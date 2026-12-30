-- |
-- Module      : Data.Array.Accelerate.Trafo.Fusion.Transform
-- Copyright   : [2012..2026] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This module implements the program transformation of fusion.
-- The analysis of fusion is implemented outside of this module.
--

module Data.Array.Accelerate.Trafo.Fusion.Transform (
  AccBlock(..), transform
) where

import Data.Array.Accelerate.AST.Operation
import Data.Array.Accelerate.AST.Partitioned
import Data.Array.Accelerate.AST.LeftHandSide
import Data.Array.Accelerate.AST.Idx
import Data.Array.Accelerate.AST.Environment
import Data.Array.Accelerate.AST.IdxSet (IdxSet)
import qualified Data.Array.Accelerate.AST.IdxSet as IdxSet
import Data.Array.Accelerate.Error
import Data.Array.Accelerate.Representation.Type
import Data.Array.Accelerate.Trafo.Operation.Substitution
import Data.Array.Accelerate.Trafo.Fusion.Constraint
import Data.Array.Accelerate.Trafo.Fusion.Environment

import Data.Maybe

-- | A block within an Accelerate program, the scope in which fusion can
-- reorder terms.
data AccBlock op env env' t where
  AccBlockExec
    :: Time
    -> IsFusibleR fusible
    -> op fusible args
    -> Args env args
    -> AccBlock op env env' t
    -> AccBlock op env env' t

  AccBlockLet
    :: Time
    -> GLeftHandSide bnd env envB
    -> Uniquenesses bnd
    -> (forall env0. TEnv env env0 -> PartitionedAcc op env0 bnd)
    -> AccBlock op envB env' t
    -> AccBlock op env  env' t
  
  AccBlockFence
    :: Time
    -> IdxSet env
    -> AccBlock op env env' t
    -> AccBlock op env env' t

  AccBlockEnd
    :: (forall env0. TEnv env env0 -> PartitionedAcc op env0 t)
    -> AccBlock op env env' t

  -- An AccBlockLet that was already placed
  AccBlockBound
    :: GLeftHandSide bnd env envB
    -> GroundVars env' bnd
    -> AccBlock op envB env' t
    -> AccBlock op env  env' t

instance Sink (AccBlock op env) where
  weaken k = \case
    -- Weakens env', which is only used in AccBlockBound.
    AccBlockBound lhs bnd next ->
      AccBlockBound lhs (mapTupR (weaken k) bnd) $ weaken k next
    -- Traverse other constructors, for recursive uses of AccBlockBound.
    AccBlockExec t f op args next -> AccBlockExec t f op args $ weaken k next
    AccBlockLet t lhs us bnd next -> AccBlockLet t lhs us bnd $ weaken k next
    AccBlockFence t waitSet next -> AccBlockFence t waitSet $ weaken k next
    AccBlockEnd acc -> AccBlockEnd acc

transform :: TEnv env env' -> AccBlock op env () t -> PartitionedAcc op env' t
transform env acc = transform' env $ weaken weakenEmpty acc

transform' :: TEnv env env' -> AccBlock op env env' t -> PartitionedAcc op env' t
transform' env (AccBlockEnd f) = f env -- Base case
transform' env (AccBlockBound lhs vars next) -- Simplify
  | env' <- pushTVars env lhs vars
  = transform' env' next
transform' env0 acc = -- Default recursive case
  case go (fromMaybe (internalError "Non-empty AccBlock should have a time") $ firstTime acc) env0 acc of
    Transform s acc' (TransformBind f) -> f $ transform' (weaken (skipWeakenIdx s) env0) acc'
    Transform _ acc' (TransformExec execs) ->
      Alet LeftHandSideUnit TupRunit (mkCluster execs) $
        transform' env0 acc'
  where
    -- Emits the instructions at the given time. Instructions at later times
    -- are preserved in the returned AccBlock in Transform.
    go :: Time -> TEnv env env' -> AccBlock op env env' t -> Transform op env env' t
    go at env (AccBlockExec t fusible op args next)
      | t == at -- Now is our time, add to TransformExec and remove from AccBlock
      , Transform s next' term <- go at env next
      = case term of
        TransformBind _ -> internalError "Exec and other nodes may not be placed at the same time"
        TransformExec execs ->
          Transform s next' $ TransformExec $
            ExecuteOp fusible op (mapArgs (weaken $ asWeaken env) args)
              : execs
      | t > at -- Not yet our time, recurse and preserve this as AccBlockExec
      , Transform s next' term <- go at env next
      = Transform
          s
          (AccBlockExec t fusible op args next')
          term
      | otherwise
      = internalError "This Exec should already have been bound at an earlier time"

    go at env (AccBlockLet t lhs us bnd body)
      | t == at -- Now is our time, bind and convert to AccBlockBound.
      , RebuildLiveLHS lhs' lhs'' vars <- rebuildLiveLHS lhs
      = Transform
          (lhsSkip lhs'')
          (AccBlockBound lhs' vars $ weaken (weakenWithLHS lhs'') body)
          (TransformBind $ Alet lhs'' us $ bnd env)
      | t > at -- Not yet our time, recurse and preserve this as AccBlockLet
      , Transform s body' term <- go at (pushTNone env lhs) body
      = Transform
          s
          (AccBlockLet t lhs us bnd body')
          term
      | otherwise
      = internalError "This binding should already have been bound at an earlier time"

    go at env (AccBlockFence t waitSet next)
      | t == at -- Now is our time, emit code and remove from AccBlock.
      = Transform
          SkipNone
          next
          (TransformBind $ Fence $ IdxSet.map (weaken $ asWeaken env) waitSet)
      | t > at -- Not yet our time.
      -- No time in 'next' will be smaller than 't', so no need to search for a
      -- time 'at' there.
      = Transform
          SkipNone
          (AccBlockFence t waitSet next)
          (TransformExec [])
      | otherwise
      = internalError "This fence should already have been placed at an earlier time"

    go _ _ (AccBlockEnd f) = Transform
      SkipNone (AccBlockEnd f) (TransformExec [])

    go at env (AccBlockBound lhs vars next)
      | env' <- pushTVars env lhs vars
      , Transform s next' term <- go at env' next
      = Transform
          s
          (AccBlockBound lhs (mapTupR (weaken $ skipWeakenIdx s) vars) next')
          term

-- | Shrinks an LHS to only contain the used variables, by removing
-- wildcards.
rebuildLiveLHS :: GLeftHandSide bnd env envB -> RebuildLiveLHS bnd env env' envB
rebuildLiveLHS (LeftHandSideWildcard tp) = RebuildLiveLHS
  (LeftHandSideWildcard TupRunit)
  (LeftHandSideWildcard tp)
  TupRunit
rebuildLiveLHS (LeftHandSideSingle tp) = RebuildLiveLHS
  (LeftHandSideSingle tp)
  (LeftHandSideSingle tp)
  (TupRsingle $ Var tp ZeroIdx)
rebuildLiveLHS (LeftHandSidePair l1 l2)
  | RebuildLiveLHS l1' l1'' v1 <- rebuildLiveLHS l1
  , RebuildLiveLHS l2' l2'' v2 <- rebuildLiveLHS l2
  = RebuildLiveLHS
    (LeftHandSidePair l1'  l2')
    (LeftHandSidePair l1'' l2'')
    (mapTupR (weaken (weakenWithLHS l2'')) v1 `TupRpair` v2)

data RebuildLiveLHS bnd env env' envB where
  -- Existentials: bnd' and envB'
  RebuildLiveLHS
    :: GLeftHandSide bnd' env envB
    -> GLeftHandSide bnd env' envB'
    -> GroundVars envB' bnd'
    -> RebuildLiveLHS bnd env env' envB

firstTime :: AccBlock op env env' t -> Maybe Time
firstTime = \case
  AccBlockExec t _ _ _ next -> go t next
  AccBlockLet t _ _ _ next -> go t next
  AccBlockFence t _ next -> go t next
  AccBlockEnd _ -> Nothing
  AccBlockBound _ _ next -> firstTime next
  where
    go :: Time -> AccBlock op env1 env' t -> Maybe Time
    go t next = case firstTime next of
      Nothing -> Just t
      Just t' -> Just $ min t t'

data Transform op env env' t where
  Transform
    -- Existential env''
    :: Skip env'' env'
    -> AccBlock op env env'' t
    -> TransformTerm op env' env'' t
    -> Transform op env env' t

data TransformTerm op env' env'' t where
  TransformBind
    :: (PartitionedAcc op env'' t -> PartitionedAcc op env' t)
    -> TransformTerm op env' env'' t
  TransformExec
    :: [ExecuteOp op env'] -- Operations that are placed together in a cluster
    -> TransformTerm op env' env' t -- Environment stays the same

data ExecuteOp op env' where
  ExecuteOp :: IsFusibleR f -> op f args -> Args env' args -> ExecuteOp op env'

mkCluster :: [ExecuteOp op env'] -> PartitionedAcc op env' ()
mkCluster [] = internalError "Empty cluster should not happen"
mkCluster [ExecuteOp NonFusibleR op args] = Exec (ExecSingle op) args
mkCluster ops = error $ "TODO: Fuse cluster of " ++ show (length ops) ++ " operations"
