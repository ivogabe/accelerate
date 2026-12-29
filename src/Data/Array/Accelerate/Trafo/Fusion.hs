-- |
-- Module      : Data.Array.Accelerate.Trafo.Fusion
-- Copyright   : [2012..2026] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This module implements fusion.
--

module Data.Array.Accelerate.Trafo.Fusion (

  convertAfun,
  module Data.Array.Accelerate.Trafo.Fusion.Operation,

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
import Data.Array.Accelerate.Trafo.WeakenedEnvironment
import Data.Array.Accelerate.Trafo.Exp.Substitution
import Data.Array.Accelerate.Trafo.Operation.Substitution
import Data.Array.Accelerate.Trafo.Fusion.Constraint
import Data.Array.Accelerate.Trafo.Fusion.Environment
import Data.Array.Accelerate.Trafo.Fusion.Solver
import Data.Array.Accelerate.Trafo.Fusion.Substitution
import Data.Array.Accelerate.Trafo.Fusion.Monad
import Data.Array.Accelerate.Trafo.Fusion.Operation

import Control.Monad
import Data.Kind
import Data.Maybe
import Data.String

convertAfun
  :: forall op f.
     FusionOp op
  => OperationAfun op () f
  -> PartitionedAfun op () f
convertAfun = go Empty WEmpty
  where
    go :: AEnv env -> TEnv env env -> OperationAfun op env t -> PartitionedAfun op env t
    go aenv tenv (Alam lhs f) =
      Alam lhs $
        go (pushA aenv lhs (TupRsingle Shared) Nothing) (pushT tenv lhs) f
    go aenv tenv (Abody acc)
      | (constraints, substitutes, p1) <- runFusionM $ convert aenv acc
      , Just constraints' <- substituteConstraints substitutes constraints
      , internalError $ fromString $ "Fusion constraints:\n" ++ show constraints ++ show substitutes ++ "\nAfter substitution:\n" ++ show constraints' ++ "\nAfter simplifier:\n" ++ show (simplify constraints')
      , Just solution <- solve constraints'
      , Phase2Single result <- asSingle $ phase2 p1 $ resultSubst solution
      = Abody $ result tenv
      | otherwise
      = internalError "Fusion constraints could not be solved"

    pushT :: TEnv env env -> GLeftHandSide t env env' -> TEnv env' env'
    pushT tenv LeftHandSideWildcard{} = tenv
    pushT tenv (LeftHandSideSingle _) = WPushB tenv (JustIdx ZeroIdx)
    pushT tenv (LeftHandSidePair l1 l2) = pushT (pushT tenv l1) l2

data Phase1 phase2 (op :: IsFusible -> Type -> Type) env t = Phase1
  { reads1 :: IdxSet env
  , writes1 :: IdxSet env
  , phase2 :: CSubstitution -> phase2 op env t
  }

data Phase2 op env t
  = Phase2AsBlock (Phase2Block op env t)
  | Phase2AsSingle (Phase2Single op env t)

-- | Phase 2 for a block (see AccBlock)
newtype Phase2Block op env t = Phase2Block (AccBlock op env t)

-- | Phase 2 for single values
newtype Phase2Single op env t = Phase2Single (forall env0. TEnv env env0 -> PartitionedAcc op env0 t)

asBlock :: Phase2 op env t -> Phase2Block op env t
asBlock (Phase2AsBlock p) = p
asBlock (Phase2AsSingle (Phase2Single f)) = Phase2Block $ AccBlockEnd f

asSingle :: Phase2 op env t -> Phase2Single op env t
asSingle (Phase2AsSingle p) = p
asSingle (Phase2AsBlock (Phase2Block b)) = Phase2Single $ \k -> transform k b

-- Add non-fusible time relations between this block and its inputs
blockInputs :: AEnv env -> CVar Time -> IdxSet env -> IdxSet env -> FusionM ()
blockInputs env tStart readSet writeSet = do
  IdxSet.envForEach env readSet $ \(Info mt' _ fusion _) -> do
    forM_ mt' $ \t' -> constraint $ CTimeBefore t' tStart
    case fusion of
      InfoFusible _ isManifest -> set isManifest $ CValueConst True
      _ -> pure ()
  IdxSet.envForEach env writeSet $ \(Info mt' rs _ _) -> do
    forM_ mt' $ \t' -> constraint $ CTimeBefore t' tStart
    forM_ rs $ \(r, _) -> constraint $ CTimeBefore r tStart

-- Updates the environment for the side effects of a block.
blockEffects :: AEnv env -> CVar Time -> IdxSet env -> IdxSet env -> AEnv env
blockEffects env tEnd readSet writeSet
  -- For all writes: reset the readers set, update produce time to tEnd
  | env' <- IdxSet.envMapEach
    (\(Info _ _ _ inplace) -> Info (Just tEnd) [] InfoNonFusible inplace)
    env
    writeSet
  -- For all reads: add tEnd to readers set
  = IdxSet.envMapEach
    (\(Info mt readers fusion inplace) -> Info mt ((tEnd, Nothing) : readers) fusion inplace)
    env'
    readSet

convertSingle
  :: forall op env t.
     FusionOp op
  => AEnv env
  -> OperationAcc op env t
  -> FusionM (CVar Time, Phase1 Phase2Single op env t)
convertSingle env acc = do
  phase1 <- block' env $ \env' ->
    convert env' acc

  t <- freshTime

  blockInputs env t (reads1 phase1) (writes1 phase1)

  return (t, phase1{ phase2 = asSingle . phase2 phase1 })

convertBlock
  :: forall op env t.
     FusionOp op
  => AEnv env
  -> OperationAcc op env t
  -> FusionM (Phase1 Phase2Block op env t)
convertBlock env acc = do
  phase1 <- convert env acc
  return phase1{ phase2 = asBlock . phase2 phase1 }

convert
  :: forall op env t.
     FusionOp op
  => AEnv env
  -> OperationAcc op env t
  -> FusionM (Phase1 Phase2 op env t)
convert env = \case
  -- Simple cases (see definition of 'simple' below)
  Return vars ->
    simple (Return vars) $ IdxSet.fromVars vars
  Manifest var ->
    simple (Return $ TupRsingle $ var) $ IdxSet.singletonVar var
  Compute expr ->
    simple (Compute expr) $ IdxSet.fromVarList $ expGroundVars expr
  Alloc shr tp sh ->
    simple (Alloc shr tp sh) $ IdxSet.fromVars sh
  Use tp n b ->
    simple (Use tp n b) $ IdxSet.empty
  Unit var ->
    simple (Unit var) $ IdxSet.singletonVar var
  Atrace msg descs ->
    simple (Atrace msg descs) $ arrayDescriptorsIdxSet descs
  Aassert msg expr ->
    simple (Aassert msg expr) $ IdxSet.fromVarList $ expGroundVars expr
  Aassume expr ->
    simple (Aassume expr) $ IdxSet.fromVarList $ expGroundVars expr

  -- Control flow
  Acond cond true false -> do
    t <- freshTime

    -- Start new blocks, to not mix contents of branches with operations
    -- outside this branch.
    true'  <- block' env $ \env' -> convert env' true
    false' <- block' env $ \env' -> convert env' false

    let readSet = IdxSet.singletonVar cond `IdxSet.union` reads1 true' `IdxSet.union` reads1 false'
    let writeSet = writes1 true' `IdxSet.union` writes1 false'
    blockInputs env t readSet writeSet

    return $ Phase1 readSet writeSet $ \solution -> Phase2AsSingle $ Phase2Single $
      \k ->
        let
          Phase2Single true''  = asSingle $ phase2 true'  solution
          Phase2Single false'' = asSingle $ phase2 false' solution
        in Acond (weaken (asWeaken k) cond) (true'' k) (false'' k)

  Awhile us cond step initial -> undefined

  -- Chain of let-bindings. Fusion can reorder statements here (and fuse
  -- multiple Exec nodes)

  -- Exec nodes are only handled as binding of an Alet
  acc@Exec{} -> convert env $ Alet (LeftHandSideWildcard TupRunit) TupRunit acc $ Return TupRunit
  -- Exec node in let binding
  Alet (LeftHandSideWildcard TupRunit) _ (Exec (ExecOp fusible op) args) next -> do
    t <- freshTime
    let readSet = IdxSet.fromList $ argsInputs args
    let writeSet = IdxSet.fromList $ argsOutputs args
    (env', nonFusibleReads, nonFusibleWrites) <- case fusible of
      FusibleR -> do
        ((), env') <- runFusionOpM env t $ fusionOp op args
        return
          ( env'
          , IdxSet.fromList $ argsNonFusibleInputs args
          , IdxSet.fromList $ argsNonFusibleOutputs args
          )
      NonFusibleR ->
        return (env, readSet, writeSet)
    blockInputs env' t nonFusibleReads nonFusibleWrites
    let env'' = blockEffects env' t nonFusibleReads nonFusibleWrites
    next' <- convertBlock env'' next

    -- Read set: variables read by op (but not overwritten by next), or read by next
    let fullReadSet = (readSet IdxSet.\\ writes1 next') `IdxSet.union` reads1 next'
    -- Write set: variables written to by op or next
    let fullWriteSet = writeSet `IdxSet.union` writes1 next'

    return $ Phase1 fullReadSet fullWriteSet $
      \solution -> Phase2AsBlock $ Phase2Block $
        let
          Phase2Block next'' = phase2 next' solution
        in
          AccBlockExec
            (solutionLookup t solution)
            fusible
            op
            args
            next''
  -- Let binding, not of an Exec node
  Alet lhs us bnd body -> do
    -- Handle binding
    bnd' <- block' env $ \env' -> convert env' bnd
    tBnd <- freshTime

    -- Handle inputs, effects and output of binding
    blockInputs env tBnd (reads1 bnd') (writes1 bnd')
    let env' = blockEffects env tBnd (reads1 bnd') (writes1 bnd')
    let env'' = pushA env' lhs us (Just tBnd)

    -- Handle body
    body' <- convertBlock env'' body

    -- Read set: variables read by bnd (but not overwritten by body), or read by body
    let readSet = (reads1 bnd' IdxSet.\\ IdxSet.drop' lhs (writes1 body')) `IdxSet.union` IdxSet.drop' lhs (reads1 body')
    -- Write set: variables written to by bnd or body
    let writeSet = writes1 bnd' `IdxSet.union` IdxSet.drop' lhs (writes1 body') 

    return $ Phase1 readSet writeSet $
      \solution -> Phase2AsBlock $ Phase2Block $
        let
          Phase2Single bnd'' = asSingle $ phase2 bnd' solution
          Phase2Block body'' = phase2 body' solution
        in
          AccBlockLet
            (solutionLookup tBnd solution)
            lhs
            us
            bnd''
            body''

  Fence waitSet next -> do
    t <- freshTime
    barrier t
    IdxSet.envForEach env waitSet $ \(Info mt' _ _ _) ->
      forM_ mt' $ \t' -> constraint $ CTimeBefore t' t

    next' <- convertBlock env next

    return $ Phase1 (waitSet `IdxSet.union` reads1 next') (writes1 next') $
      \solution -> Phase2AsBlock $ Phase2Block $
        let
          Phase2Block next'' = phase2 next' solution
        in
          AccBlockFence
            (solutionLookup t solution)
            waitSet
            next''
  where
    -- Default implementation for 'simple' terms. These terms should:
    -- * Not have OperationAcc subterms
    -- * Not have side effects (ie only read from variables, no writing)
    -- * Not interact with fusion in any other way
    -- These terms can still be reordered, but will not be broken up or
    -- combined with other terms.
    simple :: PartitionedAcc op env t -> IdxSet env -> FusionM (Phase1 Phase2 op env t)
    simple acc' readSet = do
      t <- freshTime
      blockInputs env t readSet IdxSet.empty

      return $ Phase1 readSet IdxSet.empty $ const $ Phase2AsSingle $ Phase2Single $
        \k -> weaken (asWeaken k) acc'

pushA :: AEnv env -> GLeftHandSide t env env' -> Uniquenesses t -> Maybe (CVar Time) -> AEnv env'
pushA env LeftHandSideWildcard{} _ _ = env
pushA env LeftHandSideSingle{} (TupRsingle _) t = env `Push` Info t [] InfoNonFusible InfoShared
  -- TODO: Check uniqueness, and choose between InfoShared and InfoUnique
pushA _ LeftHandSideSingle{} _ _ = internalError "Tuple mismatch"
pushA env (LeftHandSidePair l1 l2) (TupRpair u1 u2) t = pushA (pushA env l1 u1 t) l2 u2 t
pushA env (LeftHandSidePair l1 l2) (TupRsingle Shared) t = pushA (pushA env l1 (TupRsingle Shared) t) l2 (TupRsingle Shared) t

-- | A block within an Accelerate program, the scope in which fusion can
-- reorder terms.
data AccBlock op env t where
  AccBlockExec
    :: Time
    -> IsFusibleR fusible
    -> op fusible args
    -> Args env args
    -> AccBlock op env t
    -> AccBlock op env t

  AccBlockLet
    :: Time
    -> GLeftHandSide bnd env env'
    -> Uniquenesses bnd
    -> (forall env0. TEnv env env0 -> PartitionedAcc op env0 bnd)
    -> AccBlock op env' t
    -> AccBlock op env  t

  -- TODO: Add constructor for already-placed let-bindings?
  -- 'transform' would then convert AccBlockLet to this new constructor,
  -- when it handles the time of the AccBlockLet.
  
  AccBlockFence
    :: Time
    -> IdxSet env
    -> AccBlock op env t
    -> AccBlock op env t

  AccBlockEnd
    :: (forall env0. TEnv env env0 -> PartitionedAcc op env0 t)
    -> AccBlock op env t

transform :: TEnv env env' -> AccBlock op env t -> PartitionedAcc op env' t 
transform _ = undefined
