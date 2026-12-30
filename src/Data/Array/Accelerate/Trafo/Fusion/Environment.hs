-- |
-- Module      : Data.Array.Accelerate.Trafo.Fusion.Environment
-- Copyright   : [2012..2026] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This module provides the a solver for the constraint language used during
-- the Fusion pass.
--

module Data.Array.Accelerate.Trafo.Fusion.Environment where

import Data.Array.Accelerate.AST.Idx
import Data.Array.Accelerate.AST.Environment
import Data.Array.Accelerate.AST.LeftHandSide
import Data.Array.Accelerate.AST.Operation
import Data.Array.Accelerate.Array.Buffer
import Data.Array.Accelerate.Error
import Data.Array.Accelerate.Representation.Type
import Data.Array.Accelerate.Trafo.Substitution
import Data.Array.Accelerate.Trafo.Exp.Substitution
import Data.Array.Accelerate.Trafo.WeakenedEnvironment
import Data.Array.Accelerate.Trafo.Fusion.Constraint
import Data.Array.Accelerate.Trafo.Fusion.Monad

-- | Environment during fusion analysis (phase 1)
type AEnv = Env Info

-- | Info stored in environment
data Info t = Info
  -- | Time when this value was produced (initially defined, or last written
  -- to).
  -- Nothing when this value is definitely available. This is the case when
  -- the variable is introduced in a parent block; these CTimeBefore
  -- constraints are generated elsewhere via the IdxSet of read variables.
  { infoProduced :: !(Maybe (CVar Time))
  -- | List of readers of this value, grouped with their read order. This is
  -- used to detect horizontal fusion.
  --
  -- Furthermore, later write operations are placed after all readers.
  -- Only relevant when input program already contains in-place updates.
  , infoReaders :: ![(CVar Time, Maybe (CVar Dir))]
  , infoFusion :: !(InfoFusion t)
  , infoInplace :: !(InfoInplace t)
  }

type Infos = TupR Info

data InfoFusion t where
  InfoNonFusible :: InfoFusion t
  InfoFusible
    -- | Order in which the elements are produced
    :: !(CVar Dir)
    -- | Whether this array is manifest (ie whether dir < 0)
    -> !(CVar Bool)
    -- TODO: Add CVar Size for old InFoldSize, to prevent bug of zipWith after 2 folds over different sizes.
    -> InfoFusion t

data InfoInplace t where
  InfoShared :: InfoInplace t
  -- TODO: InfoUnique :: {- ... -> -} InfoInplace t

data Transformed env t where
  TransformedTo :: Idx env t -> Transformed env t
  TransformedNotYet :: Transformed env t

block' :: AEnv env -> (AEnv env -> FusionM a) -> FusionM a
block' env f = block (f $ mapEnv strip env)
  where
    strip :: Info t -> Info t
    strip _ = Info Nothing [] InfoNonFusible InfoShared
    -- TODO: Should we preserve in-place update info?
    -- In-place update in a conditional could be fine, but perhaps too rare to
    -- be worthwhile to implement that.

-- | Environment during the program transformation (phase 2 of fusion)
type TEnv env env0 = WEnv' MaybeIdx env0 env

data MaybeIdx env0 t = NoIdx | JustIdx !(Idx env0 t)

instance Sink MaybeIdx where
  weaken k = \case
    NoIdx -> NoIdx
    JustIdx idx -> JustIdx $ weaken k idx

tLookup :: Idx env t -> WEnv' MaybeIdx env0 env -> Maybe (Idx env0 t)
tLookup idx env = case wprj' weakenId idx env of
  NoIdx -> Nothing
  JustIdx idx' -> Just idx'

asWeaken :: TEnv env env0 -> env :> env0
asWeaken env = Weaken $ \idx -> case wprj' weakenId idx env of
  NoIdx -> internalError "Index missing after fusion, is a constraint missing?"
  JustIdx idx' -> idx'

pushTNone :: TEnv env env0 -> GLeftHandSide t env envB -> TEnv envB env0
pushTNone env LeftHandSideWildcard{} = env
pushTNone env LeftHandSideSingle{} = WPushA env NoIdx
pushTNone env (LeftHandSidePair l1 l2) = pushTNone (pushTNone env l1) l2

pushTVars :: TEnv env env0 -> GLeftHandSide t env envB -> GroundVars env0 t -> TEnv envB env0
pushTVars env LeftHandSideWildcard{} _ = env
pushTVars env (LeftHandSideSingle _) (TupRsingle v) = WPushA env (JustIdx $ varIdx v)
pushTVars env (LeftHandSidePair l1 l2) (TupRpair v1 v2) = pushTVars (pushTVars env l1 v1) l2 v2
