-- |
-- Module      : Data.Array.Accelerate.Trafo.Fusion.Monad
-- Copyright   : [2012..2026] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This module provides a monad for gathering fusion constraints
--

module Data.Array.Accelerate.Trafo.Fusion.Monad (
  FusionM, runFusionM, fresh, freshTime, constraint, set,
  block, barrier,
  costManifest, costRead
) where

import Data.Array.Accelerate.Trafo.Fusion.Constraint
import Data.Array.Accelerate.Trafo.Fusion.Substitution
import Control.Monad
import Control.Monad.State.Strict

newtype FusionM a = FusionM (State FusionState a)
  deriving (Functor, Applicative, Monad)

data FusionState = FusionState !Int !Constraints ![CSubstitute] !(Maybe (CVar Time))

runFusionM :: FusionM a -> (Constraints, [CSubstitute], a)
runFusionM (FusionM m)
  | empty <- FusionState 0 cEmpty [] Nothing
  , (a, FusionState _ cs k _) <- runState m empty
  = (cs, k, a)

fresh :: CType t -> FusionM (CVar t)
fresh tp = FusionM $ state $ \(FusionState idx cs k b) ->
  (CVar tp idx, FusionState (idx+1) cs k b)

-- | Creates a fresh time variable in the current block
freshTime :: FusionM (CVar Time)
freshTime = do
  t <- fresh CTypeTime
  b <- getBarrier
  forM_ b $ \t' ->
    constraint $ CTimeBefore t' t
  return t

constraint :: Constraint c => c -> FusionM ()
constraint c = FusionM $ modify' $ \(FusionState idx cs k b) ->
  FusionState idx (addConstraint c cs) k b

set :: CVar t -> CValue t -> FusionM ()
set var value = FusionM $ modify' $ \(FusionState idx cs k b) ->
  FusionState idx cs (CSubstitute var value : k) b

-- | Starts a new block, the scope in which fusion reorder operations.
block :: FusionM a -> FusionM a
block f = do
  oldBarrier <- FusionM $ state $ \(FusionState idx cs k b) ->
    (b, FusionState idx cs k Nothing)
  result <- f
  FusionM $ state $ \(FusionState idx cs k _) ->
    (result, FusionState idx cs k oldBarrier)

getBarrier :: FusionM (Maybe (CVar Time))
getBarrier = do
  FusionState _ _ _ b <- FusionM get
  return b

-- | Marks that all later operations are placed after the given time.
-- The first argument must be after the current barrier, ie there should be a
-- constraint that the current barrier <= t.
barrier :: CVar Time -> FusionM ()
barrier t = FusionM $ modify' $ \(FusionState idx cs k _) ->
  FusionState idx cs k $ Just t

-- | The cost to allocate an array in memory (ie make it manifest)
costManifest :: Int
costManifest = 1

-- | The cost to read from an array (opposed to fusing with the producer)
costRead :: Int
costRead = 1
