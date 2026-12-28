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
  Block(..), block, getBlock, barrier,
  costManifest, costRead
) where

import Data.Array.Accelerate.Trafo.Fusion.Constraint
import Data.Array.Accelerate.Trafo.Fusion.Substitution
import Control.Monad.State.Strict

newtype FusionM a = FusionM (State FusionState a)
  deriving (Functor, Applicative, Monad)

data FusionState = FusionState !Int !Constraints ![CSubstitute] !Block

data Block = Block { blockStart :: !(CVar Time), blockEnd :: !(CVar Time) }

runFusionM :: FusionM a -> (Constraints, [CSubstitute], a)
runFusionM m
  | tStart <- CVar CTypeTime 0
  , tEnd <- CVar CTypeTime 1
  , empty <- FusionState 2 cEmpty [] (Block tStart tEnd)
  -- Extend 'm' with adding a default constraint
  , FusionM m' <- constraint (CTimeBefore tStart tEnd) >> m
  , (a, FusionState _ cs k _) <-
    runState m' empty
  = (cs, k, a)

fresh :: CType t -> FusionM (CVar t)
fresh tp = FusionM $ state $ \(FusionState idx cs k b) ->
  (CVar tp idx, FusionState (idx+1) cs k b)

-- | Creates a fresh time variable in the current block
freshTime :: FusionM (CVar Time)
freshTime = do
  t <- fresh CTypeTime
  b <- getBlock
  constraint $ CTimeBefore (blockStart b) t
  constraint $ CTimeBefore t (blockEnd b)
  return t

constraint :: Constraint c => c -> FusionM ()
constraint c = FusionM $ modify' $ \(FusionState idx cs k b) ->
  FusionState idx (addConstraint c cs) k b

set :: CVar t -> CValue t -> FusionM ()
set var value = FusionM $ modify' $ \(FusionState idx cs k b) ->
  FusionState idx cs (CSubstitute var value : k) b

-- | Starts a new block, the building block in which fusion reorder operations.
block :: FusionM a -> FusionM (Block, a)
block f = do
  tStart <- fresh CTypeTime
  tEnd <- fresh CTypeTime
  oldBlock <- FusionM $ state $ \(FusionState idx cs k b) ->
    (b, FusionState idx cs k $ Block tStart tEnd)
  -- TODO: Are these constraints needed: any block already forms its own
  -- scope/namespace.
  -- Results of the solver might be easier to interpret for humans if we keep
  -- those constraints, though.
  constraint $ CTimeBefore (blockStart oldBlock) tStart
  constraint $ CTimeBefore tStart tEnd
  constraint $ CTimeBefore tEnd (blockEnd oldBlock)
  result <- f
  FusionM $ state $ \(FusionState idx cs k _) ->
    ((oldBlock, result), FusionState idx cs k oldBlock)

getBlock :: FusionM Block
getBlock = do
  FusionState _ _ _ b <- FusionM get
  return b

-- | Marks that all later operations are placed after the given time.
-- The first argument must be in the current block, ie there should be a
-- constraint that the current block start <= t.
barrier :: CVar Time -> FusionM ()
barrier t = FusionM $ modify' $ \(FusionState idx cs k (Block _ tEnd)) ->
  FusionState idx cs k $ Block t tEnd

-- | The cost to allocate an array in memory (ie make it manifest)
costManifest :: Int
costManifest = 1

-- | The cost to read from an array (opposed to fusing with the producer)
costRead :: Int
costRead = 1
