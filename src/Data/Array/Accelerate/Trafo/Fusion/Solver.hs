-- |
-- Module      : Data.Array.Accelerate.Trafo.Fusion.Solver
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

module Data.Array.Accelerate.Trafo.Fusion.Solver
  (solve, simplify, Cost, CounterValues, SolveResult(..)) where

import Data.Array.Accelerate.Error

import Data.Array.Accelerate.Trafo.Fusion.Constraint
import Data.Array.Accelerate.Trafo.Fusion.Substitution

-- Passes
import Data.Array.Accelerate.Trafo.Fusion.Solver.Dedup
import Data.Array.Accelerate.Trafo.Fusion.Solver.DefaultBinary

import Data.Map (Map)
import qualified Data.Map as Map
import Data.Maybe
import Data.Monoid

type Cost = Int
type CounterValues = Map CCounter Int
data SolveResult = SolveResult
  { resultCost :: Cost
  , resultSubst :: CSubstitution
  , resultCounters :: CounterValues
  }

solve :: Constraints -> Maybe SolveResult
solve constraints = do
  constraints' <- simplify constraints
  case isTrivial constraints' of
    Just trivial -> finalizeTrivial trivial
    Nothing -> best $ mapMaybe solve $ branch constraints
    -- TODO: Prune search when the cost of a prior solution cannot be beaten
    -- TODO: Detect when the instance can be split in independent parts, and
    -- solve these separately. Note that this is more difficult to track,
    -- because of the counters which may currently have different names, but
    -- can unify later on.

simplify :: Constraints -> Maybe Constraints
simplify = go passes (Any False)
  where
    -- TODO: Add more simplification passes
    passes = [simplifyDedup, simplifyDefaultBinary]
    go :: [Constraints -> Maybe (Any, Constraints)] -> Any -> Constraints -> Maybe Constraints
    -- We ran all passes, and didn't make any changes
    go [] (Any False) css = Just css
    -- We ran all passes, and did make a change.
    -- Run simplify again, until we reach a fixed point.
    go [] (Any True) css = simplify css
    go (p:ps) !anyChange !css = case p css of
      Nothing -> Nothing
      Just (anyChange', css') ->
        go ps (anyChange <> anyChange') css'

branch :: Constraints -> [Constraints]
branch css = case suggestBranchVar css of
  Nothing -> internalError "Cannot branch further on this instance in the constraint solver of fusion"
  Just var -> catMaybes
    [ substituteConstraints [CSubstitute var $ CValueConst True ] css
    , substituteConstraints [CSubstitute var $ CValueConst False] css
    ]

best :: [SolveResult] -> Maybe SolveResult
best [] = Nothing
best (r:rs) = case best rs of
  Nothing -> Just r
  Just r' -> Just $ if resultCost r < resultCost r' then r else r'

-- An instance is trivial if all variables are decided, except the time
-- variables. These are set at the very end. Furthermore, the counters
-- need to be evaluated.
data TrivialConstraints =
  TrivialConstraints CSubstitution [CTimeBefore] [CCount]

isTrivial :: Constraints -> Maybe TrivialConstraints
isTrivial (Constraints k [] timeBefores [] [] [] [] [] counts []) =
  Just $ TrivialConstraints k timeBefores counts
isTrivial _ = Nothing

finalizeTrivial :: TrivialConstraints -> Maybe SolveResult
finalizeTrivial = error "TODO: Implement final evaluation"
-- Use topological sorting to assign all time variables, then gather the counts
-- of the counters.
