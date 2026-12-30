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
import Data.Array.Accelerate.Trafo.Fusion.Solver.Default

import Data.Map (Map)
import qualified Data.Map as Map
import Data.IntMap (IntMap)
import qualified Data.IntMap as IntMap
import Data.IntSet (IntSet)
import qualified Data.IntSet as IntSet
import Data.Maybe
import Data.Monoid

import Data.String

type Cost = Int
type CounterValues = Map CCounter Int
data SolveResult = SolveResult
  { resultCost :: !Cost
  , resultSubst :: !CSubstitution
  }
instance Show SolveResult where
  show (SolveResult c k) = "SolveResult:\ncost = " ++ show c ++ "\n" ++ show k

-- | Solves the Constraints
solve :: Constraints -> Maybe SolveResult
solve constraints = do
  result <- solveWithoutTime constraints
  -- Recover time variables. Overwrite substitution to the empty substitution,
  -- since all those variables will be assigned in resultSubst result as well.
  case substituteConstraints' (resultSubst result) constraints{ cSubst = cSubstEmpty } of
    Nothing -> internalError "Solver returned a substitution that does not satisfy all constraints"
    Just constraints'
      -- Quick sanity check
      | Constraints subst [] timeBefore [] [] [] [] [] counts [] <- constraints' ->
        if sumCosts counts /= resultCost result then
          internalError "Solver returned a substitution that yields a different cost than expected"
        else
          Just $ ok (resultCost result) subst timeBefore
      -- Note: 'subst' may contain more substitutions than
      -- 'resultSubst result', as it may also have substituted time variables
      -- that were missing in 'resultSubst result'.
      | otherwise -> internalError "Solver returned a substitution that did not resolve all constraints"
  where
    ok :: Cost -> CSubstitution -> [CTimeBefore] -> SolveResult
    ok cost subst1 timeBefore 
      | subst2 <- solveTime timeBefore
      , subst <- cSubstitutionAppend subst1 subst2
      = SolveResult cost subst

-- | Solves the Constraints. The returned substitution does not assign all time
-- variables.
solveWithoutTime :: Constraints -> Maybe SolveResult
solveWithoutTime constraints = do
  constraints' <- simplify constraints
  case isSolved constraints' of
    Just result -> Just result
    Nothing
      | isCyclic constraints' -> Nothing
      | otherwise -> best $ mapMaybe solveWithoutTime $ branch constraints
    -- TODO: Prune search when the cost of a prior solution cannot be beaten
    -- TODO: Detect when the instance can be split in independent parts, and
    -- solve these separately. Note that this is more difficult to track,
    -- because of the counters which may currently have different names, but
    -- can unify later on.

simplify :: Constraints -> Maybe Constraints
simplify = go passes (Any False)
  where
    -- TODO: Add more simplification passes
    passes = [simplifyDedup, simplifyDefault]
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

isSolved :: Constraints -> Maybe SolveResult
isSolved (Constraints k [] [] [] [] [] [] [] counts []) = case counts of
  [CCount CCost n] -> Just $ SolveResult n k
  []               -> Just $ SolveResult 0 k
  _ -> Nothing
isSolved _ = Nothing

isCyclic :: Constraints -> Bool
-- If all constraints but CTimeBefore (and CCount) are solved,
-- and the simplifier could not remove those CTimeBefore constraints via
-- .Fusion.Solver.Default, then the CTimeBefore constraints must be cyclic.
isCyclic (Constraints _ [] (_:_) [] [] [] [] [] _ []) = True
-- TODO: Detect cycles earlier on, to prune the search early on.
isCyclic _ = False

sumCosts :: [CCount] -> Cost
sumCosts = sum . map cost
  where
    cost (CCount CCost n) = n
    cost _ = 0

-- | Solve the time variables, when only CTimeBefore constraints are remaining.
-- Performs topological sorting via DFS.
solveTime :: [CTimeBefore] -> CSubstitution
solveTime edges = CSubstitution IntMap.empty (fmap expectDone m) IntMap.empty IntMap.empty
  where
    m = fst $ IntSet.foldl visit (graph, Time 0) $ IntMap.keysSet graph

    graph :: IntMap VertexState
    graph = foldl' add IntMap.empty edges

    add :: IntMap VertexState -> CTimeBefore -> IntMap VertexState
    -- Note that the constraint a < b is converted to an edge in the other
    -- direction, (b, a), since DFS performs topological sorting in reverse
    -- order.
    add g (CTimeBefore a b) = IntMap.alter f (cVarIdx b) g
      where
        f Nothing = Just $ Edges [cVarIdx a]
        f (Just (Edges es)) = Just $ Edges $ cVarIdx a : es
        f _ = internalError "Expected Edges constructor"

    next :: Time -> Time
    next (Time t) = Time $ t + 1

    -- DFS
    visit :: (IntMap VertexState, Time) -> Int -> (IntMap VertexState, Time)
    visit (!g, !fresh) !idx = case IntMap.lookup idx g of
      Nothing -> (IntMap.insert idx (Done fresh) g, next fresh)
      Just Done{} -> (g, fresh)
      Just InProgress -> internalError "Solution has cyclic CTimeBefore constraints; invalid solution"
      Just (Edges neighbours)
        | g1 <- IntMap.insert idx InProgress g -- Mark this vertex as in-progress, to detect cycles
        , (g2, fresh') <- foldl' visit (g1, fresh) neighbours -- Recurse
        , g3 <- IntMap.insert idx (Done fresh') g2 -- Mark this vertex as complete
        -> (g3, next fresh')
  
    expectDone (Done t) = CValueConst t
    expectDone _ = internalError "Vertex was not handles in solveTime in fusion solver"

-- | Per vertex state in 'solveTime'.
data VertexState = Edges [Int] | InProgress | Done Time
