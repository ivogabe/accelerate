-- |
-- Module      : Data.Array.Accelerate.Trafo.Fusion.Solver.Dedup
-- Copyright   : [2012..2026] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This module implements a pass for the solver, that simplifies constraints
-- by removing duplicate constraints, and combining information from similar
-- looking constraints.
--

module Data.Array.Accelerate.Trafo.Fusion.Solver.Dedup ( simplifyDedup ) where

import Data.Array.Accelerate.Trafo.Fusion.Constraint
import Data.Array.Accelerate.Trafo.Fusion.Substitution

import Data.List (sort)
import Data.Monoid

simplifyDedup :: Constraints -> Maybe (Any, Constraints)
simplifyDedup css
  | css' <- sortDedup css
  , subst1 <- aliasesFromBeforeOrEq (cTimeBeforeOrEq css')
  , subst2 <- matchBeforeOrEq (cTimeBeforeOrEq css') (cTimeBefore css')
  , subst3 <- matchManifestEq (cEqConstIf css') (cManifest css')
  , subst <- subst1 ++ subst2 ++ subst3
  , css'' <- css'{ cManifestIf = matchManifestIf (cManifestIf css') (cManifest css') }
  -- Track whether this pass made a change:
  = (Any (not $ null subst) <> Any (cManifestIf css' /= cManifestIf css''), ) <$>
    substituteConstraints subst css''

-- | Sorts the lists of constraints, and deduplicates the constraints.
-- For most constraints, this means that equal constrains are deduplicated.
-- For CCount and CCountIf, we combine constraints on the same counter (and
-- boolean variable) by summing their values. See the instances of
-- CombineConstraint.
sortDedup :: Constraints -> Constraints
sortDedup (Constraints subst cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8) = Constraints subst
  (go cs0) (go cs1) (go cs2) (go cs3) (go cs4) (go cs5) (go cs6) (go cs7) (go cs8)
  where
    go :: CombineConstraint c => [c] -> [c]
    go cs = case sort cs of
      c : cs' -> go' c cs'
      [] -> []

    go' :: CombineConstraint c => c -> [c] -> [c]
    go' c1 (c2:cs) = case combine c1 c2 of
      Just c  -> go' c cs
      Nothing -> c1 : go' c2 cs
    go' c [] = [c]

class (Ord c, Constraint c) => CombineConstraint c where
  combine :: c -> c -> Maybe c
  combine c1 c2
    | c1 == c2  = Just c1
    | otherwise = Nothing

instance CombineConstraint COr where
instance CombineConstraint CTimeBefore where
instance CombineConstraint CTimeBeforeOrEq where
instance CombineConstraint CEqIf where
instance CombineConstraint CEqConstIf where
instance CombineConstraint CManifest where
instance CombineConstraint CManifestIf where

instance CombineConstraint CCount where
  combine (CCount c n) (CCount c' n')
    | c == c' = Just $ CCount c $ n + n'
    | otherwise = Nothing

instance CombineConstraint CCountIf where
  combine (CCountIf x c n) (CCountIf x' c' n')
    | x == x'
    , c == c' = Just $ CCountIf x c $ n + n'
    | otherwise = Nothing

aliasesFromBeforeOrEq :: [CTimeBeforeOrEq] -> [CSubstitute]
aliasesFromBeforeOrEq = \case
  [] -> []
  c:cs -> go c cs
  where
    go :: CTimeBeforeOrEq -> [CTimeBeforeOrEq] -> [CSubstitute]
    go _ [] = []
    go c0@(CTimeBeforeOrEq x a b) (c1@(CTimeBeforeOrEq x' a' b') : cs)
      | a == a'
      , b == b'
      = CSubstitute x (CValueVar x') : go c0 cs
      | otherwise
      = go c1 cs

-- | Matches a 'CTimeBeforeOrEq x a b' with 'CTimeBefore a b',
-- setting 'x' to True.
-- The input lists should be sorted.
matchBeforeOrEq
  :: [CTimeBeforeOrEq]
  -> [CTimeBefore]
  -> [CSubstitute]
matchBeforeOrEq (c0:cs0) (d0:ds0) = merge c0 cs0 d0 ds0
  where
    -- Similar to merge in merge sort, combine the two lists
    merge :: CTimeBeforeOrEq -> [CTimeBeforeOrEq] -> CTimeBefore -> [CTimeBefore] -> [CSubstitute]
    merge c@(CTimeBeforeOrEq x a b) cs d ds = case compare c' d of
      -- When equal, set x to true and recurse.
      -- We need to drop c, since we handled that. We could preserve d in case
      -- there is also an 'CTimeBeforeOrEq y a b' (same times, different
      -- boolean), but that is already handled in 'aliasesFromBeforeOrEq'.
      EQ -> CSubstitute x (CValueConst True) : matchBeforeOrEq cs ds
      -- When c is smaller, drop c and recurse
      LT
        | e:es <- cs -> merge e es d ds
        | otherwise -> []
      -- When d is smaller, drop d and recurse
      GT
        | e:es <- ds -> merge c cs e es
        | otherwise -> []
      where
        c' = CTimeBefore a b
matchBeforeOrEq _ _ = [] -- At least one of the inputs is empty

-- | When a 'CTimeBeforeOrEq x a b' matches with a 'CTimeBefore a b',
-- removes the CTimeBeforeOrEq constraint.
-- The input lists should be sorted.
matchManifestIf
  :: [CManifestIf]
  -> [CManifest]
  -> [CManifestIf]
matchManifestIf (c0:cs0) (d0:ds0) = merge c0 cs0 d0 ds0
  where
    merge :: CManifestIf -> [CManifestIf] -> CManifest -> [CManifest] -> [CManifestIf]
    merge c@(CManifestIf _ dir) cs d ds = case compare c' d of
      -- When equal, drop 'c'.
      -- Keep d in recursion, since there may be another CManifestIf with the
      -- same direction variable, but a different boolean.
      EQ
        | e:es <- cs -> merge e es d ds
        | otherwise -> []
      -- When c is smaller, output c, and recurse without c
      LT
        | e:es <- cs -> c : merge e es d ds
        | otherwise -> [c]
      -- When d is smaller, recurse without d
      GT
        | e:es <- ds -> merge c cs e es
        | otherwise -> c : cs
      where
        c' = CManifest dir
matchManifestIf cs _ = cs -- At least one of the inputs is empty

-- | When we find a constraint 'CEqConstIf x dir val' and 'CManifest dir',
-- and val >= 0, then we set x = False.
matchManifestEq
  :: [CEqConstIf]
  -> [CManifest]
  -> [CSubstitute]
matchManifestEq (c0:cs0) (d0:ds0) = merge c0 cs0 d0 ds0
  where
    merge :: CEqConstIf -> [CEqConstIf] -> CManifest -> [CManifest] -> [CSubstitute]
    merge c@(CEqConstIf x dir val) cs d@(CManifest dir') ds = case cVarType dir of
      CTypeDir -> case compare dir dir' of
        -- When equal, and val >= 0, then set x to False and recurse without c.
        EQ
          | not $ dirIsManifest val ->
            CSubstitute (cBoolVar x) (CValueConst $ cBoolNegated x) : merge' cs d ds
          | otherwise ->
            merge' cs d ds
        -- When c is smaller, recurse without c
        LT -> merge' cs d ds
        -- When d is smaller, recurse without d
        GT
          | e:es <- ds -> merge c cs e es
          | otherwise -> []
      _ ->
        -- CEqConstIf is first ordered on the type of the second field, so
        -- CTypeDir is in the front of the list. As soon as we see another type
        -- we can exit.
        []
    merge' :: [CEqConstIf] -> CManifest -> [CManifest] -> [CSubstitute]
    merge' (c:cs) d ds = merge c cs d ds
    merge' [] _ _ = []
matchManifestEq _ _ = [] -- At least one of the inputs is empty
