{-# LANGUAGE AllowAmbiguousTypes #-}
-- |
-- Module      : Data.Array.Accelerate.Trafo.Fusion.Solver.DefaultBinary
-- Copyright   : [2012..2026] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This module implements a pass for the solver, that defaults variables to
-- True or False, when there are no (direct) disadvantages.
-- For instance, if a boolean variable d is only used in constraints of the
-- form 'if x then ..', then x will be set to False.
--

module Data.Array.Accelerate.Trafo.Fusion.Solver.DefaultBinary ( simplifyDefaultBinary ) where

import Data.Array.Accelerate.Trafo.Fusion.Constraint
import Data.Array.Accelerate.Trafo.Fusion.Substitution

import Data.Maybe
import Data.IntMap (IntMap)
import qualified Data.IntMap as IntMap
import Data.Monoid

-- Count true and false occurrences of boolean variables,
-- and -1 and -2 occurrences of direction variables.
-- Default them if only one of these occur for a certain variable.
--
-- Otherwise, we can use the occurrence counts to choose a variable to branch
-- on.

simplifyDefaultBinary :: Constraints -> Maybe (Any, Constraints)
simplifyDefaultBinary css
  | OccurrencesMap m <- occurrences css
  , subst <- mapMaybe f $ IntMap.toList m
  -- Track whether this pass made a change:
  = (Any (not $ null subst), ) <$>
    substituteConstraints subst css
  where
    f (idx, occ)
      -- If there are no constraints that are not solved by setting this
      -- variable to False, set it to False.
      | occFalse occ == 0 = Just $ CSubstitute (CVar CTypeBool idx) (CValueConst False)
      -- Similar for True
      | occTrue  occ == 0 = Just $ CSubstitute (CVar CTypeBool idx) (CValueConst True)
      -- Otherwise, we cannot set this variable
      | otherwise = Nothing

occurrences :: Constraints -> OccurrencesMap
occurrences (Constraints _ cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8) =
  go cs8 $ go cs7 $ go cs6 $ go cs5 $ go cs4 $ go cs3 $ go cs2 $ go cs1 $ go cs0 empty
  where
    go :: forall c. CountConstraint c => [c] -> OccurrencesMap -> OccurrencesMap
    go cs m
      | hasBools @c = foldl' (flip countConstraint) m cs
      | otherwise = m

    empty = OccurrencesMap IntMap.empty

newtype OccurrencesMap = OccurrencesMap (IntMap Occurrences)

data Occurrences = Occurrences {
  -- | Number of constraints that are NOT directly satisfied by setting this
  -- variable to False, or do NOT lower a counter
  occFalse :: {-# UNPACK #-} !Int,
  -- | Number of constraints that are NOT directly satisfied by setting this
  -- variable to True, or do NOT lower a counter
  occTrue :: {-# UNPACK #-} !Int
}

instance Semigroup Occurrences where
  Occurrences f t <> Occurrences f' t' = Occurrences (f + f') (t + t')

add :: CVar Bool -> Occurrences -> OccurrencesMap -> OccurrencesMap
add var occ (OccurrencesMap m) =
  OccurrencesMap $ IntMap.insertWith (<>) (cVarIdx var) occ m

add' :: CBoolOperand -> Occurrences -> OccurrencesMap -> OccurrencesMap
add' (CBoolOperand negated var) (Occurrences f t)
  | negated   = add var (Occurrences f t)
  | otherwise = add var (Occurrences t f) -- flip

class Constraint c => CountConstraint c where
  hasBools :: Bool
  hasBools = True
  countConstraint :: c -> OccurrencesMap -> OccurrencesMap

instance CountConstraint COr where
  countConstraint (COr operands) m = foldl' f m operands
    where
      f m' operand = add' operand (Occurrences 1 0) m'

instance CountConstraint CTimeBefore where
  hasBools = False
  countConstraint _ m = m

instance CountConstraint CTimeBeforeOrEq where
  countConstraint (CTimeBeforeOrEq x _ _) = add x (Occurrences 1 1)

instance CountConstraint CEqIf where
  countConstraint (CEqIf x a b) = case cVarType a of
    CTypeBool ->
      add' x (Occurrences 0 1)
      . add a (Occurrences 1 1)
      . add b (Occurrences 1 1)
    _ -> add' x (Occurrences 0 1)

instance CountConstraint CEqConstIf where
  countConstraint (CEqConstIf x a _) = case cVarType a of
    CTypeBool ->
      add' x (Occurrences 0 1)
      . add a (Occurrences 1 1)
    _ -> add' x (Occurrences 0 1)

instance CountConstraint CManifest where
  hasBools = False
  countConstraint _ m = m

instance CountConstraint CManifestIf where
  countConstraint (CManifestIf x _) = add x (Occurrences 0 1)

instance CountConstraint CCount where
  hasBools = False
  countConstraint _ m = m

instance CountConstraint CCountIf where
  -- For cost, lower is better
  countConstraint (CCountIf x CCost n)
    | n >= 0    = add x (Occurrences 0 1)
    | otherwise = add x (Occurrences 1 0)
  -- For all other counters, we assume higher is better
  countConstraint (CCountIf x _ n)
    | n >= 0    = add x (Occurrences 1 0)
    | otherwise = add x (Occurrences 0 1)
