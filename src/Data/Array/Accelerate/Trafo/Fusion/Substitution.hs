-- |
-- Module      : Data.Array.Accelerate.Trafo.Fusion.Substitution
-- Copyright   : [2012..2026] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This module provides the constraint language used by the fusion pass.
--

module Data.Array.Accelerate.Trafo.Fusion.Substitution (
  substituteConstraints, substituteConstraints',
  cToSubstitution, cSubstitutionAppend,
  CSubstitution, CSubstitute(..),
  solutionLookup
) where

import Data.Array.Accelerate.Error
import Data.Array.Accelerate.Trafo.Fusion.Constraint
import Data.List (sort)
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import Data.Bits
import Data.Either
import Data.Maybe
import Data.Typeable
import Data.Foldable

-- Data type CSubstitution is defined in Constraint.hs, as it is part of data
-- Constraints and require circular imports if defined in this file.

substituteConstraints :: [CSubstitute] -> Constraints -> Maybe Constraints
substituteConstraints [] constraints = Just constraints
substituteConstraints ks constraints
  | Just k <- cToSubstitution ks = substituteConstraints' k constraints
  | otherwise = Nothing

substituteConstraints' :: CSubstitution -> Constraints -> Maybe Constraints
substituteConstraints' k (Constraints currentSubst cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8) = case step of
  Nothing -> Nothing
  Just (result, subst) -> substituteConstraints subst result
  where
    -- One step: simplify each constraint once, and gather new substitutions
    step =
      return (cEmpty{ cSubst = cSubstitutionAppend currentSubst k }, [])
        >>= go' cs0
        >>= go' cs1
        >>= go' cs2
        >>= go' cs3
        >>= go' cs4
        >>= go' cs5
        >>= go' cs6
        >>= go' cs7
        >>= go' cs8

    go' :: SubstConstraint c => [c] -> (Constraints, [CSubstitute]) -> Maybe (Constraints, [CSubstitute])
    go' cs (accum, subst) = go cs accum subst

    go :: SubstConstraint c => [c] -> Constraints -> [CSubstitute] -> Maybe (Constraints, [CSubstitute])
    go []     !accum !subst = Just (accum, subst)
    go (c:cs) !accum !subst = case substituteConstraint k c of
      ConstraintSimplified new subst' ->
        go cs (addConstraints new accum) (subst' ++ subst)
      ConstraintInfeasible -> Nothing

    addConstraints :: [AnyConstraint] -> Constraints -> Constraints
    addConstraints = flip $ foldl' (\cs (AnyConstraint c) -> addConstraint c cs)

-- | Converts a list of CSubstitute to a substitution.
-- Returns Nothing when the substitutions are contradictory,
-- eg [x -> 1, x -> 2]
cToSubstitution :: [CSubstitute] -> Maybe CSubstitution
cToSubstitution cs = CSubstitution <$> go CTypeBool <*> go CTypeTime <*> go CTypeDir <*> go CTypeSize
  where
    go :: forall t. CType t -> Maybe (IntMap (CValue t))
    go tp = close <$> foldlM insert IntMap.empty cs
      where
        close :: IntMap (CValue t) -> IntMap (CValue t)
        close m = fmap (`lookupValue` m) m

        insert :: IntMap (CValue t) -> CSubstitute -> Maybe (IntMap (CValue t))
        insert m (CSubstitute var value)
          | Just Refl <- matchCType tp (cVarType var) = case (lookup' var m, lookupValue value m) of
            (CValueConst c1, CValueConst c2)
              | cEq tp c1 c2 -> Just m
              | otherwise -> Nothing
            (CValueVar v1, CValueVar v2) -> case compare v1 v2 of
              EQ -> Just m
              LT -> Just $ IntMap.insert (cVarIdx v1) (CValueVar v2) m
              GT -> Just $ IntMap.insert (cVarIdx v2) (CValueVar v1) m
            (CValueVar v, val) -> Just $ IntMap.insert (cVarIdx v) val m
            (val, CValueVar v) -> Just $ IntMap.insert (cVarIdx v) val m
          | otherwise = Just m -- Different type, not relevant here

        lookup' :: CVar t -> IntMap (CValue t) -> CValue t
        lookup' var@(CVar _ idx) m = case IntMap.lookup idx m of
          Nothing -> CValueVar var
          Just (CValueConst c) -> CValueConst c
          Just (CValueVar var') -> lookup' var' m -- recurse

        lookupValue :: CValue t -> IntMap (CValue t) -> CValue t
        lookupValue (CValueConst c) _ = CValueConst c
        lookupValue (CValueVar v) m = lookup' v m

-- | Extends the first substitution with the second substitution.
-- The second substitution should not use variables that were substituted away
-- by the first substitution.
cSubstitutionAppend :: CSubstitution -> CSubstitution -> CSubstitution
cSubstitutionAppend first second = CSubstitution
  (go (cSubstBool first) (cSubstBool second))
  (go (cSubstTime first) (cSubstTime second))
  (go (cSubstDir  first) (cSubstDir  second))
  (go (cSubstSize first) (cSubstSize second))
  where
    go :: IntMap (CValue t) -> IntMap (CValue t) -> IntMap (CValue t)
    go a b = IntMap.unionWith
      (\_ _ -> internalError "Second substitution in cSubstitutionAppend may not use variables substituted away in first substitution")
      (fmap f a)
      b
      where
        f c@(CValueVar (CVar _ i)) = fromMaybe c $ IntMap.lookup i b
        f c@CValueConst{} = c

data CSubstitute where
  CSubstitute :: CVar t -> CValue t -> CSubstitute

instance Show CSubstitute where
  show (CSubstitute x y) = show x ++ " = " ++ showCValue (cVarType x) y

cLookup :: CVar t -> CSubstitution -> CValue t
cLookup var@(CVar tp idx) k = case tp of
  CTypeBool -> fromMaybe (CValueVar var) $ IntMap.lookup idx $ cSubstBool k
  CTypeTime -> fromMaybe (CValueVar var) $ IntMap.lookup idx $ cSubstTime k
  CTypeDir  -> fromMaybe (CValueVar var) $ IntMap.lookup idx $ cSubstDir  k
  CTypeSize -> fromMaybe (CValueVar var) $ IntMap.lookup idx $ cSubstSize k

cLookupValue :: CValue t -> CSubstitution -> CValue t
cLookupValue (CValueVar v) k = cLookup v k
cLookupValue c@CValueConst{} _ = c

cLookupBool :: CBoolOperand -> CSubstitution -> Either CBoolOperand Bool
cLookupBool op@(CBoolOperand negated (CVar _ idx)) k = case IntMap.lookup idx $ cSubstBool k of
  Nothing -> Left op
  Just (CValueVar var) -> Left $ CBoolOperand negated var
  Just (CValueConst c) -> Right $ xor negated c

-- | Time variables are not substituted with concrete values (CValueConst)
-- until the very end. Hence we use this helper function to directly get the
-- variable out of a substitution, assuming we don't see a concrete value.
cLookupTime :: CVar Time -> CSubstitution -> CVar Time
cLookupTime var@(CVar _ idx) k = case IntMap.lookup idx $ cSubstTime k of
  Nothing -> var
  Just (CValueVar var') -> var'
  Just (CValueConst _) -> internalError "Substitutions should not assign a concrete value to Time variables until the very end."

-- | Performs a lookup of the given variable, assuming this variable got
-- a concrete value. Throws an error otherwise.
solutionLookup :: CVar t -> CSubstitution -> t
solutionLookup var subst = case cLookup var subst of
  CValueVar _ -> internalError "Variable not assigned in solution"
  CValueConst c -> c

class Constraint c => SubstConstraint c where
  -- | Apply a substitution to this constraint. If the constraint becomes
  -- infeasible, this function returns ConstraintInfeasible. Otherwise, it
  -- returns a list of constraints that replace this constraint. This list may
  -- be empty, if the substitution is entirely satisfied by the substitution
  -- (eg, when d is set to -1, in CManifest d).
  --
  -- The returned constraints should not use the variables that were
  -- substituted away by the substitution.
  substituteConstraint :: CSubstitution -> c -> ConstraintUpdate

data ConstraintUpdate = ConstraintInfeasible | ConstraintSimplified [AnyConstraint] [CSubstitute]

data AnyConstraint where
  AnyConstraint :: Constraint c => c -> AnyConstraint

-- | Marks that the two variables have the same value
constraintUpdateAlias :: CVar t -> CVar t -> ConstraintUpdate
constraintUpdateAlias v1 v2 = case compare v1 v2 of
  EQ -> constraintUpdateSatisfied
  LT -> ConstraintSimplified [] [CSubstitute v1 $ CValueVar v2]
  GT -> ConstraintSimplified [] [CSubstitute v2 $ CValueVar v1]

-- | Registers that the two values should be equal.
-- Returns infeasible when the two values are different, or constructs a
-- substitution otherwise.
constraintUpdateEq :: CType t -> CValue t -> CValue t -> ConstraintUpdate
constraintUpdateEq _ (CValueVar v1) (CValueVar v2) = constraintUpdateAlias v1 v2
constraintUpdateEq _ (CValueVar v) c = ConstraintSimplified [] [CSubstitute v c]
constraintUpdateEq _ c (CValueVar v) = ConstraintSimplified [] [CSubstitute v c]
constraintUpdateEq t (CValueConst c1) (CValueConst c2)
  | cEq t c1 c2 = constraintUpdateSatisfied
  | otherwise = ConstraintInfeasible

-- | Sets a bool operand to a constant value
constraintUpdateBool :: CBoolOperand -> Bool -> ConstraintUpdate
constraintUpdateBool (CBoolOperand negated var) value =
  ConstraintSimplified [] [CSubstitute var $ CValueConst $ xor negated value]

-- | Denotes an already satisfied constraint
constraintUpdateSatisfied :: ConstraintUpdate
constraintUpdateSatisfied = ConstraintSimplified [] []

-- | Preserves a constraint, when a constraint cannot be simplified further.
constraintUpdateKeep :: Constraint c => c -> ConstraintUpdate
constraintUpdateKeep c = ConstraintSimplified [AnyConstraint c] []

-- Instances of SubstConstraint
-- ----------------------------
instance SubstConstraint COr where
  substituteConstraint k (COr operands)
    -- If any of the operands is substituted to True, then this constraint is
    -- already satisfied.
    | any (== Right True) operands' = constraintUpdateSatisfied
    -- If all operands are substituted to False (ie no variables remain and the
    -- previous guard doesn't match), then this constraint is not satisfiable.
    | [] <- operands'' = ConstraintInfeasible
    -- If only one operand remains, that variable must be true
    | [op] <- operands'' = constraintUpdateBool op True
    -- If two successive operands are the negated version of each other, then
    -- this constraint is always true, since one of these 
    | op : ops <- operands''
    , hasNegatedSelf op ops = constraintUpdateSatisfied
    -- Otherwise, preserve this constraint
    | otherwise = constraintUpdateKeep $ COr operands''
    where
      operands' = map (`cLookupBool` k) operands
      operands'' = nubSorted $ sort $ lefts operands'

      -- Checks whether two successive elements are the negated version of
      -- each other. If that is the case, this constraint is always satisfied,
      -- since one of them will definitely be true.
      hasNegatedSelf :: CBoolOperand -> [CBoolOperand] -> Bool
      hasNegatedSelf (CBoolOperand n1 v1) (op@(CBoolOperand n2 v2) : ops)
        | v1 == v2 && n1 /= n2 = True
        | otherwise = hasNegatedSelf op ops
      hasNegatedSelf _ [] = False

instance SubstConstraint CTimeBefore where
  substituteConstraint k (CTimeBefore t1 t2)
    | t1' == t2' = ConstraintInfeasible
    | otherwise = constraintUpdateKeep $ CTimeBefore t1' t2'
    where
      t1' = cLookupTime t1 k
      t2' = cLookupTime t2 k

instance SubstConstraint CTimeBeforeOrEq where
  substituteConstraint k (CTimeBeforeOrEq b t1 t2) = case cLookup b k of
    -- If b is True, assert t1 == t2
    CValueConst True -> constraintUpdateEq CTypeTime (cLookup t1 k) (cLookup t2 k)
    -- If b is False, convert to CTimeBefore
    CValueConst False -> substituteConstraint k (CTimeBefore t1 t2)
    -- Otherwise
    CValueVar b'
      -- If t1 and t2 are equal, set b to True
      | t1' == t2' -> ConstraintSimplified [] [CSubstitute b' $ CValueConst True]
      | otherwise -> constraintUpdateKeep $ CTimeBeforeOrEq b' t1' t2'
    where
      t1' = cLookupTime t1 k
      t2' = cLookupTime t2 k

instance SubstConstraint CEqIf where
  substituteConstraint k (CEqIf b v1 v2) = case cLookupBool b k of
    -- If b is True, then make v1 and v2 equal
    Right True -> mkEq
    -- If b is False, then this constraint implies nothing
    Right False -> constraintUpdateSatisfied
    -- If b is unknown, check if we could make v1 and v2 equal
    Left b' -> case mkEq of
      -- If not possible, make b' False
      ConstraintInfeasible -> constraintUpdateBool b' False
      -- If trivially possible, forget this constraint
      ConstraintSimplified [] [] -> constraintUpdateSatisfied
      -- If it would substitute v1' with v2', keep CEqIf
      ConstraintSimplified [] [CSubstitute v1' (CValueVar v2')] ->
        constraintUpdateKeep $ CEqIf b' v1' v2'
      -- If it would substitute some var with a constant, convert to CEqConstIf
      ConstraintSimplified [] [CSubstitute v' (CValueConst c')] ->
        constraintUpdateKeep $ CEqConstIf b' v' c'
      -- Other forms should not occur
      ConstraintSimplified _ _ -> internalError "Impossible ConstraintSimplified"
    where
      mkEq = constraintUpdateEq (cVarType v1) (cLookup v1 k) (cLookup v2 k)

instance SubstConstraint CEqConstIf where
  substituteConstraint k (CEqConstIf b v c) = case cLookupBool b k of
    -- If b is True, then make v and c equal
    Right True -> constraintUpdateEq (cVarType v) (cLookup v k) (CValueConst c)
    -- If b is False, then this constraint implies nothing
    Right False -> constraintUpdateSatisfied
    -- If b is unknown ...
    Left b' -> case cLookup v k of
      -- ... and v is unknown, then keep this constraint.
      CValueVar v' -> constraintUpdateKeep $ CEqConstIf b' v' c
      -- ... and v is known, then check if it is equal to c.
      CValueConst c'
        -- If so, this constraint is satisfied.
        | cEq (cVarType v) c c' -> constraintUpdateSatisfied
        -- If v and c are not equal, then b must be False
        | otherwise -> constraintUpdateBool b' False

instance SubstConstraint CManifest where
  substituteConstraint k (CManifest d) = case cLookup d k of
    CValueConst c
      | dirIsManifest c -> constraintUpdateSatisfied
      | otherwise -> ConstraintInfeasible
    CValueVar d' -> constraintUpdateKeep $ CManifest d'

instance SubstConstraint CManifestIf where
  substituteConstraint k (CManifestIf b d) = case cLookup b k of
    CValueConst True -> substituteConstraint k $ CManifest d
    CValueConst False -> constraintUpdateSatisfied
    CValueVar b' -> case cLookup d k of
      CValueConst c
        | dirIsManifest c -> constraintUpdateSatisfied
        | otherwise -> ConstraintSimplified [] [CSubstitute b' $ CValueConst False]
      CValueVar d' -> constraintUpdateKeep $ CManifestIf b' d'

instance SubstConstraint CCount where
  substituteConstraint _ (CCount _ 0) = constraintUpdateSatisfied
  substituteConstraint k (CCount counter n) =
    constraintUpdateKeep $ CCount (substituteCounter k counter) n

instance SubstConstraint CCountIf where
  substituteConstraint _ (CCountIf _ _ 0) = constraintUpdateSatisfied
  substituteConstraint k (CCountIf b counter n) = case cLookup b k of
    CValueConst True -> substituteConstraint k $ CCount counter n
    CValueConst False -> constraintUpdateSatisfied
    CValueVar b' -> constraintUpdateKeep $
      CCountIf b' (substituteCounter k counter) n

-- | Apply a substitution to a counter
substituteCounter :: CSubstitution -> CCounter -> CCounter
substituteCounter _ CCost = CCost
substituteCounter k (CReusable t d sz tp) =
  CReusable (cLookupValue t k) (cLookupValue d k) (cLookupValue sz k) tp

-- | Variant of 'nub', expecting a sorted input
nubSorted :: Eq a => [a] -> [a]
nubSorted [] = []
nubSorted (a:as) = a : go a as
  where
    go _ [] = []
    go x (y : ys)
      | x == y = go y ys
      | otherwise = y : go y ys
