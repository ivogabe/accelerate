{-# LANGUAGE AllowAmbiguousTypes #-}
-- |
-- Module      : Data.Array.Accelerate.Trafo.Fusion.Solver.Default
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

module Data.Array.Accelerate.Trafo.Fusion.Solver.Default ( simplifyDefault, suggestBranchVar ) where

import Data.Array.Accelerate.Error
import Data.Array.Accelerate.Trafo.Fusion.Constraint
import Data.Array.Accelerate.Trafo.Fusion.Substitution

import Data.Maybe
import Data.List (maximumBy)
import Data.IntMap (IntMap)
import qualified Data.IntMap as IntMap
import Data.IntSet (IntSet)
import qualified Data.IntSet as IntSet
import Data.Function
import Data.Monoid

-- Count true and false occurrences of boolean variables,
-- and -1 and -2 occurrences of direction variables.
-- Default them if only one of these occur for a certain variable.
--
-- Otherwise, we can use the occurrence counts to choose a variable to branch
-- on.
--
-- For direction variables, we also handle CEqIf constraints that make two
-- direction variables equal, by only performing defaulting if the same default
-- value if it works for both of these variables. This is handled by directly
-- aliasing these variables in the analysis.

simplifyDefault :: Constraints -> Maybe (Any, Constraints)
simplifyDefault css
  | m@(OccurrencesMap m1 m2 m3) <- occurrences css
  , subst1 <- mapMaybe f $ IntMap.toList m1
  , (_, subst2) <- IntMap.foldrWithKey' g (m, []) m2
  , subst <- subst1 ++ subst2
  , dropTimeSet <- IntMap.keysSet $ IntMap.filter dropTime m3
  -- Track whether this pass made a change:
  = (Any (not $ null subst) <> Any (not $ IntSet.null dropTimeSet), ) <$>
    substituteConstraints subst (dropTimeVars dropTimeSet css)
  where
    f (idx, occ)
      -- If there are no constraints that are not solved by setting this
      -- variable to False, set it to False.
      | occFalse occ == 0 = Just $ CSubstitute (CVar CTypeBool idx) (CValueConst False)
      -- Similar for True
      | occTrue  occ == 0 = Just $ CSubstitute (CVar CTypeBool idx) (CValueConst True)
      -- Otherwise, we cannot set this variable
      | otherwise = Nothing
    
    g :: Int -> Either (CVar Dir) DirOccurrences -> (OccurrencesMap, [CSubstitute]) -> (OccurrencesMap, [CSubstitute])
    g idx value (m, accum)
      | (m', _, occ) <- case value of
        Left alias -> lookupDir alias m
        Right occ -> (m, CVar CTypeDir idx, occ)
      , accum' <-
        if occLeftToRight occ == False then
          CSubstitute (CVar CTypeDir idx) (CValueConst DirLeftToRight) : accum
        else if occRightToLeft occ == False then
          CSubstitute (CVar CTypeDir idx) (CValueConst DirRightToLeft) : accum
        else
          accum
      = (m', accum')

    dropTime :: TimeOccurrences -> Bool
    dropTime occ
      -- If pi only occurs in 'pi < _', we can drop it.
      | occLow occ  == 0 = True
      -- Similarly, if it only occurs in '_ < pi', we can drop it.
      | occHigh occ == 0 = True
      | Uniq k <- occSingle occ = case k of
        -- If this variable only occurs in a CEqIf constraint,
        -- and one side of CTimeBefore constraints, drop this variable.
        -- Note: we check for 1 instead of 0, since the CEqIf is also
        -- counted in these counts.
        CKEqIf -> occLow occ == 1 || occHigh occ == 1
        -- If this variable only occurs in CBeforeOrEq, drop this variable.
        CKBeforeOrEq -> occLow occ == 1 && occHigh occ == 1
      | otherwise = False

-- | Suggests a binary variable to branch on, based on the occurrence counts.
suggestBranchVar :: Constraints -> Maybe (CVar Bool)
suggestBranchVar css
  | OccurrencesMap m1 _ _ <- occurrences css = case IntMap.toList m1 of
    [] -> Nothing
    xs
      | (idx, _) <- maximumBy (compare `on` value) xs ->
        Just $ CVar CTypeBool idx
  where
    -- Choose a variable that has some implications both when it is true,
    -- and when it is false.
    value :: (Int, Occurrences) -> Int
    value (_, Occurrences f t) = (f + 1) * (t + 1)

occurrences :: Constraints -> OccurrencesMap
occurrences (Constraints _ cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8) =
  go cs8 $ go cs7 $ go cs6 $ go cs5 $ go cs4 $ go cs3 $ go cs2 $ go cs1 $ go cs0 empty
  where
    go :: forall c. CountConstraint c => [c] -> OccurrencesMap -> OccurrencesMap
    go cs m
      | mustTraverse @c = foldl' (flip countConstraint) m cs
      | otherwise = m

    empty = OccurrencesMap IntMap.empty IntMap.empty IntMap.empty

dropTimeVars :: IntSet -> Constraints -> Constraints
dropTimeVars set css@(Constraints subst cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8)
  | IntSet.null set = css
  | otherwise = Constraints subst
    (go cs0) (go cs1) (go cs2) (go cs3) (go cs4) (go cs5) (go cs6) (go cs7) (go cs8)
  where
    go :: forall c. CountConstraint c => [c] -> [c]
    go
      | hasAnyTimeVar @c = filter (not . hasTimeVar set)
      | otherwise = id

data OccurrencesMap = OccurrencesMap
  !(IntMap Occurrences)
  !(IntMap (Either (CVar Dir) DirOccurrences))
  !(IntMap TimeOccurrences)

data Occurrences = Occurrences {
  -- | Number of constraints that are NOT directly satisfied by setting this
  -- variable to False, or do NOT lower a counter
  occFalse :: {-# UNPACK #-} !Int,
  -- | Number of constraints that are NOT directly satisfied by setting this
  -- variable to True, or do NOT lower a counter
  occTrue :: {-# UNPACK #-} !Int
}

data DirOccurrences = DirOccurrences {
  -- | Whether this variable occurs in a constraint that is NOT directly
  -- satisfied by setting this variable to DirLeftToRight
  occLeftToRight :: !Bool,
  -- | Whether this variable occurs in a constraint that is NOT directly
  -- satisfied by setting this variable to DirRightToLeft
  occRightToLeft :: !Bool
} deriving Eq

data TimeOccurrences = TimeOccurrences {
  -- | Number of constraints where this variable is used, other than 'pi < _'
  -- (CTimeBefore pi _).
  occLow :: !Int,
  -- | Number of constraints where this variable is used, other than '_ < pi'
  -- (CTimeBefore _ pi).
  occHigh :: !Int,
  -- | Kind of the single constraint in which this time variable occurs,
  -- other than CTimeBefore constraints.
  occSingle :: Single ConstraintKind
}

data Single t = None | Uniq !t | Multiple

data ConstraintKind
  = CKEqIf -- CEqIf
  | CKBeforeOrEq -- CTimeBeforeOrEq

instance Semigroup Occurrences where
  Occurrences f t <> Occurrences f' t' =
    Occurrences (f + f') (t + t')

instance Semigroup DirOccurrences where
  DirOccurrences lr rl <> DirOccurrences lr' rl' =
    DirOccurrences (lr || lr') (rl || rl')

instance Semigroup (Single t) where
  None <> s = s
  s <> None = s
  _ <> _ = Multiple

instance Semigroup TimeOccurrences where
  TimeOccurrences low high k <> TimeOccurrences low' high' k' =
    TimeOccurrences (low + low') (high + high') (k <> k')

add :: CVar Bool -> Occurrences -> OccurrencesMap -> OccurrencesMap
add var occ (OccurrencesMap m1 m2 m3) =
  OccurrencesMap (IntMap.insertWith (<>) (cVarIdx var) occ m1) m2 m3

add' :: CBoolOperand -> Occurrences -> OccurrencesMap -> OccurrencesMap
add' (CBoolOperand negated var) (Occurrences f t)
  | negated   = add var (Occurrences t f) -- flip
  | otherwise = add var (Occurrences f t)

addDir :: CVar Dir -> DirOccurrences -> OccurrencesMap -> OccurrencesMap
addDir var occ m
  | (m'@(OccurrencesMap m1 m2 m3), alias, occ') <- lookupDir var m
  , newOcc <- occ <> occ'
  = if occ' == newOcc && occ' /= DirOccurrences False False then
      -- No update needed
      -- Note that we do update if occ' is False False, since this might be a
      -- new variable, that we didn't track yet.
      m'
    else
      OccurrencesMap m1 (IntMap.insert (cVarIdx alias) (Right newOcc) m2) m3

aliasDir :: CVar Dir -> CVar Dir -> OccurrencesMap -> OccurrencesMap
aliasDir dir1 dir2 m
  | (m',  alias1, occ1) <- lookupDir dir1 m
  , (m'', alias2, occ2) <- lookupDir dir2 m'
  = if alias1 == alias2 then
      m'' -- No update needed
    else
      let
        OccurrencesMap m1 m2 m3 = m''
      in
        OccurrencesMap
          m1
          (IntMap.insert (cVarIdx alias2) (Right $ occ1 <> occ2)
            $ IntMap.insert (cVarIdx alias1) (Left alias2) m2)
          m3

lookupDir :: CVar Dir -> OccurrencesMap -> (OccurrencesMap, CVar Dir, DirOccurrences)
lookupDir var m@(OccurrencesMap _ m2 _) = case IntMap.lookup (cVarIdx var) m2 of
  Nothing -> (m, var, DirOccurrences False False)
  Just (Left alias)
    | (OccurrencesMap m1 m2' m3, alias', occ) <- lookupDir alias m
    -- Like union-find, update entry of var when we found another alias
    , m2'' <- if alias == alias' then m2' else IntMap.insert (cVarIdx var) (Left alias') m2'
    -> (OccurrencesMap m1 m2'' m3, alias', occ)
  Just (Right occ) -> (m, var, occ)

addTime :: CVar Time -> TimeOccurrences -> OccurrencesMap -> OccurrencesMap
addTime var occ (OccurrencesMap m1 m2 m3) =
  OccurrencesMap m1 m2 (IntMap.insertWith (<>) (cVarIdx var) occ m3)

class Constraint c => CountConstraint c where
  -- | Whether this type of constraints must be traversed, to perform counting.
  -- False when constraints do not contribute to the occurrence counts.
  mustTraverse :: Bool
  mustTraverse = True

  -- | Perform occurrence counting on this constraint.
  countConstraint :: c -> OccurrencesMap -> OccurrencesMap

  -- | Whether this type of constraints refers to time variables that may be
  -- dropped by this pass.
  hasAnyTimeVar :: Bool
  hasAnyTimeVar = True

  -- | Whether this constraint refers to any time variable in the given set.
  hasTimeVar :: IntSet -> c -> Bool

instance CountConstraint COr where
  countConstraint (COr operands) m = foldl' f m operands
    where
      f m' operand = add' operand (Occurrences 1 0) m'
  hasAnyTimeVar = False
  hasTimeVar _ _ = False

instance CountConstraint CTimeBefore where
  countConstraint (CTimeBefore a b) =
    addTime a (TimeOccurrences 0 1 None)
    . addTime b (TimeOccurrences 1 0 None)
  hasTimeVar set (CTimeBefore a b) =
    cVarIdx a `IntSet.member` set || cVarIdx b `IntSet.member` set

instance CountConstraint CTimeBeforeOrEq where
  countConstraint (CTimeBeforeOrEq x a b) =
    add x (Occurrences 1 1)
    . addTime a (TimeOccurrences 1 1 $ Uniq CKBeforeOrEq)
    . addTime b (TimeOccurrences 1 1 $ Uniq CKBeforeOrEq)
  hasTimeVar set (CTimeBeforeOrEq _ a b) =
    cVarIdx a `IntSet.member` set || cVarIdx b `IntSet.member` set

instance CountConstraint CEqIf where
  countConstraint (CEqIf x a b) = add' x (Occurrences 0 1) .
    (case cVarType a of
      CTypeBool ->
        add a (Occurrences 1 1)
        . add b (Occurrences 1 1)
      CTypeDir -> aliasDir a b
      CTypeTime ->
        addTime a (TimeOccurrences 1 1 $ Uniq CKEqIf)
        . addTime b (TimeOccurrences 1 1 $ Uniq CKEqIf)
      _ -> id)
  hasTimeVar set (CEqIf _ a b)
    | CTypeTime <- cVarType a =
      cVarIdx a `IntSet.member` set || cVarIdx b `IntSet.member` set
    | otherwise = False

instance CountConstraint CEqConstIf where
  countConstraint (CEqConstIf x a value) = add' x (Occurrences 0 1) .
    (case cVarType a of
      CTypeBool ->
        add a (Occurrences 1 1)
      CTypeDir -> case value of
        DirLeftToRight -> addDir a $ DirOccurrences False True
        DirRightToLeft -> addDir a $ DirOccurrences True False
        _              -> addDir a $ DirOccurrences True True
      CTypeTime -> internalError "Time variables may not be assigned a concrete value"
      _ -> id)
  hasAnyTimeVar = False
  hasTimeVar _ _ = False

instance CountConstraint CManifest where
  countConstraint (CManifest dir) = addDir dir $ DirOccurrences False False
  hasAnyTimeVar = False
  hasTimeVar _ _ = False

instance CountConstraint CManifestIf where
  countConstraint (CManifestIf x dir) =
    add x (Occurrences 0 1)
    . addDir dir (DirOccurrences False False)
  hasAnyTimeVar = False
  hasTimeVar _ _ = False

instance CountConstraint CCount where
  countConstraint (CCount counter _) = countCounter counter

  -- CCount can refer to time variables, but these will never be dropped by
  -- this pass.
  hasAnyTimeVar = False
  hasTimeVar _ _ = False

instance CountConstraint CCountIf where
  -- For cost, lower is better
  countConstraint (CCountIf x CCost n)
    | n >= 0    = add x (Occurrences 0 1)
    | otherwise = add x (Occurrences 1 0)
  -- For all other counters, we assume higher is better
  countConstraint (CCountIf x _ n)
    | n >= 0    = add x (Occurrences 1 0)
    | otherwise = add x (Occurrences 0 1)

  -- CCountIf can refer to time variables, but these will never be dropped by
  -- this pass.
  hasAnyTimeVar = False
  hasTimeVar _ _ = False

countCounter :: CCounter -> OccurrencesMap -> OccurrencesMap
countCounter CCost = id
countCounter (CReusable t dir _ _)
  = (case t of
      CValueVar t' -> addTime t' (TimeOccurrences 1 1 Multiple)
      _ -> id)
  . (case dir of
      CValueVar dir' -> addDir dir' (DirOccurrences True True)
      _ -> id)
