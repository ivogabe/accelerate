{-# LANGUAGE PatternSynonyms #-}
-- |
-- Module      : Data.Array.Accelerate.Trafo.Fusion.Constraint
-- Copyright   : [2012..2026] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This module provides the constraint language used by the fusion pass.
--

module Data.Array.Accelerate.Trafo.Fusion.Constraint (
  CType(..), matchCType, showConst, cEq,
  Dir(..), pattern DirLeftToRight, pattern DirRightToLeft, dirIsManifest,
  Size(..), Time(..),
  CVar(..), cVarIdx, cVarType, CBoolOperand(..),
  CCounter(..),
  -- Individual constraints
  Constraint(..),
  COr(..), CTimeBefore(..), CTimeBeforeOrEq(..), CEqIf(..), CEqConstIf(..),
  CManifest(..), CManifestIf(..), CCount(..), CCountIf(..),
  -- Sets of constraints
  Constraints(..), cEmpty,
  -- Substitutions
  CSubstitution(..), cSubstEmpty, CValue(..), showCValue,
) where

import Data.Array.Accelerate.AST.LeftHandSide (Exists(..))
import Data.Array.Accelerate.Analysis.Match
import Data.Array.Accelerate.Type
import Data.List (intercalate)
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap

data CType t where
  CTypeDir   :: CType Dir
  CTypeBool  :: CType Bool
  CTypeTime  :: CType Time
  CTypeSize  :: CType Size

instance Eq (CType t) where
  _ == _ = True -- CType is a singleton, so two terms of the same type are equal

matchCType :: CType t1 -> CType t2 -> Maybe (t1 :~: t2)
matchCType CTypeBool CTypeBool = Just Refl
matchCType CTypeTime CTypeTime = Just Refl
matchCType CTypeDir  CTypeDir  = Just Refl
matchCType CTypeSize CTypeSize = Just Refl
matchCType _         _         = Nothing

compareCType :: CType t1 -> CType t2 -> Ordering
-- Dir is placed in the beginning of the ordering, to simplify the definition
-- of matchManifestEq in .Solver.Dedup
compareCType CTypeDir  CTypeDir  = EQ
compareCType CTypeDir  _         = LT
compareCType _         CTypeDir  = GT
compareCType CTypeBool CTypeBool = EQ
compareCType CTypeBool _         = LT
compareCType _         CTypeBool = GT
compareCType CTypeTime CTypeTime = EQ
compareCType CTypeTime _         = LT
compareCType _         CTypeTime = GT
compareCType CTypeSize CTypeSize = EQ

instance Show (CType t) where
  show CTypeBool = "Bool"
  show CTypeTime = "Time"
  show CTypeDir  = "Dir"
  show CTypeSize = "Size"

showConst :: CType t -> t -> String
showConst CTypeBool t = show t
showConst CTypeTime t = show t
showConst CTypeDir  t = show t
showConst CTypeSize t = show t

-- | Checks whether two values in the constraint language are equal.
-- The first parameter is needed to find the right Eq instance.
cEq :: CType t -> t -> t -> Bool
cEq CTypeBool x y = x == y
cEq CTypeTime x y = x == y
cEq CTypeDir  x y = x == y
cEq CTypeSize x y = x == y

cCmp :: CType t -> t -> t -> Ordering
cCmp CTypeBool x y = compare x y
cCmp CTypeTime x y = compare x y
cCmp CTypeDir  x y = compare x y
cCmp CTypeSize x y = compare x y

-- | The time at which a statement/operation needs to be executed
-- Corresponds to 'Pi' values
newtype Time = Time Int
  deriving (Eq, Ord, Show)

-- | The direction in which an array is traversed (read or produced)
newtype Dir = Dir Int
  deriving (Eq, Ord)

pattern DirLeftToRight :: Dir
pattern DirLeftToRight = Dir (-2)
pattern DirRightToLeft :: Dir
pattern DirRightToLeft = Dir (-1)

instance Show Dir where
  show DirLeftToRight = "LeftToRight"
  show DirRightToLeft = "RightToLeft"
  show (Dir d) = show d

dirIsManifest :: Dir -> Bool
dirIsManifest (Dir d) = d < 0

-- | The size of (one dimension of) a loop or array
newtype Size = Size Int
  deriving (Eq, Ord, Show)

-- | A variable used in the constraint language.
data CVar t = CVar !(CType t) {-# UNPACK #-} !Int
  deriving (Eq)

instance Ord (CVar t) where
  -- Types of two variables are the same here, so we don't compare them
  compare (CVar _ i) (CVar _ j) = compare i j

cVarIdx :: CVar t -> Int
cVarIdx (CVar _ i) = i

cVarType :: CVar t -> CType t
cVarType (CVar t _) = t

instance Show (CVar t) where
  show (CVar tp idx) = c : show idx
    where
      c = case tp of
        CTypeBool -> 'x'
        CTypeTime -> 'π'
        CTypeDir  -> 'd'
        CTypeSize -> 's'

-- | Counters, mutable variables that can be incremented or decremented in
-- constraints.
-- Used to count number of buffers that can be used for in-place updates, or
-- to track horizontal fusion (both without a quadratic number of constraints).
-- Also used for the total cost (objective function).
data CCounter
  = CCost
  -- | 'CReusable t d sz tp' counts the number of buffers of size sz and
  -- element type tp,
  -- that may be used for in-place updates in the cluster at time t, when
  -- working in direction d
  -- TODO: Support reusing buffers of different element types, as long as the
  -- sizes of these elements are equal. Eg reuse Int32 as Float buffer.
  | CReusable (CValue Time) (CValue Dir) (CValue Size) (Exists ScalarType)
  -- TODO: Horizontal fusion

instance Show CCounter where
  show CCost = "cost"
  show (CReusable t d sz (Exists tp)) = "reusable[" ++ show t ++ ", " ++ show d ++ ", " ++ show sz ++ ", " ++ show tp ++ "]"

instance Eq CCounter where
  CCost == CCost = True
  CReusable t d s (Exists tp) == CReusable t' d' s' (Exists tp')
    | t == t', d == d', s == s'
    , Just Refl <- matchScalarType tp tp'
    = True
  _ == _ = False

instance Ord CCounter where
  CCost `compare` CReusable{} = LT
  CReusable{} `compare` CCost = GT
  CCost `compare` CCost = EQ
  CReusable t d s (Exists tp) `compare` CReusable t' d' s' tp' =
    compare t t' <> compare d d' <> compare s s' <> error "TODO: Compare tp and tp'"

-- | A boolean operand: a variable, or a negated variable
data CBoolOperand = CBoolOperand { cBoolNegated :: Bool, cBoolVar :: CVar Bool }
  deriving Eq

instance Ord CBoolOperand where
  -- First compare variables, then whether they are negated. This guarantees
  -- that the negated versions of an operator will be placed together in a
  -- sorted list.
  compare (CBoolOperand n1 v1) (CBoolOperand n2 v2) = compare v1 v2 <> compare n1 n2

instance Show CBoolOperand where
  show (CBoolOperand False var) = show var
  show (CBoolOperand True var) = "!" ++ show var

-- Individual constraints
-- ----------------------

-- | 'COr [a, b, ..]' means 'a || b || ...'
data COr = COr [CBoolOperand]
  deriving (Eq, Ord)

instance Show COr where
  show (COr operands) = intercalate " || " $ map show operands

-- | 'CTimeBefore a b' means 'a < b'
data CTimeBefore = CTimeBefore (CVar Time) (CVar Time)
  deriving (Eq, Ord)

instance Show CTimeBefore where
  show (CTimeBefore a b) = show a ++ " < " ++ show b

-- | 'CTimeBeforeOrEq x a b' means 'if x then a == b else a < b'
data CTimeBeforeOrEq = CTimeBeforeOrEq (CVar Bool) (CVar Time) (CVar Time)
  deriving Eq

instance Show CTimeBeforeOrEq where
  show (CTimeBeforeOrEq x a b) = "if " ++ show x ++ " then " ++ show a ++ " == " ++ show b ++ " else " ++ show a ++ " < " ++ show b

-- | 'CEqIf x a b' means 'if x then a == b'
data CEqIf where
  CEqIf :: CBoolOperand -> CVar t -> CVar t -> CEqIf

instance Show CEqIf where
  show (CEqIf x a b) = "if " ++ show x ++ " then " ++ show a ++ " == " ++ show b

instance Eq CEqIf where
  CEqIf x a b == CEqIf x' a' b'
    | x == x'
    , Just Refl <- matchCType (cVarType a) (cVarType a')
    = a == a' && b == b'
    | otherwise
    = False

-- | Variant of 'CEqIf' where the last argument is a constant
data CEqConstIf where
  CEqConstIf :: CBoolOperand -> CVar t -> t -> CEqConstIf

instance Eq CEqConstIf where
  CEqConstIf x a b == CEqConstIf x' a' b'
    | x == x'
    , Just Refl <- matchCType (cVarType a) (cVarType a')
    = a == a' && cEq (cVarType a) b b'
    | otherwise
    = False

instance Show CEqConstIf where
  show (CEqConstIf x a b) = "if " ++ show x ++ " then " ++ show a ++ " == " ++ showConst (cVarType a) b

-- | 'CManifest d' means 'd < 0'. The order must be manifest, either
-- DirLeftToRight or DirRightToLeft.
data CManifest = CManifest (CVar Dir)
  deriving (Eq, Ord)

instance Show CManifest where
  show (CManifest d) = show d ++ " < 0"

-- 'CManifest x d' means 'if x then 'd < 0'.
data CManifestIf = CManifestIf (CVar Bool) (CVar Dir)
  deriving (Eq, Ord)

instance Show CManifestIf where
  show (CManifestIf x d) = "if " ++ show x ++ " then " ++ show d ++ " < 0"

-- | 'CCount c n' means 'c += n'.
data CCount = CCount CCounter Int
  deriving (Eq, Ord {- default: sort on counter name first -})

instance Show CCount where
  show (CCount c n) = show c ++ " += " ++ show n

-- | 'CCount x c n' means 'if x then c += n'.
data CCountIf = CCountIf (CVar Bool) CCounter Int
  deriving (Eq, Ord)

instance Show CCountIf where
  show (CCountIf x c n) = "if " ++ show x ++ " then " ++ show c ++ " += " ++ show n

-- Substitutions
-- -------------

-- | A substitution of constraint variables, mapping variables to constant
-- values or other variables.
-- The substitution should be closed: variables that are mapped to, should not
-- be substituted by this substitution. Eg [x -> y, y -> z] is invalid, and
-- should instead be written as [x -> z, y -> z]
data CSubstitution = CSubstitution
  { cSubstBool :: !(IntMap (CValue Bool))
  , cSubstTime :: !(IntMap (CValue Time))
  , cSubstDir  :: !(IntMap (CValue Dir))
  , cSubstSize :: !(IntMap (CValue Size))
  }

instance Show CSubstitution where
  showsPrec _ (CSubstitution b t d s) = go 'x' b . go 'π' t . go 'd' d . go 's' s
    where
      go :: Show t => Char -> IntMap (CValue t) -> ShowS
      go c m = IntMap.foldrWithKey (\key value accum -> (c:) . shows key . showString " = " . shows value . showString "\n" . accum) id m

cSubstEmpty :: CSubstitution
cSubstEmpty = CSubstitution IntMap.empty IntMap.empty IntMap.empty IntMap.empty

data CValue t = CValueVar (CVar t) | CValueConst t
  deriving (Eq, Ord)

instance Show t => Show (CValue t) where
  show (CValueVar v) = show v
  show (CValueConst c) = show c

showCValue :: CType t -> CValue t -> String
showCValue _ (CValueVar v) = show v
showCValue tp (CValueConst c) = showConst tp c

-- Set of constraints
-- ------------------

-- | A set of constraints, forming an instance of the constraint language.
data Constraints = Constraints
  -- | Set of substitutions, for variables that were already instantiated with
  -- a concrete value, or alias with another variable.
  -- Variables that are substituted by this substitution should not occur in
  -- the other constraints. To add a substitution to 'Constraints', you thus
  -- should not directly update this field, but call 'substituteConstraints'
  { cSubst :: !CSubstitution
  , cOr :: ![COr]
  , cTimeBefore :: ![CTimeBefore]
  , cTimeBeforeOrEq :: ![CTimeBeforeOrEq]
  , cEqIf :: ![CEqIf]
  , cEqConstIf :: ![CEqConstIf]
  , cManifest :: ![CManifest]
  , cManifestIf :: ![CManifestIf]
  , cCount :: [CCount]
  , cCountIf :: [CCountIf]
  }

instance Show Constraints where
  showsPrec _ (Constraints k cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8) =
    showString "Constraints\n" . shows k
      . go cs0 . go cs1 . go cs2 . go cs3 . go cs4 . go cs5 . go cs6 . go cs7 . go cs8
    where
      go :: Show c => [c] -> ShowS
      go = foldr (\c accum -> shows c . showString "\n" . accum) id

cEmpty :: Constraints
cEmpty = Constraints cSubstEmpty [] [] [] [] [] [] [] [] []

class Show c => Constraint c where
  -- | Add the constraint to the full set of constraints.
  addConstraint :: c -> Constraints -> Constraints

instance Constraint COr where
  addConstraint c cs = cs{ cOr = c : cOr cs }

instance Constraint CTimeBefore where
  addConstraint c cs = cs{ cTimeBefore = c : cTimeBefore cs }

instance Constraint CTimeBeforeOrEq where
  addConstraint c cs = cs{ cTimeBeforeOrEq = c : cTimeBeforeOrEq cs }

instance Constraint CEqIf where
  addConstraint c cs = cs{ cEqIf = c : cEqIf cs }

instance Constraint CEqConstIf where
  addConstraint c cs = cs{ cEqConstIf = c : cEqConstIf cs }

instance Constraint CManifest where
  addConstraint c cs = cs{ cManifest = c : cManifest cs }

instance Constraint CManifestIf where
  addConstraint c cs = cs{ cManifestIf = c : cManifestIf cs }

instance Constraint CCount where
  addConstraint c cs = cs{ cCount = c : cCount cs }

instance Constraint CCountIf where
  addConstraint c cs = cs{ cCountIf = c : cCountIf cs }

-- Ord instances. Order in which fields are compared is chosen to work for the
-- simplifications in .Solver.Dedup

instance Ord CTimeBeforeOrEq where
  -- Place 'CTimeBeforeOrEq x a b' next to 'CTimeBeforeOrEq y a b',
  -- and sort 'CTimeBeforeOrEq ? a b' similar to 'CTimeBefore a b'.
  CTimeBeforeOrEq x a b `compare` CTimeBeforeOrEq x' a' b' =
    compare a a' <> compare b b' <> compare x x'

instance Ord CEqIf where
  -- Since this is 'if', not 'if and only if', we cannot derive much from
  -- similar CEqIf constraints.
  CEqIf x a b `compare` CEqIf x' a' b'
    | Just Refl <- matchCType (cVarType a) (cVarType a') =
      compare a a' <> compare b b' <> compare x x'
    | otherwise =
      compareCType (cVarType a) (cVarType a')

instance Ord CEqConstIf where
  CEqConstIf x a b `compare` CEqConstIf x' a' b'
    | Just Refl <- matchCType (cVarType a) (cVarType a') =
      compare a a' <> cCmp (cVarType a) b b' <> compare x x'
    | otherwise =
      compareCType (cVarType a) (cVarType a')
