{-# LANGUAGE TypeFamilies #-}

-- |
-- Module      : Data.Array.Accelerate.AST.Kernel
-- Copyright   : [2012..2020] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This module defines the interface to execute progams, to be implemented
-- in other modules for different backends.
--

module Data.Array.Accelerate.AST.Execute (
  Execute(..),
  executeAfun,
  GFunctionR(..)
) where

import Data.Array.Accelerate.AST.Schedule
import Data.Array.Accelerate.Representation.Ground
import Data.Kind

class Execute target sched kernel where
  data Linked target sched kernel :: Type -> Type
  -- For a backend that doesn't require a linking stage,
  -- one can directly store a schedule in the Linked data type.
  -- data Linked sched kernel t = MyBackendLinked (sched kernel () t)

  linkAfunSchedule :: target -> sched kernel () t -> Linked target sched kernel t

  executeAfunSchedule :: target -> GFunctionR t -> Linked target sched kernel (Scheduled sched t) -> IOFun (Scheduled sched t)

executeAfun
  :: forall target sched kernel t.
     (IsSchedule sched, Execute target sched kernel)
  => target
  -> GFunctionR t
  -> Linked target sched kernel (Scheduled sched t)
  -> IOFun t
executeAfun target repr sched
  = flattenIOFun repr
  $ callScheduledFun @sched repr
  $ executeAfunSchedule @target @sched @kernel target repr sched
