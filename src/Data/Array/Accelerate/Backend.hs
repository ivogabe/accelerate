{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeFamilies        #-}

-- |
-- Module      : Data.Array.Accelerate.Backend
-- Copyright   : [2012..2020] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This module defines the interface for kernels, to be implemented
-- in other modules.
--

module Data.Array.Accelerate.Backend (
  Backend(..),
  runAt,  runWithAt,  runAsyncAt,  runAsyncWithAt,
  run1At, run1WithAt, run1AsyncAt, run1AsyncWithAt,
  runNAt, runNWithAt, runNAsyncAt, runNAsyncWithAt,
  inspectCompiler,

  -- Async
  Async, poll, wait,

  -- Type classes that a backend should implement:
  Lowering.LowerAcc(..),

  Operation.SLVOperation(..),
  Operation.SubArgs(..), Operation.SubArg(..),
  Operation.defaultSlvGenerate, Operation.defaultSlvMap, Operation.defaultSlvBackpermute,
  Operation.EncodeOperation(..), Operation.hashOperation, Operation.hashCluster,

  Operation.SimplifyOperation(..),
  Operation.CopyOperation(..),
  Operation.detectMapCopies, Operation.detectBackpermuteCopies, Operation.copyOperationsForArray,

  Pretty.PrettyKernel(..), Pretty.PrettyKernelStyle(..),

  Partitioning.MakesILP(..),
  IsSchedule(..),
  IsKernel(..),
  Pretty.PrettyOperation(..),
  Execute(..),
  Operation.NFData'(..),
) where

import qualified Data.Array.Accelerate.Smart as Smart
import Data.Array.Accelerate.Async (Async, asyncPure, poll, wait)
import Data.Array.Accelerate.AST.Schedule
import Data.Array.Accelerate.AST.Kernel
import Data.Array.Accelerate.AST.Execute
import qualified Data.Array.Accelerate.Sugar.Array as Sugar
import Data.Array.Accelerate.Representation.Array
import Data.Array.Accelerate.Representation.Ground
import Data.Array.Accelerate.Trafo
import Data.Array.Accelerate.Trafo.Config
import qualified Data.Array.Accelerate.Trafo.Operation.LiveVars as Operation
import qualified Data.Array.Accelerate.Trafo.Operation.Simplify as Operation
import qualified Data.Array.Accelerate.Analysis.Hash.Operation  as Operation

import Data.Array.Accelerate.Trafo.Sharing (Afunction(..), AfunctionRepr(..), afunctionGroundR, afunctionRepr)
import qualified Data.Array.Accelerate.Trafo.Lowering as Lowering
import qualified Data.Array.Accelerate.Trafo.Partitioning.ILP.Graph as Partitioning
import qualified Data.Array.Accelerate.Pretty.Operation as Pretty
import qualified Data.Array.Accelerate.Pretty.Schedule as Pretty
import Data.Kind
import Data.Type.Equality
import System.IO.Unsafe (unsafePerformIO)
import qualified Data.Array.Accelerate.AST.Operation as Operation


class
  ( Trafo (Schedule backend) (Kernel backend)
  , Execute backend (Schedule backend) (Kernel backend)
  ) => Backend backend where

  type Schedule backend :: (Type -> Type) -> Type -> Type -> Type
  type Kernel backend :: Type -> Type

  defaultTarget :: backend

  targetConfig :: backend -> Config
  targetConfig _ = defaultOptions

  kernelCompileConfig :: backend -> KernelConfig (Kernel backend)

{- TODO WALL: DEAD CODE
type Operation backend = KernelOperation (Kernel backend)
-}

-- Backend can be chosen with an explicit type application, for instance:
--   runAt @Interpreter acc
runAt :: forall backend t. (Sugar.Arrays t, Backend backend) => Smart.Acc t -> t
runAt = runWithAt @backend defaultTarget

runWithAt :: forall backend t. (Sugar.Arrays t, Backend backend) => backend -> Smart.Acc t -> t
runWithAt = runNWithAt

runAsyncAt :: forall backend t. (Sugar.Arrays t, Backend backend) => Smart.Acc t -> IO (Async t)
runAsyncAt = asyncPure . runAt @backend

runAsyncWithAt :: forall backend t. (Sugar.Arrays t, Backend backend) => backend -> Smart.Acc t -> IO (Async t)
runAsyncWithAt target acc = asyncPure $ runWithAt target acc

run1At
  :: forall backend s t.
     (Sugar.Arrays s, Sugar.Arrays t, Backend backend)
  => (Smart.Acc s -> Smart.Acc t)
  -> s -> t
run1At = runNAt @backend

run1WithAt
  :: forall backend s t.
     (Sugar.Arrays s, Sugar.Arrays t, Backend backend)
  => backend
  -> (Smart.Acc s -> Smart.Acc t)
  -> s -> t
run1WithAt = runNWithAt @backend

run1AsyncAt
  :: forall backend s t.
     (Sugar.Arrays s, Sugar.Arrays t, Backend backend)
  => (Smart.Acc s -> Smart.Acc t)
  -> s -> IO (Async t)
run1AsyncAt = runNAsyncAt @backend

run1AsyncWithAt
  :: forall backend s t.
     (Sugar.Arrays s, Sugar.Arrays t, Backend backend)
  => backend
  -> (Smart.Acc s -> Smart.Acc t)
  -> s -> IO (Async t)
run1AsyncWithAt = runNAsyncWithAt @backend

runNAt
  :: forall backend f.
     (Afunction f, Backend backend)
  => f
  -> AfunctionR f
runNAt = runNWithAt @backend defaultTarget

runNWithAt
  :: forall backend f.
     (Afunction f, Backend backend)
  => backend
  -> f
  -> AfunctionR f
runNWithAt target f = program `seq` sugarFunction (afunctionRepr @f) $ executeAfun target (afunctionGroundR @f) program
  where
    config = targetConfig target
    schedule = convertAfunWith @(Schedule backend) @(Kernel backend) config (kernelCompileConfig target) f
    program = linkAfunSchedule target schedule

runNAsyncAt
  :: forall backend f.
     (Afunction f, Backend backend)
  => f
  -> AfunctionAsyncR f
runNAsyncAt = runNAsyncWithAt @backend defaultTarget

runNAsyncWithAt
  :: forall backend f.
     (Afunction f, Backend backend)
  => backend
  -> f
  -> AfunctionAsyncR f
runNAsyncWithAt target f = program `seq` mkAsyncFun (afunctionRepr @f) (sugarFunction (afunctionRepr @f) $ executeAfun target (afunctionGroundR @f) program)
  where
    schedule = convertAfunWith @(Schedule backend) @(Kernel backend) (targetConfig target) (kernelCompileConfig target) f
    program = linkAfunSchedule target schedule

mkAsyncFun :: AfunctionRepr f (AfunctionR f) (ArraysFunctionR f) -> AfunctionR f -> AfunctionAsyncR f
mkAsyncFun AfunctionReprBody f = asyncPure f
mkAsyncFun (AfunctionReprLam r) f = mkAsyncFun r . f

inspectCompiler
  :: forall backend f.
     (Afunction f, Backend backend)
  => f
  -> String
inspectCompiler = inspectCompiler' @(Schedule backend) @(Kernel backend) $ kernelCompileConfig $ defaultTarget @backend

sugarFunction
  :: forall f.
     AfunctionRepr f (AfunctionR f) (ArraysFunctionR f)
  -> IOFun (LoweredAfun (ArraysFunctionR f))
  -> AfunctionR f
sugarFunction AfunctionReprBody a
  | Refl <- loweredAfunIsBody repr
  , Refl <- reprIsBody (lowerArraysR repr) = Sugar.toArr $ sugarArrays repr $ unsafePerformIO a
  where
    repr = Sugar.arraysR @(AfunctionR f)
sugarFunction (AfunctionReprLam r) f = sugarFunction r . f . lowerArrays repr . Sugar.fromArr
  where
    repr :: forall a b. f ~ (Smart.Acc a -> b) => ArraysR (Sugar.ArraysR a)
    repr = Sugar.arraysR @a
