{-# LANGUAGE MagicHash       #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeFamilies    #-}

{-# OPTIONS_HADDOCK prune #-}
-- |
-- Module      : Data.Array.Accelerate.Interpreter
-- Description : Reference backend (interpreted)
-- Copyright   : [2008..2020] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This interpreter is meant to be a reference implementation of the
-- semantics of the embedded array language. The emphasis is on defining
-- the semantics clearly, not on performance.
--

module Data.Array.Accelerate.Interpreter (
  Acc, Arrays,
  Afunction, AfunctionR,

  run,  runWith,
  run1, run1With,
  runN, runNWith,

  Async,
  wait, poll,

  runAsync,  runAsyncWith,
  run1Async, run1AsyncWith,
  runNAsync, runNAsyncWith,
  
  Interpreter,
  SequentialSchedule,
  InterpretKernel,

  -- Other backends may use these for host-side computations
  evalExp, EvalArrayInstr(..), evalAtrace
) where

import Prelude                                                      hiding (take, (!!), sum)
import Data.Array.Accelerate.Analysis.Hash.Exp ( intHost, hashQ )
import Data.Array.Accelerate.Analysis.Hash.Operation
import Data.Array.Accelerate.Array.Buffer
import Data.Array.Accelerate.AST.Environment hiding (prjVars)
import Data.Array.Accelerate.AST.Kernel
import Data.Array.Accelerate.AST.Partitioned
import Data.Array.Accelerate.AST.Schedule
import Data.Array.Accelerate.AST.Schedule.Sequential (SequentialSchedule)
import qualified Data.Array.Accelerate.AST.Schedule.Sequential as S
import Data.Array.Accelerate.Backend
import Data.Array.Accelerate.Error
import Data.Array.Accelerate.Pretty.Operation (prettyExecute)
import Data.Array.Accelerate.Pretty.Partitioned ()
import Data.Array.Accelerate.Pretty.Schedule.Sequential ()
import Data.Array.Accelerate.Representation.Array
import Data.Array.Accelerate.Representation.Elt
import Data.Array.Accelerate.Representation.Ground
import Data.Array.Accelerate.Representation.Shape
import Data.Array.Accelerate.Representation.Type
import Data.Array.Accelerate.Representation.Vec
import Data.Array.Accelerate.Smart (Acc)
import Data.Array.Accelerate.Sugar.Array (Arrays)
import Data.Array.Accelerate.Trafo.Fusion
import Data.Array.Accelerate.Trafo.Operation.Bounds
import Data.Array.Accelerate.Trafo.Partitioning.ILP.Graph (LabelledArgOp(..))
import Data.Array.Accelerate.Trafo.Partitioning.ILP.Labels (LabelledArg(..))
import Data.Array.Accelerate.Trafo.Sharing ( Afunction, AfunctionR, AfunctionAsyncR )
import Data.Array.Accelerate.Type

import Control.Concurrent.MVar
import Control.Monad (when, unless)
import Control.Monad.IO.Class
import Control.Monad.ST
import Data.Bits
import Data.Functor.Identity
import Data.Primitive.ByteArray
import Data.Primitive.Types
import Data.Primitive.Vec
import qualified Data.Text as T
import Unsafe.Coerce (unsafeCoerce)


-- Program execution
-- -----------------

-- | Run a complete embedded array program using the reference interpreter.
--
run :: Arrays a => Acc a -> a
run = runAt @Interpreter

-- | As 'run', but execute using the specified target. Not directly useful for
-- the interpreter, but provided for parity with other backends.
--
runWith :: Arrays a => Interpreter -> Acc a -> a
runWith = runWithAt

-- | As 'run', but allow the computation to run asynchronously and return
-- immediately without waiting for the result. The status of the computation can
-- be queried using 'wait' and 'poll'.
--
runAsync :: Arrays a => Acc a -> IO (Async a)
runAsync = runAsyncAt @Interpreter

-- | As 'runWith', but allow the computation to run asynchronously and return
-- immediately without waiting for the result.
--
runAsyncWith :: Arrays a => Interpreter -> Acc a -> IO (Async a)
runAsyncWith = runAsyncWithAt

-- | This is 'runN' specialised to an array program of one argument.
--
run1 :: (Arrays a, Arrays b) => (Acc a -> Acc b) -> a -> b
run1 = run1At @Interpreter

-- | As 'run1', but execute using the specified target. Not directly useful for
-- the interpreter, but provided for parity with other backends.
--
run1With :: (Arrays a, Arrays b) => Interpreter -> (Acc a -> Acc b) -> a -> b
run1With = run1WithAt

-- | As 'run1', but execute asynchronously.
--
run1Async :: (Arrays a, Arrays b) => (Acc a -> Acc b) -> a -> IO (Async b)
run1Async = run1AsyncAt @Interpreter

-- | As 'run1With', but execute asynchronously.
--
run1AsyncWith :: (Arrays a, Arrays b) => Interpreter -> (Acc a -> Acc b) -> a -> IO (Async b)
run1AsyncWith = run1AsyncWithAt

-- | Prepare and execute an embedded array program.
--
runN :: Afunction f => f -> AfunctionR f
runN = runNAt @Interpreter

-- | As 'runN', but execute using the specified target. Not directly useful for
-- the interpreter, but provided for parity with other backends.
--
runNWith :: Afunction f => Interpreter -> f -> AfunctionR f
runNWith = runNWithAt

-- | As 'runN', but execute asynchronously.
--
runNAsync :: Afunction f => f -> AfunctionAsyncR f
runNAsync = runNAsyncAt @Interpreter

-- | As 'runNWith', but execute asynchronously.
--
runNAsyncWith :: Afunction f => Interpreter -> f -> AfunctionAsyncR f
runNAsyncWith = runNAsyncWithAt

data Interpreter = Interpreter
instance Backend Interpreter where
  type Schedule Interpreter = SequentialSchedule
  type Kernel Interpreter = InterpretKernel

  defaultTarget = Interpreter
  kernelCompileConfig _ = ()

data InterpretOp (f :: IsFusible) args where
  IGenerate
    :: InterpretOp NonFusible (Fun' (sh -> t) -> Out sh  t -> ())
  IPermute
    :: InterpretOp NonFusible (Fun' (e -> e -> e)
                            -> Mut sh' e
                            -> In sh (PrimMaybe (sh', e))
                            -> ())
  IPermuteUnique
    :: InterpretOp NonFusible (Mut sh' e
                            -> In sh (PrimMaybe (sh', e))
                            -> ())

instance LowerAcc InterpretOp where
  mkGenerate    a b          = Exec (ExecOp NonFusibleR IGenerate)    (a :>: b :>:             ArgsNil)
  mkPermute     (Just a) b c = Exec (ExecOp NonFusibleR IPermute) (a :>: b :>: c :>: ArgsNil)
  mkPermute     Nothing  b c = Exec (ExecOp NonFusibleR IPermuteUnique) (b :>: c :>: ArgsNil)

instance EncodeOperation InterpretOp where
  encodeOperation IGenerate      = intHost $(hashQ ("Generate" :: String))
  encodeOperation IPermute       = intHost $(hashQ ("Permute" :: String))
  encodeOperation IPermuteUnique = intHost $(hashQ ("PermuteUnique" :: String))

instance SimplifyOperation InterpretOp where

instance SLVOperation InterpretOp where
  slvOperation _ = Nothing

instance SetOpIndices InterpretOp where
  setOpIndices _ = \case {}

data InterpretKernel env where
  InterpretKernel :: InterpretOp NonFusible args -> Args env args -> InterpretKernel env

instance NFData' InterpretKernel where
  rnf' (InterpretKernel op args) = op `seq` rnfArgs args

instance IsKernel InterpretKernel where
  type KernelConfig    InterpretKernel = ()
  type KernelOperation InterpretKernel = InterpretOp
  type KernelMetadata  InterpretKernel = NoKernelMetadata

  compileKernel _ (ExecSingle op) = CompactedKernel $ \_ args -> InterpretKernel op args
  compileKernel _ (ExecClustered _) = internalError "Cluster impossible"

  encodeKernel (InterpretKernel op args)
    = Right $ encodeOperation op <> encodePreArgs encodeArg args

instance PrettyKernel InterpretKernel where
  prettyKernel = PrettyKernelBody False $ \env (InterpretKernel op args) -> prettyExecute env (ExecOp NonFusibleR op) args

instance FusionOp InterpretOp where
  fusionOp = \case {}

instance MakesILP InterpretOp where
  type BackendArg InterpretOp = ()
  defaultBA = ()

  mkGraph _ = \case {}
  opInplace _ = False
  labelLabelledArg _ _ (L x y) = LOp x y ()
  finalize _ = []

instance NFDataOp InterpretOp where
  rnfOp !_ = ()

instance OperationBounds InterpretOp where
  boundsOptimizeOp = \case
    IGenerate -> boundsOptimizeGenerate
    _ -> boundsOptimizeOpDefault

instance PrettyOperation InterpretOp where
  prettyOperation IGenerate    = "generate"
  prettyOperation IPermute     = "permute"
  prettyOperation IPermuteUnique{} = "permuteUnique"

instance Execute Interpreter SequentialSchedule InterpretKernel where
  data Linked Interpreter SequentialSchedule InterpretKernel t = InterpretLinked (SequentialSchedule InterpretKernel () t)
  linkAfunSchedule _ = InterpretLinked
  executeAfunSchedule _ _ (InterpretLinked sched) = executeScheduleFun Empty sched

-- Array expression evaluation
-- ---------------------------

executeScheduleFun :: Val env -> SequentialSchedule InterpretKernel env t -> IOFun t
executeScheduleFun env (S.SequentialBody schedule) = \output ->
  executeSchedule env schedule >>= putMVar output
executeScheduleFun env (S.SequentialLam lhs fun) = \input -> executeScheduleFun (env `push` (lhs, input)) fun

executeSchedule :: Val env -> S.SeqSchedule InterpretKernel env t -> IO t
executeSchedule !env = \case
  S.Exec _ kernelFun args ->
    executeKernelFun env Empty kernelFun args
  S.Return vars -> return $ prjVars vars env
  S.Compute expr ->
    return $ runIdentity $ evalExp expr (evalArrayInstrDefault env)
  S.Alet lhs _ binding body -> do
    value <- executeSchedule env binding
    let env' = env `push` (lhs, value)
    executeSchedule env' body
  S.Alloc shr tp sh -> do
    let n = size shr $ prjVars sh env
    MutableBuffer buffer <- newBuffer tp n
    return $ Buffer buffer
  S.Use _ _ buffer -> return buffer
  S.Unit (Var tp ix) -> do
    mbuffer@(MutableBuffer buffer) <- newBuffer tp 1
    writeBuffer tp mbuffer 0 $ prj ix env
    return $ Buffer buffer
  S.Acond var true false -> do
    let value = prj (varIdx var) env
    let branch = if value == 1 then true else false
    executeSchedule env branch
  S.Awhile _ cond step initial ->
    executeAwhile env cond step (prjVars initial env)
  S.Aassert msg cond -> do
    let result = runIdentity $ evalExp cond (evalArrayInstrDefault env)
    unless (result == 1) $ errorWithoutStackTrace $ "\n*** Assertion failed: " ++ T.unpack msg
  S.Aassume _ -> return ()
  S.Atrace msg desc -> evalAtrace msg desc (\var -> return $ prj (varIdx var) env)

executeAwhile
  :: Val env
  -> S.SeqScheduleFun InterpretKernel env (t -> PrimBool)
  -> S.SeqScheduleFun InterpretKernel env (t -> t)
  -> t
  -> IO t
executeAwhile env cond step state = do
  c <- executeUnaryFun env cond state
  if c == 1 then do
    state' <- executeUnaryFun env step state
    executeAwhile env cond step state'    
  else
    return state

executeUnaryFun :: Val env -> S.SeqScheduleFun InterpretKernel env (s -> t) -> s -> IO t
executeUnaryFun env (S.Slam lhs (S.Sbody schedule)) input =
  executeSchedule env' schedule
  where
    env' = env `push` (lhs, input)
executeUnaryFun _ _ _ = internalError "Expected unary function"

executeKernelFun :: Val env -> Val kenv -> OpenKernelFun InterpretKernel kenv t -> S.SArgs env t -> IO ()
executeKernelFun env kernelEnv (KernelFunLam KernelArgRscalar{} fun) (S.SArgScalar var :>: args)
  = executeKernelFun env (Push' kernelEnv (prj (varIdx var) env)) fun args
executeKernelFun env kernelEnv (KernelFunLam KernelArgRbuffer{} fun) (S.SArgBuffer _ var :>: args)
  = executeKernelFun env (Push' kernelEnv (prj (varIdx var) env)) fun args
executeKernelFun _   kernelEnv (KernelFunBody (InterpretKernel op args)) ArgsNil = evalOp op args kernelEnv

prjVars :: Vars s env t -> Val env -> t
prjVars TupRunit         _   = ()
prjVars (TupRpair v1 v2) env = (prjVars v1 env, prjVars v2 env)
prjVars (TupRsingle var) env = prj (varIdx var) env

evalOp :: InterpretOp NonFusible args -> Args env args -> Val env -> IO ()
evalOp op args env = case op of
  IGenerate
    | ArgFun f :>: ArgArray _ (ArrayR shr tp) shVars bufferVars :>: _ <- args
    , sh <- prjVars shVars env
    , buffers <- veryUnsafeUnfreezeBuffers tp $ prjVars bufferVars env
    -> iterM shr sh $ \ix ->
        writeBuffers tp buffers (toIndex shr sh ix)
          $ evalFun f (evalArrayInstrDefault env) ix
  IPermute
    | ArgFun f :>: ArgArray _ (ArrayR shr' tp') shVars' bufferVars' :>: ArgArray _ (ArrayR shr tp) shVars bufferVars :>: _ <- args
    , sh <- prjVars shVars env
    , sh' <- prjVars shVars' env
    , buffers <- prjVars bufferVars env
    , buffers' <- veryUnsafeUnfreezeBuffers tp' $ prjVars bufferVars' env
    -> iterM shr sh $ \ix ->
        let (cond, ((), (ix', e))) = indexBuffers tp buffers (toIndex shr sh ix)
        in when (cond == 1) $ do
            let ixInt' = toIndex shr' sh' ix'
            old <- readBuffers tp' buffers' ixInt'
            let new = evalFun f (evalArrayInstrDefault env) e old
            writeBuffers tp' buffers' ixInt' new
  IPermuteUnique
    | ArgArray _ (ArrayR shr' tp') shVars' bufferVars' :>: ArgArray _ (ArrayR shr tp) shVars bufferVars :>: _ <- args
    , sh <- prjVars shVars env
    , sh' <- prjVars shVars' env
    , buffers <- prjVars bufferVars env
    , buffers' <- veryUnsafeUnfreezeBuffers tp' $ prjVars bufferVars' env
    -> iterM shr sh $ \ix ->
        let (cond, ((), (ix', e))) = indexBuffers tp buffers (toIndex shr sh ix)
        in when (cond == 1) $ writeBuffers tp' buffers' (toIndex shr' sh' ix') e

evalAtrace :: forall m env t. MonadIO m => T.Text -> ArrayDescriptors env t -> (forall e. GroundVar env e -> m e) -> m ()
evalAtrace msg descs get = do
  liftIO $ putStrLn (T.unpack msg ++ ":")
  foldMapMTupR putArrayDescriptor descs
  where
    gets :: GroundVars env e -> m e
    gets (TupRsingle v) = get v
    gets (TupRpair v1 v2) = (,) <$> gets v1 <*> gets v2
    gets TupRunit = return ()

    putArrayDescriptor :: ArrayDescriptor env a -> m ()
    putArrayDescriptor (ArrayDescriptor (ArrayR shr tp) shVars bufferVars) = do
      sh <- gets shVars
      buffers <- gets bufferVars
      liftIO $ case shr of
        ShapeRz -> do
          putStr "["
          printAtIndex tp buffers 0
          putStrLn "]"
        ShapeRsnoc ShapeRz -> do
          let ((), sz) = sh
          putStr $ "(Z :. " ++ show sz ++ ") ["

          when (sz /= 0) $ do
            -- Peel first iteration out of the loop
            printAtIndex tp buffers 0
            iterM shr ((), sz - 1) $ \((), i) -> do
              putStr ", "
              printAtIndex tp buffers (i + 1)
          putStrLn "]"
        ShapeRsnoc _ -> do
          putStr $ "(" ++ showShape shr sh ++ ")\n   ["
          let sz = size shr sh
          let (_, szInner) = sh -- Extract size of innermost dimension

          when (sz /= 0) $ do
            printAtIndex tp buffers 0
            iterM (ShapeRsnoc ShapeRz) ((), sz - 1) $ \((), i') -> do
              let i = i' + 1
              putStr ","
              when (i `rem` szInner == 0) $ putStr "\n   "
              putStr " "
              printAtIndex tp buffers i
          putStrLn "]"

    printAtIndex :: TypeR e -> Buffers e -> Int -> IO ()
    printAtIndex tp buffers idx = putStr $ showElt tp $ indexBuffers tp buffers idx

-- Scalar expression evaluation
-- ----------------------------

newtype EvalArrayInstr m arr = EvalArrayInstr (forall s t. arr (s -> t) -> s -> m t)

-- TODO: Change Identity to IO, since reading from a buffer is not pure when
-- it is later destructively updated in a permute?
-- Related: Store Buffers in the environment as MutableBuffer?
-- Then we can use writeBuffer safely (without veryUnsafeUnfreezeBuffers), and
-- we should then use readBuffer (using IO) instead of indexBuffer (pure).
evalArrayInstrDefault :: Val aenv -> EvalArrayInstr Identity (ArrayInstr aenv)
evalArrayInstrDefault aenv = EvalArrayInstr $ \instr arg -> case instr of
  Index buffer  -> return $ indexBuffer (groundRelt $ varType buffer) (prj (varIdx buffer) aenv) arg
  Parameter var -> return $ prj (varIdx var) aenv

evalNoArrayInstr :: EvalArrayInstr m NoArrayInstr
evalNoArrayInstr = EvalArrayInstr $ \case {}

-- Evaluate a closed scalar expression
--
evalExp :: (Monad m, HasCallStack) => PreOpenExp arr () t -> EvalArrayInstr m arr -> m t
evalExp e = evalOpenExp e Empty

-- Evaluate a closed scalar function
--
evalFun :: HasCallStack => PreOpenFun arr () t -> EvalArrayInstr Identity arr -> t
evalFun f = evalOpenFun f Empty

-- Evaluate an open scalar function
--
evalOpenFun :: HasCallStack => PreOpenFun arr env t -> Val env -> EvalArrayInstr Identity arr -> t
evalOpenFun (Body e)    env arr = runIdentity $ evalOpenExp e env arr
evalOpenFun (Lam lhs f) env arr =
  \x -> evalOpenFun f (env `push` (lhs, x)) arr

evalUnaryFun :: (Monad m, HasCallStack) => PreOpenFun arr env (s -> t) -> Val env -> EvalArrayInstr m arr -> s -> m t
evalUnaryFun (Lam lhs (Body e)) env arr x =
  evalOpenExp e (env `push` (lhs, x)) arr
evalUnaryFun _ _ _ _ = internalError "Expected unary function"

-- Evaluate an open scalar expression
--
-- NB: The implementation of 'Index' and 'Shape' demonstrate clearly why
--     array expressions must be hoisted out of scalar expressions before code
--     execution. If these operations are in the body of a function that gets
--     mapped over an array, the array argument would be evaluated many times
--     leading to a large amount of wasteful recomputation.
--
evalOpenExp
    :: forall env arr m t. (Monad m, HasCallStack)
    => PreOpenExp arr env t
    -> Val env
    -> EvalArrayInstr m arr
    -> m t
evalOpenExp pexp env arr@(EvalArrayInstr runArrayInstr) =
  let
      evalE :: PreOpenExp arr env t' -> m t'
      evalE e = evalOpenExp e env arr

      evalF :: PreOpenFun arr env (s -> t') -> s -> m t'
      evalF f = evalUnaryFun f env arr
  in
  case pexp of
    Let lhs exp1 exp2 -> do
      !v1 <- evalE exp1
      let env' = env `push` (lhs, v1)
      evalOpenExp exp2 env' arr
    Evar (Var _ ix) ->
      return $ prj ix env
    Const _ c ->
      return c
    Undef tp ->
      return $ undefElt (TupRsingle tp)
    PrimApp f x -> do
      !v <- evalE x
      return $ evalPrim f v
    Nil ->
      return ()
    Pair e1 e2 -> do
      !v1 <- evalE e1
      !v2 <- evalE e2
      return (v1, v2)
    VecPack vecR e -> do
      !v <- evalE e
      return $ pack vecR v
    VecUnpack vecR e -> do
      !v <- evalE e
      return $ unpack vecR v
    ToIndex shr sh ix -> do
      !sh' <- evalE sh
      !ix' <- evalE ix
      return $ toIndex shr sh' ix'
    FromIndex shr sh ix -> do
      !sh' <- evalE sh
      !ix' <- evalE ix
      return $ fromIndex shr sh' ix'
    Case e rhs def -> do
      !v <- evalE e
      evalE $ caseof v rhs
      where
        caseof :: TAG -> [(TAG, PreOpenExp arr env t)] -> PreOpenExp arr env t
        caseof tag = go
          where
            go ((t,c):cs)
              | tag == t  = c
              | otherwise = go cs
            go []
              | Just d <- def = d
              | otherwise     = internalError "unmatched case"

    Cond c t e -> do
      !v <- evalE c
      if toBool v then evalE t else evalE e

    Select c t e -> do
      !v <- evalE c
      -- evaluate both branches
      let !t' = evalE t
      let !e' = evalE e
      if toBool v then t' else e'

    While cond body seed ->
      evalE seed >>= go
      where
        go !x = do
          c <- evalF cond x
          if toBool c then
            evalF body x >>= go
          else
            return x

    ArrayInstr instr ix -> do
      ix' <- evalE ix
      runArrayInstr instr ix'
    ShapeSize shr sh -> do
      !sh' <- evalE sh
      return $ size shr sh'
    Foreign _ _ f e -> do
      x <- evalE e
      -- We execute 'f' in the Identity monad instead of monad 'm', since
      -- it does not contain array instructions.
      return $ evalOpenFun f Empty evalNoArrayInstr x
    Coerce t1 t2 e -> do
      x <- evalE e
      return $ evalCoerceScalar t1 t2 x

    Assert msg g e -> do
      g' <- evalE g
      (if toBool g' then evalE e else errorWithoutStackTrace ("\n*** Assertion failed: " ++ T.unpack msg))

    Assume _ e -> evalE e


-- Coercions
-- ---------

-- Coercion between two scalar types. We require that the size of the source and
-- destination values are equal (this is not checked at this point).
--
evalCoerceScalar :: ScalarType a -> ScalarType b -> a -> b
evalCoerceScalar SingleScalarType{}    SingleScalarType{} a = unsafeCoerce a
evalCoerceScalar VectorScalarType{}    VectorScalarType{} a = unsafeCoerce a  -- XXX: or just unpack/repack the (Vec ba#)
evalCoerceScalar (SingleScalarType ta) VectorScalarType{} a = vector ta a
  where
    vector :: SingleType a -> a -> Vec n b
    vector (NumSingleType t) = num t

    num :: NumType a -> a -> Vec n b
    num (IntegralNumType t) = integral t
    num (FloatingNumType t) = floating t

    integral :: IntegralType a -> a -> Vec n b
    integral TypeInt{}     = poke
    integral TypeInt8{}    = poke
    integral TypeInt16{}   = poke
    integral TypeInt32{}   = poke
    integral TypeInt64{}   = poke
    integral TypeWord{}    = poke
    integral TypeWord8{}   = poke
    integral TypeWord16{}  = poke
    integral TypeWord32{}  = poke
    integral TypeWord64{}  = poke

    floating :: FloatingType a -> a -> Vec n b
    floating TypeHalf{}    = poke
    floating TypeFloat{}   = poke
    floating TypeDouble{}  = poke

    {-# INLINE poke #-}
    poke :: forall a b n. Prim a => a -> Vec n b
    poke x = runST $ do
      mba <- newByteArray (sizeOf (undefined::a))
      writeByteArray mba 0 x
      ByteArray ba# <- unsafeFreezeByteArray mba
      return $ Vec ba#

evalCoerceScalar VectorScalarType{} (SingleScalarType tb) a = scalar tb a
  where
    scalar :: SingleType b -> Vec n a -> b
    scalar (NumSingleType t) = num t

    num :: NumType b -> Vec n a -> b
    num (IntegralNumType t) = integral t
    num (FloatingNumType t) = floating t

    integral :: IntegralType b -> Vec n a -> b
    integral TypeInt{}     = peek
    integral TypeInt8{}    = peek
    integral TypeInt16{}   = peek
    integral TypeInt32{}   = peek
    integral TypeInt64{}   = peek
    integral TypeWord{}    = peek
    integral TypeWord8{}   = peek
    integral TypeWord16{}  = peek
    integral TypeWord32{}  = peek
    integral TypeWord64{}  = peek

    floating :: FloatingType b -> Vec n a -> b
    floating TypeHalf{}    = peek
    floating TypeFloat{}   = peek
    floating TypeDouble{}  = peek

    {-# INLINE peek #-}
    peek :: Prim a => Vec n b -> a
    peek (Vec ba#) = indexByteArray (ByteArray ba#) 0


-- Scalar primitives
-- -----------------

evalPrim :: PrimFun (a -> r) -> (a -> r)
evalPrim (PrimAdd                ty) = evalAdd ty
evalPrim (PrimSub                ty) = evalSub ty
evalPrim (PrimMul                ty) = evalMul ty
evalPrim (PrimNeg                ty) = evalNeg ty
evalPrim (PrimAbs                ty) = evalAbs ty
evalPrim (PrimSig                ty) = evalSig ty
evalPrim (PrimQuot               ty) = evalQuot ty
evalPrim (PrimRem                ty) = evalRem ty
evalPrim (PrimQuotRem            ty) = evalQuotRem ty
evalPrim (PrimIDiv               ty) = evalIDiv ty
evalPrim (PrimMod                ty) = evalMod ty
evalPrim (PrimDivMod             ty) = evalDivMod ty
evalPrim (PrimBAnd               ty) = evalBAnd ty
evalPrim (PrimBOr                ty) = evalBOr ty
evalPrim (PrimBXor               ty) = evalBXor ty
evalPrim (PrimBNot               ty) = evalBNot ty
evalPrim (PrimBShiftL            ty) = evalBShiftL ty
evalPrim (PrimBShiftR            ty) = evalBShiftR ty
evalPrim (PrimBRotateL           ty) = evalBRotateL ty
evalPrim (PrimBRotateR           ty) = evalBRotateR ty
evalPrim (PrimPopCount           ty) = evalPopCount ty
evalPrim (PrimCountLeadingZeros  ty) = evalCountLeadingZeros ty
evalPrim (PrimCountTrailingZeros ty) = evalCountTrailingZeros ty
evalPrim (PrimFDiv               ty) = evalFDiv ty
evalPrim (PrimRecip              ty) = evalRecip ty
evalPrim (PrimSin                ty) = evalSin ty
evalPrim (PrimCos                ty) = evalCos ty
evalPrim (PrimTan                ty) = evalTan ty
evalPrim (PrimAsin               ty) = evalAsin ty
evalPrim (PrimAcos               ty) = evalAcos ty
evalPrim (PrimAtan               ty) = evalAtan ty
evalPrim (PrimSinh               ty) = evalSinh ty
evalPrim (PrimCosh               ty) = evalCosh ty
evalPrim (PrimTanh               ty) = evalTanh ty
evalPrim (PrimAsinh              ty) = evalAsinh ty
evalPrim (PrimAcosh              ty) = evalAcosh ty
evalPrim (PrimAtanh              ty) = evalAtanh ty
evalPrim (PrimExpFloating        ty) = evalExpFloating ty
evalPrim (PrimSqrt               ty) = evalSqrt ty
evalPrim (PrimLog                ty) = evalLog ty
evalPrim (PrimFPow               ty) = evalFPow ty
evalPrim (PrimLogBase            ty) = evalLogBase ty
evalPrim (PrimTruncate        ta tb) = evalTruncate ta tb
evalPrim (PrimRound           ta tb) = evalRound ta tb
evalPrim (PrimFloor           ta tb) = evalFloor ta tb
evalPrim (PrimCeiling         ta tb) = evalCeiling ta tb
evalPrim (PrimAtan2              ty) = evalAtan2 ty
evalPrim (PrimIsNaN              ty) = evalIsNaN ty
evalPrim (PrimIsInfinite         ty) = evalIsInfinite ty
evalPrim (PrimCmp ty CmpLt         ) = evalLt ty
evalPrim (PrimCmp ty CmpGtEq       ) = evalGtEq ty
evalPrim (PrimCmp ty CmpEq         ) = evalEq ty
evalPrim (PrimCmp ty CmpNEq        ) = evalNEq ty
evalPrim (PrimMax                ty) = evalMax ty
evalPrim (PrimMin                ty) = evalMin ty
evalPrim PrimLAnd                    = evalLAnd
evalPrim PrimLOr                     = evalLOr
evalPrim PrimLNot                    = evalLNot
evalPrim (PrimFromIntegral ta tb)    = evalFromIntegral ta tb
evalPrim (PrimToFloating ta tb)      = evalToFloating ta tb


-- Implementation of scalar primitives
-- -----------------------------------

toBool :: PrimBool -> Bool
toBool 0 = False
toBool _ = True

fromBool :: Bool -> PrimBool
fromBool False = 0
fromBool True  = 1

evalLAnd :: (PrimBool, PrimBool) -> PrimBool
evalLAnd (x, y) = fromBool (toBool x && toBool y)

evalLOr  :: (PrimBool, PrimBool) -> PrimBool
evalLOr (x, y) = fromBool (toBool x || toBool y)

evalLNot :: PrimBool -> PrimBool
evalLNot = fromBool . not . toBool

evalFromIntegral :: IntegralType a -> NumType b -> a -> b
evalFromIntegral ta (IntegralNumType tb)
  | IntegralDict <- integralDict ta
  , IntegralDict <- integralDict tb
  = fromIntegral

evalFromIntegral ta (FloatingNumType tb)
  | IntegralDict <- integralDict ta
  , FloatingDict <- floatingDict tb
  = fromIntegral

evalToFloating :: NumType a -> FloatingType b -> a -> b
evalToFloating (IntegralNumType ta) tb
  | IntegralDict <- integralDict ta
  , FloatingDict <- floatingDict tb
  = realToFrac

evalToFloating (FloatingNumType ta) tb
  | FloatingDict <- floatingDict ta
  , FloatingDict <- floatingDict tb
  = realToFrac


-- Extract methods from reified dictionaries
--

-- Constant method of floating
--

evalSin :: FloatingType a -> (a -> a)
evalSin ty | FloatingDict <- floatingDict ty = sin

evalCos :: FloatingType a -> (a -> a)
evalCos ty | FloatingDict <- floatingDict ty = cos

evalTan :: FloatingType a -> (a -> a)
evalTan ty | FloatingDict <- floatingDict ty = tan

evalAsin :: FloatingType a -> (a -> a)
evalAsin ty | FloatingDict <- floatingDict ty = asin

evalAcos :: FloatingType a -> (a -> a)
evalAcos ty | FloatingDict <- floatingDict ty = acos

evalAtan :: FloatingType a -> (a -> a)
evalAtan ty | FloatingDict <- floatingDict ty = atan

evalSinh :: FloatingType a -> (a -> a)
evalSinh ty | FloatingDict <- floatingDict ty = sinh

evalCosh :: FloatingType a -> (a -> a)
evalCosh ty | FloatingDict <- floatingDict ty = cosh

evalTanh :: FloatingType a -> (a -> a)
evalTanh ty | FloatingDict <- floatingDict ty = tanh

evalAsinh :: FloatingType a -> (a -> a)
evalAsinh ty | FloatingDict <- floatingDict ty = asinh

evalAcosh :: FloatingType a -> (a -> a)
evalAcosh ty | FloatingDict <- floatingDict ty = acosh

evalAtanh :: FloatingType a -> (a -> a)
evalAtanh ty | FloatingDict <- floatingDict ty = atanh

evalExpFloating :: FloatingType a -> (a -> a)
evalExpFloating ty | FloatingDict <- floatingDict ty = exp

evalSqrt :: FloatingType a -> (a -> a)
evalSqrt ty | FloatingDict <- floatingDict ty = sqrt

evalLog :: FloatingType a -> (a -> a)
evalLog ty | FloatingDict <- floatingDict ty = log

evalFPow :: FloatingType a -> ((a, a) -> a)
evalFPow ty | FloatingDict <- floatingDict ty = uncurry (**)

evalLogBase :: FloatingType a -> ((a, a) -> a)
evalLogBase ty | FloatingDict <- floatingDict ty = uncurry logBase

evalTruncate :: FloatingType a -> IntegralType b -> (a -> b)
evalTruncate ta tb
  | FloatingDict <- floatingDict ta
  , IntegralDict <- integralDict tb
  = truncate

evalRound :: FloatingType a -> IntegralType b -> (a -> b)
evalRound ta tb
  | FloatingDict <- floatingDict ta
  , IntegralDict <- integralDict tb
  = round

evalFloor :: FloatingType a -> IntegralType b -> (a -> b)
evalFloor ta tb
  | FloatingDict <- floatingDict ta
  , IntegralDict <- integralDict tb
  = floor

evalCeiling :: FloatingType a -> IntegralType b -> (a -> b)
evalCeiling ta tb
  | FloatingDict <- floatingDict ta
  , IntegralDict <- integralDict tb
  = ceiling

evalAtan2 :: FloatingType a -> ((a, a) -> a)
evalAtan2 ty | FloatingDict <- floatingDict ty = uncurry atan2

evalIsNaN :: FloatingType a -> (a -> PrimBool)
evalIsNaN ty | FloatingDict <- floatingDict ty = fromBool . isNaN

evalIsInfinite :: FloatingType a -> (a -> PrimBool)
evalIsInfinite ty | FloatingDict <- floatingDict ty = fromBool . isInfinite


-- Methods of Num
--

evalAdd :: NumType a -> ((a, a) -> a)
evalAdd (IntegralNumType ty) | IntegralDict <- integralDict ty = uncurry (+)
evalAdd (FloatingNumType ty) | FloatingDict <- floatingDict ty = uncurry (+)

evalSub :: NumType a -> ((a, a) -> a)
evalSub (IntegralNumType ty) | IntegralDict <- integralDict ty = uncurry (-)
evalSub (FloatingNumType ty) | FloatingDict <- floatingDict ty = uncurry (-)

evalMul :: NumType a -> ((a, a) -> a)
evalMul (IntegralNumType ty) | IntegralDict <- integralDict ty = uncurry (*)
evalMul (FloatingNumType ty) | FloatingDict <- floatingDict ty = uncurry (*)

evalNeg :: NumType a -> (a -> a)
evalNeg (IntegralNumType ty) | IntegralDict <- integralDict ty = negate
evalNeg (FloatingNumType ty) | FloatingDict <- floatingDict ty = negate

evalAbs :: NumType a -> (a -> a)
evalAbs (IntegralNumType ty) | IntegralDict <- integralDict ty = abs
evalAbs (FloatingNumType ty) | FloatingDict <- floatingDict ty = abs

evalSig :: NumType a -> (a -> a)
evalSig (IntegralNumType ty) | IntegralDict <- integralDict ty = signum
evalSig (FloatingNumType ty) | FloatingDict <- floatingDict ty = signum

evalQuot :: IntegralType a -> ((a, a) -> a)
evalQuot ty | IntegralDict <- integralDict ty = uncurry quot

evalRem :: IntegralType a -> ((a, a) -> a)
evalRem ty | IntegralDict <- integralDict ty = uncurry rem

evalQuotRem :: IntegralType a -> ((a, a) -> (a, a))
evalQuotRem ty | IntegralDict <- integralDict ty = uncurry quotRem

evalIDiv :: IntegralType a -> ((a, a) -> a)
evalIDiv ty | IntegralDict <- integralDict ty = uncurry div

evalMod :: IntegralType a -> ((a, a) -> a)
evalMod ty | IntegralDict <- integralDict ty = uncurry mod

evalDivMod :: IntegralType a -> ((a, a) -> (a, a))
evalDivMod ty | IntegralDict <- integralDict ty = uncurry divMod

evalBAnd :: IntegralType a -> ((a, a) -> a)
evalBAnd ty | IntegralDict <- integralDict ty = uncurry (.&.)

evalBOr :: IntegralType a -> ((a, a) -> a)
evalBOr ty | IntegralDict <- integralDict ty = uncurry (.|.)

evalBXor :: IntegralType a -> ((a, a) -> a)
evalBXor ty | IntegralDict <- integralDict ty = uncurry xor

evalBNot :: IntegralType a -> (a -> a)
evalBNot ty | IntegralDict <- integralDict ty = complement

evalBShiftL :: IntegralType a -> ((a, Int) -> a)
evalBShiftL ty | IntegralDict <- integralDict ty = uncurry unsafeShiftL

evalBShiftR :: IntegralType a -> ((a, Int) -> a)
evalBShiftR ty | IntegralDict <- integralDict ty = uncurry unsafeShiftR

evalBRotateL :: IntegralType a -> ((a, Int) -> a)
evalBRotateL ty | IntegralDict <- integralDict ty = uncurry rotateL

evalBRotateR :: IntegralType a -> ((a, Int) -> a)
evalBRotateR ty | IntegralDict <- integralDict ty = uncurry rotateR

evalPopCount :: IntegralType a -> (a -> Int)
evalPopCount ty | IntegralDict <- integralDict ty = popCount

evalCountLeadingZeros :: IntegralType a -> (a -> Int)
evalCountLeadingZeros ty | IntegralDict <- integralDict ty = countLeadingZeros

evalCountTrailingZeros :: IntegralType a -> (a -> Int)
evalCountTrailingZeros ty | IntegralDict <- integralDict ty = countTrailingZeros

evalFDiv :: FloatingType a -> ((a, a) -> a)
evalFDiv ty | FloatingDict <- floatingDict ty = uncurry (/)

evalRecip :: FloatingType a -> (a -> a)
evalRecip ty | FloatingDict <- floatingDict ty = recip


evalLt :: SingleType a -> ((a, a) -> PrimBool)
evalLt (NumSingleType (IntegralNumType ty)) | IntegralDict <- integralDict ty = fromBool . uncurry (<)
evalLt (NumSingleType (FloatingNumType ty)) | FloatingDict <- floatingDict ty = fromBool . uncurry (<)

evalGtEq :: SingleType a -> ((a, a) -> PrimBool)
evalGtEq (NumSingleType (IntegralNumType ty)) | IntegralDict <- integralDict ty = fromBool . uncurry (>=)
evalGtEq (NumSingleType (FloatingNumType ty)) | FloatingDict <- floatingDict ty = fromBool . uncurry (>=)

evalEq :: SingleType a -> ((a, a) -> PrimBool)
evalEq (NumSingleType (IntegralNumType ty)) | IntegralDict <- integralDict ty = fromBool . uncurry (==)
evalEq (NumSingleType (FloatingNumType ty)) | FloatingDict <- floatingDict ty = fromBool . uncurry (==)

evalNEq :: SingleType a -> ((a, a) -> PrimBool)
evalNEq (NumSingleType (IntegralNumType ty)) | IntegralDict <- integralDict ty = fromBool . uncurry (/=)
evalNEq (NumSingleType (FloatingNumType ty)) | FloatingDict <- floatingDict ty = fromBool . uncurry (/=)

evalMax :: SingleType a -> ((a, a) -> a)
evalMax (NumSingleType (IntegralNumType ty)) | IntegralDict <- integralDict ty = uncurry max
evalMax (NumSingleType (FloatingNumType ty)) | FloatingDict <- floatingDict ty = uncurry max

evalMin :: SingleType a -> ((a, a) -> a)
evalMin (NumSingleType (IntegralNumType ty)) | IntegralDict <- integralDict ty = uncurry min
evalMin (NumSingleType (FloatingNumType ty)) | FloatingDict <- floatingDict ty = uncurry min
