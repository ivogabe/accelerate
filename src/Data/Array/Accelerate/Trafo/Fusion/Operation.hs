-- |
-- Module      : Data.Array.Accelerate.Trafo.Fusion.Operation
-- Copyright   : [2012..2026] The Accelerate Team
-- License     : BSD3
--
-- Maintainer  : Trevor L. McDonell <trevor.mcdonell@gmail.com>
-- Stability   : experimental
-- Portability : non-portable (GHC extensions)
--
-- This module provides the type class that backends should implement for
-- fusion, plus utilities to implement that type class
--

module Data.Array.Accelerate.Trafo.Fusion.Operation (
  FusionOp(..), FusionOpM, freshDir, freshConstDir, freshDirManifest,
  dirConst, dirConst',
  inputFusible, inputStrict, outputFusible, outputStrict,
  runFusionOpM
) where

import Data.Array.Accelerate.AST.Operation
import Data.Array.Accelerate.AST.IdxSet (IdxSet)
import qualified Data.Array.Accelerate.AST.IdxSet as IdxSet
import Data.Array.Accelerate.Trafo.Fusion.Constraint
import Data.Array.Accelerate.Trafo.Fusion.Environment
import Data.Array.Accelerate.Trafo.Fusion.Substitution
import Data.Array.Accelerate.Trafo.Fusion.Monad

import Control.Monad
import Control.Monad.Reader
import Control.Monad.State.Strict
import Data.Maybe

class FusionOp op where
  -- | Analyses an operation for fusion. Only In and Out buffers need to be
  -- handled. Other arguments (Mut, Exp, Var and Fun, and the shapes in In and
  -- Out) are automatically handled (and are marked as not fusible).
  --
  -- This currently assumes that Mut arguments are never fusible. If we later
  -- add operations with Mut that are fusible, we need to change this here.
  fusionOp :: op Fusible args -> Args env args -> FusionOpM env ()

-- | Monad for the fusion analysis of an operation.
newtype FusionOpM env a = FusionOpM (ReaderT (CVar Time) (StateT (AEnv env) FusionM) a)
  deriving (Functor, Applicative, Monad, MonadReader (CVar Time))
-- Reader monad to get access to the time of this operation. Via the state
-- monad, a new environment is built for later operations in this block.

runFusionOpM :: AEnv env -> CVar Time -> FusionOpM env a -> FusionM (a, AEnv env)
runFusionOpM env t (FusionOpM m) = runStateT (runReaderT m t) env

liftFusionM :: FusionM a -> FusionOpM env a
liftFusionM = FusionOpM . lift . lift

freshDir :: FusionOpM env (CVar Dir)
freshDir = liftFusionM $ fresh CTypeDir

-- | Creates a fresh constant direction, used for a backpermute
freshConstDir :: FusionOpM env (CVar Dir, Dir)
freshConstDir = do
  var <- freshDir
  let dir = Dir $ cVarIdx var
  liftFusionM $ set var $ CValueConst dir
  return (var, dir)

freshDirManifest :: FusionOpM env (CVar Dir)
freshDirManifest = do
  var <- freshDir
  liftFusionM $ constraint $ CManifest var
  return var

dirConst :: Dir -> FusionOpM env (CVar Dir)
dirConst dir = do
  var <- freshDir
  liftFusionM $ set var $ CValueConst dir
  return var

dirConst' :: Direction -> FusionOpM env (CVar Dir)
dirConst' LeftToRight = dirConst DirLeftToRight
dirConst' RightToLeft = dirConst DirRightToLeft

-- | Marks that this input is fusible
inputFusible :: CVar Dir -> Arg env (In sh e) -> FusionOpM env ()
inputFusible dir (ArgArray _ _ _ bs) = do
  t <- ask
  env <- FusionOpM get
  let
    f :: Info t -> FusionM (Info t)
    f (Info mt' readers fusion inplace) = do
      -- Vertical or diagonal fusion: check if the producer was fusible
      isVerticalFused <- case (mt', fusion) of
        (Just t', InfoFusible dir' isManifest) -> do
          -- Decision variable whether this is vertically (or diagonally) fused
          isFused <- fresh CTypeBool
          constraint $ CTimeBeforeOrEq isFused t' t
          constraint $ CEqIf (CBoolOperand False isFused) dir dir'
          -- When not fused, the input should be manifest:
          -- isFused or isManifest should be true
          constraint $ COr [CBoolOperand False isFused, CBoolOperand False isManifest]
          return $ Just isFused
        (Just t', _) -> do
          constraint $ CTimeBefore t' t
          return Nothing
        _ -> return Nothing
      -- Horizontal fusion: for each other reader, check if it is at the same
      -- time (cluster) and in same direction
      isHorizontalFused <- do
        isHorizontals' <- forM readers $ \(readerT, readerDirM) -> case readerDirM of
          Nothing -> return Nothing
          Just readerDir -> do
            h <- fresh CTypeBool
            constraint $ CEqIf (CBoolOperand False h) t readerT
            constraint $ CEqIf (CBoolOperand False h) dir readerDir
            return $ Just h
        let isHorizontals = catMaybes isHorizontals'
        case isHorizontals of
          [] -> return Nothing
          -- Special case for length 1, to avoid an indirection
          [isFused] -> return $ Just isFused
          _ -> do
            isFused <- fresh CTypeBool
            constraint $ isFused `impliesAny` isHorizontals
            return $ Just isFused
      -- Cost: reduce cost with costRead if this input was horizontally fused
      -- *xor* vertically fused.
      case (isVerticalFused, isHorizontalFused) of
        (Nothing, Nothing) -> return ()
        (Just isVer, Nothing) ->
          constraint $ CCountIf isVer CCost (-costRead)
        (Nothing, Just isHor) ->
          constraint $ CCountIf isHor CCost (-costRead)
        (Just isVer, Just isHor) -> do
          -- If both horizontal and vertical fusion are possible, we should
          -- perform the cost reduction only once.
          isVerOrHor <- fresh CTypeBool
          constraint $ impliesAny isVerOrHor [isVer, isHor]
          constraint $ CCountIf isVerOrHor CCost (-costRead)
      return $ Info mt' ((t, Just dir) : readers) fusion inplace
  env' <- liftFusionM $ IdxSet.envMapMEach f env (IdxSet.fromVars bs)
  FusionOpM $ put env'
  where
    -- 'impliesAny x ys' means 'x ==> (y_0 || y_1 || .. y_n)
    -- Encoded as !x || y_0 || y_1 || .. y_n
    impliesAny :: CVar Bool -> [CVar Bool] -> COr
    impliesAny x ys = COr $ CBoolOperand True x : map (CBoolOperand False) ys

-- | Marks that this input is not fusible
inputStrict :: Arg env (In sh e) -> FusionOpM env ()
inputStrict (ArgArray _ _ _ bs) = do
  t <- ask
  env <- FusionOpM get
  liftFusionM $
    IdxSet.envForEach env (IdxSet.fromVars bs) $ \(Info mt' _ fusion _) -> do
      forM_ mt' $ \t' -> constraint $ CTimeBefore t' t
      case fusion of
        InfoFusible _ isManifest -> set isManifest $ CValueConst True
        _ -> pure ()

-- | Marks that this output is fusible
outputFusible :: CVar Dir -> Arg env (Out sh e) -> FusionOpM env ()
outputFusible dir (ArgArray _ _ _ bs) = do
  t <- ask
  let
    f :: Info t -> FusionM (Info t)
    f (Info _ readers _ inplace) = do
      forM_ readers $ \(r, _) -> constraint $ CTimeBefore r t
      isManifest <- fresh CTypeBool
      constraint $ CManifestIf isManifest dir
      constraint $ CCountIf isManifest CCost costManifest
      return $ Info (Just t) [] (InfoFusible dir isManifest) inplace
  env <- FusionOpM get
  env' <- liftFusionM $ IdxSet.envMapMEach f env (IdxSet.fromVars bs)
  FusionOpM $ put env'

-- | Marks that this output is not fusible
outputStrict :: Arg env (Out sh e) -> FusionOpM env ()
outputStrict (ArgArray _ _ _ bs) = do
  t <- ask
  let
    f :: Info t -> FusionM (Info t)
    f (Info _ readers _ inplace) = do
      forM_ readers $ \(r, _) -> constraint $ CTimeBefore r t
      return $ Info (Just t) [] InfoNonFusible inplace
  env <- FusionOpM get
  env' <- liftFusionM $ IdxSet.envMapMEach f env (IdxSet.fromVars bs)
  FusionOpM $ put env'
