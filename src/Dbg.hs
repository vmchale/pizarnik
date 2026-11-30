module Dbg ( tyC
           , adbg
           , idbg
           , module P
           ) where

import           A
import           Control.Exception (Exception, throwIO)
import           Data.Foldable     (traverse_)
import           Data.Functor      (void)
import           P
import           Pr
import           Prettyprinter     (hardline, pretty)
import           Ty.D

tyC :: [FilePath] -> [FilePath] -> IO ()
tyC incls = void.tyIO incls

tyIO incls fp = fIO =<< rRepl (tMs incls fp)

idbg :: [FilePath] -> FilePath -> IO ()
idbg incls fp = do
    [(_,i)] <- fIO =<< rRepl (iC incls [fp])
    rDoc (pM i<>hardline)

adbg :: [FilePath] -> [FilePath] -> IO ()
adbg incls fp = do
    ms <- tyIO incls fp
    traverse_ (traverse_ (rDoc.(\(mn,m,_,_) -> pretty mn <> ":" <##> am m))) ms

fIO :: Exception e => Either e a -> IO a
fIO (Right x)  = pure x
fIO (Left err) = throwIO err
