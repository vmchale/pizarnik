module Dbg ( adbg
           , idbg
           , module P
           ) where

import           A
import           Control.Exception (Exception, throwIO)
import           Data.Foldable     (traverse_)
import           P
import           Pr
import           Prettyprinter     (pretty)
import           Ty.D

idbg :: [FilePath] -> FilePath -> IO ()
idbg incls fp = do
    [(_,i)] <- fIO =<< rRepl (iC incls [fp])
    rDoc (pF i)

adbg :: [FilePath] -> [FilePath] -> IO ()
adbg incls fp = do
    ms <- fIO =<< rRepl (tMs incls fp)
    traverse_ (traverse_ (rDoc.(\(mn,m,_,_) -> pretty mn <> ":" <##> am m))) ms

fIO :: Exception e => Either e a -> IO a
fIO (Right x)  = pure x
fIO (Left err) = throwIO err
