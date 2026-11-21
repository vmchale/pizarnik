module Main (main) where

import           Control.Monad.Trans.State.Strict (evalStateT)
import qualified Data.ByteString.Lazy             as BSL
import           REPL
import           System.Console.Haskeline         (defaultSettings, runInputTBehavior, useFile)
import           System.IO                        (hClose)
import           System.IO.Silently               (silence)
import           System.IO.Temp                   (withSystemTempFile)
import           Test.Tasty                       (defaultMain, testGroup)
import           Test.Tasty.Golden                (goldenVsString)

main = defaultMain $ testGroup "REPL"
  [ gR ["examples/set.piz"] "rot"
  , gR ["examples/systemT.piz"] "s"
  , gR ["examples/ast.piz"] "ast"
  ]
  where
    gR src e = goldenVsString e ("i/o" </> e <.> "out") (testRepl src ("i/ex" </> e <.> "piz"))
    x </> y = x ++ "/" ++ y
    x <.> y = x ++ "." ++ y

testRepl :: [FilePath] -> FilePath -> IO BSL.ByteString
testRepl src fp = withSystemTempFile "REPL" $ \t h -> do
    st <- iRepl src
    silence $ flip evalStateT st $ runInputTBehavior (useFile fp) defaultSettings (loop h)
    hClose h *> BSL.readFile t

-- -<.>
