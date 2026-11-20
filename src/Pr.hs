module Pr ( pBound, pB
          , (<##>), (<#>), (<.>)
          , sq, sqs
          , i4
          ) where

import qualified Data.IntMap   as IM
import           Prettyprinter (Doc, Pretty (pretty), hardline, hsep, indent, softline, vsep, (<+>))

infixr 6 <#>
infixr 6 <##>
infixr 5 <.>

(<.>), (<#>), (<##>) :: Doc ann -> Doc ann -> Doc ann
x <.> y = x <> softline <> y
x <#> y = x <> hardline <> y
x <##> y = x <> hardline <> hardline <> y

pB :: (Pretty c, Pretty b) => (c, b) -> Doc a
pB (i,j) = pretty i <+> "→" <+> pretty j

pBound :: Pretty b => IM.IntMap b -> Doc a
pBound b = vsep (pB<$>IM.toList b)

sqs x = "‘" <> hsep (pretty<$>x) <> "’"
sq x = "‘" <> pretty x <> "’"

i4=indent 4
