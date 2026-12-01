module Ty.D ( pM, pTs ) where

import           A
import           Loc
import           Pr
import           Prettyprinter (Doc, Pretty (pretty), concatWith, flatAlt, group, hardline, hsep, indent, vsep, (<+>))
import           Ty

pM :: [MT Loc] -> Doc x
pM = concatWith (<##>).map (\(MT n l as) -> pretty n <#> indent 2 (pSeq l <#> pSs as))

pSs, pTs :: [TN (AP Loc)] -> Doc x
pTs = vsep.pT []; pSs = vsep.pS []

pS _ []                                 = []
pS c (TN (a, Right t):TN (_, Left e):_) = let c'= c++[a] in [ps [a] t, pan c' e]
pS c (TN (a, Right t):ts)               = let c'=c++[a] in ps c' t:pS c' ts
pS c (TN (a, Left e):_)                 = let c'=c++[a] in [pan c' e]
pS c (TArm (a, Right t) as:ts)          = let c'=c++[a] in pas as ++ nl:ps c' t:pS c' ts
pS c (TArm (a, Left e) as:_)            = let c'=c++[a] in pas as ++ [nl,pan c' e]
pS c (TQ (a, Right t) as:ts)            = let c'=c++[a] in qa as:ps c' t:pS c' ts
pS c (TQ (a, Left e) as:_)              = let c'=c++[a] in [qa as, pan c' e]

pT _ []                                 = []
pT c (TN (a, Right t):TN (_, Left e):_) = let c'= c++[a] in [pan [a] t, pan c' e]
pT c (TN (a, Right t):ts)               = let c'=c++[a] in pan c' t:pT c' ts
pT c (TN (a, Left e):_)                 = let c'=c++[a] in [pan c' e]
pT c (TArm (a, Right t) as:ts)          = let c'=c++[a] in cas as ++ nl:pan c' t:pT c' ts
pT c (TArm (a, Left e) as:_)            = let c'=c++[a] in cas as ++ [nl,pan c' e]
pT c (TQ (a, Right t) as:ts)            = let c'=c++[a] in ca as:nl:pan c' t:pT c' ts
pT c (TQ (a, Left e) as:_)              = let c'=c++[a] in [ca as, nl, pan c' e]

ps e (TS _ r) = group (hsep (pretty<$>e) <+> ":" <^> group (pSeq r))
pan e t = group (hsep (pretty<$>e) <+> ":" <^> group (pretty t))
s <^> t = flatAlt (s<#>i4 t) (s<+>t); qa=i4.pTs; ca=(nl<>).qa; cas=map ca; pas=map (i4.pSs); nl=hardline
