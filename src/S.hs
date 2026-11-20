module S ( MC, F, S, DT, lm, τ, r, stack, ped ) where

import           A
import           B
import           D
import           Data.Bifunctor (second)
import           Data.Functor   (($>))
import qualified Data.IntMap    as IM
import           Data.List      (find)
import           G
import           Nm
import qualified Nm.Map         as Nm
import           Pr
import           Prettyprinter  (Doc, pretty,indent,vsep)

type S a = [A (TS a)]

type F a = IM.IntMap (ASeq a)
type MC a b = (F a, Cs b, Ar)

data E a = Ψ [E a] | A1 (A (TS a)) (S a)
type DT a = [E a]

τ :: MC (TS a) a -> [A (TS a)] -> S a -> DT a
τ e as = snd.τs e as

τs e as v = t v as
  where t c [] = (c,[])
        t c (V _ n:aa) = let a=lV e n in t c (aas a++aa)
        t c (a:aa) = let (σ,η)=ti e a c in second (η:)$t σ aa

r :: MC (TS a) a -> [A (TS a)] -> S a -> S a
r e as v = s v as where s c [] = c; s c (a:aa) = s (ι e a c) aa

lm :: M b a -> F a
lm (M _ ds) = f ds where f [] = IM.empty; f (d:dd) = b d (f dd)
b (F _ (Nm _ (U i) _) _ as) = IM.insert i as; b TD{} = id

i_ c a | [L t (I i)] <- ι c a [] = (i,t); s_ c a | [L t (Str s)] <- ι c a [] = (s,t)

ta l=let nm=true l;t=TS [] [TT l nm] in C t (nm$>t)
fa l=let nm=false l;t=TS [] [TT l nm] in C t (nm$>t)

i2 c op (a0:a1:as) = let (i0,_)=i_ c a0;(i1,t)=i_ c a1 in L t (I$i1`op`i0):as
ib c rel (a0:a1:as) = let (i0,_)=i_ c a0;(i1,TS _ rs)=i_ c a1 in bt (tL$head rs) (i1`rel`i0):as
    where bt l True  = ta l
          bt l False = fa l

qt :: MC (TS a) a -> [ASeq (TS a)] -> S a -> (S a, [E a])
qt c@(_,cϵ,_) aa (k:as) | t <- last (trights (aL k)), Just as₀ <- find (h t) (map aas aa) = τs c as₀ (k:as)
  where
    h t (a:_) | t' <- last (tlefts (aL a)), t ≺ t' = True
              | otherwise = False

    (TT _ tt₀) ≺ (TT _ tt₁) = tt₀==tt₁
    (TT _ tt) ≺ (Σ _ σ)     = tt `Nm.member` σ
    t₀ ≺ t₁ | Just (TC _ n, s) <- tun t₀, Right t₀' <- β cϵ n s = t₀' ≺ t₁
    t₀ ≺ t₁ | Just (TC _ n, s) <- tun t₁, Right t₁' <- β cϵ n s = t₀ ≺ t₁'
    _ ≺ _                   = False

ψ :: MC (TS a) a -> [ASeq (TS a)] -> S a -> S a
ψ c@(_,cϵ,_) aa (k:as) | t <- last (trights (aL k)), Just as₀ <- find (h t) (map aas aa) = r c as₀ (k:as)
  where
    h t (a:_) | t' <- last (tlefts (aL a)), t ≺ t' = True
              | otherwise = False

    (TT _ tt₀) ≺ (TT _ tt₁) = tt₀==tt₁
    (TT _ tt) ≺ (Σ _ σ)     = tt `Nm.member` σ
    t₀ ≺ t₁ | Just (TC _ n, s) <- tun t₀, Right t₀' <- β cϵ n s = t₀' ≺ t₁
    t₀ ≺ t₁ | Just (TC _ n, s) <- tun t₁, Right t₁' <- β cϵ n s = t₀ ≺ t₁'
    _ ≺ _                   = False

ti :: MC (TS a) a -> A (TS a) -> S a -> (S a, E a)
ti c (Pat _ (SL _ aa)) as = second Ψ $ qt c aa as
ti c a as                 = let aa=ι c a as in (aa, A1 a aa)

ι :: MC (TS a) a -> A (TS a) -> S a -> S a
ι _ (B _ Dup) (a:as)       = a:a:as
ι _ (B _ Un) (_:as)        = as
ι c (B _ Plus) as          = i2 c (+) as
ι c (B _ Minus) as         = i2 c (-) as
ι c (B _ Mul) as           = i2 c (*) as
ι c (B _ Div) as           = i2 c quot as
ι c (B _ Rem) as           = i2 c rem as
ι c (B _ Eq) as            = ib c (==) as
ι c (B _ Gt) as            = ib c (>) as
ι c (B _ Lt) as            = ib c (<) as
ι c (B _ Cat) (a0:a1:as)   = let (s0,_)=s_ c a0; (s1,t)=s_ c a1 in L t (Str$s1<>s0):as
ι c (B _ Ap) (Q _ a:as)    = r c (aas a) as
ι c (B _ Dip) (Q _ f:a:as) = a:r c (aas f) as
ι _ (L _ (S p)) a          = let n = gn p; (x,a_)=splitAt n a in gp p x++a_
ι _ a@L{} as               = a:as
ι _ a@Q{} as               = a:as
-- FIXME: type catenation? FIXME don't pinch off if there aren't enough...
ι c a@(C (TS _ tr) tt) as  = let n=lA c tt; (x,a_)=splitAt n as; (ᴀ:_)=tr in if n==0 then a:as else let in Ca (TS [ᴀ] tr) (a:x):a_
ι c (Pat _ (SL _ aa)) as   = ψ c aa as -- FIXME: this pinches off stack variables...
ι c (V _ n) as             = let a = lV c n in r c (aas a) as
ι _ (Inv _ (C _ tt₀)) (Ca _ (C _ tt₁:cs):as) | tt₀==tt₁ = cs++as
ι _ (Inv _ (C _ tt₀)) (C _ tt₁:as) | tt₀==tt₁ = as
ι c a₀@Inv{} (a₁@Inv{}:as) = r c [a₀,a₁] as

lA (_,_,a) (Nm _ (U u) _) = im"arity not found" u a
lV (c,_,_) n@(Nm _ (U u) _) = im ("variable " ++ show n ++ " not found.") u c

ped :: [E a] -> Doc ann
ped e = vsep (map pr e)
  where
    pr :: E a -> Doc ann
    pr (A1 a σ) = indent 2 (pretty a) <#> stack σ
    pr (Ψ η) = indent 2 (vsep (map pr η))

stack :: S a -> Doc ann
stack = p.reverse where
    p []     = "----"
    p (l:ls) = pretty l <#> p ls

im s = IM.findWithDefault (error ("internal error: "++s))
