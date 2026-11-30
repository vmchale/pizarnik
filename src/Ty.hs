module Ty ( UM, TE, Ext (..), tM, rty, tAS, TN (..), MT (..), AP, tdbg, iD ) where

import           A
import           B
import           C
import           Control.Arrow                    ((&&&))
import           Control.Monad                    (foldM, when, (<=<))
import           Control.Monad.Except             (liftEither, throwError)
import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.State.Strict (State, StateT (StateT), execStateT, get, modify, modifyM, put, runState, runStateT, state)
import           D
import           Data.Bifunctor                   (first, second)
import           Data.Either                      (partitionEithers)
import           Data.Foldable                    (traverse_)
import           Data.Functor                     (($>))
import qualified Data.IntMap                      as IM
import qualified Data.IntSet                      as IS
import           Data.Maybe                       (catMaybes)
import qualified Data.Text                        as T
import           G
import           Nm
import           Nm.Map                           (NmMap (NmMap), (!?), (⊂))
import qualified Nm.Map                           as Nm
import           Nm.Set                           ((∈))
import qualified Nm.Set                           as NmSet
import           Pr
import           Prettyprinter                    (Pretty (pretty), hsep, vsep, (<+>))
import           Q
import           Ty.A

infixl 7 \-
infixr 6 @>
infixl 6 @@
infixr 6 @*
infix 4 ?

data Nt a = Nt { tβ :: Cs a, ars :: Ar }
π (Ext _ c r) = Nt c r

data Ext a = Ext { fns :: IM.IntMap (TS a), tds :: Cs a, arit :: Ar }

instance Semigroup (Ext a) where (<>) (Ext f0 td0 a0) (Ext f1 td1 a1) = Ext (f0<>f1) (td0<>td1) (a0<>a1)
instance Monoid (Ext a) where mempty = Ext IM.empty IM.empty (IM.fromDistinctAscList [(-2,0),(-1,0)])

data TE a = BE (BE a) | O (T a) (T a) | Os (Nm a) (TSeq a)
          | PM (TSeq a)
          | LE (TSeq a) (TSeq a)
          | LF (T a) (T a) | ΦF (T a) (T a) | CF (T a) (T a)
          | UF (T a) (T a) | MF (T a) (T a) | Ϙ (T a) (T a)
          | Bare (T a) | AM (Nm a) | IS (Nm a)
          | CA (T a)
          deriving Functor

instance PT (TE a) where
    pp (UF t₀ t₁) = UF <$> pp t₀ <*> pp t₁; pp (O t₀ t₁) = O <$> pp t₀ <*> pp t₁
    pp (Os n ts)  = Os <$> psv n <*> traverse pp ts; pp (Ϙ t₀ t₁) = Ϙ <$> pp t₀ <*> pp t₁
    pp (LE ts₀ ts₁) = LE <$> traverse pp ts₀ <*> traverse pp ts₁
    pp (LF t₀ t₁) = LF <$> pp t₀ <*> pp t₁; pp (ΦF t₀ t₁) = ΦF <$> pp t₀ <*> pp t₁
    pp (CF t₀ t₁) = CF <$> pp t₀ <*> pp t₁; pp (MF t₀ t₁) = MF <$> pp t₀ <*> pp t₁
    pp e@(AM{};IS{};Bare{};PM{};BE{};CA{}) = pure e

tLs :: TSeq a -> a
tLs = tL.head

instance Pretty a => Pretty (TE a) where
    pretty=p.ppt where
        p (LE ts0 ts1) = tsc ts0$"length mismatch:" <+> sq ts0 <+> "and" <+> sq ts1
        p (AM n)       = tn n$"unknown arity:" <+> sq n
        p (BE e)       = pretty e
        p (PM ts)      = tsc ts"Pattern match arms must begin with an inverse constructor."
        p (O t₀ t₁)    = tc t₀$"occurs check failed:" <+> sq t₀ <> "," <+> sq t₁
        p (Os n t)     = tn n$"occurs check failed:" <+> sq n <> "," <+> sqs t
        p (LF t0 t1)   = tc t0$pretty t0 <.> "⊀" <.> pretty t1
        p (ΦF t0 t1)   = tc t0$sq t0 <+> "not compatible with" <+> sq t1
        p (CF t0 t1)   = tc t0$sq t0 <+> "is not an acceptable argument, expected" <.> sq t1
        p (UF t0 t1)   = tc t0$"failed to unify" <+> sq t0 <+> "with" <+> sq t1
        p (Ϙ t0 t1)    = tc t0$sq t0 <> "," <+> sq t1 <+> "are disjoint"
        p (MF t0 t1)   = tc t1$"could not match" <+> sq t0 <+> "against" <+> sq t1
        p (IS n)       = tn n (sq n <+> "not in scope.")
        p (Bare t)     = tc t$"Bare union:" <+> sq t
        p (CA t)       = tc t"Type declaration includes tag with conflicting arity"

tn n p = pretty (Nm.loc n) <> ":" <+> p
tc t p = pretty (tL t) <> ":" <+> p; tsc t p = pretty (tLs t) <> ":" <+> p

data TSt a = TSt !Int !(Ext a)

type TM x = StateT (TSt x) (Either (TE x))
type UM x = StateT Int (Either (TE x))

liftTM :: TM a b -> UM a (b, Ext a)
liftTM x = StateT $ \u -> do {(y, TSt u' c) <- runStateT x (TSt u mempty); Right ((y,c),u')}

type Bt a = IM.IntMap (T a)
data Subst a = Subst { tvs :: Bt a, svs :: IM.IntMap (TSeq a) }

instance Pretty (Subst a) where pretty (Subst t s) = "tv" <#> pBound t <##> "sv" <#> pBound s

instance Semigroup (Subst a) where (<>) (Subst tv0 sv0) (Subst tv1 sv1) = Subst (tv0<>tv1) (sv0<>sv1)
instance Monoid (Subst a) where mempty = Subst IM.empty IM.empty

mapTV f (Subst v s) = Subst (f v) s; mapSV f (Subst v s) = Subst v (f s)
iSV n t = mapSV (IM.insert (unU$un n) t); iTV n t = mapTV (IM.insert (unU$un n) t)
sTV (Nm _ (U u) _) t = Subst (IM.singleton u t) IM.empty

(\-) s u = mapTV (IM.delete u) s

lC :: Cs a -> Nm a -> UM a (T a)
lC c n@(Nm _ (U i) l) | Just ([],t) <- c IM.!? i = pure (t$>l) | otherwise = throwError$IS n

lA :: IM.IntMap (TS a) -> Nm a -> UM a (TS a)
lA c n@(Nm _ (U i) l) | Just ts <- c IM.!? i = (l<$) <$> liftClone ts | otherwise = throwError$IS n

lT :: Ar -> Nm a -> UM a Int
lT ar n@(Nm _ (U u) _) | Just i <- ar IM.!? u = pure i
                       | otherwise = throwError$AM n

liftClone :: TS a -> UM a (TS a)
liftClone ts = StateT $ \u -> let (w, ts') = cloneSig u ts in Right (ts',w)

c1 :: Nm a -> T a -> T a -> UM a (Subst a)
c1 (Nm _ (U u) _) t te | u `IS.member` occ t = throwError $ O te t
                       | otherwise = pure (Subst (IM.singleton u t) IM.empty)

ci :: Nm a -> T a -> T a -> Subst a -> UM a (Subst a)
ci (Nm _ (U u) _) t te s | u `IS.member` occ t = throwError $ O te t
                         | otherwise = pure (mapTV (IM.insert u t) s)

mf, cf, sf, φf, ϙf  :: T a -> T a -> UM a b
mf t0 t1 = throwError$MF t0 t1; sf t0 t1 = throwError$LF t0 t1
φf t0 t1 = throwError$ΦF t0 t1; cf t0 t1 = throwError$CF t0 t1
ϙf t0 t1 = throwError$Ϙ t0 t1

lΒ :: Cs a -> T a -> UM a (T a)
lΒ cϵ = liftEither . first BE . tCtx
  where
    tCtx tϵ | Just (TC _ n,s) <- tun tϵ = β cϵ n s | otherwise = Right tϵ

{-# SCC (@*) #-}
(@*) :: Subst a -> TS a -> TS a
s @* (TS l r) = TS (s@@l) (s@@r)

{-# SCC peek #-}
peek :: Subst a -> TSeq a -> TSeq a
peek _ []          = []
peek s (SV _ n:ts) = let v = s@~>n in if null v then peek s ts else v++ts
peek s (t:ts)      = s@>t:ts

peekS :: Subst a -> TS a -> TS a
peekS s (TS l r) = TS (peek s l) (peek s r)

{-# SCC (@@) #-}
(@@) :: Subst a -> TSeq a -> TSeq a
(@@) _ []          = []
(@@) s (SV _ n:ts) = s@~>n ++ s@@ts
(@@) s (t:ts)      = s@>t : s@@ts

(@~>) :: Subst a -> Nm a -> TSeq a
(@~>) s v@(Nm _ (U i) x) =
    case svs s IM.!? i of
        Just ts -> mapSV (IM.delete i) s @@ ts
        Nothing -> [SV x v]

{-# SCC (@>) #-}
(@>) :: Subst a -> T a -> T a
(@>) _ t@(TP{};TT{};TC{}) = t
(@>) s (TA x t0 t1)       = TA x (s@>t0) (s@>t1)
(@>) s (QT x sig)         = QT x (s@*sig)
(@>) s (UU x ts)          = UU x (map (s@>) ts)
(@>) s t@(TV _ (Nm _ (U u) _)) =
    case tvs s IM.!? u of
        Nothing -> t
        Just t' -> s\-u@>t'
(@>) s (Ρ l n@(Nm _ (U u) _) a) =
    case tvs s IM.!? u of
        Nothing -> Ρ l n (fmap (s@@) a)
        Just t' -> s\-u@>t'
(@>) s (Σ x ts) = Σ x (fmap (s@@) ts)
(@>) _ SV{} = error"Internal error: (@>) applied to stack variable "

occ, so :: T a -> IS.IntSet
occ (TV _ n)              = NmSet.singleton n
occ (TA _ t0 t1)          = occ t0<>occ t1
occ (TP{};TT{};TC{};SV{}) = IS.empty
occ (UU _ ts)             = occ@<>ts
occ (QT _ (TS l r))       = occ@<>l <> occ@<>r
occ (Σ _ a)               = foldMap (occ@<>) a
occ (Ρ _ n a)             = NmSet.insert n$foldMap (occ@<>) a

so (TT{};TC{};TP{};TV{}) = IS.empty
so (SV _ n)              = NmSet.singleton n
so (TA _ t₀ t₁)          = so t₀<>so t₁
so (UU _ ts )            = so@<>ts
so (QT _ (TS l r))       = so@<>l <> so@<>r
so (Σ _ a)               = foldMap (so@<>) a
so (Ρ _ _ σ)             = foldMap (so@<>) σ

occρ :: Nm a -> NmMap (TSeq a) -> Bool
occρ n σ = n ∈ foldMap (occ@<>) σ

roll = foldl (\t₀ -> TA (tL t₀) t₀)

nv s n σ t e eo | n ∈ occ t = throwError eo
                | Nm.null σ = pure (t, iTV n t s)
                | otherwise = throwError e

{-# SCC su #-}
-- "subsumes" ≺
su :: Nt a -> Subst a -> T a -> T a -> UM a (T a, Subst a)
su _ s t@(TV _ n0) (TV _ n1) | n0==n1 = pure (t,s)
su _ s t@(Ρ _ n0 _) (Ρ _ n1 _) | n0==n1 = pure (t,s)
-- FIXME we have a special case for `tag and a (universal var) but we fumble subsumption w.r.t. stack variables...
su c s (TT l tt) (TV _ n) = do {r <- lT (ars c) tt; ρ <- pad l r; (n',g) <- nρ n (Nm.singleton tt ρ); pure (n',g s)}
su _ s (Σ _ σ) (TV _ n) = do {(n',g) <- nρ n σ; pure (n',g s)}
su _ s t0@(TV _ n) t1 = (t1,) <$> ci n t1 t0 s
su _ s t0 t1@(TV _ n) = (t0,) <$> ci n t0 t1 s
su c s (QT x (TS l0 r0)) (QT _ (TS l1 r1)) = do
    -- contravariant
    (l',s₀) <- susc c s l1 l0
    (r',s₁) <- susc c s₀ r0 r1
    pure (QT x (l' --: r'), s₁)
    -- [tag:constant]
su c s t0 t1 | Just (th@(TC _ n0), a0) <- tun t0, Just (TC _ n1, a1) <- tun t1, n0==n1 = do
    (a',s') <- zS (su c) s a0 a1
    pure (roll th a',s')
su c s (TC _ n) t1 = do {t0 <- lC (tβ c) n; su c s t0 t1}
su c s t0 (TC _ n) = do {t1 <- lC (tβ c) n; su c s t0 t1}
su c s t0 t1 | Just{} <- tun t0 = do {t0' <- lΒ (tβ c) t0; su c s t0' t1}
su c s t0 t1 | Just{} <- tun t1 = do {t1' <- lΒ (tβ c) t1; su c s t0 t1'}
su c s t0@(Ρ _ n σ0) t1@(Σ x σ1) | σ0 ⊂ σ1 = do
    (ς,s') <- sσ c s x σ0 σ1
    (n',g) <- ρc n (σ0<>σ1<>ς) t0
    pure (n',g s')
                                 | otherwise = cf t0 t1
su c s (Σ x σ0) t@(Ρ _ n σ1) = do
    (ς,s') <- sσ c s x σ0 σ1
    (n',g) <- ρc n (σ0<>σ1<>ς) t
    pure (n',g s')
su _ s t0@(TT _ tt) t1@(Ρ _ n σ) =
    case σ !? tt of
        Nothing -> do {(n',g) <- nρ n (Nm.insert tt [] σ); pure (n',g s)}
        Just [] -> pure (t1, s)
        Just _  -> sf t0 t1
su c s (Ρ x n0 σ0) t1@(Ρ _ _ σ1) = do
    (ς,s') <- sσ c s x σ0 σ1
    (n',g) <- ρc n0 (σ0<>σ1<>ς) t1
    pure (n',g s')
su _ s t0@(TT _ tt0) t1@(TT _ tt1) | tt0==tt1 = pure (t0, s)
                                   | otherwise = cf t0 t1
su _ s t0@(TP _ l0) t1@(TP _ l1) | l0==l1 = pure (t0, s)
                                 | otherwise = cf t0 t1
su c s t0@(Σ x a0) t1@(Σ _ a1) | a0 ⊂ a1 = do {(ς,s') <- sσ c s x a0 a1; pure (Σ x ς, s')}
                               | otherwise = cf t0 t1
                               -- TODO: should we check TT has arity 0?
su _ _ t0@(TT _ n) t1@(Σ _ σ) | Just [] <- σ!?n = pure (t0, mempty)
                              | otherwise = cf t0 t1
su _ _ t0@(Σ _ σ) t1@(TT _ n) | [(n₀,[])] <- Nm.toList undefined σ, n==n₀ = pure (t0, mempty)
                              | otherwise = cf t0 t1
su c s (UU x ts) t1 = do {t0 <- uU (tβ c) x ts; su c s t0 t1}
su c s t0 (UU x ts) = do {t1 <- uU (tβ c) x ts; su c s t0 t1}
su _ s t te@(Ρ _ n σ) = nv s n σ t (CF t te) (O t te)
su _ s te@(Ρ _ n σ) t = nv s n σ t (CF te t) (O te t)
su _ _ t0@(QT{};TP{};TT{}) t1 = cf t0 t1; su _ _ t0 t1@(QT{};TP{};TT{}) = cf t0 t1
su _ _ SV{} _ = ie; su _ _ _ SV{} = ie

uσ u c s l σ0 σ1 =
    us s (Nm.toList l ς)
  where
    ς=Nm.intersectionWith (,) σ0 σ1

    us sϵ []              = pure (Nm.empty, sϵ)
    us sϵ ((n,(x,y)):xys) = do {(xy,s') <- u c sϵ x y; first (Nm.insert n xy) <$> us s' xys}

sus=sv su;susc=ctx'ize sus;sσ=uσ susc

type UC v a = Nt a -> Subst a -> v -> v -> UM a (v, Subst a)

si :: Nm a -> TSeq a -> UM a (Subst a -> Subst a)
si n₀ [SV _ n₁] | n₀==n₁ = pure id
-- if we have A, B [B c -- A b] (say) then say A=0
si n₀ t@(SV _ n₁:_) | n₀ ∈ so@<>t = if n₀==n₁ then throwError (Os n₀ t) else pure (iSV n₁ [])
-- TODO: prove/investigate stuff related to occurs check/stack variables
si n t = pure (iSV n t)


-- this is wrong for su b/c it handles stack variables the same on left vs. right
-- but for universal variables we have su `t a = { ρ ⊃ `t }
--
-- we want
-- sus B (A `t) to yield
-- B <- A (ρ ⊃ `t)

sv :: UC (T a) a -> UC (TSeq a) a
sv _ _ s [] [] = pure ([], s)
sv u c s t0@(SV x sn0:t0d) t1@(s1@(SV _ sn1):t1d) =
    case n0?n1 of
        EQ -> first (SV x sn0:) <$> ctx'ize (sv u) c (iSV sn0 [s1] s) t0d t1d
        GT -> let (uws, res) = t0/|n1 in do {ς <- si sn1 uws; first (uws++) <$> ctx'ize (sv u) c (ς s) res t1d}
        LT -> let (uws, res) = t1/|n0 in do {ς <- si sn0 uws; first (uws++) <$> ctx'ize (sv u) c (ς s) t0d res}
  where
    n0=length t0d; n1=length t1d
sv u c s t0@(SV _ sn0:t0d) t1
    | n1>=n0 = let (uws,res) = t1/|n0 in first (uws++) <$> ctx'ize (sv u) c (iSV sn0 uws s) t0d res
    | otherwise = throwError$LE t0 t1

  where
    n0=length t0d; n1=length t1
sv u c s t0 t1@(SV _ sn1:t1d)
    | n0>=n1 = let (uws, res) = t0/|n1 in first (uws++) <$> ctx'ize (sv u) c (iSV sn1 uws s) res t1d
    | otherwise = throwError$LE t1 t0
  where
    n0=length t0; n1=length t1d
sv u c s (t0:ts0) (t1:ts1) = do
    (t',s') <- u c s t0 t1
    first (t':) <$> ctx'ize (sv u) c s' ts0 ts1
sv _ _ _ t0 [] = throwError$LE t0 []
sv _ _ _ [] t1 = throwError$LE t1 []

ctx'ize us c s = us c s `onM` (rwAr (ars c).peek s)

ρc :: Nm a -> NmMap (TSeq a) -> T a -> UM a (T a, Subst a -> Subst a)
ρc n σ te | occρ n σ = throwError $ O (TV (Nm.loc n) n) te
          | otherwise = nρ n σ

nρ n@(Nm t _ l) σ = do
    n' <- fr l t
    let t'=Ρ l n' σ
    pure (t', iTV n t')

-- fan out
φ :: Nt a -> Subst a -> T a -> T a -> UM a (T a, Subst a)
φ _ s t@(TV _ n0) (TV _ n1) | n0==n1 = pure (t,s)
                            | otherwise = pure (t, iTV n1 t s)
φ _ s t0@(TV _ n) t1 = (t1,) <$> ci n t1 t0 s
φ _ s t0 t1@(TV _ n) = (t0,) <$> ci n t0 t1 s
φ _ s t0@(TP _ l0) t1@(TP _ l1) | l0==l1 = pure (t0, s)
                                | otherwise = φf t0 t1
φ _ s t@(TT x n0) (TT _ n1) | n0==n1 = pure (t,s)
                            | otherwise = pure (Σ x (Nm.fromList [(n0,[]),(n1,[])]), s)
φ _ s t0@(Σ _ as) t1@(TT x n) | Just (_:_) <- as!?n = φf t0 t1
                              | otherwise = pure (Σ x (Nm.insert n [] as), s)
φ _ s t0@(TT x n) t1@(Σ _ as) | Just (_:_) <- as!?n = φf t0 t1
                              | otherwise = pure (Σ x (Nm.insert n [] as), s)
φ c s (Σ x σ₀) (Σ _ σ₁) = do
    (ς,s') <- φσ c s x σ₀ σ₁
    pure (Σ x (σ₀<>σ₁<>ς), s')
φ c s t@(Σ _ as) (Ρ x n σ) = do
    (ς, s') <- φσ c s x σ as
    (n',g) <- ρc n (σ<>as<>ς) t
    pure (n', g s')
φ c s (Ρ x n σ) t@(Σ _ as) = do
    (ς, s') <- φσ c s x σ as
    (n',g) <- ρc n (σ<>as<>ς) t
    pure (n', g s')
φ _ s t0@(TT _ tt) t1@(Ρ _ n σ) =
    case σ !? tt of
        Just [] -> pure (t1,s)
        Just _  -> φf t0 t1
        _ -> do
            (n',g) <- nρ n (Nm.insert tt [] σ)
            pure (n',g s)
φ _ s t0@(Ρ _ n σ) t1@(TT _ tt) =
    case σ !? tt of
        Just [] -> pure (t0,s)
        Just _  -> φf t0 t1
        _ -> do
            (n',g) <- nρ n (Nm.insert tt [] σ)
            pure (n',g s)
φ c s t0 t1 | Just (th@(TC _ n0), a0) <- tun t0, Just (TC _ n1, a1) <- tun t1, n0==n1 = do
    (a',s') <- zS (φ c) s a0 a1
    pure (roll th a',s')
φ c s (TC _ n) t1 = do {t0 <- lC (tβ c) n; φ c s t0 t1}
φ c s t0 (TC _ n) = do {t1 <- lC (tβ c) n; φ c s t0 t1}
φ c s t0 t1 | Just{} <- tun t0 = do {t0' <- lΒ (tβ c) t0; φ c s t0' t1}
φ c s t0 t1 | Just{} <- tun t1 = do {t1' <- lΒ (tβ c) t1; φ c s t0 t1'}
φ c s (Ρ x n σ0) t@(Ρ _ _ σ1) = do
    (ς, s') <- φσ c s x σ0 σ1
    (n',g) <- ρc n (σ0<>σ1<>ς) t
    pure (n', g s')
φ c s (UU x ts) t1 = do {t0 <- uU (tβ c) x ts; φ c s t0 t1}
φ c s t0 (UU x ts) = do {t1 <- uU (tβ c) x ts; φ c s t0 t1}
φ _ s t te@(Ρ _ n σ) = nv s n σ t (ΦF t te) (O t te)
φ _ s te@(Ρ _ n σ) t = nv s n σ t (ΦF te t) (O t te)
φ c s (QT x (TS l0 r0)) (QT _ (TS l1 r1)) = do
    (l',s') <- ϙs c s l0 l1
    (r',s'') <- φsc c s' r0 r1
    pure (QT x (l' --: r'), s'')
φ _ _ t0@TP{} t1 = φf t0 t1; φ _ _ t0 t1@TP{} = φf t0 t1
φ _ _ t0@TT{} t1@QT{} = φf t0 t1; φ _ _ t0@QT{} t1@TT{} = φf t0 t1
φ _ _ t0@QT{} t1@Σ{} = φf t0 t1; φ _ _ t0@Σ{} t1@QT{} = φf t0 t1
φ _ _ SV{} _ = ie; φ _ _ _ SV{} = ie

φs=sv φ;φsc=ctx'ize φs; φσ = uσ φsc

-- "pin"/intersect
ϙ :: Nt a -> Subst a -> T a -> T a -> UM a (T a, Subst a)
ϙ _ s t@(TV _ n0) (TV _ n1) | n0==n1 = pure (t,s)
ϙ _ s t@(Ρ _ ρ₀ σ₀) (Ρ _ ρ₁ σ₁) | ρ₀==ρ₁&&Nm.null σ₀&&Nm.null σ₁ = pure (t,s) -- TODO: not null probably ok?
ϙ _ s t0@(TV _ n) t1 = (t1,) <$> ci n t1 t0 s
ϙ _ s t0 t1@(TV _ n) = (t0,) <$> ci n t0 t1 s
ϙ c s t₀ t₁ | Just (th@(TC _ n₀), a₀) <- tun t₀, Just (TC _ n₁, a₁) <- tun t₁, n₀==n₁ = do
    (a,s') <- zS (ϙ c) s a₀ a₁
    pure (roll th a, s')
ϙ c s t0 t1 | Just{} <- tun t0 = do {t0' <- lΒ (tβ c) t0; ϙ c s t0' t1}
ϙ c s t0 t1 | Just{} <- tun t1 = do {t1' <- lΒ (tβ c) t1; ϙ c s t0 t1'}
ϙ _ s t0@(TT _ tt₀) t1@(TT _ tt₁) | tt₀==tt₁ = pure (t0,s)
                                  | otherwise = ϙf t0 t1
ϙ _ s t0@(TP _ p₀) t1@(TP _ p₁) | p₀==p₁ = pure (t0,s)
                                | otherwise = ϙf t0 t1
ϙ c s t0@(Σ l a0) t1@(Σ _ a1) | eqKeys a0 a1 = first (Σ l) <$> ϙσ c s l a0 a1
                              | otherwise = ϙf t0 t1
ϙ c s t0@(Σ _ as) t1@(Ρ l n σ) | n `occρ` as = throwError$O t0 t1
                               | σ ⊂ as = do {(σ',s') <- ϙσ c s l as σ; second ($s') <$> nρ n σ'}
                               | otherwise = ϙf t0 t1
ϙ c s t0@(Ρ l n σ) t1@(Σ _ as) | n `occρ` as = throwError$O t0 t1
                               | σ ⊂ as = do {(σ',s') <- ϙσ c s l as σ; second ($s') <$> nρ n σ'}
                               | otherwise = ϙf t0 t1
ϙ _ s te@(Ρ _ n σ) t = nv s n σ t (Ϙ te t) (O te t)
ϙ _ s t te@(Ρ _ n σ) = nv s n σ t (Ϙ t te) (O t te)
ϙ c s (QT x (TS l₀ r₀)) (QT _ (TS l₁ r₁)) = do {(l',s') <- ϙs c s l₀ l₁; (r',s'') <- ϙs c s' r₀ r₁; pure (QT x (l'--:r'), s'')}
ϙ c s (UU x ts) t1 = do {t0 <- uU (tβ c) x ts; ϙ c s t0 t1}
ϙ c s t0 (UU x ts) = do {t1 <- uU (tβ c) x ts; ϙ c s t0 t1}
ϙ _ _ t0@(TP{};QT{}) t1 = ϙf t0 t1
ϙ _ _ t0 t1@(TP{};QT{}) = ϙf t0 t1
ϙ _ _ SV{} _ = ie; ϙ _ _ _ SV{} = ie

ϙs=sv ϙ;ϙsc=ctx'ize ϙs; ϙσ = uσ ϙs

-- FIXME eat into stack var when present
rwAr :: Ar -> TSeq a -> UM a (TSeq a)
rwAr ar = under (fmap reverse . g . reverse)
    where g ((TT x n):ts) = do {k <- lT ar n; if length ts>=k then let (a,r)=splitAt k ts in (Σ x (Nm.singleton n (reverse a)):)<$>g r else ie}
          g (t:ts)        = (t:)<$>g ts
          g []            = pure []

          under f (t@SV{}:ts) = (t:)<$>f ts
          under f ts          = f ts

mc u c s = ms u c s `onM` (rwAr (ars c).peek s)

-- 'A ['A ρ₂ -- 'A] {`nil ⊕ ρ₁ ρ₂ `cons}
-- 'B ['B a -- 'B] List(a)
--
-- same length... then tying off 'A=ø is ???
ms :: (Nt a -> T a -> T a -> UM a (Subst a))
   -> Nt a -> Subst a
   -> TSeq a -- ^ inferred
   -> TSeq a -- ^ signature
   -> UM a (Subst a)
ms u c s t0e@(t0ϵ@(SV _ nm₀):t0) t1e@(t1ϵ@(SV _ nm₁):t1) =
    case n0?n1 of
        EQ -> mc u c (iSV nm₀ [t1ϵ]$iSV nm₁ [t0ϵ] s) t0 t1
        LT -> let (uws, res) = t1/|n0 in mc u c (iSV nm₀ []$iSV nm₁ uws s) t0 res
        GT -> throwError$LE t0e t1e
  where n0=length t0;n1=length t1
ms u c s t0e@(SV _ n:t0) t1
    | n0<=n1 = let (uws, res) = t1/|n0 in mc u c (iSV n uws s) t0 res
    | otherwise = throwError$LE t0e t1
  where n0=length t0;n1=length t1
ms u c s t0 t1e@(SV _ n:t1)
    | n0>=n1 = let (uws, res) = t0/|n1 in mc u c (iSV n uws s) res t1
    | otherwise = throwError$LE t1e t0
  where n0=length t0; n1=length t1
ms u c s (t0:t0s) (t1:t1s) = do {s' <- u c t0 t1; mc u c (s<>s') t0s t1s}
-- FIXME: check for clashes ^ e.g.
-- a b c
-- d e d
ms _ _ s [] [] = pure s
ms _ _ _ t0 [] = throwError$LE t0 []
ms _ _ _ [] t1 = throwError$LE t1 []

mσ u c σ0 σ1 =
    execStateT (traverse (uncurry g) (Nm.intersectionWith (,) σ0 σ1)) mempty
  where
    g t0 t1 = do {s <- get; s' <- lift (mc u c s t0 t1); put s'}

μn :: (Nt a -> T a -> T a -> UM a (Subst a))
   -> Nt a
   -> T a -- ^ inferred
   -> T a -- ^ sig
   -> UM a (Subst a)
μn μ c t0 t1@TV{} = μ c t0 t1
μn μ c t0@Σ{} t1@Σ{} = μ c t0 t1
μn μ c t0@Ρ{} t1@Σ{} = μ c t0 t1
μn _ _ t0@(Ρ _ n σ) t1 | Nm.null σ = c1 n t1 t0
-- TODO: this proceeds the same as [ref:expand] in expanding constants...
μn μ c t0 t1 | Just (TC _ n0, a0) <- tun t0, Just (TC _ n1, a1) <- tun t1, n0==n1 = ms (μn μ) c mempty a0 a1
μn μ c (TC _ n) t1 = do {t0 <- lC (tβ c) n; μn μ c t0 t1}
μn μ c t0 (TC _ n) = do {t1 <- lC (tβ c) n; μn μ c t0 t1}
μn μ c t0 t1 | Just{} <- tun t0 = do {t0' <- lΒ (tβ c) t0; μn μ c t0' t1}
μn μ c t0 t1 | Just{} <- tun t1 = do {t1' <- lΒ (tβ c) t1; μn μ c t0 t1'}
μn μ c (UU x ts) t1 = do {t0 <- uU (tβ c) x ts; μn μ c t0 t1}
μn μ c t0 (UU x ts) = do {t1 <- uU (tβ c) x ts; μn μ c t0 t1}
μn _ _ t0@(TP _ p₀) t1@(TP _ p₁) | p₀==p₁ = pure mempty | otherwise = mf t0 t1
μn _ _ (TT _ n0) (TT _ n1) | n0==n1 = pure mempty
μn _ _ (Σ l σ) (TT _ n) | [(n₀,[])] <- Nm.toList l σ, n==n₀ = pure mempty
μn _ _ t0 t1@(TP{};QT{};Σ{};TT{}) = mf t0 t1
μn _ _ SV{} _ = ie; μn _ _ _ SV{} = ie

μl :: Nt a
   -> T a -- ^ inferred
   -> T a -- ^ sig
   -> UM a (Subst a)
μl _ (TV _ n0) (TV _ n1) | n0==n1 = pure mempty
μl _ t0@(TV _ n) t1 = c1 n t1 t0
μl _ t0@(Ρ _ n σ) t1 | Nm.null σ = c1 n t1 t0
μl _ t0@(Ρ _ n σ) t1@(TT _ tt) | [(tt₀,[])] <- Nm.toList undefined σ, tt==tt₀ = pure$sTV n t1
                               | otherwise = mf t0 t1
μl _ t0 t1@TV{} = mf t0 t1
μl c (Σ _ σ0) (Σ _ σ1) = mσ (μn μl) c σ0 σ1
μl c (Ρ _ _ σ0) (Σ _ σ1) = mσ (μn μl) c σ0 σ1 -- find universality but do not substitute so we can check case coverage later TODO: substitute later for sake of clearer annotations
μl c (QT _ ts0) (QT _ ts1) = μq c mempty ts0 ts1
μl c t0 t1 = μn μl c t0 t1

μr :: Nt a -> T a -> T a -> UM a (Subst a)
μr _ (TV _ n₀) (TV _ n₁) | n₀==n₁ = pure mempty
μr _ t0@(Ρ _ n σ) t1 | Nm.null σ = c1 n t1 t0
μr c (Σ _ σ0) (Σ _ σ1) = mσ (μn μr) c σ0 σ1
μr c (Ρ _ _ σ0) (Σ _ σ1) = mσ (μn μr) c σ0 σ1 -- find universality but do not substitute so we can check case coverage later TODO: substitute later for sake of clearer annotations
μr _ t0 t1@TV{} = mf t0 t1
μr c t0 t1 = μn μr c t0 t1

μq c s (TS l0 r0) (TS l1 r1) = do {s' <- mc μl c s l0 l1; mc μl c s' r0 r1}

-- ≺
lt :: Nt a -> T a -> T a -> UM a (Subst a)
lt c t0@(Σ _ σ0) t1@(Σ _ σ1) | σ0 ⊂ σ1 = mσ lt c σ0 σ1
                             | otherwise = sf t0 t1
lt _ t0@(TT _ tt0) t1@(TT _ tt1) | tt0==tt1 = pure mempty
                                 | otherwise = sf t0 t1
lt _ (TV _ n0) (TV _ n1) | n0==n1 = pure mempty
lt _ t0@(TV _ n) t1 = c1 n t1 t0
lt _ t0@(Ρ _ n σ) t1 | Nm.null σ = c1 n t1 t0
lt _ t0 t1@TV{} = sf t0 t1
-- [tag:expand]
lt c t0 t1 | Just (TC _ n0, a0) <- tun t0, Just (TC _ n1, a1) <- tun t1, n0==n1 = ms lt c mempty a0 a1
lt c (TC _ n) t1 = do {t0 <- lC (tβ c) n; lt c t0 t1}
lt c t0 (TC _ n) = do {t1 <- lC (tβ c) n; lt c t0 t1}
lt c t0 t1 | Just{} <- tun t0 = do {t0' <- lΒ (tβ c) t0; lt c t0' t1}
lt c t0 t1 | Just{} <- tun t1 = do {t1' <- lΒ (tβ c) t1; lt c t0 t1'}
lt c (UU x ts) t1 = do {t0 <- uU (tβ c) x ts; lt c t0 t1}
lt c t0 (UU x ts) = do {t1 <- uU (tβ c) x ts; lt c t0 t1}
lt c (QT _ ts0) (QT _ ts1) = lts c mempty ts0 ts1
lt _ (TP _ l0) (TP _ l1) | l0==l1 = pure mempty
lt c t0@(Ρ _ n σ0) t1@(Σ _ σ1)
    | occρ n σ1 = throwError$O t0 t1
    -- [tag:right]
    | σ0 ⊂ σ1 = iTV n t1 <$> mσ lt c σ0 σ1
    | otherwise = sf t0 t1
lt _ t0@(TT _ n) t1@(Σ _ a) | Just [] <- a !? n = pure mempty | otherwise = sf t0 t1
lt _ t0@(Σ _ a) t1@(TT _ n) | Just [] <- a !? n = pure mempty | otherwise = sf t0 t1
lt c t0@(Σ _ σ0) t1@(Ρ _ n σ1) | occρ n σ0 = throwError$O t1 t0
                               -- [ref:right] at one point we didn't bind a variable here for some test
                               | σ0 ⊂ σ1 = iTV n t0 <$> mσ lt c σ0 σ1
                               | otherwise = sf t0 t1
lt c t0@(Ρ _ n0 σ0) t1@(Ρ _ n1 σ1) | occρ n0 σ1 = throwError$O t0 t1
                                   | occρ n1 σ0 = throwError$O t1 t0
                                   | σ0 ⊂ σ1 = mσ lt c σ0 σ1
                                   | otherwise = sf t0 t1
lt _ t0@(TP{};QT{}) t1 = sf t0 t1; lt _ t0 t1@(TP{};QT{}) = sf t0 t1
lt _ SV{} _ = ie; lt _ _ SV{} = ie

{-# SCC uU #-}
uU :: Cs a -> a -> [T a] -> UM a (T a)
uU c x ts = Σ x <$> foldMapM f ts where
    f (TT _ n)    = pure (Nm.singleton n [])
    f (Σ _ σ)     = pure σ
    f (TC _ n)    = f =<< lC c n
    f t           | Just{} <- tun t = f =<< lΒ c t
    f (UU _ ts_)  = foldMapM f ts_
    -- TODO would unions on variables be instantiated wrong?
    f (SV{};Ρ{})  = ie
    f (TP{};QT{}) = throwError$Bare (UU x ts)

μs, lts :: Nt a -> Subst a
        -> TS a -- ^ inferred
        -> TS a -- ^ signature
        -> UM a (Subst a)
μs c s (TS l0 r0) (TS l1 r1) = do {s' <- mc μl c s l0 l1; mc μr c s' r0 r1}
lts c s (TS l0 r0) (TS l1 r1) = do {s' <- mc lt c s r0 r1; mc (\cϵ t0 t1 -> lt cϵ t1 t0) c s' l0 l1} -- right first to "fill out" ρ

{-# SCC mtsc #-}
mtsc :: Nt a -> Subst a -> TS a -> TS a -> UM a (Subst a)
mtsc c s ts0 ts1 = do {s' <- μs c s ts0 ts1; lts c s' ts0 ts1}

tM :: Ext a -> M a a -> UM a (M a (TS a), Ext a)
tM b (M is ds) = first (M is) <$> tD b ds

tD :: Ext a -> [D a a] -> UM a ([D a (TS a)], Ext a)
tD b ds = do {(_,c) <- liftTM (traverse_ tD0 ds); (,c) <$> traverse (tD1 (c<>b)) ds}

rty :: Ext a -> a -> [A (TS a)] -> UM a [A (TS a)]
rty b x s = do
    (_,a,s0) <- tsb b mempty (SL x (map ($>x) (reverse s)))
    pure (map ((s0@*)<$>) a)

tAS :: Ext a -> [A (TS a)] -> ASeq a -> UM a (TS a, ASeq (TS a))
tAS b s a = do
    (t0,s0) <- sseq n (aLs a) mempty (reverse s)
    (t1,s1) <- tseq b s0 a
    (t2,s2) <- cat n s1 t0 (aLs t1)
    pure (s2@*t2, faseq (s2@*) t1)
  where n=π b

tD0 :: D a a -> TM a ()
tD0 (F _ n ts _)  = iFn n ts
tD0 (TD _ n vs t) = iTD n vs t *> cA t

tD1 :: Ext a -> D a a -> UM a (D a (TS a))
tD1 _ (TD x n vs t) = pure (TD x n vs t)
tD1 c (F _ n ts as) = do
    (as', s) <- tseq c mempty as
    s' <- mtsc (π c) s (aLs as') ts
    pure (F ts (n$>ts) ts (faseq (s'@*) as'))

data MT a = MT !(Nm a) (TSeq a) [TN (AP a)] -- !(Maybe (TE a))

iD :: Ext a -> M a a -> UM a [MT a]
iD b (M _ ds) = do (_,c) <- liftTM (traverse_ tD0 ds); e (catMaybes<$>traverse (i (c<>b)) ds) where
  i _ TD{}                = pure Nothing
  i c (F _ n (TS l _) as) = Just.(MT n l) <$> tlc c l as

  e :: State Int x -> UM a x
  e x = StateT (Right . runState x)

-- TODO check that user-supplied signatures have at most one stack variable, and that it occurs at the leftmost
iFn (Nm _ (U i) _) ts = modify (\(TSt m (Ext f c a)) -> TSt m (Ext (IM.insert i ts f) c a))
iTD (Nm _ (U i) _) vs t = modify (\(TSt m (Ext f c a)) -> TSt m (Ext f (IM.insert i (vs,t) c) a))

cA :: T a -> TM a ()
cA (UU _ ts) = traverse_ cA ts
cA te@(Σ _ t) = modifyM (\(TSt m (Ext f c a)) -> TSt m.Ext f c <$> (fmap length (Nm.xx t)</>a))
    where (</>) x y | rs <- IM.intersectionWith (,) x y, all (uncurry (==)) rs = pure (x<>y)
                    | otherwise = Left (CA te)
cA _=pure ()

sseq :: Nt a -> a -> Subst a -> [A (TS a)] -> UM a (TS a, Subst a)
sseq b l s as = do {ᴀ <- fsv l "A"; γ s ([ᴀ] --: [ᴀ]) as}
  where
    γ sϵ tl []     = pure (tl, sϵ)
    γ sϵ tl (a:aa) = do {(t',s') <- cat b sϵ tl (aL a); γ s' t' aa}

data TN a = TN { can :: a } | TArm { can :: a, ρs :: [[TN a]] }
          | TQ { can :: a, qs :: [TN a] } deriving Functor

type AP a = (A a, Either (TE a) (TS a))

tdbg :: Ext a -> ASeq a -> State Int [TN (AP a)]
tdbg b = tlc b []

{-# SCC pickL #-}
pickL :: Nt a -> TS a -> [ASeq a] -> UM a [(A a, TS a, [A a])]
pickL c (TS l r) as = do
    ctx <- fmap (TS l.reverse) <$> simp vr
    -- FIXME or-patterns...
    pure (map (`aCtx` ctx) as)
  where vr = reverse r
        simp (t:ts) | Just{} <- tun t = do t' <- lΒ (tβ c) t; simp (t':ts)
        simp (UU x t:ts) = do t' <- uU (tβ c) x t; simp (t':ts)
        simp (TT _ tt:ts) = pure (Nm.singleton tt ts)
        simp (Σ _ σ:ts) = pure (fmap ((++ts).reverse) σ)
        simp ts@((TV{};QT{};TP{}):_) = throwError (PM ts)
        simp (SV{}:_) = ie

        aCtx (SL _ (a@(Inv _ (C x tt)):as)) ctx | Just (TS lϵ rϵ) <- Nm.lookup tt ctx = (a, TS (rϵ++[TT x tt]) rϵ, as)

{-# SCC tlc #-}
tlc :: Ext a -> [T a] -> ASeq a -> State Int [TN (AP a)]
tlc b tl = fmap fst.d tl mempty
  where
    d t s (SL l as) = do ᴀ <- fsv l "A"; iγ s ([ᴀ] --: (ᴀ:t)) [] as
    dr s a t = iγ s t [TN (a,Right t)]

    iγ sϵ _ τ [] = pure (τ,sϵ)
    iγ sϵ t τ (a@(Q l (SL _ aq)):aa) = do
        ᴀ <- fsv l "A"
        (v₀,s₀) <- iγ sϵ ([ᴀ] --: [ᴀ]) [] aq
        case snd (can (last v₀)) of
            Left e   -> pure (τ++[TQ (a, Left e) v₀], s₀)
            Right t₀ -> do
                ᴄ <- fsv l "C"
                v₁ <- eu$cat (π b) s₀ t ([ᴄ] --: [ᴄ, QT l t₀]) -- q
                case v₁ of
                    Left e        -> pure (τ++v₀++[TN (a, Left e)], s₀)
                    Right (t₁,s₁) -> iγ s₁ t₁ (τ++[TQ (a, Right (s₁@*t₁)) v₀]) aa
    iγ sϵ t τ (a@(Pat l (SL _ pa)):aa) = do
        tp <- eu (pickL (π b) t pa)
        (p, s₀) <- case tp of
            Right c -> mS (uncurry3.dr) sϵ c
            -- Left{} -> mS (d []) sϵ pa
        case partitionEithers (map (snd.can.last) p) of
            ([], sigs) -> do
                v <- eu$ψ (π b) s₀ l sigs
                case v of
                    Left e        -> pure (τ++[TArm (a, Left e) p], s₀)
                    Right (t₁,s₁) -> do
                        v₁ <- eu$cat (π b) s₁ t t₁
                        case v₁ of
                            Left e        -> pure (τ++[TArm (a, Right (s₁@*t₁)) p, TN (a, Left e)], s₁)
                            Right (t₂,s₂) -> iγ s₂ t₂ (τ++[TArm (a, Right (s₁@*t₁)) p, TN (a, Right (s₂@*t₂))]) aa
            (e:_, _) -> pure (τ++[TArm (a, Left e) p], s₀)
    iγ sϵ t τ (a:aa) = do
        v <- eu$tae b sϵ a
        case v of
            Left e -> pure ([TN (a, Left e)], sϵ)
            Right (t₀,s₀) -> do
                v₁ <- eu$cat (π b) s₀ t (aL t₀)
                case v₁ of
                    Left e        -> pure (τ++[TN (a, Right (s₀@*aL t₀)), TN (a, Left e)], s₀)
                    Right (t₁,s₁) -> iγ s₁ t₁ (τ++[TN (a, Right (s₁@*t₁))]) aa

    eu :: UM a x -> State Int (Either (TE a) x)
    eu x = state (\i -> let v = runStateT x i in case v of Right (y,j) -> (Right y,j); Left e -> (Left e,i))

    uncurry3 f ~(x,y,z) = f x y z

tsb :: Ext a -> Subst a -> ASeq a -> UM a (TS a, [A (TS a)], Subst a)
tsb b s (SL l as) = do {ᴀ <- fsv l "A"; (SL t x, s') <- tγ s (SL ([ᴀ] --: [ᴀ]) []) as; pure (t,x,s')}
  where
    tγ sϵ c []              = pure (c, sϵ)
    tγ sϵ (SL t al) (a:aa) = do
        (a',s0) <- tae b sϵ a
        (t',s1) <- cat (π b) s0 t (aL a')
        tγ s1 (SL t' (a':al)) aa

tseq :: Ext a -> Subst a -> ASeq a -> UM a (ASeq (TS a), Subst a)
tseq b s ts = do (t,x,s') <- tsb b s ts; pure (SL t (reverse x), s')

(/|) :: [a] -> Int -> ([a], [a])
xs /| n | nl <- length xs = splitAt (nl-n) xs

{-# SCC cat #-}
cat :: Nt a -> Subst a -> TS a -> TS a -> UM a (TS a, Subst a)
cat c s (TS l0 r0) (TS l1 r1) = do
    (_, s') <- susc c s r0 l1
    pure (l0 --: r1, s')

fr :: Monad m => a -> T.Text -> StateT Int m (Nm a)
fr l t = state (\m -> let n=m+1 in (Nm t (U n) l, n))

ftv, fsv, erv :: Monad m => a -> T.Text -> StateT Int m (T a)
ftv l n = TV l <$> fr l n; fsv l n = SV l <$> fr l ("'" <> n)
erv l n = Ρ l <$> fr l n <*> pure Nm.empty

exps :: a -> TS a -> UM a (TS a)
exps _ t@(TS (SV{}:_) _) = pure t; exps _ t@(TS _ (SV{}:_)) = pure t
exps x (TS l r) = do {ᴀ <- fsv x "A"; pure (ᴀ:l --: ᴀ:r)}

tae :: Ext a -> Subst a -> A a -> UM a (A (TS a), Subst a)
tae _ s (B l Dip)  = do {a <- fsv l "A"; b <- ftv l "b"; c <- fsv l "C"; pure (B ([a, b, QT l ([a] --: [c])] --: [c,b]) Dip, s)}
tae _ s (B l Ap) = do {a <- fsv l "A"; b <- fsv l "B"; pure (B ([a, QT l ([a] --: [b])] --: [b]) Ap, s)}
tae b s a = do
    (a',s') <- ta b s a
    let t=aL a'
    t' <- exps (aL a) t
    pure (a' {aL = t'}, s')

ib l = B ([TP l Int, TP l Int] --: [TP l Int])
rel l = B ([TP l Int, TP l Int] --: [ʙ l])

-- should I make < (gt, etc.) leave its arguments on the stack? (then losing information is only result of explicit drop... hm)

ta :: Ext a -> Subst a -> A a -> UM a (A (TS a), Subst a)
ta b s (Ca x as) = (\(t,a,sϵ) -> (Ca t a,sϵ))<$>tsb b s (SL x (reverse as))
ta _ s (L l lit@I{})   = pure (L ([] --: [TP l Int]) lit, s)
ta _ s (L l lit@Str{}) = pure (L ([] --: [TP l StrT]) lit, s)
ta _ s (L l (S p)) = do
    ns <- traverse (\_ -> ftv l "a") [1..gn p]
    pure (L (ns --: gr p ns) (S p), s)
ta b s (V _ n)         = do {ts <- lA (fns b) n; pure (V ts (n$>ts), s)}
ta _ s (B l Un)        = do {n <- erv l "ρ"; pure (B ([n] --: []) Un, s)}
ta _ s (B l Dup)       = do {n <- ftv l "a"; pure (B ([n] --: [n,n]) Dup, s)}
ta _ s (B l op@(Plus{};Minus{};Mul{};Div{};Rem{})) = pure (ib l op, s)
ta _ s (B l r@(Eq{};Gt{};Lt{})) = pure (rel l r, s)
ta _ s (B l Cat)       = pure (B ([TP l StrT, TP l StrT] --: [TP l StrT]) Cat, s)
ta b s (Q l as)        = do {(as', s') <- tseq b s as; pure (Q ([] --: [QT l (aLs as')]) as', s')}
ta b s (Inv _ a)       = do {(a', s') <- ta b s a; let TS l r = aL a' in pure (Inv (r--:l) a', s')}
ta b s (C l tt)        = do
    p <- lT (arit b) tt
    ρ <- pad l p
    let ts=TS ρ (ρ++[TT l tt]) in pure (C ts (tt$>ts), s)
ta b s (Pat l as)      = do
    (as', s0) <- mS (tseq b) s (aas as)
    let sigs = map (peekS s0.aLs) as'
    (t, s1) <- ψ (π b) s0 l sigs
    pure (Pat t (SL t as'), s1)

newtype TR a = TR [T a]
data Ψ f a = Ψ (NmMap (TSeq a, Ψ f a)) | Lb (f a)

instance PT (f a) => PT (Ψ f a) where
    pp (Lb ts) = Lb <$> pp ts
    pp (Ψ as)  = Ψ <$> traverse (\(a,t) -> (,) <$> traverse pp a <*> pp t) as

instance (PT (f a), P0 (f a)) => Pretty (Ψ f a) where
    pretty=p.ppt where
      p (Lb ts) = p0 ts
      p (Ψ as)  = vsep (map (\(nm, (tl, tr)) -> hsep (pretty nm : map p0 tl) <+> "--" <#> i4 (p tr)) (Nm.nmlist as))

ψ :: Nt a -> Subst a -> a -> [TS a] -> UM a (TS a, Subst a)
ψ c s l sigs = do q <- tab c sigs; tψ c s l q

tab :: Nt a -> [TS a] -> UM a (Ψ TS a)
tab c = (Ψ<$>) . graft <=< traverse tst
  where
    viewL (TT _ tt:ts) = do
        n <- lψ tt
        when (length ts<n) $ throwError (error"nyi")
        let (a,r) = splitAt n ts
        l <- viewL r
        pure (Ψ (Nm.singleton tt (reverse a, l)))
    viewL (Σ _ σ:ts)   = do
        l <- viewL ts
        pure (Ψ ((,l) <$> σ))
    viewL (UU x ts0:ts1)= do {ts0' <- uU (tβ c) x ts0; viewL (ts0':ts1)}
    viewL (t:ts) | Just{} <- tun t = do {t' <- lΒ (tβ c) t; viewL (t':ts)}
    viewL ts = pure (Lb (TR ts))

    tst (TS l r) = (,r) <$> viewL (reverse l)

    alt :: NmMap (TSeq a, Ψ TS a) -> NmMap (TSeq a, Ψ TS a) -> NmMap (TSeq a, Ψ TS a)
    alt = Nm.unionWith f where f (l0, Ψ q0) (_, Ψ q1) = (l0, Ψ$alt q0 q1)

    graft :: [(Ψ TR a, TSeq a)] -> UM a (NmMap (TSeq a, Ψ TS a))
    graft ((Ψ a, r):ts)      = (fmap (pushdown r) a `alt`) <$> graft ts
    graft ((Lb (TR t), _):_) = throwError (PM t)
    graft []                 = pure Nm.empty

    pushdown :: TSeq a -> (TSeq a, Ψ TR a) -> (TSeq a, Ψ TS a)
    pushdown r (ts, Lb (TR l)) = (ts, Lb (TS (reverse l) r))
    pushdown r (ts, Ψ as)      = (ts, Ψ (fmap (pushdown r) as))

    lψ = lT (ars c)

pad :: a -> Int -> UM a (TSeq a)
pad l n = traverse (\i -> erv l ("ρ"<>pᵤ i)) [1..n]

tψ :: Nt a -> Subst a -> a -> Ψ TS a -> UM a (TS a, Subst a)
tψ _ s _ (Lb (TS l r)) = pure (TS l r, s)
tψ c s x (Ψ q)         = do
      (ts',s0) <- mm (\sϵ (_,(_,ts)) -> tψ c sϵ x ts) s q
      let (ls,rs) = unzip$map (tlefts &&& trights) ts'
      (l',s1) <- ll s0 ls; (r',s2) <- rr s1 rs;
      pure (TS (l'++[lσ]) r', s2)
  where
    lσ=Σ x (fmap fst q)

    rr sϵ [t]    = pure (t, sϵ)
    rr sϵ (t:ts) = do {(tr,s0) <- rr sϵ ts; φsc c s0 tr t}

    ll sϵ [t]    = pure (t, sϵ)
    ll sϵ (t:ts) = do {(tr,s0) <- ll sϵ ts; ϙsc c s0 tr t}

    mm f sϵ = mS f sϵ . Nm.toList x

mS :: Monad m => (Subst a -> b -> m (c, Subst a)) -> Subst a -> [b] -> m ([c], Subst a)
mS _ s []     = pure ([], s)
mS f s (a:as) = do {(a',s') <- f s a; first (a':)<$>mS f s' as}

zS op s (t0:t0s) (t1:t1s) = do {(t',s') <- op s t0 t1; first (t':) <$> zS op s' t0s t1s}
zS _ s [] []              = pure ([], s)

eqKeys :: NmMap a -> NmMap b -> Bool
eqKeys (NmMap x0 _) (NmMap x1 _) = IM.keys x0==IM.keys x1

onM :: Monad m => (b -> b -> m c) -> (a -> m b) -> a -> a -> m c
onM g f x y = do {x' <- f x; y' <- f y; g x' y'}

foldMapM f = foldM (\x y -> (x `mappend`) <$> f y) mempty

ie=error"internal error."

(?) = compare
