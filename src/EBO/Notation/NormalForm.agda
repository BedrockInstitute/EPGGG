{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Coefficient sets G_u, hereditary normality and the countable fragment.
--
-- The normal form and fundamental sequence proofs follow the organisation of
-- Googology/Notation/ExBuchholz in https://github.com/koteitan/googology-lean (commit 6da2de5, MIT),
-- rewritten in Agda for the definitions of this library.
module EBO.Notation.NormalForm where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_; _++_; replicate)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; s≤s)
open import Data.Nat.Properties using (≤-trans; m≤m+n; m≤n+m; +-suc; n≤1+n)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

open import EBO.Notation.Terms
open import EBO.Notation.Order public

data InG  (u : T) : T → T → Set
data InGP (u : T) : T → PT → Set

data InG u where
  gp  : ∀ {z x xs} → InGP u z x → InG u z (x ∷ xs)
  gtl : ∀ {z x xs} → InG u z xs → InG u z (x ∷ xs)

data InGP u where
  gh : ∀ {w c}   → u ≤ᵀ w → InGP u c (ψ w c)
  gw : ∀ {w c z} → u ≤ᵀ w → InG u z w → InGP u z (ψ w c)
  gc : ∀ {w c z} → u ≤ᵀ w → InG u z c → InGP u z (ψ w c)

GB : T → T → T → Set
GB u t Z = ∀ {z} → InG u z t → z <ᵀ Z

GB[] : ∀ {u Z} → GB u [] Z
GB[] ()

G-mono  : ∀ {u u′ z t} → u ≤ᵀ u′ → InG u′ z t → InG u z t
GP-mono : ∀ {u u′ z x} → u ≤ᵀ u′ → InGP u′ z x → InGP u z x
G-mono l (gp p)  = gp (GP-mono l p)
G-mono l (gtl p) = gtl (G-mono l p)
GP-mono l (gh m)   = gh (≤-trans′ l m)
GP-mono l (gw m p) = gw (≤-trans′ l m) (G-mono l p)
GP-mono l (gc m p) = gc (≤-trans′ l m) (G-mono l p)

G-++ˡ : ∀ {u z} p q → InG u z p → InG u z (p ++ q)
G-++ˡ (x ∷ p) q (gp h)  = gp h
G-++ˡ (x ∷ p) q (gtl h) = gtl (G-++ˡ p q h)

G-sucT : ∀ {u z} ν → InG u z ν → InG u z (sucT ν)
G-sucT ν h = G-++ˡ ν (𝟏 ∷ []) h

G-rep : ∀ {u z x} n → InG u z (replicate n x) → InG u z (x ∷ [])
G-rep (suc n) (gp h)  = gp h
G-rep (suc n) (gtl h) = G-rep n h

HdLe : PT → T → Set
HdLe x []      = ⊤
HdLe x (y ∷ _) = y ≤ᴾ x

data NF  : T → Set
data NFP : PT → Set

data NF where
  n[] : NF []
  n∷  : ∀ {x xs} → NFP x → HdLe x xs → NF xs → NF (x ∷ xs)

data NFP where
  nψ : ∀ {u a} → NF u → NF a → GB u a a → NFP (ψ u a)

nf-hd : ∀ {x xs} → NF (x ∷ xs) → NFP x
nf-hd (n∷ p _ _) = p

nf-tl : ∀ {x xs} → NF (x ∷ xs) → NF xs
nf-tl (n∷ _ _ n) = n

nf-le : ∀ {x xs} → NF (x ∷ xs) → HdLe x xs
nf-le (n∷ _ h _) = h

nfp-u : ∀ {u a} → NFP (ψ u a) → NF u
nfp-u (nψ n _ _) = n

nfp-a : ∀ {u a} → NFP (ψ u a) → NF a
nfp-a (nψ _ n _) = n

nfp-g : ∀ {u a} → NFP (ψ u a) → GB u a a
nfp-g (nψ _ _ g) = g

nf-ψ : ∀ {u a} → NF u → NF a → GB u a a → NF (ψ u a ∷ [])
nf-ψ nu na g = n∷ (nψ nu na g) tt n[]

nf-Ω : ∀ {u} → NF u → NF (ψ u [] ∷ [])
nf-Ω nu = nf-ψ nu n[] GB[]

tail< : ∀ x t → HdLe x t → NF t → t <ᵀ (x ∷ t)
tail< x [] _ _ = []<
tail< x (y ∷ ys) (inj₁ p) _ = hd< p
tail< x (y ∷ ys) (inj₂ refl) n = tl< (tail< y ys (nf-le n) (nf-tl n))

hd-lt : ∀ {x t y} → HdLe x t → y <ᵀ t → HdLe x y
hd-lt {y = []} _ _ = tt
hd-lt {t = z ∷ zs} {y = y′ ∷ ys} h (hd< p) = ≤ᴾ-trans (inj₁ p) h
hd-lt {t = z ∷ zs} {y = y′ ∷ ys} h (tl< p) = h

noG∷ : ∀ {u w a xs z} → NF (ψ w a ∷ xs) → w <ᵀ u → InG u z (ψ w a ∷ xs) → ⊥
noG∷ _ p (gp (gh l))   = ≤¬> l p
noG∷ _ p (gp (gw l _)) = ≤¬> l p
noG∷ _ p (gp (gc l _)) = ≤¬> l p
noG∷ {xs = ψ w′ a′ ∷ xs′} n p (gtl h) = noG∷ (nf-tl n) (≤-< (sub≤ (nf-le n)) p) h

noG-le : ∀ {u X z} → NF X → X ≤ᵀ u → InG u z X → ⊥
noG-le {X = ψ w a ∷ xs} n l h = noG∷ n (<-≤ (idx< w a xs) l) h

noG-Ω : ∀ {u Y z} → NF Y → Y <ᵀ (ψ u [] ∷ []) → InG u z Y → ⊥
noG-Ω {Y = ψ w a ∷ xs} n (hd< (lv< p)) h = noG∷ n p h
noG-Ω {Y = ψ w a ∷ xs} n (hd< (ar< ())) h
noG-Ω {Y = ψ w a ∷ xs} n (tl< ()) h

hd-pred : ∀ {x} y ys → HdLe x (y ∷ ys) → HdLe x (pred (y ∷ ys))
hd-pred y (z ∷ zs) h = h
hd-pred 𝟏 [] h = tt
hd-pred (ψ [] (c ∷ cs)) [] h = h
hd-pred (ψ (w ∷ ws) a) [] h = h

nf-pred : ∀ {t} → NF t → NF (pred t)
nf-pred n[] = n[]
nf-pred (n∷ {xs = y ∷ ys} p h n) = n∷ p (hd-pred y ys h) (nf-pred n)
nf-pred (n∷ {x = 𝟏} {xs = []} p h n) = n[]
nf-pred (n∷ {x = ψ [] (c ∷ cs)} {xs = []} p h n) = n∷ p h n
nf-pred (n∷ {x = ψ (w ∷ ws) a} {xs = []} p h n) = n∷ p h n

nf-rep : ∀ {x} → NFP x → ∀ n → NF (replicate n x)
nf-rep p zero = n[]
nf-rep p (suc zero) = n∷ p tt n[]
nf-rep p (suc (suc n)) = n∷ p (inj₂ refl) (nf-rep p (suc n))

size  : T → ℕ
sizeP : PT → ℕ
size [] = 0
size (x ∷ xs) = sizeP x + size xs
sizeP (ψ u a) = suc (size u + size a)

size-sucT : ∀ ν → size (sucT ν) ≡ suc (size ν)
size-sucT [] = refl
size-sucT (x ∷ xs) = trans (cong (sizeP x +_) (size-sucT xs)) (+-suc (sizeP x) (size xs))

G-size  : ∀ {u z t} → InG u z t → size z < size t
GP-size : ∀ {u z x} → InGP u z x → size z < sizeP x
G-size {t = x ∷ xs} (gp p)  = ≤-trans (GP-size p) (m≤m+n (sizeP x) (size xs))
G-size {t = x ∷ xs} (gtl p) = ≤-trans (G-size p) (m≤n+m (size xs) (sizeP x))
GP-size {x = ψ w c} (gh l)   = s≤s (m≤n+m (size c) (size w))
GP-size {x = ψ w c} (gw l p) = ≤-trans (G-size p) (≤-trans (n≤1+n (size w)) (s≤s (m≤m+n (size w) (size c))))
GP-size {x = ψ w c} (gc l p) = ≤-trans (G-size p) (≤-trans (n≤1+n (size c)) (s≤s (m≤n+m (size c) (size w))))

data Ctbl : T → Set where
  c[] : Ctbl []
  c∷  : ∀ {a xs} → Ctbl xs → Ctbl (ψ [] a ∷ xs)

Ctbl-pred : ∀ {u} → Ctbl u → Ctbl (pred u)
Ctbl-pred c[] = c[]
Ctbl-pred (c∷ {a = []} c[]) = c[]
Ctbl-pred (c∷ {a = y ∷ ys} c[]) = c∷ c[]
Ctbl-pred (c∷ (c∷ c)) = c∷ (Ctbl-pred (c∷ c))

nf-suc : ∀ {t} → NF t → NF (sucT t)
nf-suc n[] = nf-Ω n[]
nf-suc (n∷ {x} {xs = []} p _ _)     = n∷ p (one≤ᴾ x) (nf-Ω n[])
nf-suc (n∷ {xs = _ ∷ _} p h n) = n∷ p h (nf-suc n)

nf-h : ∀ {x xs} → NF (x ∷ xs) → NF (x ∷ [])
nf-h n = n∷ (nf-hd n) tt n[]

h<s : ∀ {x y ys} → (x ∷ []) <ᵀ (x ∷ y ∷ ys)
h<s = tl< []<

t<s : ∀ {x y ys} → NF (x ∷ y ∷ ys) → (y ∷ ys) <ᵀ (x ∷ y ∷ ys)
t<s {x} {y} {ys} n = tail< x (y ∷ ys) (nf-le n) (nf-tl n)

G-trans : ∀ {w ζ d t} → InG w ζ d → InG w d t → InG w ζ t
G-trans i (gp (gh h))   = gp (gc h i)
G-trans i (gp (gw h j)) = gp (gw h (G-trans i j))
G-trans i (gp (gc h j)) = gp (gc h (G-trans i j))
G-trans i (gtl j)       = gtl (G-trans i j)

G-NF : ∀ {u z t} → NF t → InG u z t → NF z
G-NF n (gp (gh _))   = nfp-a (nf-hd n)
G-NF n (gp (gw _ i)) = G-NF (nfp-u (nf-hd n)) i
G-NF n (gp (gc _ i)) = G-NF (nfp-a (nf-hd n)) i
G-NF n (gtl i)       = G-NF (nf-tl n) i

into-head : ∀ {j v a xs p} → NF (ψ v a ∷ xs) → InG j p v → InG j p (ψ v a ∷ xs)
into-head {j} {v} n h with dec≤ j v
... | inj₁ l = gp (gw l h)
... | inj₂ l = ⊥-elim (noG-le (nfp-u (nf-hd n)) (inj₁ l) h)

lt⇒GB : ∀ {w c y} → NF y → y <ᵀ (ψ w c ∷ []) → GB w y c
lt⇒GB n[] _ ()
lt⇒GB {w} {c} (n∷ {x = ψ v e} {xs = ys} pv h nys) q (gp i) = head q i
  where
    head : ∀ {z} → (ψ v e ∷ ys) <ᵀ (ψ w c ∷ []) → InGP w z (ψ v e) → z <ᵀ c
    head (hd< (lv< v<w)) (gh l)   = ⊥-elim (≤¬> l v<w)
    head (hd< (lv< v<w)) (gw l _) = ⊥-elim (≤¬> l v<w)
    head (hd< (lv< v<w)) (gc l _) = ⊥-elim (≤¬> l v<w)
    head (hd< (ar< e<c)) (gh l)   = e<c
    head (hd< (ar< e<c)) (gw l j) = ⊥-elim (noG-le (nfp-u pv) (inj₂ refl) j)
    head (hd< (ar< e<c)) (gc l j) = <ᵀ-trans (nfp-g pv j) e<c
lt⇒GB (n∷ {x = x} {xs = ys} pv h nys) q (gtl i) = lt⇒GB nys (<ᵀ-trans (tail< x ys h nys) q) i

GB⇒lt : ∀ {w c y} → y <ᵀ Ωs w → GB w y c → y <ᵀ (ψ w c ∷ [])
GB⇒lt {y = []} _ _ = []<
GB⇒lt {w} {y = ψ v e ∷ ys} (hd< (lv< p)) g with <sucT w p
... | inj₁ v<w  = hd< (lv< v<w)
... | inj₂ refl = hd< (ar< (g (gp (gh (inj₂ refl)))))
GB⇒lt {y = ψ v e ∷ ys} (hd< (ar< ())) g
GB⇒lt {y = ψ v e ∷ ys} (tl< ()) g

G-++ʳ : ∀ {d z x} p → InG d z x → InG d z (p ++ x)
G-++ʳ [] i = i
G-++ʳ (y ∷ p) i = gtl (G-++ʳ p i)

posG : ∀ {u x b} → InG u x b → [] <ᵀ b
posG {b = _ ∷ _} _ = []<
