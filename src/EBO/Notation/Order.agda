{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Lexicographic order, successors and bounds read from the leading subscript.
module EBO.Notation.Order where

open import EBO.Notation.Terms
open import Data.Empty using (⊥)
open import Data.List.Base using ([]; _∷_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

cmpᵀ-refl : ∀ a → cmpᵀ a a ≡ eq
cmpᴾ-refl : ∀ x → cmpᴾ x x ≡ eq
cmpᵀ-refl []       = refl
cmpᵀ-refl (x ∷ xs) rewrite cmpᴾ-refl x = cmpᵀ-refl xs
cmpᴾ-refl (ψ u a) rewrite cmpᵀ-refl u = cmpᵀ-refl a

<→lt  : ∀ {a b} → a <ᵀ b → cmpᵀ a b ≡ lt
<ᴾ→lt : ∀ {x y} → x <ᴾ y → cmpᴾ x y ≡ lt
<→lt []< = refl
<→lt (hd< p) rewrite <ᴾ→lt p = refl
<→lt (tl< {x = x} p) rewrite cmpᴾ-refl x = <→lt p
<ᴾ→lt (lv< p) rewrite <→lt p = refl
<ᴾ→lt (ar< {u = u} p) rewrite cmpᵀ-refl u = <→lt p

lt→<  : ∀ a b → cmpᵀ a b ≡ lt → a <ᵀ b
lt→<ᴾ : ∀ x y → cmpᴾ x y ≡ lt → x <ᴾ y
eq→≡  : ∀ a b → cmpᵀ a b ≡ eq → a ≡ b
eq→≡ᴾ : ∀ x y → cmpᴾ x y ≡ eq → x ≡ y
lt→< [] [] ()
lt→< [] (y ∷ ys) e = []<
lt→< (x ∷ xs) [] ()
lt→< (x ∷ xs) (y ∷ ys) e with cmpᴾ x y in ex
... | lt = hd< (lt→<ᴾ x y ex)
... | eq rewrite eq→≡ᴾ x y ex = tl< (lt→< xs ys e)
lt→<ᴾ (ψ u a) (ψ v b) e with cmpᵀ u v in eu
... | lt = lv< (lt→< u v eu)
... | eq rewrite eq→≡ u v eu = ar< (lt→< a b e)
eq→≡ [] [] e = refl
eq→≡ [] (y ∷ ys) ()
eq→≡ (x ∷ xs) [] ()
eq→≡ (x ∷ xs) (y ∷ ys) e with cmpᴾ x y in ex
... | eq rewrite eq→≡ᴾ x y ex | eq→≡ xs ys e = refl
eq→≡ᴾ (ψ u a) (ψ v b) e with cmpᵀ u v in eu
... | eq rewrite eq→≡ u v eu | eq→≡ a b e = refl

gt→<  : ∀ a b → cmpᵀ a b ≡ gt → b <ᵀ a
gt→<ᴾ : ∀ x y → cmpᴾ x y ≡ gt → y <ᴾ x
gt→< [] [] ()
gt→< [] (y ∷ ys) ()
gt→< (x ∷ xs) [] e = []<
gt→< (x ∷ xs) (y ∷ ys) e with cmpᴾ x y in ex
... | gt = hd< (gt→<ᴾ x y ex)
... | eq rewrite eq→≡ᴾ x y ex = tl< (gt→< xs ys e)
gt→<ᴾ (ψ u a) (ψ v b) e with cmpᵀ u v in eu
... | gt = lv< (gt→< u v eu)
... | eq rewrite eq→≡ u v eu = ar< (gt→< a b e)

<ᵀ-trans : ∀ {a b c} → a <ᵀ b → b <ᵀ c → a <ᵀ c
<ᴾ-trans : ∀ {x y z} → x <ᴾ y → y <ᴾ z → x <ᴾ z
<ᵀ-trans []< (hd< q) = []<
<ᵀ-trans []< (tl< q) = []<
<ᵀ-trans (hd< p) (hd< q) = hd< (<ᴾ-trans p q)
<ᵀ-trans (hd< p) (tl< q) = hd< p
<ᵀ-trans (tl< p) (hd< q) = hd< q
<ᵀ-trans (tl< p) (tl< q) = tl< (<ᵀ-trans p q)
<ᴾ-trans (lv< p) (lv< q) = lv< (<ᵀ-trans p q)
<ᴾ-trans (lv< p) (ar< q) = lv< p
<ᴾ-trans (ar< p) (lv< q) = lv< q
<ᴾ-trans (ar< p) (ar< q) = ar< (<ᵀ-trans p q)

<ᵀ-irrefl : ∀ {a} → a <ᵀ a → ⊥
<ᵀ-irrefl {a} p with trans (sym (<→lt p)) (cmpᵀ-refl a)
... | ()

<ᵀ-asym : ∀ {a b} → a <ᵀ b → b <ᵀ a → ⊥
<ᵀ-asym p q = <ᵀ-irrefl (<ᵀ-trans p q)

Pen : Cmp → Set
Pen m = (m ≡ lt) ⊎ (m ≡ eq)

<sucT : ∀ {a} ν → a <ᵀ sucT ν → (a <ᵀ ν) ⊎ (a ≡ ν)
<sucT [] []< = inj₂ refl
<sucT [] (hd< (lv< ()))
<sucT [] (hd< (ar< ()))
<sucT [] (tl< ())
<sucT (y ∷ ys) []< = inj₁ []<
<sucT (y ∷ ys) (hd< p) = inj₁ (hd< p)
<sucT (y ∷ ys) (tl< p) with <sucT ys p
... | inj₁ q = inj₁ (tl< q)
... | inj₂ refl = inj₂ refl

gt→≤ : ∀ ν w → cmpᵀ (sucT ν) w ≡ gt → (w <ᵀ ν) ⊎ (w ≡ ν)
gt→≤ ν w e = <sucT ν (gt→< (sucT ν) w e)

infix 4 _≤ᵀ_ _≤ᴾ_

_≤ᵀ_ : T → T → Set
a ≤ᵀ b = (a <ᵀ b) ⊎ (a ≡ b)

_≤ᴾ_ : PT → PT → Set
x ≤ᴾ y = (x <ᴾ y) ⊎ (x ≡ y)

≤-trans′ : ∀ {a b c} → a ≤ᵀ b → b ≤ᵀ c → a ≤ᵀ c
≤-trans′ (inj₁ p) (inj₁ q)    = inj₁ (<ᵀ-trans p q)
≤-trans′ (inj₁ p) (inj₂ refl) = inj₁ p
≤-trans′ (inj₂ refl) q        = q

≤-< : ∀ {a b c} → a ≤ᵀ b → b <ᵀ c → a <ᵀ c
≤-< (inj₁ p) q    = <ᵀ-trans p q
≤-< (inj₂ refl) q = q

<-≤ : ∀ {a b c} → a <ᵀ b → b ≤ᵀ c → a <ᵀ c
<-≤ p (inj₁ q)    = <ᵀ-trans p q
<-≤ p (inj₂ refl) = p

≤ᴾ-trans : ∀ {x y z} → x ≤ᴾ y → y ≤ᴾ z → x ≤ᴾ z
≤ᴾ-trans (inj₁ p) (inj₁ q)    = inj₁ (<ᴾ-trans p q)
≤ᴾ-trans (inj₁ p) (inj₂ refl) = inj₁ p
≤ᴾ-trans (inj₂ refl) q        = q

<ᴾ-irrefl : ∀ {x} → x <ᴾ x → ⊥
<ᴾ-irrefl p = <ᵀ-irrefl {_ ∷ []} (hd< p)

≤¬> : ∀ {a b} → a ≤ᵀ b → b <ᵀ a → ⊥
≤¬> (inj₁ p) q    = <ᵀ-asym p q
≤¬> (inj₂ refl) q = <ᵀ-irrefl q

tri : ∀ a b → (a <ᵀ b) ⊎ (a ≡ b) ⊎ (b <ᵀ a)
tri a b = go (cmpᵀ a b) refl where
  go : ∀ m → cmpᵀ a b ≡ m → (a <ᵀ b) ⊎ (a ≡ b) ⊎ (b <ᵀ a)
  go lt e = inj₁ (lt→< a b e)
  go eq e = inj₂ (inj₁ (eq→≡ a b e))
  go gt e = inj₂ (inj₂ (gt→< a b e))

dec≤ : ∀ a b → (a ≤ᵀ b) ⊎ (b <ᵀ a)
dec≤ a b with tri a b
... | inj₁ p        = inj₁ (inj₁ p)
... | inj₂ (inj₁ e) = inj₁ (inj₂ e)
... | inj₂ (inj₂ p) = inj₂ p

≤[] : ∀ {a} → a ≤ᵀ [] → a ≡ []
≤[] (inj₁ ())
≤[] (inj₂ e) = e

Pen→≤ : ∀ a b → Pen (cmpᵀ a b) → a ≤ᵀ b
Pen→≤ a b (inj₁ e) = inj₁ (lt→< a b e)
Pen→≤ a b (inj₂ e) = inj₂ (eq→≡ a b e)

idx< : ∀ v a vs → v <ᵀ (ψ v a ∷ vs)
idx< [] a vs = []<
idx< (ψ v′ a′ ∷ vs′) a vs = hd< (lv< (idx< v′ a′ vs′))

sub≤ : ∀ {w a w′ a′} → ψ w′ a′ ≤ᴾ ψ w a → w′ ≤ᵀ w
sub≤ (inj₁ (lv< p)) = inj₁ p
sub≤ (inj₁ (ar< _)) = inj₂ refl
sub≤ (inj₂ refl)    = inj₂ refl

[]≤ : ∀ a → [] ≤ᵀ a
[]≤ []      = inj₂ refl
[]≤ (_ ∷ _) = inj₁ []<

<-sucT : ∀ a → a <ᵀ sucT a               -- a < a+1
<-sucT [] = []<
<-sucT (x ∷ xs) = tl< (<-sucT xs)

hs : T → T                      -- index of the leading term, 0 at 0
hs []          = []
hs (ψ w _ ∷ _) = w

Ω≤ : ∀ v e ys → Ωt v ≤ᵀ (ψ v e ∷ ys)
Ω≤ v []      []      = inj₂ refl
Ω≤ v []      (_ ∷ _) = inj₁ (tl< []<)
Ω≤ v (_ ∷ _) ys      = inj₁ (hd< (ar< []<))

hd<Ω : ∀ {v e ys k} → (ψ v e ∷ ys) <ᵀ Ωt k → v <ᵀ k
hd<Ω (hd< (lv< p)) = p
hd<Ω (hd< (ar< ()))
hd<Ω (tl< ())

noleaf : ∀ {v e ys} → (ψ v e ∷ ys) <ᵀ Ωt v → ⊥
noleaf p = <ᵀ-irrefl (hd<Ω p)

<Ωt : ∀ a → a <ᵀ Ωt a
<Ωt a = idx< a [] []

hs≤ : ∀ a → hs a ≤ᵀ a
hs≤ []           = inj₂ refl
hs≤ (ψ v e ∷ as) = inj₁ (idx< v e as)

hs<Ω : ∀ {y k} → hs y <ᵀ k → y <ᵀ Ωt k
hs<Ω {y = []}     _ = []<
hs<Ω {y = ψ v e ∷ ys} p = hd< (lv< p)

Ωt-mono : ∀ {k l} → k ≤ᵀ l → Ωt k ≤ᵀ Ωt l
Ωt-mono (inj₁ p)    = inj₁ (hd< (lv< p))
Ωt-mono (inj₂ refl) = inj₂ refl

lvl : ∀ {y l} → y <ᵀ Ωs l → hs y ≤ᵀ l
lvl {y = []}     {l} _ = []≤ l
lvl {y = ψ v e ∷ ys} {l} p = <sucT l (hd<Ω p)

lvl⁻ : ∀ {y l} → hs y ≤ᵀ l → y <ᵀ Ωs l
lvl⁻ {l = l} p = hs<Ω (≤-< p (<-sucT l))

≤→<Ωs : ∀ {v l} → v ≤ᵀ l → v <ᵀ Ωs l
≤→<Ωs {l = l} p = ≤-< p (<ᵀ-trans (<-sucT l) (<Ωt (sucT l)))

hs-mono : ∀ {y m} → y ≤ᵀ m → hs y ≤ᵀ hs m
hs-mono (inj₂ refl) = inj₂ refl
hs-mono {y = []} {m} (inj₁ _) = []≤ (hs m)
hs-mono {ψ v e ∷ ys} {ψ w b ∷ ms} (inj₁ (hd< (lv< p))) = inj₁ p
hs-mono {ψ v e ∷ ys} {ψ w b ∷ ms} (inj₁ (hd< (ar< _))) = inj₂ refl
hs-mono {ψ v e ∷ ys} {ψ w b ∷ ms} (inj₁ (tl< _))       = inj₂ refl

Ω≤→ : ∀ {k v e ys} → Ωt k ≤ᵀ (ψ v e ∷ ys) → k ≤ᵀ v
Ω≤→ (inj₂ refl)              = inj₂ refl
Ω≤→ (inj₁ (hd< (lv< p)))     = inj₁ p
Ω≤→ (inj₁ (hd< (ar< _)))     = inj₂ refl
Ω≤→ (inj₁ (tl< _))           = inj₂ refl

-- Below the layer of m is below m.
Ωhs≤ : ∀ {z m} → z <ᵀ Ωt (hs m) → z ≤ᵀ m
Ωhs≤ {m = []} []<            = inj₂ refl
Ωhs≤ {m = []} (hd< (lv< ()))
Ωhs≤ {m = []} (hd< (ar< ()))
Ωhs≤ {m = []} (tl< ())
Ωhs≤ {m = ψ v e ∷ ms} p      = inj₁ (<-≤ p (Ω≤ v e ms))

one≤ᴾ : ∀ x → 𝟏 ≤ᴾ x
one≤ᴾ (ψ [] [])      = inj₂ refl
one≤ᴾ (ψ [] (_ ∷ _)) = inj₁ (ar< []<)
one≤ᴾ (ψ (_ ∷ _) _)  = inj₁ (lv< []<)

sucT≤ : ∀ {y a} → y <ᵀ a → sucT y ≤ᵀ a
sucT≤ {y = []} {x ∷ []}     []< with one≤ᴾ x
... | inj₁ p    = inj₁ (hd< p)
... | inj₂ refl = inj₂ refl
sucT≤ {y = []} {x ∷ _ ∷ _}  []< with one≤ᴾ x
... | inj₁ p    = inj₁ (hd< p)
... | inj₂ refl = inj₁ (tl< []<)
sucT≤ (hd< p) = inj₁ (hd< p)
sucT≤ (tl< {x = x} p) with sucT≤ p
... | inj₁ q = inj₁ (tl< q)
... | inj₂ e = inj₂ (cong (x ∷_) e)
