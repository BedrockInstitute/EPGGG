{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Normal forms bundled with their evidence. W x is ψ_x(0), and U x is W (x + 1).
module EBO.UpperBound.RankOrder where

open import Data.Nat.Base public using (ℕ)
open import Data.List.Base public using ([]; _∷_; _++_)
open import Data.Sum.Base public using (_⊎_; inj₁; inj₂)
open import Data.Product.Base public using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty public using (⊥; ⊥-elim)
open import Data.Unit.Base public using (⊤; tt)
open import Relation.Binary.PropositionalEquality public using (_≡_; refl; cong; subst; trans; sym)
open import EBO.Notation.Terms public using
  (T; PT; 𝟏; _<ᵀ_; _<ᴾ_; []<; hd<; tl<; lv<; ar<; sucT; Ωt; Ωs; ΩTower; EBOψ)
  renaming (ψ to Ψ)
open import EBO.Notation.NormalForm public

record Rank : Set where
  constructor code
  field
    raw : T
    nf : NF raw
open Rank public

infix 4 _≺_ _⊑_

data _≺_ (x y : Rank) : Set where
  lt : raw x <ᵀ raw y → x ≺ y

data _⊑_ (x y : Rank) : Set where
  le : raw x ≤ᵀ raw y → x ⊑ y

unlt : ∀ {x y} → x ≺ y → raw x <ᵀ raw y
unlt (lt p) = p
unle : ∀ {x y} → x ⊑ y → raw x ≤ᵀ raw y
unle (le p) = p

weak : ∀ {x y} → x ≺ y → x ⊑ y
weak (lt p) = le (inj₁ p)

⊑-refl : ∀ {x} → x ⊑ x
⊑-refl = le (inj₂ refl)

≺-trans : ∀ {x y z} → x ≺ y → y ≺ z → x ≺ z
≺-trans (lt p) (lt q) = lt (<ᵀ-trans p q)

⊑-≺ : ∀ {x y z} → x ⊑ y → y ≺ z → x ≺ z
⊑-≺ (le p) (lt q) = lt (≤-< p q)

≺-⊑ : ∀ {x y z} → x ≺ y → y ⊑ z → x ≺ z
≺-⊑ (lt p) (le q) = lt (<-≤ p q)

⊑-trans : ∀ {x y z} → x ⊑ y → y ⊑ z → x ⊑ z
⊑-trans (le p) (le q) = le (≤-trans′ p q)

bot : Rank
bot = code [] n[]

s : Rank → Rank
s x = code (sucT (raw x)) (nf-suc (nf x))

W : Rank → Rank
W x = code (Ωt (raw x)) (nf-Ω (nf x))

U : Rank → Rank
U x = W (s x)

principal : Rank → Set
principal x = Σ PT λ p → raw x ≡ p ∷ []

single : ∀ x → principal (W x)
single x = _ , refl

W-lt : ∀ {x y} → x ≺ y → W x ≺ W y
W-lt (lt p) = lt (hd< (lv< p))

belowW : ∀ x → x ≺ W x
belowW x = lt (idx< (raw x) [] [])

below-successor : ∀ x → x ≺ s x
below-successor x = lt (<-sucT (raw x))

Equivalent : Rank → Rank → Set
Equivalent x y = (x ⊑ y) × (y ⊑ x)

s-lt : ∀ {x y} → x ≺ y → s x ≺ s y
s-lt {y = y} p = lt (≤-< (sucT≤ (unlt p)) (<-sucT (raw y)))

s-mono : ∀ {x y} → x ⊑ y → s x ⊑ s y
s-mono (le (inj₁ p)) = weak (s-lt (lt p))
s-mono (le (inj₂ p)) = le (inj₂ (cong sucT p))

limU : ∀ {x a} → x ≺ U a → s x ≺ U a
limU {a = a} (lt []<) = lt (hd< (lv< (≤-< ([]≤ (raw a)) (<-sucT (raw a)))))
limU (lt (hd< p)) = lt (hd< p)
limU (lt (tl< ()))

U-lt : ∀ {x y} → x ≺ y → U x ≺ U y
U-lt p = W-lt (s-lt p)

U-mono : ∀ {x y} → x ⊑ y → U x ⊑ U y
U-mono p = le (Ωt-mono (unle (s-mono p)))

U-W : ∀ {x y} → x ≺ y → U x ⊑ W y
U-W p = le (Ωt-mono (sucT≤ (unlt p)))

bot-le : ∀ x → bot ⊑ x
bot-le x = le ([]≤ (raw x))

pos : ∀ x → bot ≺ W x
pos x = lt []<

W-U : ∀ x → W x ≺ U x
W-U x = W-lt (below-successor x)
