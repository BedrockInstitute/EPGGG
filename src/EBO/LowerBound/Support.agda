{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Supports m a x says that x reaches at least the notation a. At a countable
-- limit the same x must support every branch. A larger subtree context suffices too.
module EBO.LowerBound.Support where

open import EBO.LowerBound.Intervals public
open import EBO.LowerBound.Subtrees public using (_⋖_; next; nth; root; left; lift; join; shift; origin)
open import EBO.Tree.Occurrences public
open import Data.Container.Core using (Shape)
open import Data.Nat.Base public using () renaming (zero to zn; suc to sn)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (tt)

data Lev (AtComponent Next : T → Set) : T → Set where
  level-zero : Lev AtComponent Next []
  level-suc : ∀ {i} → Next i → Lev AtComponent Next (sucT i)
  level-limit : ∀ {k} → cofinality k ≡ cω → (∀ n → Lev AtComponent Next (fsn k n)) → Lev AtComponent Next k
  in-component : ∀ {k} → AtComponent k → Lev AtComponent Next k

data Branch (H : Set) (L : T → Set) (S K : T → H → Set) (o : H) : T → Set where
  at-zero : ∀ {k} → K k o → Branch H L S K o k
  at-omega : ∀ {k d} → NF d → L d → (∀ c → S (Ωt d) c → K k c) → Branch H L S K o k
  at-limit : ∀ {k d} → cofinality k ≡ cΩ d → NF d → L d →
       (∀ y → NF y → y <ᵀ Ωs d → ∀ c → S y c → K (fsT k y) c) → Branch H L S K o k
  at-interval : ∀ {k d X} → Gap d X k → NF d → L d → (∀ c → K X c) →
       (∀ θ → [] <ᵀ θ → NF (C d θ) → GB d X θ → ∀ c → S (C d θ) c → K k c) → Branch H L S K o k

At : Set → Set₁
At H = (T → Set) × (T → H → Set)

data Support (m : Ord∞) (F : (p : Occurrence< m) → At (Fibre< m p))
             (K : (c : Shape (Branches m)) → T → Position (Branches m) c → Set) :
             T → Ord m → Set where
  empty : ∀ {t} → Support m F K [] t
  successor : ∀ {t a} → Support m F K a t → Support m F K (sucT a) (just (S⁺ t))
  limit : ∀ {t a} → cofinality a ≡ cω → (∀ n → Support m F K (fsn a n) t) → Support m F K a t
  weaken : ∀ {t u a} → Support m F K a t → t ⋖ u → Support m F K a u
  append : ∀ {t c w a b} → Support m F K a t → K c b w → Support m F K (a ++ b) (just (t +↑[ c ] w))
  at-start : ∀ {p g d a} → NF d → proj₁ (F p) d →
       (∀ z → proj₂ (F p) (Ωt d) z → Support m F K a (g z)) → Support m F K a (just (limᵢ (p , g)))
  indexed : ∀ {p g d a} → cofinality a ≡ cΩ d → NF d → proj₁ (F p) d →
       (∀ y → NF y → y <ᵀ Ωs d → ∀ z → proj₂ (F p) y z → Support m F K (fsT a y) (g z)) →
       Support m F K a (just (limᵢ (p , g)))
  interval : ∀ {p g d a X} → Gap d X a → NF d → proj₁ (F p) d → (∀ z → Support m F K X (g z)) →
       (∀ θ → [] <ᵀ θ → NF (C d θ) → GB d X θ → ∀ z →
          proj₂ (F p) (C d θ) z → Support m F K a (g z)) →
       Support m F K a (just (limᵢ (p , g)))

mutual
  Level : Ord∞ → T → Set
  Level m = Lev (Component m) (Predecessor m)
  Component Predecessor : Ord∞ → T → Set
  Component zero = λ _ → ⊥
  Component (sup 𝟏 h) = Level (h tt)
  Component (sup ω h) k = Σ ℕ λ n → Level (h n) k
  Component (sup (higher∞ j) h) = Branch (Ord j) (Level j) (Supports j) (λ k c → Level (h c) k) nothing
  Predecessor (sup 𝟏 h) = Level (h tt)
  Predecessor _ = λ _ → ⊥

  Supports : (m : Ord∞) → T → Ord m → Set
  Supports m = Support m (slot m) (ComponentSupport m)
  ComponentSupport : ∀ m (c : Shape (Branches m)) → T → Position (Branches m) c → Set
  ComponentSupport (sup s h) c u w = Supports (h c) u (just w)

  slot : ∀ m (p : Occurrence< m) → At (Fibre< m p)
  slot (sup s h) (inj₂ c , p) = info (h c) p
  slot (sup (higher∞ j) h) (inj₁ _ , p) = info j p
  info : ∀ m (p : Occurrence≤ m) → At (Fibre≤ m p)
  info m nothing = Level m , Supports m
  info m (just p) = slot m p

LevelAt : ∀ m → Occurrence< m → T → Set
LevelAt m p = proj₁ (slot m p)
SupportsAt : ∀ m p → T → Fibre< m p → Set
SupportsAt m p = proj₂ (slot m p)

open-slot : ∀ m p → (∀ {i} → proj₁ (info m p) i → Level (at≤ m p) i)
                  × (∀ {i z} → Supports (at≤ m p) i z → proj₂ (info m p) i (coe≤ m {p} z))
open-slot m nothing = (λ x → x) , (λ {i} → coe≤-root m (Supports m i))
open-slot (sup s h) (just (inj₂ c , p)) = open-slot (h c) p
open-slot (sup (higher∞ j) h) (just (inj₁ _ , p)) = open-slot j p

level-at : ∀ m p {i} → LevelAt m p i → Level (at< m p) i
level-at m p = proj₁ (open-slot m (just p))
inject : ∀ m p {i z} → Supports (at< m p) i z → SupportsAt m p i (coe< m {p} z)
inject m p = proj₂ (open-slot m (just p))

Covers : ∀ m → Ord⁺ m → Set
Covers m β = ∀ {k} → NF k → Level m k → Supports m (Ωt k) (just β)
Floor : ∀ m → Starts m → Set
Floor m B = ∀ p → Covers (at< m p) (start-at m B p)
