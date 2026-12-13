{-# OPTIONS --safe --without-K #-}
-- A path selects both a level and the type of positive arguments at that level.
module EBO.Tree.Paths where

open import EBO.Tree as Core public
  using (ℕ; Ord∞; Ord; Ord⁺; sup⁺; 𝟏; ω; higher∞; zero; _+_; _+⁺_; ↑[_]_; ⟦_⟧; Σω; Ω; Λ; tower
       ; ψ₀; FGH; limAlong; _↝_; Branches; Paths; NonemptyPaths; S; S⁺; iterate; overExtensions; overStrictExtensions)
open Core.BigNumber public using (fromStandard)
open import Data.Maybe.Base as M using (Maybe; nothing; just)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Container.Core using (Shape; Position)
open import Data.Empty using (⊥)

-- Matching a node never needs the proof carried by the family.
pattern sup s h = Core.sup s h _

-- Unbounded trees admit every sequence.
sup∞ : ∀ s → (⟦ s ⟧ → Ord∞) → Ord∞
sup∞ s h = Core.sup s h (vacant s h)
  where
  vacant : ∀ s (h : ⟦ s ⟧ → Ord∞) c d →
    proj₂ (proj₂ (Core.Arity s) (Core.domains∞ s)) (λ _ _ _ → ⊥) c d → h c ↝ h d
  vacant 𝟏 h c d ()
  vacant ω h c d ()
  vacant (higher∞ k) h c d ()

_+[_]_ : Ord∞ → (i : Ord∞) → Ord i → Ord∞
j +[ i ] x = Core.fold (Core.translation i j) x

partialSum : ∀ {i} → (ℕ → Ord i) → ℕ → Ord i
partialSum f = Core.rec (f nothing) λ n x → x + f (S n)

-- The comparison uses this abbreviation for adding a lifted term.
_+↑[_]_ : ∀ {i} → Ord i → (c : Shape (Branches i)) → Position (Branches i) c → Ord⁺ i
x +↑[ c ] y = x +⁺ (↑[ c ] y)

pattern lim f a = sup⁺ ω f a

-- Paths and strict occurrences carry positive positions. Branching adds zero.
module _ (i : Ord∞) where
  Occurrence< = Shape (NonemptyPaths i)
  Occurrence≤ = Shape (Paths i)
  Positive = Position (Paths i)
  Fibre≤ = λ p → Maybe (Positive p)
  Fibre< = λ p → Fibre≤ (just p)
  at≤ = λ p → proj₁ (Core.endpoint i p)
  at< = λ p → at≤ (just p)
  carry≤ : ∀ p → Ord⁺ (at≤ p) → Positive p
  carry≤ p = proj₂ (Core.endpoint i p)
  coe≤ : ∀ {p} → Ord (at≤ p) → Fibre≤ p
  coe≤ {p} = M.map (carry≤ p)
  coe< = λ {p} → coe≤ {just p}
  Starts = (p : Occurrence<) → Positive (just p)
  Ω-starts : Starts
  Ω-starts = Core.Ω-initial i

limᵢ : ∀ {i} → (Σ (Occurrence< i) λ p → Fibre< i p → Ord i) → Ord⁺ i
limᵢ (p , g) = sup⁺ (Core.higher p) g λ _ _ ()

ψ[_∣_] : ∀ j p i → Ord i → Starts i → Positive j p → Positive j p
ψ[ j ∣ p ] i x F β = Core.collapseAt j p i x (β , F)

ψ[_] : (j i : Ord∞) → Ord i → Starts i → Ord⁺ j → Ord⁺ j
ψ[ j ] = ψ[ j ∣ nothing ]
