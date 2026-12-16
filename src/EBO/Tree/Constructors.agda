{-# OPTIONS --safe --without-K #-}
-- Patterns and operations for building trees in the two comparison proofs.
module EBO.Tree.Constructors where

open import EBO.Tree as Core public
  using (ℕ; Ord∞; Ord; Ord⁺; sup⁺; 𝟏; ω; higher∞; zero; _+_; ⟦_⟧; Σω; Ω; Branches; S; S⁺; iterate)
open import Data.Maybe.Base public using (Maybe; nothing; just)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Container.Core public using (Shape; Position)

-- Matching a node never needs the proof carried by the family.
pattern sup s h = Core.sup s h _

-- Subscripts admit any family, for both countable and higher limits.
sup∞ : ∀ s → (⟦ s ⟧ → Ord∞) → Ord∞
sup∞ s h = Core.sup s h (vacant s h)
  where
  vacant : ∀ s (h : ⟦ s ⟧ → Ord∞) → let _ , _ , R = proj₂ (Core.Arity s) (Core.domains∞ s) in
           ∀ c d → R c d → h c Core.↝ h d
  vacant = λ { 𝟏 h c d () ; ω h c d () ; (higher∞ k) h c d () }

_+[_]_ : Ord∞ → (i : Ord∞) → Ord i → Ord∞
j +[ i ] x = Core.fold (Core.translation i j) x

partialSum : ∀ {i} → (ℕ → Ord i) → ℕ → Ord i
partialSum f = Core.rec (f nothing) λ n x → x + f (S n)

-- The comparison uses this abbreviation for adding a lifted term.
_+↑[_]_ : ∀ {i} → Ord i → (c : Shape (Branches i)) → Position (Branches i) c → Ord⁺ i
x +↑[ c ] y = x Core.+⁺ (Core.↑[ c ] y)

pattern lim f a = sup⁺ ω f a
