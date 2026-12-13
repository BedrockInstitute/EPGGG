{-# OPTIONS --safe --without-K #-}
-- Collapse with local starts B and a family F of target starts. If they agree,
-- reading a prefix updates both in the same way at every remaining occurrence.
module EBO.Tree.Starts where

open import EBO.Tree.Occurrences
open import Data.Nat.Base using (ℕ)
open import Data.Nat.GeneralisedArithmetic using () renaming (fold to iterate)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)

Φ : ∀ m → Starts m → ∀ a → Ord⁺ a → Ord m → Ord a
Φ m B a β t = just (ψ[ a ] m t B β)

fold-Ω : ∀ i j → Ord i → Ord j
fold-Ω i j = Φ i (Ω-starts i) j (Ω j)

feedback-index : ∀ m → Starts m → (p : Occurrence< m) → (Fibre< m p → Ord m) → ℕ → Fibre< m p
feedback-index m B p g = iterate nothing λ z → coe< m {p} (just (ψ[ m ∣ just p ] m (g z) B (B p)))

component-starts : ∀ {s} (h : ⟦ s ⟧ → Subscript) (B : Starts (sup s h)) (x : Ord (sup s h)) c →
                   Starts (h c)
component-starts {s} h B x c q = ψ[ sup s h ∣ just p ] (sup s h) x B (B p)
  where p = inj₂ (c , just q)

StartFamily : Set
StartFamily = ∀ L → Ord⁺ L

update : ∀ L → Starts L → StartFamily → Ord L → StartFamily
update L B F x J = ψ[ J ] L x B (F J)

Coherent : ∀ L → Starts L → StartFamily → Set
Coherent L B F = ∀ p → B p ≡ F (at< L p)

update-at : ∀ {L B F} → Coherent L B F → (p : Occurrence< L) (x : Ord L) →
            ψ[ L ∣ just p ] L x B (B p) ≡ update L B F x (at< L p)
update-at {L} {B} coh p x = trans (ψ-at≤ L (just p) L x B (B p))
  (cong (ψ[ at< L p ] L x B) (coh p))

component-coherent : ∀ {s} (h : ⟦ s ⟧ → Subscript) {B F} x c →
  Coherent (sup s h) B F → Coherent (h c) (component-starts h B x c) (update (sup s h) B F x)
component-coherent h {F = F} x c coh q = update-at {F = F} coh (inj₂ (c , just q)) x
