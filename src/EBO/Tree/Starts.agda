{-# OPTIONS --safe --without-K #-}
-- Collapse with local starts B and a family F of target starts. If they agree,
-- reading a prefix updates both in the same way at every remaining occurrence.
module EBO.Tree.Starts where

open import EBO.Tree.Occurrences
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)

Φ : ∀ m → Starts m → ∀ a → Ord⁺ a → Ord m → Ord a
Φ m B a β t = just (ψ[ a ] m t B β)

fold-Ω : ∀ i j → Ord i → Ord j
fold-Ω i j = Φ i (Ω-starts i) j (Ω j)

feedback-index : ∀ m → Starts m → (p : Occurrence< m) → (Fibre< m p → Ord m) → ℕ → Fibre< m p
feedback-index m B p g = iterate nothing λ z → just (ψ[ m ∣ just p ] m (g z) B (B p))

component-starts : ∀ {s} (h : ⟦ s ⟧ → Ord∞) (B : Starts (sup∞ s h)) (x : Ord (sup∞ s h)) c →
                   Starts (h c)
component-starts {s} h B x c q = ψ[ sup∞ s h ∣ just p ] (sup∞ s h) x B (B p)
  where p = inj₂ c , just q

StartFamily : Set
StartFamily = ∀ L → Ord⁺ L

update : ∀ L → Starts L → StartFamily → Ord L → StartFamily
update L B F x J = ψ[ J ] L x B (F J)

Coherent : ∀ L → Starts L → StartFamily → Set
Coherent L B F = ∀ p → B p ≡ carry≤ L (just p) (F (at< L p))

update-at : ∀ {L B F} → Coherent L B F → (p : Occurrence< L) (x : Ord L) →
            ψ[ L ∣ just p ] L x B (B p) ≡ carry≤ L (just p) (update L B F x (at< L p))
update-at {L} {B} {F} coh p x = trans (cong (ψ[ L ∣ just p ] L x B) (coh p))
  (ψ-at≤ L (just p) L x B (F (at< L p)))

component-coherent : ∀ {s} (h : ⟦ s ⟧ → Ord∞) {B F} x c →
  Coherent (sup∞ s h) B F → Coherent (h c) (component-starts h B x c) (update (sup∞ s h) B F x)
component-coherent {s} h {B = B} {F = F} x c coh q = update-at {L = sup∞ s h} {B = B} {F = F} coh (inj₂ c , just q) x
