{-# OPTIONS --safe --without-K #-}
-- Collapse with local starts B and a family F of target starts. If they agree,
-- reading a prefix updates both in the same way at every remaining occurrence.
module EBO.Tree.Starts where

import EBO.Tree as Core
open import EBO.Tree.Occurrences
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

Starts = λ i → (p : Occurrence< i) → Positive i (just p)
Ω-starts = Core.Ω-initial

start-at : ∀ j → Starts j → (p : Occurrence< j) → Ord⁺ (at< j p)
start-at j B p = read≤ j (just p) (B p)

ψ[_∣_] : ∀ j p i → Ord i → Starts i → Positive j p → Positive j p
ψ[ j ∣ p ] i x F β = Core.collapseAt j p i x (β , F)

ψ[_] : (j i : Ord∞) → Ord i → Starts i → Ord⁺ j → Ord⁺ j
ψ[ j ] = ψ[ j ∣ nothing ]

read-ψ : ∀ j p i x F β → read≤ j p (ψ[ j ∣ p ] i x F β) ≡ ψ[ at≤ j p ] i x F (read≤ j p β)
read-ψ j nothing i x F β = refl
read-ψ (sup s h) (just (inj₂ c , p)) i x F β = read-ψ (h c) p i x F β
read-ψ (sup (higher∞ k) h) (just (inj₁ _ , p)) i x F β = read-ψ k p i x F β

ψ-at≤ : ∀ j p i x F β → ψ[ j ∣ p ] i x F (carry≤ j p β) ≡ carry≤ j p (ψ[ at≤ j p ] i x F β)
ψ-at≤ j nothing i x F β = refl
ψ-at≤ (sup s h) (just (inj₂ c , p)) i x F β = ψ-at≤ (h c) p i x F β
ψ-at≤ (sup (higher∞ k) h) (just (inj₁ _ , p)) i x F β = ψ-at≤ k p i x F β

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
