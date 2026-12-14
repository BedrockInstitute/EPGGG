{-# OPTIONS --safe --without-K --lossy-unification #-}
-- A position at an occurrence is a tree at its subscript, up to transport.
module EBO.Tree.Occurrences where

open import EBO.Tree.Constructors public
open import EBO.Tree as Core public using (Paths; NonemptyPaths)
open import Data.Unit.Base using (tt)
import Data.Maybe.Base as M
open import Data.Container.Core public using (shape; position)
open import Data.Container.Core using (_⇒_; _▷_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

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

limᵢ : ∀ {i} → (Σ (Occurrence< i) λ p → Fibre< i p → Ord i) → Ord⁺ i
limᵢ (p , g) = sup⁺ (Core.higher p) g λ _ _ ()

ι-component : ∀ {s h} c → Paths (h c) ⇒ NonemptyPaths (sup∞ s h)
ι-component c = Core.prepend (inj₂ c)

ι-domain : ∀ {k h} → Paths k ⇒ NonemptyPaths (sup∞ (higher∞ k) h)
ι-domain = Core.prepend (inj₁ tt)

strict-inclusion : ∀ i → NonemptyPaths i ⇒ Paths i
strict-inclusion i = just ▷ id

map-id : ∀ {A : Set} (P : Maybe A → Set) {z} → P z → P (M.map id z)
map-id P {z = nothing} d = d
map-id P {z = just z} d = d

coe≤-root : ∀ i (P : Ord i → Set) {z} → P z → P (coe≤ i {nothing} z)
coe≤-root i = map-id

read≤ : ∀ j p → Positive j p → Ord⁺ (at≤ j p)
read≤ j nothing = id
read≤ (sup s h) (just (inj₂ c , p)) = read≤ (h c) p
read≤ (sup (higher∞ k) h) (just (inj₁ _ , p)) = read≤ k p

carry-read : ∀ j p z → carry≤ j p (read≤ j p z) ≡ z
carry-read j nothing z = refl
carry-read (sup s h) (just (inj₂ c , p)) z = carry-read (h c) p z
carry-read (sup (higher∞ k) h) (just (inj₁ _ , p)) z = carry-read k p z

-- Transfer any predicate on positions across a positive endpoint calculation.
at-position : ∀ j p {z β} → z ≡ carry≤ j p β → (P : Fibre≤ j p → Set) →
              P (coe≤ j {p} (just β)) → P (just z)
at-position j p refl P d = d

read-carry : ∀ j p z → read≤ j p (carry≤ j p z) ≡ z
read-carry j nothing z = refl
read-carry (sup s h) (just (inj₂ c , p)) z = read-carry (h c) p z
read-carry (sup (higher∞ k) h) (just (inj₁ _ , p)) z = read-carry k p z
