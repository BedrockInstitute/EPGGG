{-# OPTIONS --safe --without-K --lossy-unification #-}
-- A position at an occurrence is a tree at its subscript, up to transport.
module EBO.Tree.Occurrences where

open import EBO.Tree.Paths public
import EBO.Tree as Core
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base as M public using (Maybe; just; nothing)
open import Data.Container.Core public using (Position; shape; position)
open import Data.Container.Core using (_⇒_; _▷_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

ι-component : ∀ {s h} c → Paths (h c) ⇒ NonemptyPaths (sup∞ s h)
ι-component c = Core.prepend (inj₂ c)

ι-domain : ∀ {k h} → Paths k ⇒ NonemptyPaths (sup∞ (higher∞ k) h)
ι-domain = Core.prepend (inj₁ tt)

strict-inclusion : ∀ i → NonemptyPaths i ⇒ Paths i
strict-inclusion i = just ▷ id

coe≤-zero : ∀ i p → coe≤ i {p} nothing ≡ nothing
coe≤-zero i p = refl

map-id : ∀ {A : Set} (P : Maybe A → Set) {z} → P z → P (M.map id z)
map-id P {z = nothing} d = d
map-id P {z = just z} d = d

coe≤-root : ∀ i (P : Ord i → Set) {z} → P z → P (coe≤ i {nothing} z)
coe≤-root i = map-id

read≤ : ∀ j p → Positive j p → Ord⁺ (at≤ j p)
read≤ j nothing = id
read≤ (sup s h) (just (inj₂ c , p)) = read≤ (h c) p
read≤ (sup (higher∞ k) h) (just (inj₁ _ , p)) = read≤ k p

start-at : ∀ j → Starts j → (p : Occurrence< j) → Ord⁺ (at< j p)
start-at j B p = read≤ j (just p) (B p)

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

read-ψ : ∀ j p i x F β → read≤ j p (ψ[ j ∣ p ] i x F β) ≡ ψ[ at≤ j p ] i x F (read≤ j p β)
read-ψ j nothing i x F β = refl
read-ψ (sup s h) (just (inj₂ c , p)) i x F β = read-ψ (h c) p i x F β
read-ψ (sup (higher∞ k) h) (just (inj₁ _ , p)) i x F β = read-ψ k p i x F β

ψ-at≤ : ∀ j p i x F β → ψ[ j ∣ p ] i x F (carry≤ j p β) ≡ carry≤ j p (ψ[ at≤ j p ] i x F β)
ψ-at≤ j nothing i x F β = refl
ψ-at≤ (sup s h) (just (inj₂ c , p)) i x F β = ψ-at≤ (h c) p i x F β
ψ-at≤ (sup (higher∞ k) h) (just (inj₁ _ , p)) i x F β = ψ-at≤ k p i x F β
