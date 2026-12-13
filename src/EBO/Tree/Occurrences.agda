{-# OPTIONS --safe --without-K --lossy-unification #-}
-- A position at an occurrence is a tree at its subscript, up to transport.
module EBO.Tree.Occurrences where

open import EBO.Tree public
open import Data.Maybe.Base public using (Maybe; just; nothing)
open import Data.Container.Core public using (Position; shape; position)
open import Data.Container.Core using (_⇒_; _▷_)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

Fibre< : ∀ i → Occurrence< i → Set
Fibre< i = Position (Occurrence<ᶜ i)
Fibre≤ : ∀ i → Occurrence≤ i → Set
Fibre≤ i = Position (Occurrence≤ᶜ i)

strict-inclusion : ∀ i → Occurrence<ᶜ i ⇒ Occurrence≤ᶜ i
strict-inclusion i = just ▷ id

cast-zero : ∀ {S T : SignatureTree} (e : S ≡ T) → subst Tree e nothing ≡ nothing
cast-zero refl = refl

coe≤-zero : ∀ i p → coe≤ i {p} nothing ≡ nothing
coe≤-zero i p = cast-zero (proj₂ (proj₂ (resolve≤ i p)))

ψ-at≤ : ∀ j p i x F β → ψ[ j ∣ p ] i x F β ≡ ψ[ at≤ j p ] i x F β
ψ-at≤ j nothing i x F β = refl
ψ-at≤ (sup s h) (just (inj₂ (c , p))) i x F β = ψ-at≤ (h c) p i x F β
ψ-at≤ (sup (ord k) h) (just (inj₁ p)) i x F β = ψ-at≤ k p i x F β
