{-# OPTIONS --safe --without-K #-}
-- Two countable sums determine the root. First form the partial sums of
-- Ω(Λ), then collapse each of those sums and take partial sums again.
module EBO.Tree.FundamentalSequence where

open import EBO.Tree
open import Data.Maybe.Base using (nothing; just)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

lifted-Ω : ℕ → Ord Λ
lifted-Ω n = just (nothing +↑[ n ] Ω (tower n))

collapse-prefix : ℕ → Ord⁺ zero
collapse-prefix n = ψ[ zero ] Λ (partialSum lifted-Ω n) (Ω-starts Λ) (Ω zero)

root : ψ₀ Λ ≡ just (Σω collapse-prefix)
root = refl

b[_] : ℕ → Ord zero
b[ n ] = partialSum (λ k → just (collapse-prefix k)) n

first-branch : b[ 0 ] ≡ just (Σω λ _ → Ω zero)
first-branch = refl

first-step : ∀ n → FGH (ψ₀ Λ) n ≡ FGH b[ n ] n
first-step n = refl
