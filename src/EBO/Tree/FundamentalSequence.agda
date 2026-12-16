{-# OPTIONS --safe --without-K #-}
-- Two countable sums determine the root. First form the partial sums of
-- Ω(Λ), then collapse each of those sums and take partial sums again.
module EBO.Tree.FundamentalSequence where

open import EBO.Tree.Constructors
open import EBO.Tree using (ψ₀; Λ; tower; FGH; collapseAt; Ω-initial)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

lifted-Ω : ℕ → Ord Λ
lifted-Ω n = just (_+↑[_]_ {Λ} nothing n (Ω (tower n)))

collapse-prefix : ℕ → Ord⁺ zero
collapse-prefix n = collapseAt zero nothing Λ (partialSum {Λ} lifted-Ω n) (Ω zero , Ω-initial Λ)

root : ψ₀ Λ ≡ just (Σω {zero} collapse-prefix)
root = refl

b[_] : ℕ → Ord zero
b[ n ] = partialSum {zero} (λ k → just (collapse-prefix k)) n

first-branch : b[ nothing ] ≡ just (Σω {zero} λ _ → Ω zero)
first-branch = refl

first-step : ∀ n → FGH (ψ₀ Λ) n ≡ FGH b[ n ] n
first-step n = refl
