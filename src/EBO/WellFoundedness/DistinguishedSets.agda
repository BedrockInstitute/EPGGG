{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Distinguished sets for the terms of the extended Buchholz notation.
--
-- The proof of accessibility for all normal forms adapts the method of
-- A. Setzer, Well-ordering proofs for Martin-Löf type theory, APAL 92 (1998).
-- Numbers in comments refer to that paper.
module EBO.WellFoundedness.DistinguishedSets where

open import Level using (Level; 0ℓ) renaming (suc to lsuc)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import EBO.Notation.Terms hiding (lt; eq; gt)
open import EBO.Notation.NormalForm

Pred : (ℓ : Level) → Set (lsuc ℓ)
Pred ℓ = T → Set ℓ

data C {ℓ} (A : Pred ℓ) (l : T) : T → Set ℓ where
  cl : ∀ {y} → A y → y <ᵀ Ωt l → C A l y                       -- leaves of A below Ω_l
  c0 : C A l []
  c+ : ∀ {x y ys} → C A l (x ∷ []) → C A l (y ∷ ys) → C A l (x ∷ y ∷ ys)
  cΩ : ∀ {w} → C A l w → C A l (ψ w [] ∷ [])                   -- Ω_w, including 1 = ψ₀(0)
  cψ : ∀ {w c} → l ≤ᵀ w → C A l w → C A l c → C A l (ψ w c ∷ [])  -- ψ_w is analysed only for l ≤ w

module _ {ℓ} (A : Pred ℓ) where
  M : Pred ℓ                    -- y ∈ C^y(A)
  M y = C A (hs y) y

  τ : T → Pred ℓ                -- τ^A(a) = C^a(A) ∩ a
  τ a y = NF y × C A (hs a) y × y <ᵀ a

data 𝒲 {ℓ} (A : Pred ℓ) : Pred ℓ where
  sup : ∀ {a} → NF a → M A a → (∀ {y} → τ A a y → 𝒲 A y) → 𝒲 A a

-- A distinguished set A satisfies A ⊆ NF and agrees with 𝒲 A up to each of its elements (4.18).
Ag : ∀ {ℓ} → Pred ℓ → Set ℓ
Ag A = (∀ {x} → A x → NF x)
     × (∀ {x} → A x → ∀ {z} → (z <ᵀ x ⊎ z ≡ x) → (A z → 𝒲 A z) × (𝒲 A z → A z))

𝕎 : Pred (lsuc 0ℓ)             -- union of all distinguished sets (4.25)
𝕎 y = Σ (Pred 0ℓ) λ X → Ag X × X y

C-all  : ∀ {ℓ} {A : Pred ℓ} y → C A [] y
C-allP : ∀ {ℓ} {A : Pred ℓ} w c → C A [] (ψ w c ∷ [])
C-all [] = c0
C-all (ψ w c ∷ []) = C-allP w c
C-all (ψ w c ∷ y ∷ ys) = c+ (C-allP w c) (C-all (y ∷ ys))
C-allP w []       = cΩ (C-all w)
C-allP w (c ∷ cs) = cψ ([]≤ w) (C-all w) (C-all (c ∷ cs))
