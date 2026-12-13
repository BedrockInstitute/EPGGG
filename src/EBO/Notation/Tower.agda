{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Normality of the finite tower and cofinality of its collapses among countable terms.
module EBO.Notation.Tower where

open import EBO.Notation.Terms
open import EBO.Notation.NormalForm
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

G0 : ∀ k {z} → InG [] z (ΩTower k) → z ≡ []
G0 zero    (gp (gh _))   = refl
G0 zero    (gp (gw _ ()))
G0 zero    (gp (gc _ ()))
G0 zero    (gtl ())
G0 (suc k) (gp (gh _))   = refl
G0 (suc k) (gp (gw _ i)) = G0 k i
G0 (suc k) (gp (gc _ ()))
G0 (suc k) (gtl ())

nf-ΩT : ∀ k → NF (ΩTower k)
nf-ΩT zero    = nf-Ω n[]
nf-ΩT (suc k) = nf-Ω (nf-ΩT k)

nf-row : ∀ n → NF (EBOψ n)
nf-row n = nf-ψ n[] (nf-ΩT n) λ i →
  subst (_<ᵀ ΩTower n) (sym (G0 n i)) (posG i)

depth : T → ℕ
depth [] = zero
depth (ψ a b ∷ xs) = suc (depth a)

high : ∀ t → t <ᵀ ΩTower (depth t)
high [] = []<
high (ψ a b ∷ xs) = hd< (lv< (high a))

upper-index : ∀ {t} → Ctbl t → Σ ℕ λ k → t <ᵀ EBOψ k
upper-index c[] = 0 , []<
upper-index (c∷ {a} c) = depth a , hd< (ar< (high a))
