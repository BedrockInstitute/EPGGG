{-# OPTIONS --safe --without-K --lossy-unification #-}
-- The internal term algebra for the extended Buchholz notation.
-- A term is a list of principal terms ψ u a, whose index u and argument a are again terms.
-- EBO.Notation.Encoding proves that this presentation agrees with EBO.Notation.
--
-- W. Buchholz, A new system of proof-theoretic ordinal functions, APAL 32 (1986).
-- D. Maksudov, The extended Wilfried Buchholz's functions.
module EBO.Notation.Terms where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; replicate)
open import EBO.Notation public using (Cmp; lt; eq; gt)
open import EBO.Notation using (_then_)

data PT : Set          -- principal terms
T : Set                -- terms, intended as descending sums
T = List PT

data PT where
  ψ : (u a : T) → PT   -- ψ_u(a)

pattern 𝟏 = ψ [] []    -- 1 = ψ₀(0)

private variable
  u v a b : T
  x y : PT
  xs ys : T

natT : ℕ → T
natT n = replicate n 𝟏

sucT : T → T           -- a + 1
sucT a = a ++ (𝟏 ∷ [])

Ωt : T → T             -- Ω_μ = ψ_μ(0), with Ω₀ = 1
Ωt μ = ψ μ [] ∷ []

Ωs : T → T             -- Ω_{μ+1}
Ωs μ = Ωt (sucT μ)

pred : T → T            -- remove a final 𝟏 when present
pred [] = []
pred (x ∷ y ∷ ys) = x ∷ pred (y ∷ ys)
pred (𝟏 ∷ []) = []
pred (x ∷ []) = x ∷ []

ΩTower : ℕ → T          -- 1, Ω, Ω_Ω, Ω_Ω_Ω, ...
ΩTower zero    = Ωt []
ΩTower (suc k) = Ωt (ΩTower k)

EBOψ : ℕ → T            -- ψ₀ of the nth term of the tower
EBOψ n = ψ [] (ΩTower n) ∷ []

infix 4 _<ᵀ_ _<ᴾ_

data _<ᵀ_ : T → T → Set
data _<ᴾ_ : PT → PT → Set

data _<ᵀ_ where
  []< : [] <ᵀ (x ∷ xs)
  hd< : x <ᴾ y → (x ∷ xs) <ᵀ (y ∷ ys)
  tl< : xs <ᵀ ys → (x ∷ xs) <ᵀ (x ∷ ys)

data _<ᴾ_ where
  lv< : u <ᵀ v → ψ u a <ᴾ ψ v b
  ar< : a <ᵀ b → ψ u a <ᴾ ψ u b

cmpᵀ : T → T → Cmp
cmpᴾ : PT → PT → Cmp

cmpᵀ [] [] = eq
cmpᵀ [] (y ∷ ys) = lt
cmpᵀ (x ∷ xs) [] = gt
cmpᵀ (x ∷ xs) (y ∷ ys) = cmpᴾ x y then cmpᵀ xs ys
cmpᴾ (ψ u a) (ψ v b) = cmpᵀ u v then cmpᵀ a b
