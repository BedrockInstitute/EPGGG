{-# OPTIONS --safe --without-K --lossy-unification #-}
-- The two arities of branching on lists of principal terms.
-- The encoding theorem identifies these equations with those of EBO.Notation.
module EBO.Notation.FundamentalSequences where

open import EBO.Notation.Terms public
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using ([]; _∷_; replicate)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

data Cof : Set where
  c0 : Cof              -- zero
  c1 : Cof              -- successor
  cω : Cof              -- cofinality ω
  cΩ : (μ : T) → Cof    -- cofinality Ω_{μ+1}

-- The cofinality of ψ_u(0). The second argument is cof u.
cofψ0 : T → Cof → Cof
cofψ0 u c0     = c0                -- unreachable
cofψ0 u c1     = cΩ (pred u)       -- u successor: Ω_u is regular
cofψ0 u cω     = cω                -- u limit: Ω_u has the cofinality of u
cofψ0 u (cΩ μ) = cΩ μ

-- The cofinality of ψ_u(b) when b has cofinality Ω_{μ+1}. The third argument is cmpᵀ (μ+1) u.
cofψ₊ : T → T → Cmp → Cof
cofψ₊ u μ lt = cΩ μ                -- μ+1 < u: the cofinality is retained
cofψ₊ u μ eq = cΩ μ                -- μ+1 = u: likewise
cofψ₊ u μ gt = cω                  -- μ+1 > u: the cofinality collapses to ω

-- The cofinality of ψ_u(b) for b ≠ 0. The second argument is cof b.
cofA : T → Cof → Cof
cofA u c0     = cω                 -- unreachable
cofA u c1     = cω                 -- ψ_u(b+1)[n] = ψ_u(b)·n
cofA u cω     = cω                 -- ψ_u(b)[n] = ψ_u(b[n])
cofA u (cΩ μ) = cofψ₊ u μ (cmpᵀ (sucT μ) u)

cof  : T → Cof
cofP : PT → Cof

cof [] = c0
cof (x ∷ []) = cofP x
cof (x ∷ xs@(_ ∷ _)) = cof xs      -- cofinality of the last summand

cofP (ψ u (y ∷ ys))  = cofA u (cof (y ∷ ys))
cofP (ψ (w ∷ ws) []) = cofψ0 (w ∷ ws) (cof (w ∷ ws))
cofP 𝟏 = c1

fsT  : T → T → T
fsT0 : T → Cof → T → T              -- second argument: cof u
fsT₊ : T → T → Cof → T → T          -- third argument: cof b
fsTc : T → T → T → Cmp → T → T      -- fourth argument: cmpᵀ (ν+1) u

fsT []                   η = []      -- outside this arity
fsT (x ∷ xs@(_ ∷ _))     η = x ∷ fsT xs η
fsT (ψ u (y ∷ ys) ∷ [])  η = fsT₊ u (y ∷ ys) (cof (y ∷ ys)) η
fsT (ψ (w ∷ ws) [] ∷ []) η = fsT0 (w ∷ ws) (cof (w ∷ ws)) η
fsT (𝟏 ∷ [])             η = []      -- outside this arity

fsT0 u c0     η = ψ u [] ∷ []        -- outside this arity
fsT0 u c1     η = η                  -- Ω_{μ+1}[η] = η
fsT0 u cω     η = ψ u [] ∷ []        -- outside this arity
fsT0 u (cΩ ν) η = ψ (fsT u η) [] ∷ []

fsT₊ u b c0     η = ψ u b ∷ []       -- outside this arity
fsT₊ u b c1     η = ψ u b ∷ []       -- outside this arity
fsT₊ u b cω     η = ψ u b ∷ []       -- outside this arity
fsT₊ u b (cΩ ν) η = fsTc u b ν (cmpᵀ (sucT ν) u) η

fsTc u b ν lt η = ψ u (fsT b η) ∷ [] -- ψ_u(b)[η] = ψ_u(b[η])
fsTc u b ν eq η = ψ u (fsT b η) ∷ []
fsTc u b ν gt η = ψ u b ∷ []         -- outside this arity

γT : T → T → ℕ → T
γT β μ zero    = Ωt μ
γT β μ (suc k) = ψ μ (fsT β (γT β μ k)) ∷ []

fsn  : T → ℕ → T
fsn0 : T → Cof → ℕ → T              -- second argument: cof u
fsn₊ : T → T → Cof → ℕ → T          -- third argument: cof b
fsnc : T → T → T → Cmp → ℕ → T      -- fourth argument: cmpᵀ (ν+1) u

fsn []                   n = []
fsn (x ∷ xs@(_ ∷ _))     n = x ∷ fsn xs n
fsn (ψ u b@(_ ∷ _) ∷ []) n = fsn₊ u b (cof b) n
fsn (ψ u@(_ ∷ _) [] ∷ []) n = fsn0 u (cof u) n
fsn (𝟏 ∷ [])             n = []

fsn0 u c0     n = []                         -- unreachable
fsn0 u c1     n = natT n                     -- outside this arity
fsn0 u cω     n = ψ (fsn u n) [] ∷ []
fsn0 u (cΩ ν) n = ψ (fsT u (natT n)) [] ∷ []

fsn₊ u b c0     n = []                       -- unreachable
fsn₊ u b c1     n = replicate n (ψ u (pred b))   -- ψ_u(b+1)[n] = ψ_u(b)·n
fsn₊ u b cω     n = ψ u (fsn b n) ∷ []       -- ψ_u(b)[n] = ψ_u(b[n])
fsn₊ u b (cΩ ν) n = fsnc u b ν (cmpᵀ (sucT ν) u) n

fsnc u b ν gt n = ψ u (fsT b (γT b ν n)) ∷ []   -- ψ_u(b)[n] = ψ_u(b[γ_n])
fsnc u b ν lt n = ψ u (fsT b (natT n)) ∷ []     -- outside this arity
fsnc u b ν eq n = ψ u (fsT b (natT n)) ∷ []

cofA≢c1 : ∀ u c → cofA u c ≡ c1 → ⊥
cofA≢c1 u c0 ()
cofA≢c1 u c1 ()
cofA≢c1 u cω ()
cofA≢c1 u (cΩ μ) e = go (cmpᵀ (sucT μ) u) e where
  go : ∀ m → cofψ₊ u μ m ≡ c1 → ⊥
  go lt ()
  go eq ()
  go gt ()

ψ0≢c1 : ∀ {u} c → cofψ0 u c ≡ c1 → ⊥
ψ0≢c1 c0 ()
ψ0≢c1 c1 ()
ψ0≢c1 cω ()
ψ0≢c1 (cΩ _) ()

pred-suc : ∀ a → cof a ≡ c1 → sucT (pred a) ≡ a
pred-suc [] ()
pred-suc (x ∷ y ∷ ys) e = cong (x ∷_) (pred-suc (y ∷ ys) e)
pred-suc (𝟏 ∷ []) e = refl
pred-suc (ψ u@(_ ∷ _) [] ∷ []) e = ⊥-elim (ψ0≢c1 (cof u) e)
pred-suc (ψ u b@(_ ∷ _) ∷ []) e = ⊥-elim (cofA≢c1 u (cof b) e)
