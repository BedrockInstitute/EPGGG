{-# OPTIONS --safe --without-K --lossy-unification #-}
-- How fundamental sequences behave under Ω, collapse and prefixing a sum.
module EBO.Notation.BranchLaws where

open import EBO.Notation.FundamentalSequences
open import EBO.Notation.NormalForm
open import EBO.Notation.Branching using (ωr; w4; fω-eq; fΩ-eq; fsTc-pen)
open import Data.List.Base using ([]; _∷_; _++_; replicate)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)

cof-Ω1 : ∀ u → cof u ≡ c1 → cof (Ωt u) ≡ cΩ (pred u)
cof-Ω1 u@(_ ∷ _) e = cong (cofψ0 u) e

fsT-Ω1 : ∀ u η → cof u ≡ c1 → fsT (Ωt u) η ≡ η
fsT-Ω1 u η e = fΩ-eq (ωr e) η

cof-Ωω : ∀ u → cof u ≡ cω → cof (Ωt u) ≡ cω
cof-Ωω u@(_ ∷ _) e = cong (cofψ0 u) e

fsn-Ωω : ∀ u n → cof u ≡ cω → fsn (Ωt u) n ≡ Ωt (fsn u n)
fsn-Ωω u@(_ ∷ _) n e = cong (λ c → fsn0 u c n) e

cof-ΩΩ : ∀ u {ν} → cof u ≡ cΩ ν → cof (Ωt u) ≡ cΩ ν
cof-ΩΩ u@(_ ∷ _) e = cong (cofψ0 u) e

fsT-ΩΩ : ∀ u {ν} η → cof u ≡ cΩ ν → fsT (Ωt u) η ≡ Ωt (fsT u η)
fsT-ΩΩ u@(_ ∷ _) η e = cong (λ c → fsT0 u c η) e

cof-ψ1 : ∀ u b → cof b ≡ c1 → cof (ψ u b ∷ []) ≡ cω
cof-ψ1 u (_ ∷ _) e = cong (cofA u) e

fsn-ψ1 : ∀ u b n → cof b ≡ c1 → fsn (ψ u b ∷ []) n ≡ replicate n (ψ u (pred b))
fsn-ψ1 u b n e = fω-eq (w4 {u} e) n

cof-ψω : ∀ u b → cof b ≡ cω → cof (ψ u b ∷ []) ≡ cω
cof-ψω u (_ ∷ _) e = cong (cofA u) e

fsn-ψω : ∀ u b n → cof b ≡ cω → fsn (ψ u b ∷ []) n ≡ ψ u (fsn b n) ∷ []
fsn-ψω u b@(_ ∷ _) n e = cong (λ c → fsn₊ u b c n) e

data CollapseCase (u b ν : T) : Set where
  retained : ν <ᵀ u → cof (ψ u b ∷ []) ≡ cΩ ν →
        (∀ η → fsT (ψ u b ∷ []) η ≡ ψ u (fsT b η) ∷ []) → CollapseCase u b ν
  iterated : u ≤ᵀ ν → cof (ψ u b ∷ []) ≡ cω →
        (∀ n → fsn (ψ u b ∷ []) n ≡ ψ u (fsT b (γT b ν n)) ∷ []) → CollapseCase u b ν

collapse-case : ∀ u b {ν} → cof b ≡ cΩ ν → CollapseCase u b ν
collapse-case u b@(_ ∷ _) {ν} e = pick (cmpᵀ (sucT ν) u) refl
  where
  head = cong (cofA u) e
  pass : ∀ m → Pen m → cofψ₊ u ν m ≡ cΩ ν
  pass .lt (inj₁ refl) = refl
  pass .eq (inj₂ refl) = refl
  keep : Pen (cmpᵀ (sucT ν) u) → CollapseCase u b ν
  keep p = retained (<-≤ (<-sucT ν) (Pen→≤ _ _ p)) (trans head (pass _ p)) λ y →
    trans (cong (λ c → fsT₊ u b c y) e) (fsTc-pen u b ν _ p y)
  pick : ∀ m → cmpᵀ (sucT ν) u ≡ m → CollapseCase u b ν
  pick lt h = keep (inj₁ h)
  pick eq h = keep (inj₂ h)
  pick gt h = iterated (gt→≤ ν u h) (trans head (cong (cofψ₊ u ν) h)) λ n →
    trans (cong (λ c → fsn₊ u b c n) e) (cong (λ m → fsnc u b ν m n) h)

cofT++ : ∀ t y ys → cof (t ++ y ∷ ys) ≡ cof (y ∷ ys)
cofT++ [] y ys = refl
cofT++ (x ∷ []) y ys = refl
cofT++ (x ∷ z ∷ t) y ys = cofT++ (z ∷ t) y ys

cof++Ω : ∀ t s {ν} → cof s ≡ cΩ ν → cof (t ++ s) ≡ cΩ ν
cof++Ω t (y ∷ ys) e = trans (cofT++ t y ys) e

fsT++ : ∀ P A {ν} η → cof A ≡ cΩ ν → fsT (P ++ A) η ≡ P ++ fsT A η
fsT++ [] (y ∷ ys) η e = refl
fsT++ (x ∷ []) (y ∷ ys) η e = refl
fsT++ (x ∷ z ∷ P) (y ∷ ys) η e = cong (x ∷_) (fsT++ (z ∷ P) (y ∷ ys) η e)

cof++ω : ∀ P A → cof A ≡ cω → cof (P ++ A) ≡ cω
cof++ω P (y ∷ ys) e = trans (cofT++ P y ys) e

fsn++ : ∀ P A n → cof A ≡ cω → fsn (P ++ A) n ≡ P ++ fsn A n
fsn++ [] (y ∷ ys) n e = refl
fsn++ (x ∷ []) (y ∷ ys) n e = refl
fsn++ (x ∷ z ∷ P) (y ∷ ys) n e = cong (x ∷_) (fsn++ (z ∷ P) (y ∷ ys) n e)

cof-s : ∀ a → cof (sucT a) ≡ c1
cof-s a = cofT++ a (ψ [] []) []

pred-s : ∀ a → pred (sucT a) ≡ a
pred-s [] = refl
pred-s (x ∷ []) = refl
pred-s (x ∷ y ∷ ys) = cong (x ∷_) (pred-s (y ∷ ys))

cof-Ωs : ∀ i → cof (Ωs i) ≡ cΩ i
cof-Ωs i = trans (cof-Ω1 (sucT i) (cof-s i)) (cong cΩ (pred-s i))

fsT-Ωs : ∀ i y → fsT (Ωs i) y ≡ y
fsT-Ωs i y = fsT-Ω1 (sucT i) y (cof-s i)
