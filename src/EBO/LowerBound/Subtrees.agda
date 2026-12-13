{-# OPTIONS --safe --without-K #-}
-- Closing the immediate subtree steps under composition gives the weakening
-- relation used by the lower bound. Every admitted step is a weakening step.
module EBO.LowerBound.Subtrees where

open import EBO.Tree.Paths
open import EBO.Tree using (higher; lifted; +-mono; zero↝; ↝sequence; zeroBranch↝; lift-step; ↝-trans)
open import Data.Maybe.Base using (nothing; just)
open import Data.Container.Core using (Shape; Position)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

infix 4 _⋖_
TailStep : ∀ m (c : Shape (Branches m)) → Position (Branches m) c → Position (Branches m) c → Set
data _⋖_ {m : Ord∞} : Ord m → Ord m → Set where
  next : ∀ {f} → f tt ⋖ just (sup⁺ 𝟏 f λ _ _ ())
  nth  : ∀ {f : ℕ → Ord m} .{e : ∀ c d → S c ≡ d → f c ↝ f d} n →
           f n ⋖ just (sup⁺ ω f e)
  root : ∀ {i g} → g nothing ⋖ just (sup⁺ (higher i) g (λ _ _ ()))
  left : ∀ {x c y} → x ⋖ just (x +⁺ (↑[ c ] y))
  lift : ∀ {x c y′ y} → TailStep m c y′ y → just (x +⁺ (↑[ c ] y′)) ⋖ just (x +⁺ (↑[ c ] y))
  join : ∀ {x y z} → x ⋖ y → y ⋖ z → x ⋖ z
TailStep (sup s h) c y′ y = _⋖_ {h c} (just y′) (just y)

module _ {m : Ord∞} where
  shift : (x : Ord m) {y z : Ord m} → y ⋖ z → x + y ⋖ x + z
  shift x next = next
  shift x (nth n) = nth n
  shift x root = root
  shift x left = left
  shift x (lift p) = lift p
  shift x (join p q) = join (shift x p) (shift x q)

  origin : (y : Ord⁺ m) → nothing ⋖ just y
  via : (x : Ord m) {y : Ord m} → x ⋖ y → nothing ⋖ y
  origin (sup⁺ 𝟏 f _) = via (f tt) next
  origin (sup⁺ ω f _) = via (f nothing) (nth nothing)
  origin (sup⁺ (higher i) g _) = via (g nothing) root
  origin (sup⁺ (lifted c y) f _) = via (f tt) left
  via nothing p = p
  via (just x) p = join (origin x) p

module Admission where
  admit : ∀ {m} {x y : Ord m} → x ↝ y → x ⋖ y
  admit (zero↝ y) = origin y
  admit (+-mono x d) = shift x (admit d)
  admit (↝sequence n) = nth n
  admit zeroBranch↝ = root
  admit {m = sup s h} (lift-step d) = lift (admit d)
  admit (↝-trans p q) = join (admit p) (admit q)
