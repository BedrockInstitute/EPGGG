{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Descend into a summand or a distinguished branch. Such paths witness weakening.
module EBO.LowerBound.Subtrees where

open import EBO.Tree
open import Data.Maybe.Base using (nothing; just)
open import Data.Product.Base using (_,_)
open import Data.Nat.Base using (zero)

infix 4 _⋖_
data _⋖_ {S : SignatureTree} : Tree S → Tree S → Set where
  next : ∀ {x} → x ⋖ just (suc x)
  nth  : ∀ {f} .{e} n → f n ⋖ just (lim f e)
  root : ∀ {i g} → g nothing ⋖ just (limᵢ (i , g))
  left : ∀ {x c y} → x ⋖ just (x +↑[ c ] y)
  lift : ∀ {x c y′ y} → just y′ ⋖ just y → just (x +↑[ c ] y′) ⋖ just (x +↑[ c ] y)
  join : ∀ {x y z} → x ⋖ y → y ⋖ z → x ⋖ z

module _ {S : SignatureTree} where
  shift : (x : Tree S) {y z : Tree S} → y ⋖ z → x + y ⋖ x + z
  shift x next = next
  shift x (nth n) = nth n
  shift x root = root
  shift x left = left
  shift x (lift p) = lift p
  shift x (join p q) = join (shift x p) (shift x q)

  origin : (y : Tree⁺ S) → nothing ⋖ just y
  via : (x : Tree S) {y : Tree S} → x ⋖ y → nothing ⋖ y
  origin (suc x) = via x next
  origin (lim f _) = via (f zero) (nth zero)
  origin (limᵢ (i , g)) = via (g nothing) root
  origin (x +↑[ c ] y) = via x left
  via nothing p = p
  via (just x) p = join (origin x) p
