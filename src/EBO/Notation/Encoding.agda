{-# OPTIONS --safe --without-K #-}
-- The list representation preserves comparison, both kinds of branches and the tower.
module EBO.Notation.Encoding where

open import EBO.Notation
import EBO.Notation.FundamentalSequences as O
import Data.List.Base as L
open import Data.Nat.Base as Nat using (zero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)

code : Term → O.T
code [] = L.[]
code (ψ[ i ] a ∷ r) = O.ψ (code i) (code a) L.∷ code r

decode : O.T → Term
decode L.[] = []
decode (O.ψ i a L.∷ r) = ψ[ decode i ] decode a ∷ decode r

decode-code : ∀ t → decode (code t) ≡ t
decode-code [] = refl
decode-code (ψ[ i ] a ∷ r) rewrite decode-code i | decode-code a | decode-code r = refl

code-decode : ∀ t → code (decode t) ≡ t
code-decode L.[] = refl
code-decode (O.ψ i a L.∷ r) rewrite code-decode i | code-decode a | code-decode r = refl

suc-code : ∀ x → O.sucT (code x) ≡ code (suc x)
suc-code [] = refl
suc-code (ψ[ i ] a ∷ r) = cong (O.ψ (code i) (code a) L.∷_) (suc-code r)

pred-code : ∀ x → O.pred (code x) ≡ code (pred x)
pred-code [] = refl
pred-code (ψ[ [] ] [] ∷ []) = refl
pred-code (ψ[ ψ[ _ ] _ ∷ _ ] _ ∷ []) = refl
pred-code (ψ[ [] ] (ψ[ _ ] _ ∷ _) ∷ []) = refl
pred-code (ψ[ i ] a ∷ r@(ψ[ _ ] _ ∷ _)) = cong (O.ψ (code i) (code a) L.∷_) (pred-code r)

repeat-code : ∀ i a n → L.replicate n (O.ψ (code i) (code a)) ≡ code (repeat i a n)
repeat-code i a zero = refl
repeat-code i a (Nat.suc n) = cong (O.ψ (code i) (code a) L.∷_) (repeat-code i a n)

nat-code : ∀ n → O.natT n ≡ code (repeat [] [] n)
nat-code = repeat-code [] []

cmp-code : ∀ x y → O.cmpᵀ (code x) (code y) ≡ cmp x y
cmp-code [] [] = refl
cmp-code [] (ψ[ _ ] _ ∷ _) = refl
cmp-code (ψ[ _ ] _ ∷ _) [] = refl
cmp-code (ψ[ i ] a ∷ r) (ψ[ j ] b ∷ s) rewrite cmp-code i j | cmp-code a b | cmp-code r s with cmp i j
... | lt = refl
... | eq = refl
... | gt = refl

cut : ∀ k i → O.cmpᵀ (O.sucT (code k)) (code i) ≡ cmp (suc k) i
cut k i = trans (cong (λ v → O.cmpᵀ v (code i)) (suc-code k)) (cmp-code (suc k) i)

kind : Cof → O.Cof
kind c0 = O.c0
kind c1 = O.c1
kind cω = O.cω
kind (cΩ k) = O.cΩ (code k)

cof-code : ∀ t → O.cof (code t) ≡ kind (cof t)
cof-code [] = refl
cof-code (ψ[ _ ] _ ∷ r@(ψ[ _ ] _ ∷ _)) = cof-code r
cof-code (ψ[ [] ] [] ∷ []) = refl
cof-code (ψ[ i@(ψ[ _ ] _ ∷ _) ] [] ∷ []) with cof i | O.cof (code i) | cof-code i
... | c0 | _ | refl = refl
... | c1 | _ | refl = cong O.cΩ (pred-code i)
... | cω | _ | refl = refl
... | cΩ k | _ | refl = refl
cof-code (ψ[ i ] a@(ψ[ _ ] _ ∷ _) ∷ []) with cof a | O.cof (code a) | cof-code a
... | c0 | _ | refl = refl
... | c1 | _ | refl = refl
... | cω | _ | refl = refl
... | cΩ k | _ | refl rewrite cut k i with cmp (suc k) i
...   | lt = refl
...   | eq = refl
...   | gt = refl

branch-code : ∀ t u → O.fsT (code t) (code u) ≡ code (branch t u)
branch-code [] u = refl
branch-code (ψ[ i ] a ∷ r@(ψ[ _ ] _ ∷ _)) u =
  cong (O.ψ (code i) (code a) L.∷_) (branch-code r u)
branch-code (ψ[ [] ] [] ∷ []) u = refl
branch-code (ψ[ i@(ψ[ _ ] _ ∷ _) ] [] ∷ []) u with branch-code i u
... | ih rewrite cof-code i with cof i
...   | c0 = refl
...   | c1 = refl
...   | cω = refl
...   | cΩ k rewrite ih = refl
branch-code (ψ[ i ] a@(ψ[ _ ] _ ∷ _) ∷ []) u with branch-code a u
... | ih rewrite cof-code a with cof a
...   | c0 = refl
...   | c1 = refl
...   | cω = refl
...   | cΩ k rewrite cut k i with cmp (suc k) i
...     | lt rewrite ih = refl
...     | eq rewrite ih = refl
...     | gt = refl

γ-code : ∀ a k n → O.γT (code a) (code k) n ≡ code (γ a k n)
γ-code a k zero = refl
γ-code a k (Nat.suc n) rewrite γ-code a k n | branch-code a (γ a k n) = refl

fs-code : ∀ t n → O.fsn (code t) n ≡ code (fs t n)
fs-code [] n = refl
fs-code (ψ[ i ] a ∷ r@(ψ[ _ ] _ ∷ _)) n =
  cong (O.ψ (code i) (code a) L.∷_) (fs-code r n)
fs-code (ψ[ [] ] [] ∷ []) n = refl
fs-code (ψ[ i@(ψ[ _ ] _ ∷ _) ] [] ∷ []) n with fs-code i n
... | ih rewrite cof-code i with cof i
...   | c0 = refl
...   | c1 = nat-code n
...   | cω rewrite ih = refl
...   | cΩ k rewrite nat-code n | branch-code i (repeat [] [] n) = refl
fs-code (ψ[ i ] a@(ψ[ _ ] _ ∷ _) ∷ []) n with fs-code a n
... | ih rewrite cof-code a with cof a
...   | c0 = refl
...   | c1 rewrite pred-code a = repeat-code i (pred a) n
...   | cω rewrite ih = refl
...   | cΩ k rewrite cut k i with cmp (suc k) i
...     | lt rewrite nat-code n | branch-code a (repeat [] [] n) = refl
...     | eq rewrite nat-code n | branch-code a (repeat [] [] n) = refl
...     | gt rewrite γ-code a k n | branch-code a (γ a k n) = refl

tower-code : ∀ n → O.ΩTower n ≡ code (tower n)
tower-code zero = refl
tower-code (Nat.suc n) rewrite tower-code n = refl

ψ₀-tower-code : ∀ n → O.EBOψ n ≡ code (ψ₀ Λ[ n ])
ψ₀-tower-code n rewrite tower-code n = refl
