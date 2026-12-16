# Finite trees and natural numbers

The finite trees of [EBO.Tree](../Tree.lagda.md) have only zero and successor.
Count their successor nodes to obtain a standard natural number.
The inverse is the same map that interprets numerals in the closed term.
The [comparison](../Statement.lagda.md) uses this map to enumerate the branches of a countable limit.
The [lower bound](../LowerBound.agda) uses `from-to` below to recover any given branch.

At a successor the domain is a singleton. The unique branch determines its family by definitional equality,
so the two inverse laws require no function extensionality.

```agda
{-# OPTIONS --safe --without-K #-}
module EBO.Tree.Naturals where

open import EBO.Tree
open BigNumber using (fromStandard; numeral; Number; tt)
import Data.Nat.Literals as Lit
open import Data.Maybe.Base using (nothing)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_↔_; mk↔ₛ′)
import Data.Nat.Properties as NatProps
import Data.Nat.Base as Nat
import Data.Nat.GeneralisedArithmetic as Arithmetic
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans; subst)

toStandard : ℕ → Nat.ℕ
toStandard = iterate Nat.zero Nat.suc

to-from : ∀ n → toStandard (fromStandard n) ≡ n
to-from Nat.zero = refl
to-from (Nat.suc n) = cong Nat.suc (to-from n)

from-to : ∀ n → fromStandard (toStandard n) ≡ n
from-to nothing = refl
from-to (sup 𝟏 f _) = cong S (from-to (f tt))

ℕ≅Nat : ℕ ↔ Nat.ℕ
ℕ≅Nat = mk↔ₛ′ toStandard fromStandard to-from from-to

ω-domain : ⟦ ω ⟧ ≡ ℕ
ω-domain = refl
```

## Addition and strict order

Left addition carries the step from zero to one to a step from any tree to its successor.
On finite trees these steps and transitivity recover the full strict order.

```agda
toStandard-+ : ∀ x y → toStandard (x + y) ≡ toStandard x Nat.+ toStandard y
toStandard-+ x nothing = sym (NatProps.+-identityʳ (toStandard x))
toStandard-+ x (sup 𝟏 f _) = trans (cong Nat.suc (toStandard-+ x (f tt)))
                                  (sym (NatProps.+-suc (toStandard x) (toStandard (f tt))))

step→< : ∀ {x y : ℕ} → x ↝ y → toStandard x Nat.< toStandard y
step→< (zero↝ (sup⁺ 𝟏 f _)) = Nat.s≤s Nat.z≤n
step→< (+-mono x {y} {z} a) rewrite toStandard-+ x y | toStandard-+ x z =
  NatProps.+-monoʳ-< (toStandard x) (step→< a)
step→< (↝-trans a b) = NatProps.<-trans (step→< a) (step→< b)

step-S : ∀ {I E domains liftSteps} (x : Tree {I} {E} {domains} {liftSteps}) → x ↝ S x
step-S x = +-mono x (zero↝ (S⁺ nothing))

toStandard-injective : ∀ {x y} → toStandard x ≡ toStandard y → x ≡ y
toStandard-injective {x} {y} e = trans (sym (from-to x)) (trans (cong fromStandard e) (from-to y))

<→step : ∀ x y → toStandard x Nat.< toStandard y → x ↝ y
<→step x (sup 𝟏 f _) a with NatProps.m<1+n⇒m<n∨m≡n a
... | inj₁ b = ↝-trans (<→step x (f tt) b) (step-S (f tt))
... | inj₂ e = subst (λ z → z ↝ S (f tt)) (sym (toStandard-injective e)) (step-S (f tt))
```

## Iteration and the fast-growing hierarchy

Changing the representation of the iteration count preserves iteration, in particular the tower.
Changing both the argument and the result transports the tree hierarchy to functions on standard naturals.
The three equations below hold for every countable tree of the indicated form.

```agda
iterate-fold : ∀ {A : Set} (z : A) s n → iterate z s n ≡ Arithmetic.fold z s (toStandard n)
iterate-fold z s nothing = refl
iterate-fold z s (sup 𝟏 f _) = cong s (iterate-fold z s (f tt))

tower-fold : ∀ n → tower (fromStandard n) ≡ Arithmetic.fold zero towerStep n
tower-fold n = trans (iterate-fold zero towerStep (fromStandard n)) (cong (Arithmetic.fold zero towerStep) (to-from n))

interpret : (ℕ → ℕ) → Nat.ℕ → Nat.ℕ
interpret f n = toStandard (f (fromStandard n))

iterate-law : ∀ x f n →
  toStandard (iterate x f (fromStandard n)) ≡ Arithmetic.fold (toStandard x) (interpret f) n
iterate-law x f Nat.zero = refl
iterate-law x f (Nat.suc n) =
  trans (cong (λ y → toStandard (f y)) (sym (from-to (iterate x f (fromStandard n)))))
        (cong (interpret f) (iterate-law x f n))

F : Ord zero → Nat.ℕ → Nat.ℕ
F α = interpret (FGH α)

F-zero : ∀ n → F nothing n ≡ Nat.suc n
F-zero n = cong Nat.suc (to-from n)

F-suc : ∀ f .a n → F (sup 𝟏 f a) n ≡ Arithmetic.fold n (F (f tt)) n
F-suc f a n = trans (iterate-law (fromStandard n) (FGH (f tt)) n)
                    (cong (λ m → Arithmetic.fold m (F (f tt)) n) (to-from n))

F-limit : ∀ (f : ℕ → Ord zero) .{a} n → F (sup ω f a) n ≡ F (f (fromStandard n)) n
F-limit f n = refl
```

## Evaluation at 99

The two occurrences of $99$ in the first equation have different types.
The second equation applies to any countable tree, so we can specialize it at the closed tree
without evaluating the resulting number.

```agda
private
  instance
    natural : Number Nat.ℕ
    natural = Lit.number

open BigNumber using (fromNat)

literal : toStandard 99 ≡ 99
literal = refl

evaluate : ∀ α → toStandard (FGH α 99) ≡ F α 99
evaluate α = refl

big-value = evaluate (ψ₀ Λ)
```
