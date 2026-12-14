# Two presentations of the extended Buchholz ordinal

The [closed tree](Tree.lagda.md) is already available for computation.
The [notation](Notation.lagda.md) presents a sequence of finite terms $r_n=\psi_0(\Lambda[n])$.
We compare them by interpreting both in the same type of Brouwer trees.

To audit the ordinal claim, read these two definitions and the interpretation and order below.
The type `Bounds` fixes both sides of the comparison before any proof is imported.
The [proof](Proof.agda) must supply a witness and establish both inequalities for every witness.

```agda
{-# OPTIONS --safe --without-K #-}
module EBO.Statement where

open import EBO.Tree as Tree using (Ord; fold; algebra)
open import EBO.Notation using (HC; h0; h1; hω; CollapsedTowerHC)
import Data.Nat.Base as Nat
```

## A common type of trees

Let $B$ be the type of well-founded trees for $X\mapsto 1+X+X^{\mathbb N}$.
Its three constructors give zero, successor and countable limit.
Every sequence is allowed, even a constant one.

The fold `realiseTree` forgets the step proofs of a countable tree.
Its branches are indexed by finite trees. To obtain the branch at a standard natural number $n$,
we evaluate the family at $S^n(0)$. The [finite-tree isomorphism](Tree/Naturals.lagda.md)
proves that this enumerates each argument exactly once.

```agda
data BrouwerTree : Set where
  zero : BrouwerTree
  suc  : BrouwerTree → BrouwerTree
  lim  : (Nat.ℕ → BrouwerTree) → BrouwerTree

realiseTree : Ord Tree.zero → BrouwerTree
realiseTree = fold (algebra zero suc λ f → lim λ n → f (Tree.BigNumber.fromStandard n))
```

The three rules of `HC` match the same constructors. The map `realiseTerm` reads a derivation as a tree.
Given a family $h$ of derivations for the terms $r_n$, take the limit of their trees.
Write $R(h)$ for this interpretation `realiseNotation h`.

```agda
realiseTerm : ∀ {t} → HC t → BrouwerTree
realiseTerm (h0 _)   = zero
realiseTerm (h1 _ p) = suc (realiseTerm p)
realiseTerm (hω _ f) = lim λ n → realiseTerm (f n)

realiseNotation : CollapsedTowerHC → BrouwerTree
realiseNotation h = lim λ n → realiseTerm (h n)
```

## Comparing ordinal values

The first two rules make zero least and successor monotone.
The last two make a limit the least upper bound of its branches.
In particular two different sequences can yield limits that bound each other.

```agda
infix 4 _≼_
data _≼_ : BrouwerTree → BrouwerTree → Set where
  z≼  : ∀ {y} → zero ≼ y
  s≼s : ∀ {x y} → x ≼ y → suc x ≼ suc y
  ≼l  : ∀ {x f} n → x ≼ f n → x ≼ lim f
  l≼  : ∀ {f y} → (∀ n → f n ≼ y) → lim f ≼ y
```

## The theorem

For a tree $b$, `BoundsFor b` packages a witness and the two comparisons below.
We take $b$ to be `realiseTree (Tree.ψ₀ Tree.Λ)`. There exists a family $h$ of derivations for the terms $r_n$.
For **every** such family we have

$$
R(h)\preceq b\qquad\text{and}\qquad b\preceq R(h).
$$

Quantifying over $h$ makes the conclusion independent of which derivations we choose.
There is no need to identify the derivations or the fundamental sequences.
In fact the first branch on each side represents $\omega$, with its sequence starting at zero in $R(h)$ and at one in $b$.

[Proof](Proof.agda) assembles the three fields from [well-foundedness](WellFoundedness.agda),
the [lower bound](LowerBound.agda) and the [upper bound](UpperBound.agda).

```agda
record BoundsFor (b : BrouwerTree) : Set where
  field
    witness : CollapsedTowerHC
    lower   : ∀ h → realiseNotation h ≼ b
    upper   : ∀ h → b ≼ realiseNotation h

Bounds : Set
Bounds = BoundsFor (realiseTree (Tree.ψ₀ Tree.Λ))
```
