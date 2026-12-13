# Two presentations of the extended Buchholz ordinal

The [closed tree](Tree.lagda.md) is already available for computation.
The [notation](Notation.lagda.md) presents a sequence of finite terms $r_n=\psi_0(\Lambda[n])$.
We compare them by interpreting both in the same type of Brouwer trees.

```agda
{-# OPTIONS --safe --without-K #-}
module EBO.Statement where

open import EBO.Tree as Tree using (Subscript; Ord; fold)
open import EBO.Notation using (HC; h0; h1; hω; CollapsedTowerHC)
open import Data.Nat.Base using (ℕ)
```

## A common type of trees

Let $B$ be the type of well-founded trees for $X\mapsto 1+X+X^{\mathbb N}$.
Its three constructors give zero, successor and countable limit.
Every sequence is allowed, even a constant one.

The fold `realiseTree` forgets the step proofs carried by a tree at level zero.
It preserves the branches and their indices.

```agda
data BrouwerTree : Set where
  zero : BrouwerTree
  suc  : BrouwerTree → BrouwerTree
  lim  : (ℕ → BrouwerTree) → BrouwerTree

realiseTree : Ord Subscript.zero → BrouwerTree
realiseTree = fold zero suc lim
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

Let $b$ denote `realiseTree (Tree.ψ₀ Tree.Λ)`. There exists a family $h$ of derivations for the terms $r_n$.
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
record Bounds : Set where
  field
    witness : CollapsedTowerHC
    lower   : ∀ h → realiseNotation h ≼ realiseTree (Tree.ψ₀ Tree.Λ)
    upper   : ∀ h → realiseTree (Tree.ψ₀ Tree.Λ) ≼ realiseNotation h
```
