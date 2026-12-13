# A notation system for the extended Buchholz ordinal

We want to unfold each finite expression $r_n=\psi_0(\Lambda[n])$ into a countably branching tree.
Computing the next branch is a matter of syntax. Knowing that the unfolding is well founded requires a derivation.
This file specifies both the syntax and the type of derivation used in the [comparison theorem](Statement.lagda.md).

```agda
{-# OPTIONS --safe --without-K #-}
module EBO.Notation where

open import Data.Nat.Base as Nat using (ℕ; zero)
open import Data.Nat.GeneralisedArithmetic using () renaming (fold to iterate)
open import Relation.Binary.PropositionalEquality using (_≡_)
```

## Finite sums

Read `ψ[ i ] a ∷ r` as $\psi_i(a)+r$. Each of the subscript, argument and remaining sum is itself a term.
The empty sum is zero, so the term algebra is the initial algebra for $X\mapsto 1+X^3$.
Its constructors impose no normal form condition.

Write $\Omega_i=\psi_i(0)$ and $1=\Omega_0$. The operations `suc` and `pred` append a final $1$
and remove one when present. The term `repeat i a n` is the sum of $n$ copies of $\psi_i(a)$.
Comparison is lexicographic in $i,a,r$, with the empty sum least.

The proofs use lists of principal terms to split sums at arbitrary places.
[Encoding](Notation/Encoding.agda) gives inverse translations and proves that the operations agree.

```agda
infixr 5 ψ[_]_∷_
data Term : Set where
  [] : Term
  ψ[_]_∷_ : Term → Term → Term → Term

Ω : Term → Term
Ω i = ψ[ i ] [] ∷ []

repeat : Term → Term → ℕ → Term
repeat i a zero    = []
repeat i a (Nat.suc n) = ψ[ i ] a ∷ repeat i a n

suc pred : Term → Term
suc [] = Ω []
suc (ψ[ i ] a ∷ r) = ψ[ i ] a ∷ suc r
pred [] = []
pred (ψ[ i ] a ∷ r@(ψ[ _ ] _ ∷ _)) = ψ[ i ] a ∷ pred r
pred (ψ[ [] ] [] ∷ []) = []
pred (ψ[ i ] a ∷ []) = ψ[ i ] a ∷ []

data Cmp : Set where lt eq gt : Cmp

infixr 6 _then_
_then_ : Cmp → Cmp → Cmp
eq then c = c
c  then _ = c

cmp : Term → Term → Cmp
cmp [] [] = eq
cmp [] _  = lt
cmp _  [] = gt
cmp (ψ[ i ] a ∷ r) (ψ[ j ] b ∷ s) = cmp i j then cmp a b then cmp r s
```

## Which indices can a term accept?

The formal cofinality `cof` distinguishes zero, successor, countable limit and the larger arities `cΩ k`,
representing $\Omega_{k+1}$. A nonempty sum inherits the cofinality of its last summand.
For an argument $a$ of cofinality $\Omega_{k+1}$, the collapse $\psi_i(a)$ retains this arity
when $k+1\leq i$. Otherwise it has countable cofinality.

```agda
data Cof : Set where
  c0 c1 cω : Cof
  cΩ : Term → Cof

cof : Term → Cof
cof [] = c0
cof (ψ[ _ ] _ ∷ r@(ψ[ _ ] _ ∷ _)) = cof r
cof (ψ[ i ] a@(ψ[ _ ] _ ∷ _) ∷ []) with cof a
... | cΩ k with cmp (suc k) i
...   | gt = cω
...   | _  = cΩ k
cof (ψ[ i ] a@(ψ[ _ ] _ ∷ _) ∷ []) | _ = cω
cof (ψ[ [] ] [] ∷ []) = c1
cof (ψ[ i ] [] ∷ []) with cof i
... | c1 = cΩ (pred i)
... | c  = c
```

Write $a[u]$ for `branch a u`, with both $a$ and $u$ terms. For instance, $\Omega_{k+1}[u]=u$.
When passing from this kind of indexing to a countable sequence, we need a term to use at each natural number.
Start with $\Omega_k$, take a branch of $a$, and collapse it at $k$ to get the next index.

$$
\gamma_0=\Omega_k,\qquad \gamma_{n+1}=\psi_k(a[\gamma_n]).
$$

```agda
branch : Term → Term → Term
branch [] u = []
branch (ψ[ i ] a ∷ r@(ψ[ _ ] _ ∷ _)) u = ψ[ i ] a ∷ branch r u
branch (ψ[ i ] a@(ψ[ _ ] _ ∷ _) ∷ []) u with cof a | branch a u
... | cΩ k | v with cmp (suc k) i
...   | gt = ψ[ i ] a ∷ []
...   | _  = ψ[ i ] v ∷ []
branch (ψ[ i ] a@(ψ[ _ ] _ ∷ _) ∷ []) u | _ | _ = ψ[ i ] a ∷ []
branch (ψ[ [] ] [] ∷ []) u = []
branch (ψ[ i ] [] ∷ []) u with cof i
... | c1   = u
... | cΩ _ = Ω (branch i u)
... | _    = Ω i

γ : Term → Term → ℕ → Term
γ a k zero    = Ω k
γ a k (Nat.suc n) = ψ[ k ] branch a (γ a k n) ∷ []
```

The countable sequence `fs` uses $\psi_i(a[\gamma_n])$ in the case just described.
For $\psi_i(b+1)$ it gives the sum of $n$ copies of $\psi_i(b)$.
In particular the first tower term after collapse, $\psi_0(1)$, has sequence $0,1,2,\ldots$.

Both `branch` and `fs` are total operations on raw terms.
The unfolding below uses `fs` only at countable limits.

```agda
fs : Term → ℕ → Term
fs [] n = []
fs (ψ[ i ] a ∷ r@(ψ[ _ ] _ ∷ _)) n = ψ[ i ] a ∷ fs r n
fs (ψ[ i ] a@(ψ[ _ ] _ ∷ _) ∷ []) n with cof a | fs a n
... | c0   | _ = []
... | c1   | _ = repeat i (pred a) n
... | cω   | b = ψ[ i ] b ∷ []
... | cΩ k | _ with cmp (suc k) i
...   | gt = ψ[ i ] branch a (γ a k n) ∷ []
...   | _  = ψ[ i ] branch a (repeat [] [] n) ∷ []
fs (ψ[ [] ] [] ∷ []) n = []
fs (ψ[ i ] [] ∷ []) n with cof i
... | c0   = []
... | cω   = Ω (fs i n)
... | cΩ _ = Ω (branch i (repeat [] [] n))
... | c1   = repeat [] [] n
```

## The tower and its well-founded unfolding

The finite terms represent successive approximations to $\Lambda$.

$$
a_0=1,\qquad a_{n+1}=\Omega_{a_n},\qquad r_n=\psi_0(a_n).
$$

Here `Λ[ n ]` denotes $a_n$. The limit of the tower itself lies outside the finite term algebra.

A derivation of `HC t` witnesses hereditary countability. At zero it ends, at a successor it continues
with the predecessor, and at a countable limit it supplies a derivation for every term of the fundamental sequence.
There is no rule for `cΩ k`. Since `HC` is inductive, these derivations are well founded.

`CollapsedTowerHC` asks for a derivation at each $r_n$.
[WellFoundedness](WellFoundedness.agda) constructs one such family.

```agda
tower : ℕ → Term
tower = iterate (Ω []) Ω
syntax tower n = Λ[ n ]

ψ₀ : Term → Term
ψ₀ a = ψ[ [] ] a ∷ []

data HC (t : Term) : Set where
  h0 : cof t ≡ c0 → HC t
  h1 : cof t ≡ c1 → HC (pred t) → HC t
  hω : cof t ≡ cω → (∀ n → HC (fs t n)) → HC t

CollapsedTowerHC : Set
CollapsedTowerHC = ∀ n → HC (ψ₀ Λ[ n ])
```
