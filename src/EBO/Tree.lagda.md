# From a tower of subscripts to a single countable tree

The tree $\Omega(1)$ has a branch for every tree at level zero. How can we use the same family of trees to **index a new level**?
We let a tree act on a subscript. This gives the tower `tower`, its limit $\Lambda$, and the tree $\Omega(\Lambda)$.
Collapsing this tree to level zero gives the closed term `ψ₀ Λ`. This file defines the entire computation, including `big`.

```agda
{-# OPTIONS --safe --without-K --lossy-unification --cubical-compatible --guardedness --hidden-argument-puns #-}
module EBO.Tree where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Nat.GeneralisedArithmetic using () renaming (fold to iterate)
open import Data.Maybe.Base using (Maybe; just; nothing)

open import Data.Container.Core renaming (⟦_⟧ to ⟦_⟧ᶜ)
open import Data.Container.Morphism using (_∘_) renaming (id to id⇒)
open import Function.Base using (id)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
```

## What a level needs

A higher limit has two pieces of data. A *shape* specifies which kind of limit to take.
A *position* at that shape selects a branch. Together they form a container $A\mathbin{\triangleright}P$,
whose extension at $X$ is $\sum_{a:A}(P(a)\to X)$.

We can define the trees at a level before deciding how to name the levels.
A `SignatureTree` supplies the higher limits at its root and a family of component signatures.
We single out zero twice. Adjoining it to the positions of `higherLimits⁺` gives a distinguished index for each higher limit.
Adjoining it to `Tree⁺ S` gives `Tree S`.

The last constructor of `Tree⁺` keeps a positive tree at its original component and records a prefix at the current level.
In $x+{\uparrow}_c y$, only $x$ belongs to the current level.

```agda
record SignatureTree : Set₁ where
  inductive
  field
    higherLimits⁺ : Container 0ℓ 0ℓ
    arity         : Set
    _[_]          : arity → SignatureTree
  higherLimits : Container 0ℓ 0ℓ
  higherLimits = Shape higherLimits⁺ ▷ λ p → Maybe (Position higherLimits⁺ p)
open SignatureTree

mutual
  Tree : SignatureTree → Set
  Tree S = Maybe (Tree⁺ S)

  data Tree⁺ (S : SignatureTree) : Set where
    suc     : Tree S → Tree⁺ S
    lim     : (f : ℕ → Tree S) → .(∀ n → f n ↝ f (suc n)) → Tree⁺ S
    limᵢ    : ⟦ higherLimits S ⟧ᶜ (Tree S) → Tree⁺ S
    _+↑[_]_ : Tree S → (c : arity S) → Tree⁺ (S [ c ]) → Tree⁺ S
```

### Which sequences can form a limit?

A countable limit requires a step $f(n)\leadsto f(n+1)$ at each $n$. The evidence is irrelevant to computation.
The step relation is generated together with the trees. Every branch of a countable limit steps into the limit.
For a higher limit the corresponding rule uses the distinguished branch at zero.

```agda
  data _↝_ {S : SignatureTree} : Tree S → Tree S → Set where
    z↝      : (y : Tree⁺ S) → nothing ↝ just y
    +-mono  : (x : Tree S) {y z : Tree S} → y ↝ z → (x + y) ↝ (x + z)
    ↝lim    : ∀ {f} .{a} n → f n ↝ just (lim f a)
    ↝limᵢ   : ∀ {p g} → g nothing ↝ just (limᵢ (p , g))
    +↑↝+↑   : ∀ {c y′ y} → just y′ ↝ just y → just (nothing +↑[ c ] y′) ↝ just (nothing +↑[ c ] y)
    ↝-trans : ∀ {x y z} → x ↝ y → y ↝ z → x ↝ z
```

### Addition and countable sums

The sum $x+y$ substitutes $x$ for the zero leaves of $y$ at the current level.
In particular, $x+(y+{\uparrow}_c w)=(x+y)+{\uparrow}_c w$. The component $w$ stays intact.

A sequence of positive trees $F(n)$ need not come with steps. Its partial sums always do.
The step from zero to $F(n+1)$, prefixed by the current sum $s_n$, gives $s_n\leadsto s_n+F(n+1)$.
Thus `Σω F` is available for any such $F$. Its branch at zero is already $F(0)$.

```agda
  _+_ : ∀ {S} → Tree S → Tree S → Tree S
  _+⁺_ : ∀ {S} → Tree S → Tree⁺ S → Tree⁺ S

  x + nothing           = x
  x + just y            = just (x +⁺ y)
  x +⁺ suc y            = suc (x + y)
  x +⁺ lim f a          = lim (λ n → x + f n) (λ n → +-mono x (a n))
  x +⁺ limᵢ (p , g)     = limᵢ (p , λ z → x + g z)
  x +⁺ (y +↑[ c ] w)    = (x + y) +↑[ c ] w

partialSum : ∀ {S} → (ℕ → Tree S) → ℕ → Tree S
partialSum F zero    = F zero
partialSum F (suc n) = partialSum F n + F (suc n)

Σω : ∀ {S} → (ℕ → Tree⁺ S) → Tree⁺ S
Σω F = lim (partialSum λ n → just (F n)) (λ n → +-mono _ (z↝ (F (suc n))))
```

## Subscripts and occurrences

We now generate the subscripts $i$ and compute their signatures by induction and recursion together.
Once we have $k$, its trees $\mathrm{Ord}(k)$ may themselves index the components of a new subscript.

| Index type | Subscript | Agda |
|---|---|---|
| empty | zero | `zero` |
| singleton | successor | `sup 𝟏` |
| $\mathbb N$ | countable limit | `sup ω` |
| $\mathrm{Ord}(k)$ | tree-indexed limit | `sup (ord k)` |

The name `sup` follows the convention for W-types. The construction uses no order comparison.
A separate constructor for zero gives a unique empty case without function extensionality.

A strict occurrence in `sup s h` is a nonempty path. Its first step selects $h(c)$ or, if `s` is `ord k`, the subscript $k$ used for indexing.
For example, in `sup (ord zero) (λ _ → zero)` we can reach zero through the index type and also through every component.
`Occurrence≤` allows the empty path as well. Each strict occurrence supplies one shape of higher limit.

```agda
mutual
  data Subscript : Set where
    zero : Subscript
    sup  : (s : Cof) → (⟦ s ⟧ → Subscript) → Subscript

  data Cof : Set where
    𝟏 ω : Cof
    ord : Subscript → Cof

  ⟦_⟧ OccurrenceOfCof : Cof → Set
  ⟦ 𝟏 ⟧     = ⊤
  ⟦ ω ⟧     = ℕ
  ⟦ ord k ⟧ = Ord k

  OccurrenceOfCof (ord k) = Occurrence≤ k
  OccurrenceOfCof _       = ⊥

  Ord Ord⁺ Occurrence≤ Occurrence< : Subscript → Set
  Ord i     = Tree (signatureTree i)
  Ord⁺ i    = Tree⁺ (signatureTree i)

  Occurrence≤ i         = Maybe (Occurrence< i)
  Occurrence< zero      = ⊥
  Occurrence< (sup s h) = OccurrenceOfCof s ⊎ Σ ⟦ s ⟧ λ c → Occurrence≤ (h c)

  signatureTree : Subscript → SignatureTree

  resolve< : (i : Subscript) → Occurrence< i → Σ SignatureTree λ X → Σ Subscript λ j → signatureTree j ≡ X
  resolve< (sup s h)       (inj₂ (c , p)) = resolve≤ (h c) p
  resolve< (sup (ord k) h) (inj₁ p)       = resolve≤ k p

  resolve≤ : (i : Subscript) → Occurrence≤ i → Σ SignatureTree λ X → Σ Subscript λ j → signatureTree j ≡ X
  resolve≤ i nothing  = signatureTree i , i , refl
  resolve≤ i (just p) = resolve< i p

  higherLimits⁺ (signatureTree i) = Occurrence< i ▷ λ p → Tree⁺ (proj₁ (resolve< i p))
  arity (signatureTree zero)      = ⊥
  arity (signatureTree (sup s h)) = ⟦ s ⟧
  signatureTree (sup s h) [ c ] = signatureTree (h c)
```

### Reading a path

Write $\partial p$ for the subscript at the end of $p$. Resolving the path also returns a signature
and a proof that it is the signature of $\partial p$. The map `coe≤` uses this equality to view a tree in
$\mathrm{Ord}(\partial p)$ as a position at $p$. The variants `at<` and `coe<` take a nonempty path.

The collapse will sometimes use a branch value as the next index. To compute such a value at $p$
it needs a positive starting tree at $\partial p$. The family `Starts i` supplies one for each strict occurrence in $i$.

```agda
module _ (i : Subscript) where
  Occurrence<ᶜ Occurrence≤ᶜ : Container 0ℓ 0ℓ
  Occurrence<ᶜ = higherLimits (signatureTree i)
  Occurrence≤ᶜ = Occurrence≤ i ▷ λ p → Tree (proj₁ (resolve≤ i p))

  at≤ : Occurrence≤ i → Subscript
  at≤ p = proj₁ (proj₂ (resolve≤ i p))

  coe≤ : ∀ {p} → Ord (at≤ p) → Position Occurrence≤ᶜ p
  coe≤ {p} = subst Tree (proj₂ (proj₂ (resolve≤ i p)))

  at< : Occurrence< i → Subscript
  at< p = at≤ (just p)
  coe< = λ {p} → coe≤ {just p}

  Starts = (p : Occurrence< i) → Ord⁺ (at< p)
```

## Reading a tree as a subscript

Start at $j$ and read a tree $x$ as instructions for building a subscript. Zero returns $j$,
successor takes a successor, and each limit retains its index type. For a lift, read the prefix first
and start the component at the resulting subscript. We write the result as `j +[ i ] x` for $x\in\mathrm{Ord}(i)$.

At stage $k$ of the construction, every tree over $k$ can now supply a component of a new subscript.
Starting at zero and repeating this operation gives

$$
\tau_0=0,\qquad \tau_{n+1}=\mathsf{sup}_{c:\mathrm{Ord}(\tau_n)}(\tau_n+c),\qquad \Lambda=\mathsf{sup}_n\tau_n.
$$

```agda
_+[_]_ : Subscript → (i : Subscript) → Ord i → Subscript
j +[ i ] nothing                 = j
j +[ i ] just (suc x)            = sup 𝟏 λ _ → j +[ i ] x
j +[ i ] just (lim f _)          = sup ω λ n → j +[ i ] f n
j +[ i ] just (limᵢ (p , g))     = sup (ord (at< i p)) λ z → j +[ i ] g (coe< i z)
j +[ sup s h ] just (x +↑[ c ] y) = (j +[ sup s h ] x) +[ h c ] just y

tower : ℕ → Subscript
tower = iterate zero λ k → sup (ord k) λ c → k +[ k ] c

Λ : Subscript
Λ = sup ω tower
```

## Reading a subscript as a tree

Conversely, each $i$ gives a positive tree $\Omega(i)$ at its own level.
At zero take $1$. At a successor of $k$, lift the successor of each tree over $k$ and take their higher limit.
For every other `sup`, lift the trees of the components and combine them using the original index type.

Why is the required higher limit available? The inclusions `ι-component` and `ι-ord` extend a path
by one step, preserving the positions. In particular `limᵢ⁺` uses the image of the empty path
to form a limit over all trees of the included subscript. At a countable limit `combineByCof` takes a sum,
since the input family has no step condition. Hence $\Omega(\Lambda)$ is the sum of the lifted $\Omega(\tau_n)$.

```agda
ι-component : ∀ {s h} c → Occurrence≤ᶜ (h c) ⇒ Occurrence<ᶜ (sup s h)
ι-component c = (λ t → inj₂ (c , t)) ▷ id

ι-ord : ∀ {k h} → Occurrence≤ᶜ k ⇒ Occurrence<ᶜ (sup (ord k) h)
ι-ord = inj₁ ▷ id

limᵢ⁺ : ∀ {j k} → Occurrence≤ᶜ k ⇒ Occurrence<ᶜ j → (Ord k → Ord⁺ j) → Ord⁺ j
limᵢ⁺ ι g = limᵢ (⟪ ι ⟫ (nothing , λ z → just (g z)))

combineByCof : ∀ {j} s h → Occurrence<ᶜ (sup s h) ⇒ Occurrence<ᶜ j → (⟦ s ⟧ → Ord⁺ j) → Ord⁺ j
combineByCof 𝟏       h ι f = f tt
combineByCof ω       h ι f = Σω f
combineByCof (ord k) h ι f = limᵢ⁺ (ι ∘ ι-ord) f

Ω : (i : Subscript) → Ord⁺ i
Ω zero      = suc nothing
Ω (sup 𝟏 h) = limᵢ⁺ (ι-component tt) λ z → nothing +↑[ tt ] suc z
Ω (sup s h) = combineByCof s h (id⇒ _) λ c → nothing +↑[ c ] Ω (h c)
```

## Collapsing a tree

Write $\psi^F_j(x,\beta)$ for `ψ[ j ] i x F β`. The source $i$ and target $j$ are independent.
The target start $\beta$ gives the value at zero. The starts $F$ at strict occurrences in $i$
will be used for feedback. A successor repeats the preceding value countably often.
A countable limit sums the branch values in order.

```agda
Ω-starts : (i : Subscript) → Starts i
Ω-starts i p = Ω (at< i p)

mutual
  ψ[_] : (j i : Subscript) → Ord i → Starts i → Ord⁺ j → Ord⁺ j
  ψ[ j ] i nothing F β           = β
  ψ[ j ] i (just (suc x)) F β    = Σω λ _ → ψ[ j ] i x F β
  ψ[ j ] i (just (lim f _)) F β  = Σω λ n → ψ[ j ] i (f n) F β
```

### Feedback and a change of index

For a higher limit $(p,g)$ put $k=\partial p$ and write $r_p$ for `coe<` at $p$.
Collapsing a branch to $j$ gives an output. Collapsing it to $k$ supplies a new index.

$$
G(z)=\psi^F_j(g(z),\beta),\qquad z_0=0,\qquad
z_{n+1}=r_p\bigl(\psi^F_k(g(z_n),F(p))\bigr).
$$

The countable sum of the $G(z_n)$ works for every target. We also use the higher limits available at $j$.
Their contribution, `keep`, comes **before** this sum. The order matters.

For $x+{\uparrow}_c y$, first use $x$ to update $\beta$ and the starts for the component $c$.
Then collapse $y$ with those values. [The laws for starts](Tree/Starts.agda) relate this local update
to the simultaneous update of a family of starts at all levels.

```agda
  ψ[ j ] i (just (limᵢ (p , g))) F β =
    let G = λ z → ψ[ j ] i (g z) F β
        next = λ z → coe< i {p} (just (ψ[ i ∣ just p ] i (g z) F (F p)))
    in keep i j (p , G) j (id⇒ _) +⁺ Σω λ n → G (iterate nothing next n)

  ψ[ j ] i@(sup s h) (just (x +↑[ c ] y)) F β =
    let update = λ p → ψ[ i ∣ just p ] i x F (F p)
    in ψ[ j ] (h c) (just y) (λ q → update (shape (ι-component {s} {h} c) (just q))) (ψ[ j ] i x F β)
```

To form a higher limit at a strict occurrence of $m$ in $j$, we need a map $\mathrm{Ord}(m)\to\mathrm{Ord}(k)$.
Use the collapse itself, starting afresh at $\Omega$, and precompose $G$ with the resulting change of index.
This recursive call goes from $m$ to $k$, with $m$ strictly inside $j$ and $k$ strictly inside $i$.
The helper `ψ[ j ∣ p ]` follows a path to the requested target.

`keep` collects the contributions of strict occurrences. On entering a component, `keep⁺` adds
the contribution of that component itself after those of its strict occurrences.
A tree-indexed subscript also contributes through its index type. At zero there is nothing to retain.
Finally `ψ₀ i` collapses $\Omega(i)$ to level zero, using the standard starts throughout the initial call.

```agda
  ψ[_∣_] : ∀ j p i → Ord i → Starts i → Ord⁺ (at≤ j p) → Ord⁺ (at≤ j p)
  ψ[ j ∣ nothing ] i x F                     = ψ[ j ] i x F
  ψ[ sup s h ∣ just (inj₂ (c , p)) ] i x F   = ψ[ h c ∣ p ] i x F
  ψ[ sup (ord k) h ∣ just (inj₁ p) ] i x F   = ψ[ k ∣ p ] i x F

  keep : (i j : Subscript) → ⟦ Occurrence<ᶜ i ⟧ᶜ (Ord⁺ j) → ∀ k → Occurrence<ᶜ k ⇒ Occurrence<ᶜ j → Ord j
  keep i j G zero ι = nothing
  keep i j G (sup s h) ι with combineByCof s h ι (λ c → keep⁺ i j G (h c) (ι ∘ ι-component c))
  keep i j G (sup (ord k) h) ι | x = just x + just (keep⁺ i j G k (ι ∘ ι-ord))
  keep i j G (sup _ h) ι       | x = just x

  keep⁺ : (i j : Subscript) → ⟦ Occurrence<ᶜ i ⟧ᶜ (Ord⁺ j) → ∀ k → Occurrence≤ᶜ k ⇒ Occurrence<ᶜ j → Ord⁺ j
  keep⁺ i j G@(p , g) k ι =
    keep i j G k (ι ∘ (just ▷ id)) +⁺ limᵢ⁺ ι λ z →
      g (coe< i {p} (just (ψ[ i ∣ just p ] k z (Ω-starts k) (Ω-starts i p))))

ψ₀ : Subscript → Ord zero
ψ₀ i = just (ψ[ zero ] i (just (Ω i)) (Ω-starts i) (Ω zero))
```

## The number

At level zero there are no components and no strict occurrences. We can therefore interpret any tree
at this level by giving a point, an endomorphism and a countable operation on a carrier $A$.

For the fast-growing hierarchy take $A=\mathbb N\to\mathbb N$. Interpret zero as successor,
a successor step as $f\mapsto(n\mapsto f^n(n))$, and a limit by the diagonal $n\mapsto f_n(n)$.
The first step of `big` selects branch $99$. The [root equations](Tree/FundamentalSequence.agda)
unfold that branch as a sum of the first hundred collapsed partial sums.

```agda
fold : ∀ {A : Set} → A → (A → A) → ((ℕ → A) → A) → Ord zero → A
fold z s l nothing          = z
fold z s l (just (suc x))   = s (fold z s l x)
fold z s l (just (lim f _)) = l λ n → fold z s l (f n)

FGH : Ord zero → ℕ → ℕ
FGH = fold suc (λ f n → iterate n f n) λ fs n → fs n n

big : ℕ
big = FGH (ψ₀ Λ) 99
```
