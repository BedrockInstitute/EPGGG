# From finite trees to the extended Buchholz ordinal

Zero and successor generate the finite trees, our natural numbers $\mathbb N$.
The first ordinal level $T_0$ also admits limits of sequences indexed by finite trees,
with a structural step between consecutive terms. Each successor level $T_{i+1}$
retains the previous domains and adds $T_i$ itself. The same construction
also produces the trees used as subscripts.

The result is the closed tree `ψ₀ Λ`. The [comparison theorem](Statement.lagda.md)
identifies its ordinal value with $\psi_0(\Lambda)$. One last fold turns the tree
into a function $\mathbb N\to\mathbb N$. Evaluating it at $99$ gives a finite tree.

```agda
{-# OPTIONS --safe --without-K --lossy-unification #-}
module EBO.Tree where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_) renaming (proj₁ to π₁; proj₂ to π₂)
open import Data.Maybe.Base as M using (Maybe; just; nothing)

open import Data.Container.Core renaming (⟦_⟧ to ⟦_⟧ᶜ)
import Data.Container.Combinator as C
open import Data.Container.Morphism using (_∘_) renaming (id to id⇒)
open import Function.Base using (id; _∘′_; _∋_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
```

## One family of trees

Each nonzero tree has a root shape and a family of immediate subtrees.
A successor has one branch. A lifted summand also has one branch, its prefix,
and carries a positive tree from a child level in the container $E$.
A limit has a label in $I$. Where limits are available, `ω` denotes a countable
limit and `higher p` selects a whole level of trees as its domain.

A limit label determines a triple $(P,X,R)$. The shapes of $P$ are paths to available
levels. The positive arguments $X$ form the full domain $1+X$ once we adjoin zero.
The relation $R$ specifies which pairs of arguments must give a structural step
between the corresponding branches. A countable limit in $T_i$ requires a step
from branch $n$ to branch $n+1$. For a higher limit at a path $p$, $X$ is the
set of positions of $P$ at $p$ and $R$ is empty.

`Domain Maybe` stores $X$ and `Domain id` stores the full domain.
`Arity` requests this information only for limits. It supplies the singleton
domain for both unary shapes. The separate relation `liftSteps` specifies
which steps lifting must preserve.

```agda
data NodeShape (I : Set) (E : Container 0ℓ 0ℓ) : Set where
  𝟏      : NodeShape I E
  limit  : I → NodeShape I E
  lifted : (c : Shape E) → Position E c → NodeShape I E

pattern ω = limit nothing
pattern higher p = limit (just p)

Relations = λ (C : Container 0ℓ 0ℓ) → ∀ c → Position C c → Position C c → Set
∅ = Container 0ℓ 0ℓ ∋ C.const ⊥
Domain = λ (T : Set → Set) → Container 0ℓ 0ℓ × Σ Set λ X → T X → T X → Set
fromPath = λ (P : Container 0ℓ 0ℓ) p → Domain Maybe ∋ (P , Position P p , λ _ _ → ⊥)

Arity : ∀ {I E} → NodeShape I E → Σ Set λ H → (H → Domain Maybe) → Domain id
Arity (limit i) = ⊤ , λ d → let P , X , R = d tt in P , Maybe X , R
Arity _         = ⊥ , λ _ → ∅ , ⊤ , λ _ _ → ⊥

Domains = λ I E → (s : NodeShape I E) → π₁ (Arity s) → Domain Maybe
```

A tree is either zero or positive. Positive trees have one constructor, `sup⁺`.
The proof that the branches satisfy the step condition is irrelevant to computation.

```agda
module _ {I E} {domains : Domains I E} {liftSteps : Relations E} where
  mutual
    Tree : Set
    Tree = Maybe Tree⁺

    data Tree⁺ : Set where
      sup⁺ : ∀ s → let _ , X , R = π₂ (Arity s) (domains s) in
             (f : X → Tree) → .(∀ c d → R c d → f c ↝ f d) → Tree⁺

    pattern sup s h a = just (sup⁺ s h a)

    S⁺ = λ (x : Tree) → sup⁺ 𝟏 (λ _ → x) λ _ _ ()
    S = just ∘′ S⁺
    ↑[_]_ : (c : Shape E) → Position E c → Tree⁺
    ↑[ c ] y = sup⁺ (lifted c y) (λ _ → nothing) λ _ _ ()
```

Write $x\prec y$ for a structural step. Zero steps to every positive tree.
The rule `↝limit` admits a direct step from branch $z$ to its limit given a proof of
$\mathrm{Shape}(P)\to (z=0)$. For countable limits $P$ has no shapes, so every
branch qualifies. For higher limits the chosen path provides a shape, so the
rule applies precisely to the zero branch. Left addition and lifting preserve
steps, and steps compose.

```agda
    data _↝_ : Tree → Tree → Set where
      zero↝       : (y : Tree⁺) → nothing ↝ just y
      +-mono      : ∀ x {y z} → y ↝ z → (x + y) ↝ (x + z)
      ↝limit      : ∀ {i f} .{a} n → (Shape (π₁ (domains (limit i) tt)) → n ≡ nothing) → f n ↝ sup (limit i) f a
      lift-step   : ∀ {c y z} → liftSteps c y z → just (↑[ c ] y) ↝ just (↑[ c ] z)
      ↝-trans     : ∀ {x y z} → x ↝ y → y ↝ z → x ↝ z
```

Left addition replaces the zero leaves at the current level. In particular,
$w+(x+\iota_c y)=(w+x)+\iota_c y$. The summand $y$ belongs to the child level and remains unchanged.

```agda
    _+_ : Tree → Tree → Tree
    _+⁺_ : Tree → Tree⁺ → Tree⁺
    x + nothing     = x
    x + just y      = just (x +⁺ y)
    x +⁺ sup⁺ s f a = sup⁺ s (λ c → x + f c) (λ c d e → +-mono x (a c d e))
```

## Natural numbers

With the label type $I$ and the lifting container $E$ empty, a positive tree can only be a successor.
Recursion on the unique branch gives primitive recursion and hence iteration.
The [isomorphism with standard naturals](Tree/Naturals.lagda.md) also identifies addition and strict order.

All subsequent trees admit the shape $\omega$, with these finite trees as its domain.
At any level $T_i$ the higher domains and the sequence condition depend only on the path container $P$.
The lifting container $E$ does not enter their definition.

```agda
Finite⁺ = Tree⁺ {domains = Domains ⊥ ∅ ∋ λ { 𝟏 () }} {liftSteps = λ ()}
ℕ = Maybe Finite⁺

rec : ∀ {A : Set} → A → (ℕ → A → A) → ℕ → A
rec z s nothing = z
rec z s (sup 𝟏 f _) = s (f tt) (rec z s (f tt))

iterate = λ {A : Set} z (s : A → A) → rec z (λ _ → s)

domainsAt : ∀ {E} P → Domains (Maybe (Shape P)) E
domainsAt P (limit w) _ = M.maybe′ (fromPath P) (∅ , Finite⁺ , λ n m → S n ≡ m) w
```

## Trees as subscripts

Write $T_\infty$ (`Ord∞`) for the trees that may serve as subscripts. For each $i\in T_\infty$,
the type $T_i$ (`Ord i`) is the domain of a higher limit labelled by $i$ in $T_\infty$.
Thus the two equations for domains are

$$
\llbracket\omega\rrbracket=\mathbb N,\qquad
\llbracket\mathrm{higher}_\infty(i)\rrbracket=T_i.
$$

The definition is inductive-recursive. A subscript specifies the domains available at its level,
and those domains in turn support the formation of further subscripts.
The private type $\mu$ makes this recursion explicit in Agda. Its sole constructor
`roll` carries just the subscript $k$. The pattern `higher∞ k` hides this constructor.

```agda
mutual
  private
    data μ : Set where
      roll : Ord∞ → μ

  pattern higher∞ k = higher (roll k)
  domains∞ : Domains (Maybe μ) ∅
  ⟦_⟧ = λ s → let _ , X , _ = π₂ (Arity s) (domains∞ s) in X
  Ord∞ : Set
  Ord∞ = Tree {domains = domains∞} {liftSteps = λ ()}
  Ord = λ (i : Ord∞) → ⟦ higher∞ i ⟧

  pattern zero = nothing

  Ord⁺ : Ord∞ → Set
  signature : Ord∞ → Container 0ℓ 0ℓ × Σ (Container 0ℓ 0ℓ) Relations
  NonemptyPaths = λ i → π₁ (signature i)
  Branches = λ i → π₁ (π₂ (signature i))
  Paths : Ord∞ → Container 0ℓ 0ℓ

  Paths i = Maybe (Shape (NonemptyPaths i)) ▷ M.maybe′ (Position (NonemptyPaths i)) (Ord⁺ i)
```

A path from $i$ selects a level. The empty path selects $i$ itself.
For a higher limit in $T_\infty$, choose any $k$ and take the empty path in $P=\mathrm{Paths}(k)$.
For a higher limit in $T_i$, take a path $p$ in $P=\mathrm{NonemptyPaths}(i)$.
Here $P$ contains all nonempty paths from $i$ and $p$ selects just one of them.
In both cases the selected path determines a domain on which any family is admitted.
Sequences of finite-tree arguments are unrestricted in $T_\infty$. In $T_i$ adjacent terms must form a step.

```agda
  domains∞ (higher∞ k) _ = fromPath (Paths k) nothing
  domains∞ ω           _ = ∅ , Finite⁺ , λ _ _ → ⊥

  Ord⁺ i = let P , E , R = signature i in Tree⁺ {E = E} {domains = domainsAt P} {liftSteps = R}
```

A single recursion on the subscript, `signature`, gives the paths to higher domains, the positive trees
available for lifting, and the steps preserved by lifting. At subscript zero both containers
are empty. The countable limit is already present in every $T_i$.
For a subscript in $T_\infty$, a nonempty path starts either at the subscript of a higher
domain or in a branch. The first summand is $P=\mathrm{Paths}(k)$ for a higher limit and
empty otherwise. The other summand runs over all branches and supports lifting.
The two inclusions are `viaDomain` and `viaBranch c` below. In each case positions are preserved.

```agda
  signature zero = ∅ , ∅ , λ _ _ _ → ⊥
  signature (sup s h _) = let P , X , _ = π₂ (Arity s) (domains∞ s) in
    (P C.⊎ C.Σ X (λ c → Paths (h c))) , (X ▷ λ c → Ord⁺ (h c)) , λ _ y z → just y ↝ just z
```

## Countable sums and endpoints

For positive $a_n$ the partial sums satisfy $s_n=s_n+0\prec s_n+a_{n+1}=s_{n+1}$.
Their limit therefore exists at every level. We will use this operation even for constant sequences.

Following a path also provides a map from the positive trees at its endpoint to the positions of the path.
[Occurrences](Tree/Occurrences.agda) constructs the inverse.

```agda
Σω : ∀ {i} → (ℕ → Ord⁺ i) → Ord⁺ i
Σω F = sup⁺ ω (rec (just (F nothing)) λ n x → x + just (F (S n)))
              (λ { n _ refl → +-mono _ (zero↝ (F (S n))) })

pattern viaDomain p = inj₁ p
pattern viaBranch c p = inj₂ (c , p)

endpoint : ∀ i (p : Shape (Paths i)) → Σ Ord∞ λ k → Ord⁺ k → Position (Paths i) p
endpoint i nothing = i , id
endpoint (sup s h _) (just (viaBranch c p)) = endpoint (h c) p
endpoint (sup (higher∞ k) h _) (just (viaDomain p)) = endpoint k p
```

## The tree at each level

Prepending an edge sends paths forward and maps their positions back.
This is the direction needed to reindex a family of branches.

To assemble a family over a subscript, take its unique value, its countable sum or its higher limit,
according to the form of the subscript. For $\Omega(i+1)$ use the new domain $T_i$ itself and lift
the successors $z+1$ for all $z\in T_i$.

```agda
limAlong : ∀ {j k} → Paths k ⇒ NonemptyPaths j → (Ord k → Ord⁺ j) → Ord⁺ j
limAlong (s ▷ p) g = sup⁺ (higher (s nothing)) (just ∘′ g ∘′ M.map p) λ _ _ ()

combineBranches : ∀ {j} s h .{a} → NonemptyPaths (sup s h a) ⇒ NonemptyPaths j → (⟦ s ⟧ → Ord⁺ j) → Ord⁺ j
combineBranches 𝟏           h ι = λ f → f tt
combineBranches ω           h ι = Σω
combineBranches (higher∞ k) h ι = limAlong (ι ∘ (viaDomain ▷ id))

Ω : (i : Ord∞) → Ord⁺ i
Ω zero        = S⁺ nothing
Ω (sup 𝟏 h _) = limAlong (viaBranch tt ▷ id) λ z → ↑[ tt ] S⁺ z
Ω (sup s h _) = combineBranches s h (id⇒ _) λ c → ↑[ c ] Ω (h c)
```

## Three interpretations of a single fold

On $T_0$ an algebra gives the images of zero, successor and countable limit.
Two further interpretations apply on every $T_i$. Translation sends $x\in T_i$ to the subscript $a+_i x$.
Collapse sends it to a positive tree in $T_j$. Its successor rule takes a countable sum.
Even with initial value $1$, the first successor gives $\omega$, so $T_0$ is the first possible target.

Collapse takes an initial value at the target and one at each nonempty path from the source.
The canonical value at a path ending at $k$ is $\Omega(k)$.

```agda
InitialValues = λ i (A : Set) → A × ((p : Shape (NonemptyPaths i)) → Position (NonemptyPaths i) p)

Ω-initial : ∀ i p → Position (NonemptyPaths i) p
Ω-initial i p = let k , ρ = endpoint i (just p) in ρ (Ω k)

data FoldRule : Ord∞ → Ord∞ → (A : Set) → A → (A → A) → ((⟦ ω ⟧ → A) → A) → Set₁ where
  algebra     : ∀ {A} z s l → FoldRule zero zero A z s l
  translation : ∀ i a → FoldRule i zero Ord∞ a S (λ f → sup ω f λ _ _ ())
  collapse    : ∀ i j (U : InitialValues i (Ord⁺ j)) → FoldRule i j (Ord⁺ j) (π₁ U) (λ y → Σω λ _ → y) Σω

fold : ∀ {i j A z s l} → FoldRule i j A z s l → Ord i → A
```

To collapse at a path, descend to its endpoint. Reading a prefix advances both the target value
and all the values assigned to paths in the source.

```agda
collapseAt : ∀ j p i → Ord i → InitialValues i (Position (Paths j) p) → Position (Paths j) p
collapseAt j nothing i x U = fold (collapse i j U) x
collapseAt (sup s h _) (just (viaBranch c p)) = collapseAt (h c) p
collapseAt (sup (higher∞ k) h _) (just (viaDomain p)) = collapseAt k p

advance : ∀ i → Ord i → ∀ j → InitialValues i (Ord⁺ j) → InitialValues i (Ord⁺ j)
advance i x j U@(_ , B) = fold (collapse i j U) x , λ p → collapseAt i (just p) i x (B p , B)
```

For $x+\iota_c y$, first fold $x$. Continue with $y$ at the child level,
using the result as the new initial value. A map from paths at the child level to nonempty
paths at the source reindexes the remaining values. In the lift rule this map prepends the edge $c$.

```agda
restrictAfter : ∀ {i j A z s l} (t : FoldRule i j A z s l) k x → Paths k ⇒ NonemptyPaths i → FoldRule k j A (fold t x) s l
restrictAfter (algebra z s l) k x (f ▷ _) = ⊥-elim (f nothing)
restrictAfter t@(translation i a) k x ι = translation k (fold t x)
restrictAfter (collapse i j U) k x (f ▷ g) =
  let β , B = advance i x j U in collapse k j (β , λ p → g {just p} (B (f (just p))))
```

## Reindexing a higher limit

The pair `indexedFamily` consists of a source path $p$ ending at $k$ and the folded branches $G$.
Each nonempty target path $q$ ending at $m$ admits a limit over $T_m$.
Canonical collapse from $T_m$ to $T_k$ supplies the argument of $G$.
No comparison of $m$ and $k$ is needed.

Order matters. At each path, first assemble the contributions of its strict extensions
and then append the limit at the path itself. At the root only the strict extensions contribute.

```agda
module _ (i j : Ord∞) (indexedFamily : ⟦ NonemptyPaths i ⟧ᶜ (Ord⁺ j)) where
  overExtensions       : ∀ k → Paths k ⇒ NonemptyPaths j → Ord⁺ j
  overStrictExtensions : ∀ k → NonemptyPaths k ⇒ NonemptyPaths j → Ord j
  overStrictExtensions zero ι = nothing
  overStrictExtensions (sup s h _) ι with combineBranches s h ι (λ c → overExtensions (h c) (ι ∘ (viaBranch c ▷ id)))
  overStrictExtensions (sup (higher∞ k) h _) ι | x = just x + just (overExtensions k (ι ∘ (viaDomain ▷ id)))
  overStrictExtensions (sup _ h _) ι           | x = just x

  overExtensions k ι = overStrictExtensions k (ι ∘ (just ▷ id)) +⁺ limAlong ι λ z →
    let p , g = indexedFamily in g (collapseAt i (just p) k z (Ω-initial i p , Ω-initial k))
```

A second contribution comes from iteration. Starting at zero, fold the selected branch at $p$
to obtain the next argument. At the target take the countable sum of the values along this orbit.
Append that sum after the contributions of all nonempty target paths.

```agda
fold {z} t nothing = z
fold {s} t (sup 𝟏 f _) = s (fold t (f tt))
fold {l} t (sup ω f _) = l λ n → fold t (f n)
fold t@(translation i a) (sup (higher p) g _) =
  let k , ρ = endpoint i (just p) in sup (higher∞ k) (λ z → fold t (g (M.map ρ z))) λ _ _ ()
fold (collapse i j U) (sup (higher p) g _) =
  let V = λ z → advance i (g z) j U
      G = π₁ ∘′ V
      nextArgument = λ z → just (π₂ (V z) p)
  in overStrictExtensions i j (p , G ∘′ just) j (id⇒ _) +⁺ Σω (G ∘′ iterate nothing nextArgument)
fold {sup _ h _} t (sup (lifted c y) f _) = fold {h c} (restrictAfter t (h c) (f tt) (viaBranch c ▷ id)) (just y)
```

## The tower

The successor of $i$ has a single branch $i$. Enlarge its domain to $T_i$ and extend the branch
by translation. Its value at zero is still $i$. Write $T$ for the resulting operation
`towerStep` and $\tau_n$ for the $n$th term of `tower`.

$$
T(i)=\sup_{x\in T_i}(i+_i x),\qquad
\tau_n=T^n(0),\qquad \widehat{\Lambda}=\sup_{n<\omega}\tau_n.
$$

```agda
towerStep : Ord∞ → Ord∞
towerStep i = sup (higher∞ i) (fold (translation i i)) λ _ _ ()

tower = iterate zero towerStep
Λ = sup ω tower λ _ _ ()
```

## Collapse to the countable level

Collapse $\Omega(i)$ to $T_0$ with the canonical initial values.
Here `Λ` denotes the subscript tree $\widehat{\Lambda}$. The hat distinguishes
the tree from the ordinal $\Lambda$ used in the [theorem](Statement.lagda.md).
Writing $\Phi_0$ for this collapse, `ψ₀ Λ` is $\Phi_0(\Omega(\widehat{\Lambda}))$.
Its [fundamental sequence](Tree/FundamentalSequence.agda) consists of partial sums of collapsed partial sums.

```agda
ψ₀ : Ord∞ → Ord zero
ψ₀ i = just (fold (collapse i zero (Ω zero , Ω-initial i)) (just (Ω i)))
```

There is no nonempty path from zero. Thus only the three operations of a countable-tree algebra remain.
For the fast-growing hierarchy they are successor, iteration and diagonal evaluation.
This last fold takes values in $\mathbb N\to\mathbb N$. Applying the resulting function to a
finite tree returns a finite tree.

```agda
FGH : Ord zero → ℕ → ℕ
FGH = fold (algebra S (λ f n → iterate n f n) (λ fs n → fs n n))
```

## The number

Only here do we import standard natural numbers to interpret decimal notation.
The literal $n$ denotes the finite tree $S^n(0)$. Both the input and the result belong to the finite layer.

```agda
module BigNumber where
  open import Agda.Builtin.FromNat public using (Number; fromNat)
  open Data.Unit.Base public using (tt)
  import Data.Nat.Base as Nat
  import Data.Nat.GeneralisedArithmetic as Arithmetic

  fromStandard : Nat.ℕ → ℕ
  fromStandard = Arithmetic.fold nothing S

  instance
    numeral : Number ℕ
    numeral = record { Constraint = λ _ → ⊤ ; fromNat = λ n → fromStandard n }

  big : ℕ
  big = FGH (ψ₀ Λ) 99
```
