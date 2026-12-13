{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Addition, the action on subscripts and the trees Ω preserve support.
module EBO.LowerBound.Operations where
open import Data.Unit.Base using (tt)

open import EBO.LowerBound.Support public
open import EBO.Notation.BranchLaws public
open import EBO.Notation.Branching public using (vΩ; fΩ-eq)
open import EBO.Notation.CountableClosure public using (cl-fsn-NF)
open import Data.List.Properties public using (++-assoc; ++-identityʳ)
open import EBO.Notation.IndexedClosure using (NFΩ)

normal-Ω : ∀ {k i y} → NF k → cofinality k ≡ cΩ i → NF y → y <ᵀ Ωs i → NF (fsT k y)
normal-Ω {k} {i} {y} n e ny l =
  subst NF (sym (fΩ-eq (vΩ k e) y)) (NFΩ n (vΩ k e) ny l)

++s : ∀ P A → sucT (P ++ A) ≡ P ++ sucT A
++s P A = ++-assoc P A (Ψ [] [] ∷ [])

suc-nf : ∀ {k} → NF (sucT k) → NF k
suc-nf {k} n = subst NF (pred-s k) (nf-pred n)

transport : ∀ {m A B t} → A ≡ B → Supports m B t → Supports m A t
transport refl d = d

left-support : ∀ m {x a} (y : Ord m) → Supports m a x → Supports m a (x + y)
left-support m nothing p = p
left-support m {x} (just y) p = weaken p (shift x (origin y))

add-support : ∀ m {x y a b} → Supports m a x → Supports m b y → Supports m (a ++ b) (x + y)
add-support m {y = y} {a = a} p empty =
  transport (++-identityʳ a) (left-support m y p)
add-support m {a = a} p (successor {a = b} q) =
  transport (sym (++s a b)) (successor (add-support m p q))
add-support m {a = a} p (limit {a = b} e q) =
  limit (cof++ω a b e) λ n → transport (fsn++ a b n e) (add-support m p (q n))
add-support m {x} p (weaken q r) = weaken (add-support m p q) (shift x r)
add-support m {a = a} p (append {a = b} {b = c} q r) =
  transport (sym (++-assoc a b c)) (append (add-support m p q) r)
add-support m p (at-start nd l q) = at-start nd l λ z u → add-support m p (q z u)
add-support m {a = a} p (indexed {a = b} e nd l q) =
  indexed (cof++Ω a b e) nd l λ y ny lt z u →
    transport (fsT++ a b y e) (add-support m p (q y ny lt z u))
add-support m {a = a} p (interval k nd l q r) =
  interval (gap-pre a k) nd l (λ z → add-support m p (q z)) λ θ t n g z u →
    add-support m p (r θ t n (gb-pre a g) z u)

right-support : ∀ m (x : Ord m) {y a} → Supports m a y → Supports m a (x + y)
right-support m x = add-support m {x = x} empty

series : ∀ m (f : ℕ → Ord⁺ m) n {a} → Supports m a (just (f n)) → Supports m a (just (Σω f))
series m f nothing p = weaken p (nth nothing)
series m f n@(just (sup⁺ 𝟏 h _)) p =
  weaken (right-support m (partialSum (λ i → just (f i)) (h tt)) p) (nth n)

move-level : ∀ m {x y : Ord m} → x ⋖ y → ∀ a {i} → Level (a +[ m ] x) i → Level (a +[ m ] y) i
move-level m next a l = in-component l
move-level m (nth n) a l = in-component (n , l)
move-level m (root {i = p} {g}) a {i} l =
  in-component (at-zero (subst (λ z → Level (a +[ m ] g z) i) (sym (coe≤-zero m (just p))) l))
move-level m@(sup s h) (left {x} {c} {y}) a l = move-level (h c) (origin y) (a +[ m ] x) l
move-level m@(sup s h) (lift {x} {c} d) a l = move-level (h c) d (a +[ m ] x) l
move-level m (join d e) a l = move-level m e a (move-level m d a l)

left-level : ∀ m t a {i} → Level a i → Level (a +[ m ] t) i
left-level m nothing a l = l
left-level m (just y) a l = move-level m (origin y) a l

read-support : ∀ m {u t} → Supports m u t → ∀ a {P} → Level a P → Level (a +[ m ] t) (P ++ u)
read-support m {t = t} empty a {P} l =
  subst (Level (a +[ m ] t)) (sym (++-identityʳ P)) (left-level m t a l)
read-support m (successor {a = u} q) a {P} l = subst (Level _) (++s P u) (level-suc (read-support m q a l))
read-support m (limit {a = u} e q) a {P} l = level-limit (cof++ω P u e) λ n →
  subst (Level _) (sym (fsn++ P u n e)) (read-support m (q n) a l)
read-support m (weaken q r) a l = move-level m r a (read-support m q a l)
read-support m@(sup s h) (append {t} {c} {a = u} {b = v} q r) a {P} l =
  subst (Level _) (++-assoc P u v) (read-support (h c) r (a +[ m ] t) (read-support m q a l))
read-support m (at-start {p} nd ld q) a l =
  in-component (at-omega nd (level-at m p ld) λ c w →
    read-support m (q (coe< m {p} c) (inject m p {z = c} w)) a l)
read-support m (indexed {p} {a = u} e nd ld q) a {P} l =
  in-component (at-limit (cof++Ω P u e) nd (level-at m p ld) λ y ny t c w →
    subst (Level _) (sym (fsT++ P u y e))
      (read-support m (q y ny t (coe< m {p} c) (inject m p {z = c} w)) a l))
read-support m (interval {p} v nd ld q r) a {P} l =
  in-component (at-interval (gap-pre P v) nd (level-at m p ld) (λ c → read-support m (q (coe< m {p} c)) a l)
    λ θ t n g c w → read-support m (r θ t n (gb-pre P g) (coe< m {p} c) (inject m p {z = c} w)) a l)

omega : ∀ m → Covers m (Ω m)
omega zero n level-zero = successor empty
omega (sup 𝟏 h) n level-zero = weaken (append empty (successor empty)) root
omega (sup ω h) n level-zero = weaken (append empty (omega (h nothing) n[] level-zero)) (nth nothing)
omega (sup (higher∞ j) h) n level-zero = weaken (append empty (omega (h nothing) n[] level-zero)) root
omega m {k} n (level-limit e l) = limit (cof-Ωω k e) λ i →
  transport (fsn-Ωω k i e) (omega m (cl-fsn-NF n e i) (l i))
omega (sup 𝟏 h) n (level-suc {i} l) = indexed (cof-Ωs i) (suc-nf n) l λ y ny lt c t →
  transport (fsT-Ωs i y) (append empty (weaken (coe≤-root (h tt) (Supports (h tt) y) t) next))
omega (sup 𝟏 h) {k} n (in-component l) = at-start n l λ c t →
  append empty (weaken (coe≤-root (h tt) (Supports (h tt) (Ωt k)) t) next)
omega m@(sup ω h) n (in-component (i , l)) = series m (λ j → nothing +↑[ j ] Ω (h j)) i
  (append empty (omega (h i) n l))
omega (sup (higher∞ j) h) n (in-component (at-zero l)) = weaken (append empty (omega (h nothing) n l)) root
omega (sup (higher∞ j) h) n (in-component (at-omega nd ld f)) =
  at-start nd ld λ c t → append empty (omega (h _) n (f _ (coe≤-root j (Supports j (Ωt _)) t)))
omega (sup (higher∞ j) h) {k} n (in-component (at-limit e nd ld f)) = indexed (cof-ΩΩ k e) nd ld λ y ny lt c t →
  transport (fsT-ΩΩ k y e) (append empty (omega (h _) (normal-Ω n e ny lt)
    (f y ny lt _ (coe≤-root j (Supports j y) t))))
omega (sup (higher∞ j) h) n (in-component (at-interval v nd ld f g)) =
  interval (gap-Ω v) nd ld (λ c → append empty (omega (h _) (normal v n) (f _))) λ θ t u w c q →
    append empty (omega (h _) n (g θ t u (λ i → w (into-head (nf-Ω (normal v n)) i)) _
      (coe≤-root j (Supports j _) q)))

floor-Ω-starts : ∀ j → Floor j (Ω-starts j)
floor-Ω-starts j p = subst (Covers (at< j p)) (sym (read-carry j (just p) (Ω (at< j p)))) (omega (at< j p))
