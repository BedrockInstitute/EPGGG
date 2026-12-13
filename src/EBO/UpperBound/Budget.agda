{-# OPTIONS --safe --without-K --lossy-unification #-}
-- A pending collapse has a budget and a cap. Finite constraints on coefficients
-- are combined by taking a maximum, giving a sufficient prefix for the cap.
module EBO.UpperBound.Budget where

import Data.Nat.Base as Nat
open import EBO.UpperBound.Coefficients public

record Pending (n : Nat.ℕ) : Set where
  constructor cut
  field
    level pre budget : Rank
    short : U level ≺ limit n
    nonempty : bot ≺ budget
    slim : budget ≺ limit n
  topH : Head (d n) budget
  topH = ψ-head nonempty (inLow slim)
  mark : Rank
  mark = ψ (d n) budget
  hi : limit n ≺ mark
  hi = ψ-floor topH nonempty
  cap : Rank
  cap = pre +ᴿ mark
  previous : pre ≺ cap
  previous = grow pre (≺-trans (pos (d n)) hi)
  aboveK : limit n ≺ cap
  aboveK = ≺-⊑ hi (right pre mark)
  positive : bot ≺ cap
  positive = ≺-trans (pos (d n)) aboveK
  room : ∀ {x y} → x ≺ cap → y ≺ mark → x +ᴿ y ≺ cap
  room {x} {y} = under {x} {pre} {y} {mark} (ψ-atom topH)
open Pending public

Has : ∀ {n} → Pending n → Rank → Set
Has r = In (level r) (cap r)

infixr 5 _&_
data Constraint : Set where
  lock : Nat.ℕ → Constraint
  localT : Rank → Constraint
  _&_ : Constraint → Constraint → Constraint
  clip : Rank → Constraint → Constraint

BaseOK : Nat.ℕ → Constraint → Set
BaseOK n (lock m) = n ≡ m
BaseOK n (localT _) = ⊤
BaseOK n (f & g) = BaseOK n f × BaseOK n g
BaseOK n (clip _ f) = BaseOK n f

Sat : Rank → Rank → Constraint → Set
Sat q h (lock _) = ⊤
Sat q h (localT x) = In q h x
Sat q h (f & g) = Sat q h f × Sat q h g
Sat q h (clip a f) = q ⊑ a → Sat q h f

isSat : ∀ {n} → Pending n → Constraint → Set
isSat r = Sat (level r) (cap r)

extendSat : ∀ {q q′ h h′} f → q ⊑ q′ → h ⊑ h′ → Sat q h f → Sat q′ h′ f
extendSat (lock _) l e g = tt
extendSat (localT x) l e g = gen λ i → <-≤ (get g (G-mono (unle l) i)) (unle e)
extendSat (f & g) l e (p , r) = extendSat f l e p , extendSat g l e r
extendSat (clip a f) l e k = λ u → extendSat f l e (k (⊑-trans l u))

mx : Rank → Rank → Rank
mx x y with cmp x y
... | inj₁ _ = y
... | inj₂ _ = x

splitMx : ∀ x y {z} → mx x y ≺ z → x ≺ z × y ≺ z
splitMx x y l with cmp x y
... | inj₁ p = ⊑-≺ p l , l
... | inj₂ p = l , ≺-trans p l

Tame : Rank → Rank → Rank → Set
Tame q h x = x ≺ h × In q h x

unseal : ∀ {q h a x} → Head a x → q ⊑ a → In q h (ψ a x) → In q h a × Tame q h x
unseal {q} {h} {a} {x} (head e) l g =
  let b = subst (λ u → GB (raw q) u (raw h)) e (get g)
  in gen (λ i → b (gp (gw (unle l) i))) , lt (b (gp (gh (unle l)))) ,
     gen (λ i → b (gp (gc (unle l) i)))

mergeMx : ∀ {x y q h} → Tame q h x → Tame q h y → Tame q h (mx x y)
mergeMx {x} {y} p r with cmp x y
... | inj₁ _ = r
... | inj₂ _ = p

cost : Rank → Constraint → Rank
cost a (lock _) = bot
cost a (localT x) = costG a x
cost a (f & g) = mx (cost a f) (cost a g)
cost a (clip v f) with cmp a v
... | inj₁ _ = cost a f
... | inj₂ _ = bot

estimate : ∀ {q h a} f → q ⊑ a → bot ≺ h → Sat q h f → Tame q h (cost a f)
estimate (lock _) _ p _ = p , in0
estimate (localT x) l p g = quoteG l p g
estimate (f & h) l p (x , y) = mergeMx (estimate f l p x) (estimate h l p y)
estimate {a = a} (clip v f) l p h with cmp a v
... | inj₁ k = estimate f l p (h (⊑-trans l k))
... | inj₂ _ = p , in0

pay : ∀ {a h} f → cost a f ≺ h → Sat a h f
pay (lock _) e = tt
pay (localT x) e = paidG e
pay {a} (f & g) e =
  let l , p = splitMx (cost a f) (cost a g) e in pay f l , pay g p
pay {a} (clip v f) e with cmp a v
... | inj₁ _ = λ _ → pay f e
... | inj₂ p = λ l → ⊥-elim (absurd l p)
