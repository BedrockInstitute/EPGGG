{-# OPTIONS --safe --without-K --lossy-unification #-}
-- A local assertion depends on finitely many constraints below a level.
-- An extension supplies bounds C < K j < Y and transfers those constraints.
module EBO.UpperBound.Environment where

import Data.Nat.Base as Nat
open import EBO.UpperBound.RankOrder public hiding (𝟏)
open import EBO.UpperBound.Addition public
open import EBO.UpperBound.PendingCollapses as R public using (Constraint)
open R using (Schedule; Valid; BaseOK; At; level; isSat; Views; Allowed; localT; cmp;
              inLow; stop; allowed; d)
open import EBO.Notation.Tower using (depth; high)

record Env : Set where
  constructor env
  field
    key : Nat.ℕ
    rows : Schedule key
    legal : Valid rows
open Env public

record Holds (w : Env) (a : Rank) (f : Constraint) : Set where
  constructor holds
  field
    anchor : BaseOK (key w) f
    licenses : ∀ {r} → At r (rows w) → level r ⊑ a → isSat r f
open Holds public

Visible : Env → Rank → Set
Visible w = Views (rows w)

Credit : Env → Rank → Set
Credit w = Allowed (rows w)

unscope : ∀ {w a x} → x ≺ U a → Holds w a (localT x) → Visible w x
unscope {a = a} l o {r} z with cmp (level r) a
... | inj₁ p = licenses o z p
... | inj₂ p = inLow (≺-⊑ l (U-W p))

choose : ∀ x → Σ Env λ w → Credit w x × (∀ z → Visible w z)
choose x = env (depth (raw x)) [] stop ,
    allowed (λ ()) (≺-trans (lt (high (raw x))) (belowW (d (depth (raw x))))) tt , λ z ()

data Box (w : Env) (b : Rank) (P : Env → Set) : Set where
  pack : ∀ {f} → Holds w b f → (∀ {v} → Holds v b f → P v) → Box w b P

here : ∀ {w b P} → Box w b P → P w
here (pack f k) = k f

mapB : ∀ {w b P Q} → (∀ {v} → P v → Q v) → Box w b P → Box w b Q
mapB k (pack f h) = pack f λ g → k (h g)

pairB : ∀ {w b P Q} → Box w b P → Box w b Q → Box w b (λ v → P v × Q v)
pairB (pack {f} (holds x g) h) (pack {f = t} (holds y i) k) =
  pack {f = f R.& t} (holds (x , y) λ p l → g p l , i p l) λ where
    (holds (x′ , y′) u) →
      h (holds x′ (λ p l → proj₁ (u p l))) , k (holds y′ (λ p l → proj₂ (u p l)))

liftB : ∀ {w a b P} → a ⊑ b → Box w a P → Box w b P
liftB {a = a} e (pack {f} (holds x g) h) =
  pack {f = R.clip a f} (holds x (λ p _ l → g p l)) λ where
    (holds y k) → h (holds y (λ p l → k p (⊑-trans l e) l))

empty : ∀ {w a} → Holds w a (R.localT bot)
empty = holds tt (λ _ _ → R.in0)

opaque
  See Fit : Env → Rank → Set
  See = Visible
  Fit = Credit

  see0 : ∀ {w} → See w bot
  see0 _ = R.in0
  seeS : ∀ {w x} → See w x → See w (s x)
  seeS g {r} p = R.inS (R.positive r) (g p)
  seeW : ∀ {w x} → See w x → See w (W x)
  seeW g {r} p = R.inW (R.positive r) (g p)
  seeAdd : ∀ {w x y} → See w x → See w y → See w (x +ᴿ y)
  seeAdd f g p = R.inPlus (f p) (g p)
  shrink : ∀ {w x y} → x ⊑ y → See w x → Fit w y → Fit w x
  shrink {w} l v f = proj₁ (R.restrict (legal w) l v f)
  start : ∀ x → Σ Env λ w → Fit w x × (∀ z → See w z)
  start = choose
  local : ∀ {w x a} → x ≺ U a → See w x → Box w a (λ v → See v x)
  local {w} {x} {a} l g = pack {f = R.localT x} (holds tt (λ p _ → g p))
    λ {v} → unscope {v} {a} {x} l

Ready : Env → Rank → Set
Ready w a = Fit w (U a)
seeU : ∀ {w a} → See w a → See w (U a)
seeU p = seeW (seeS p)
down : ∀ {w a b} → a ⊑ b → See w a → Ready w b → Ready w a
down p v = shrink (U-mono p) (seeU v)

record Transfer (a m t C : Rank) (f : Constraint) (v : Env) : Set where
  field
    u : Env
    old : Holds u m f
    smaller : ∀ {x} → x ≺ t → See u x → Fit u x
    send : ∀ {j g} → j ≺ a → Holds v j g → Holds u j g
    bring : ∀ {g} → Holds u a g → Holds v a g
    bound : ∀ {x} → x ≺ U a → See u x → x ≺ C

record Extension (w : Env) (a m t : Rank) (f : Constraint) : Set where
  field
    C Y : Rank
    K : Rank → Rank
    small : Y ≺ U a
    pc : principal C
    py : principal Y
    pk : ∀ {j} → j ⊑ a → principal (K j)
    floor : W a ⊑ C
    ck : ∀ {j} → j ⊑ a → C ≺ K j
    ky : ∀ {j} → j ⊑ a → K j ≺ Y
    rise : ∀ {i j} → i ≺ j → j ⊑ a → K i ≺ K j
    condition : Constraint
    satisfied : Holds w a condition
    seeA : ∀ {v} → Holds v a condition → See v a
    seeC : ∀ {v} → Holds v a condition → See v C
    seeY : ∀ {v} → Holds v a condition → See v Y
    seeK : ∀ {v j} → Holds v a condition → j ⊑ a → See v j → See v (K j)
    transfer : ∀ {v} → Holds v a condition → Ready v a → Transfer a m t C f v
