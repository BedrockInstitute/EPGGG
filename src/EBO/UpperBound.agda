{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Each branch of the closed tree has a countable root rank. A finite
-- stage of the collapsed notation tower strictly bounds that branch.
module EBO.UpperBound where

open import EBO.UpperBound.Collapse
open import EBO.UpperBound.Marking using (Mark; mz; ms; ml; below; ctbl-raw; Ranked; UnderTower)
open import EBO.Comparison using (_≼_; ≼l; l≼; drop-successor; realiseTree; realiseNotation;
  unfold-tower; realiseTerm)
import EBO.Statement as B
open import EBO.Notation using (CollapsedTowerHC)
open import EBO.Tree.FundamentalSequence using (lifted-Ω; collapse-prefix; b[_])
import Data.Nat.Base as Nat

private
  -- The ranks follow t₀ = 0, tₙ₊₁ = Ω(tₙ + 1).
  height : ℕ → Rank
  height = iterate bot U

  next : ∀ i → height i ≺ height (Nat.suc i)
  next i = ≺-trans (belowW (height i)) (W-U (height i))

  level : ∀ {w} i → Level (tower i) w (height i)
  level Nat.zero = zero-level
  level {w} (Nat.suc i) = let a = level {w} i in rank-level (seeU (level-visible a))
    (mapB (λ a _ → height i , next i , a , λ z {Z} t →
      _ , closed (single (s (height i))) (next i) (rank-bound t) , subscript-rank ⊑-refl a t)
      (liftB (weak (next i)) (local-level a)))

  accumulate : ∀ {w L d m} (f : ℕ → Ord L) → (∀ i → height i ≺ m → Rankable L w d (f i)) →
               ∀ n → height n ≺ m → Rankable L w d (partialSum f n)
  accumulate f p Nat.zero l = p 0 l
  accumulate f p (Nat.suc n) l =
    let _ , x = accumulate f p n (≺-trans (next n) l)
        _ , y = p (Nat.suc n) l
    in _ , add-ranks x y

  rank-collapse : ∀ {w m} → Fit w (U (s m)) → (∀ x → See w x) → ∀ n → height n ≺ m →
                  Rankable zero w bot (just (collapse-prefix n))
  rank-collapse {m = m} r v n l =
    let X , t = accumulate lifted-Ω
          (λ i q → _ , lift-rank {r = ω} {h = tower} {i = i} q (zero-rank Λ (v m)) (omega (level i))) n l
    in run (shrink (weak (singleTime ⊑-refl (below-successor m) (rank-bound t))) (v _) r) (v m)
         (push {L = Λ} {B = Ω-starts Λ} init (λ i → refl) ⊑-refl t) (bot-le m) zero-level

  mark : ∀ {w} → Ready w bot → ∀ x {X} → HasRank zero w bot X x → Mark (realiseTree x) (raw X)
  mark f nothing t = mz
  mark f (just (suc x)) t with open-tree f t
  ... | suc-node {Y = Y} p u = ms (nf Y) (unlt p) (mark f x u)
  mark f (just (lim g r)) t with open-tree f t
  ... | limit-node k = ml λ i → let Y , p , u = k i in raw Y , nf Y , unlt p , mark f (g i) u

branch-rank : ∀ n → Ranked (realiseTree b[ n ])
branch-rank n =
  let w , r , v = start (U (s (s (height n))))
      X , t = accumulate (λ i → just (collapse-prefix i)) (rank-collapse r v) n (below-successor (height n))
  in raw X , nf X , ctbl-raw (nf X) (unlt (rank-bound t)) ,
     mark (down (bot-le (s (s (height n)))) see0 r) b[ n ] t

uniform : ∀ n → UnderTower (realiseTree b[ n ])
uniform n = let _ , nr , c , d = branch-rank n in below nr c d

branch-upper : ∀ n → Σ ℕ λ k → (h : CollapsedTowerHC) →
               B.suc (realiseTree b[ n ]) ≼ realiseTerm (h k)
branch-upper n = let k , p = uniform n in k , λ h → p (unfold-tower h k)

upper : ∀ h → realiseTree (ψ₀ Λ) ≼ realiseNotation h
upper h = l≼ λ n → let k , p = branch-upper n in drop-successor (≼l k (p h))
