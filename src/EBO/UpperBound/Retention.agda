{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Traverse the target using K j for a component of rank j. The retained sum
-- stays below Y because each new indexed limit is bounded by C.
module EBO.UpperBound.Retention where

open import EBO.Tree using (overStrictExtensions; overExtensions)
open import EBO.UpperBound.Operations public
import Data.Maybe.Base as M
open import EBO.Tree.Starts using (fold-Ω; Ω-starts; ψ-at≤)

module Traverse (L : Ord∞) (p : Occurrence< L) (J : Ord∞) (G : Fibre< L p → Ord⁺ J)
   {w a m t f} (e : Extension w a m t f)
   (direct : ∀ {v I j Z z} → Holds v a (Extension.condition e) → Ready v a → j ≺ a →
     HasRank I v j Z z →
     Bounded J v a (Extension.C e) (just (G (coe< L {p} (fold-Ω I (at< L p) z))))) where
  open Extension e

  request : Σ (Occurrence< L) λ q → Position (NonemptyPaths L) q → Ord⁺ J
  request = p , λ z → G (just z)

  Frame : Env → Set
  Frame v = Holds v a condition × Ready v a

  inspect : ∀ {v I j} → Frame v → j ⊑ a → Level I v j → View I j v
  inspect g l u = open-level (down l (level-visible u) (proj₂ g)) u

  fix : ∀ {v I j X x} → Frame v → j ⊑ a → Level I v j →
        X ≺ U a → See v X →
        (∀ {u} → Frame u → Level I u j → Step J u a X x) → HasRank J v a X x
  fix (q , _) l b u sx k = rank-tree u (seeA q) sx
    (mapB (λ { (p , h) rd → k (p , rd) h }) (pairB (pack q id) (liftB l (local-level b))))

  Along< : ∀ I → NonemptyPaths I ⇒ NonemptyPaths J → Set
  Along< I ι = ∀ q → Pass (port< I q) (port< J (shape ι q)) (M.map (position ι {q}))
  Along≤ : ∀ I → Paths I ⇒ NonemptyPaths J → Set
  Along≤ I ι = ∀ q → Pass (port≤ I q) (port< J (shape ι q)) (M.map (position ι {q}))

  Case : Rank → Set
  Case j = ∀ {v I R} → Frame v → j ⊑ a → Level I v j →
           ∀ ι → Along< I ι → principal R → K j ≺ R → Bounded J v a R (overStrictExtensions L J request I ι)
  Before : Rank → Set
  Before j = ∀ {k} → k ≺ j → Case k

  extend : ∀ {v I j k} → Before j → Frame v → j ⊑ a → k ≺ j → Level I v k →
           ∀ ι → Along≤ I ι → Bounded J v a (K j) (just (overExtensions L J request I ι))
  extend {I = I} ih g l q b ι h = sum (pk l)
    (ih q g (weak ja) b (ι ∘ (just ▷ id)) (λ z → h (just z)) (pk l) (rise q l))
    (C , ck l , fix g (weak ja) b (≺-trans (ck l) (≺-trans (ky l) small)) (seeC (proj₁ g))
      λ {u} g′ b′ → indexed-node ja (⊑-trans (U-W ja) floor) (sendL (h nothing) b′) λ z tz →
        at-position L (just p) (ψ-at≤ L (just p) I (M.map (position ι {nothing}) z) (Ω-starts I) (Ω (at< L p)))
          (λ y → Bounded J u a C (just (G y))) (direct (proj₁ g′) (proj₂ g′) ja (pull (h nothing) tz)))
    where ja = ≺-⊑ q l

  advance : ∀ j → Before j → Case j
  advance j ih {I = zero} g l b ι u d q =
    bot , ⊑-≺ (bot-le C) (≺-trans (ck l) q) , zero-rank J (seeA (proj₁ g))
  advance j ih {I = sup 𝟏 h} g l b ι u d q =
    let k , k< , y = inspect g l b in
    lower q (extend ih g l k< y (ι ∘ ι-component tt) (λ z → u (viaBranch tt z)))
  advance j ih {I = sup ω h} g l b ι u d q =
    K j , q , fix {x = overStrictExtensions L J request (sup∞ ω h) ι} g l b
      (≺-trans (ky l) small) (seeK (proj₁ g) l (level-visible b)) λ g′ b′ →
      limit-node (partial (pk l) (λ n → just (overExtensions L J request (h n) (ι ∘ ι-component n))) λ n →
        let _ , lt′ , y = inspect g′ l b′ n in
        extend ih g′ l lt′ y (ι ∘ ι-component n) (λ z → u (viaBranch n z)))
  advance j ih {I = sup (higher∞ k) h} g l b ι u d q =
    let _ , lk , y , _ = inspect g l b
    in sum d
      (K j , q , fix g l b (≺-trans (ky l) small) (seeK (proj₁ g) l (level-visible b)) λ g′ b′ →
        let _ , lk′ , y′ , ranks = inspect g′ l b′
            dk = ≺-⊑ lk′ l
            slot = u (viaDomain nothing)
        in indexed-node dk (⊑-trans (U-W dk) (⊑-trans floor (weak (ck l)))) (sendL slot y′) λ z tz →
          let c = M.map (position ι {viaDomain nothing}) z
              _ , e′ , v = ranks c (pull slot tz)
          in extend ih g′ l e′ v (ι ∘ ι-component c) (λ i → u (viaBranch c i)))
      (lower q (extend ih g l lk y (ι ∘ ι-domain) (λ z → u (viaDomain z))))

  finish : ∀ {v} → Holds v a condition → Ready v a → Level J v a →
           Bounded J v a Y (overStrictExtensions L J request J (id⇒ _))
  finish q rd b = rank-induction {A = Case} advance a (q , rd)
    ⊑-refl b (id⇒ _) (λ q → pass id (λ {u b Z} → map-id (Site.tree (port< J q) u b Z))) py (ky ⊑-refl)
