{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Traverse the target using K j for a component of rank j. The retained sum
-- stays below Y because each new indexed limit is bounded by C.
module EBO.UpperBound.Retention where

open import EBO.UpperBound.Operations public
open import EBO.Tree.Starts using (fold-Ω)

module Traverse (L : Subscript) (p : Occurrence< L) (J : Subscript) (G : Fibre< L p → Ord⁺ J)
   {w a m t f} (e : Extension w a m t f)
   (direct : ∀ {v I j Z z} → Holds v a (Extension.condition e) → Ready v a → j ≺ a →
     HasRank I v j Z z →
     Bounded J v a (Extension.C e) (just (G (coe< L {p} (fold-Ω I (at< L p) z))))) where
  open Extension e

  Frame : Env → Set
  Frame v = Holds v a condition × Ready v a

  inspect : ∀ {v I j} → Frame v → j ⊑ a → Level I v j → View I j v
  inspect g l u = open-level (down l (level-visible u) (proj₂ g)) u

  fix : ∀ {v I j X x} → Frame v → j ⊑ a → Level I v j →
        X ≺ U a → See v X →
        (∀ {u} → Frame u → Level I u j → Step J u a X x) → HasRank J v a X x
  fix (q , _) l b u sx k = rank-tree u (seeA q) sx
    (mapB (λ { (p , h) rd → k (p , rd) h }) (pairB (pack q id) (liftB l (local-level b))))

  Along< : ∀ I → Occurrence<ᶜ I ⇒ Occurrence<ᶜ J → Set
  Along< I ι = ∀ q → Pass (port< I q) (port< J (shape ι q)) (position ι {q})
  Along≤ : ∀ I → Occurrence≤ᶜ I ⇒ Occurrence<ᶜ J → Set
  Along≤ I ι = ∀ q → Pass (port≤ I q) (port< J (shape ι q)) (position ι {q})

  Case : Rank → Set
  Case j = ∀ {v I R} → Frame v → j ⊑ a → Level I v j →
           ∀ ι → Along< I ι → principal R → K j ≺ R → Bounded J v a R (keep L J (p , G) I ι)
  Before : Rank → Set
  Before j = ∀ {k} → k ≺ j → Case k

  extend : ∀ {v I j k} → Before j → Frame v → j ⊑ a → k ≺ j → Level I v k →
           ∀ ι → Along≤ I ι → Bounded J v a (K j) (just (keep⁺ L J (p , G) I ι))
  extend {I = I} ih g l q b ι h = sum (pk l)
    (ih q g (weak ja) b (ι ∘ (just ▷ id)) (λ z → h (just z)) (pk l) (rise q l))
    (C , ck l , fix g (weak ja) b (≺-trans (ck l) (≺-trans (ky l) small)) (seeC (proj₁ g))
      λ g′ b′ → indexed-node ja (⊑-trans (U-W ja) floor) (sendL (h nothing) b′) λ z tz →
        subst (λ y → Bounded J _ a C (just (G (coe< L {p} (just y)))))
          (sym (ψ-at≤ L (just p) I (position ι {nothing} z) (Ω-starts I) (Ω-starts L p)))
          (direct (proj₁ g′) (proj₂ g′) ja (pull (h nothing) tz)))
    where ja = ≺-⊑ q l

  advance : ∀ j → Before j → Case j
  advance j ih {I = zero} g l b ι u d q =
    bot , ⊑-≺ (bot-le C) (≺-trans (ck l) q) , zero-rank J (seeA (proj₁ g))
  advance j ih {I = sup 𝟏 h} g l b ι u d q =
    let k , k< , y = inspect g l b in
    lower q (extend ih g l k< y (ι ∘ ι-component tt) (λ z → u (inj₂ (tt , z))))
  advance j ih {I = sup ω h} g l b ι u d q =
    K j , q , fix {x = keep L J (p , G) (sup ω h) ι} g l b
      (≺-trans (ky l) small) (seeK (proj₁ g) l (level-visible b)) λ g′ b′ →
      limit-node (partial (pk l) (λ n → just (keep⁺ L J (p , G) (h n) (ι ∘ ι-component n))) λ n →
        let _ , lt′ , y = inspect g′ l b′ n in
        extend ih g′ l lt′ y (ι ∘ ι-component n) (λ z → u (inj₂ (n , z))))
  advance j ih {I = sup (ord k) h} g l b ι u d q =
    let _ , lk , y , _ = inspect g l b
    in sum d
      (K j , q , fix g l b (≺-trans (ky l) small) (seeK (proj₁ g) l (level-visible b)) λ g′ b′ →
        let _ , lk′ , y′ , ranks = inspect g′ l b′
            dk = ≺-⊑ lk′ l
            slot = u (inj₁ nothing)
        in indexed-node dk (⊑-trans (U-W dk) (⊑-trans floor (weak (ck l)))) (sendL slot y′) λ z tz →
          let c = position ι {inj₁ nothing} z
              _ , e′ , v = ranks c (pull slot tz)
          in extend ih g′ l e′ v (ι ∘ ι-component c) (λ i → u (inj₂ (c , i))))
      (lower q (extend ih g l lk y (ι ∘ ι-ord) (λ z → u (inj₁ z))))

  finish : ∀ {v} → Holds v a condition → Ready v a → Level J v a →
           Bounded J v a Y (keep L J (p , G) J (id⇒ _))
  finish q rd b = rank-induction {A = Case} advance a (q , rd)
    ⊑-refl b (id⇒ _) (λ _ → pass id id) py (ky ⊑-refl)
