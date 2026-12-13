{-# OPTIONS --safe --without-K --lossy-unification #-}
-- A state records a family of starts after consecutive collapses. Induction
-- on time accounts for both prefix composition and conversion of indices.
module EBO.UpperBound.Collapse where

open import EBO.UpperBound.Retention public
open import EBO.Tree.Starts using
  (StartFamily; update; update-at; Coherent; component-coherent; fold-Ω; feedback-index)
open import EBO.UpperBound.Extension using (extend)

data State (w : Env) (m : Rank) : Rank → StartFamily → Set where
  init : State w m bot Ω
  push : ∀ {R F L b X B x} → State w m R F → Coherent L B F → b ⊑ m →
         HasRank L w b X x → State w m (R +ᴿ s X) (update L B F x)

time : Rank → Rank → Rank
time m R = U m +ᴿ s R

singleTime : ∀ {j Z k m} → j ⊑ k → k ≺ m → Z ≺ U j → time k (bot +ᴿ s Z) ≺ U m
singleTime {m = m} jk km small = closed (single (s m)) (U-lt km)
  (limU (closed (single (s m)) (pos (s m)) (limU (≺-trans small (U-lt (⊑-≺ jk km))))))

PreservesRank : Rank → Set
PreservesRank t = ∀ {w m R F J a} → time m R ⊑ t → Fit w (time m R) → See w m →
        State w m R F → a ⊑ m → Level J w a → Rankable J w a (just (F J))

pastRead : ∀ {w m R F} → State w m R F → See w R
pastRead init = see0
pastRead (push r _ _ t) = seeAdd (pastRead r) (seeS (rank-visible t))

viewTime : ∀ {w m R F} → See w m → State w m R F → See w (time m R)
viewTime e r = seeAdd (seeU e) (seeS (pastRead r))

above : ∀ x y → x ≺ x +ᴿ s y
above x y = ≺-⊑ (⊑-≺ (left x y) (below-successor (x +ᴿ y))) (proj₂ (add-s x y))

earlier : ∀ m {R R′} → R′ ≺ R → time m R′ ≺ time m R
earlier m p = strict (U m) (s-lt p)

common : ∀ {w j d m} → j ≺ m → d ≺ m → See w j → See w d →
         Σ Rank λ k → k ≺ m × j ⊑ k × d ⊑ k × See w k
common {j = j} {d} pj pd vj vd with dec≤ (raw j) (raw d)
... | inj₁ q = d , pd , le q , ⊑-refl , vd
... | inj₂ q = j , pj , ⊑-refl , weak (lt q) , vj

shorter : ∀ m R {T Z X} → s T +ᴿ s Z ⊑ X → time m (R +ᴿ s T +ᴿ s Z) ≺ time m (R +ᴿ s X)
shorter m R {T} {Z} {X} e = earlier m
  (⊑-≺ (proj₁ (assoc R (s T) (s Z))) (strict R (⊑-≺ e (below-successor X))))

scope : ∀ {w m R F} → State w m R F → Box w m (λ v → State v m R F)
scope init = pack empty λ _ → init
scope (push r coh e t) = mapB (λ q → push (proj₁ q) coh e (proj₂ q))
                               (pairB (scope r) (liftB e (localT t)))

module LastTree {w m R F J b a X f} (src : b ⊑ m) (dst : a ⊑ m)
     (held : ∀ {v} → Holds v m f → See v m × State v m R F × Level J v a)
     (requirement : Extension w a m (time m (R +ᴿ s X)) f)
     (ih : ∀ {t} → t ≺ time m (R +ᴿ s X) → PreservesRank t) where
  open Extension requirement

  module At {v} (pay : Holds v a condition) (rd : Ready v a) where
    open Transfer (transfer pay rd) public
    viewM = proj₁ (held old)
    past = proj₁ (proj₂ (held old))
    tgt = proj₂ (proj₂ (held old))

    look : ∀ {L x} → HasRank L u b X x → Step L u b X x
    look t = open-tree (smaller (⊑-≺ (U-mono src) (above (U m) (R +ᴿ s X)))
                            (seeU (see-level t))) t

    job : ∀ {k S H I j} → time k S ≺ time m (R +ᴿ s X) → See u k → State u k S H →
          j ⊑ k → Level I u j → Rankable I u j (just (H I))
    job e p h = ih e ⊑-refl (smaller e (viewTime p h)) p h

    move : ∀ {P} → Box u a P → P v
    move (pack f′ k) = k (bring f′)

    back : ∀ {y} → Rankable J u a y → Bounded J v a C y
    back (_ , t) = _ , bound (rank-bound t) (rank-visible t) , move (localT t)

    sub : ∀ {L B y Y I d} → Coherent L B F → Y ≺ X → HasRank L u b Y y →
          d ⊑ m → Level I u d → Rankable I u d (just (update L B F y I))
    sub coh e t = job (earlier m (strict R (s-lt e))) viewM (push past coh src t)

    target : ∀ {L B y} → Coherent L B F → Bounded L u b X y →
             Bounded J v a C (just (update L B F y J))
    target coh (_ , e , t) = back (sub coh e t dst tgt)

    enterLow : ∀ {j P} → j ≺ a → Box v j P → P u
    enterLow e (pack f′ k) = k (send e f′)

    convert : ∀ {I j Z z K′ d} → j ≺ a → HasRank I v j Z z → d ≺ b → Level K′ u d →
              Rankable K′ u d (fold-Ω I K′ z)
    convert {I} ja tz db kd =
      let tz′ = enterLow ja (localT tz)
          k , km , jk , dk , vk = common (≺-⊑ ja dst) (≺-⊑ db src) (see-level tz′) (level-visible kd)
      in job (≺-trans (singleTime jk km (rank-bound tz′)) (above (U m) (R +ᴿ s X)))
             vk (push init (λ _ → refl) jk tz′) dk kd

  direct : ∀ L B p g → Coherent L B F →
    (∀ {u} → Holds u m f → HasRank L u b X (just (limᵢ (p , g)))) →
    ∀ {v I j Z z} → Holds v a condition → Ready v a → j ≺ a → HasRank I v j Z z →
    Bounded J v a C (just (update L B F (g (coe< L {p} (fold-Ω I (at< L p) z))) J))
  direct L B p g coh arg pay rd ja tz = use (look (arg old))
    where
    open At pay rd
    use : Step L u b X (just (limᵢ (p , g))) → Bounded J _ a C _
    use (indexed-node db _ pl ask) =
      let path = locate L (just p)
          _ , t = convert ja tz db (sendL path pl)
      in target coh (ask _ (pull path t))

  module Stage {v} (pay : Holds v a condition) (rd : Ready v a) where
    open At pay rd

    cy : C ≺ Y
    cy = ≺-trans (ck ⊑-refl) (ky ⊑-refl)

    atRoot : ∀ {y} → Bounded J v a C y → Step J v a Y y
    atRoot (_ , e , t) = raise (weak (≺-trans e cy)) (open-tree rd t)

    series : (g : ℕ → Ord⁺ J) → (∀ n → Bounded J v a C (just (g n))) →
             Step J v a Y (just (Σω g))
    series g k = limit-node λ n → lower cy (partial pc (λ i → just (g i)) k n)

    check : ∀ L B {x} → Coherent L B F → (∀ {u′} → Holds u′ m f → HasRank L u′ b X x) →
            Step L u b X x → Step J v a Y (just (update L B F x J))
    check L B coh arg zero-node = atRoot (back (job (earlier m (above R X)) viewM past dst tgt))
    check L B coh arg (suc-node {x = y} e t) = series (λ _ → update L B F y J)
      λ _ → target coh (_ , e , t)
    check L B coh arg (limit-node {f = g} k) = series (λ n → update L B F (g n) J)
      λ n → target coh (k n)
    check (sup r h) B coh arg (lift-node {x} {i} db l t z) = atRoot (back (job (shorter m R l)
      viewM (push (push past coh src t) (component-coherent h {F = F} x i coh)
                  (weak (≺-⊑ db src)) z) dst tgt))
    check zero _ _ _ (lift-node {i = ()} _ _ _ _)
    check L B coh arg (indexed-node {p} {g} {d} db _ pl ask) =
      limit-node λ n → sum py kept (lower cy (partial pc (λ i → just (G (address i)))
                                      (λ i → target coh (branch i)) n))
      where
      G = λ z → update L B F (g z) J
      kept : Bounded J v a Y (overStrictExtensions L J (p , λ z → G (just z)) J (id⇒ _))
      kept = Traverse.finish L p J G requirement (direct L B p g coh arg) pay rd (move (local-level tgt))
      path = locate L (just p)
      level = sendL path pl

      address = feedback-index L B p g
      branch : ∀ n → Bounded L u b X (g (address n))
      branch nothing = subst (λ z → Bounded L u b X (g z)) (coe≤-zero L (just p))
        (ask _ (pull path (zero-rank (at< L p) (level-visible level))))
      branch (sup 𝟏 h) =
        let n = h tt
            _ , e , t = branch n
            Z , k = sub coh e t (weak (≺-⊑ db src)) level
        in at-position L (just p) (update-at {F = F} coh p (g (address n)))
             (λ z → Bounded L u b X (g z)) (ask _ (pull path k))

  frame : ∀ L B {x} → Coherent L B F → (∀ {v} → Holds v m f → HasRank L v b X x) →
          Rankable J w a (just (update L B F x J))
  frame L B coh arg = Y , rank-tree small (seeA satisfied) (seeY satisfied) (pack satisfied λ pay rd →
    Stage.check pay rd L B coh arg (At.look pay rd (arg (At.old pay rd))))

step : ∀ t → (∀ {t′} → t′ ≺ t → PreservesRank t′) → PreservesRank t
step t ih q fit vm init dst tgt = _ , omega tgt
step t ih {m = m} q fit vm (push {R} {L = L} {X = X} {B = B} past coh src arg) dst tgt
  with pairB (pairB (own-level vm) (pairB (scope past) (liftB dst (local-level tgt))))
             (liftB src (localT arg))
... | pack pay k = LastTree.frame src dst (λ e → proj₁ (k e))
  (extend dst (above (U m) (R +ᴿ s X)) (level-visible tgt) pay fit)
  (λ d → ih (≺-⊑ d q)) L B coh (λ e → proj₂ (k e))

run : ∀ {w m R F J a} → Fit w (time m R) → See w m → State w m R F →
      a ⊑ m → Level J w a → Rankable J w a (just (F J))
run {m = m} {R} = rank-induction {A = PreservesRank} step (time m R) ⊑-refl
