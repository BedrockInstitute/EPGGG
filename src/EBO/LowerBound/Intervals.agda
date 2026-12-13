{-# OPTIONS --safe --without-K --lossy-unification #-}
-- A Band records a smaller normal form and the coefficients visible from it.
-- The interval argument lets a retained limit serve a range of requested indices.
module EBO.LowerBound.Intervals where

open import EBO.Notation.FundamentalSequences public
  using (T; PT; _<ᵀ_; sucT; Ωt; Ωs; c1; cω; cΩ; fsT; fsn; γT; pred; []<; hd<; lv<)
  renaming (ψ to Ψ; cof to cofinality)
open import EBO.Notation.NormalForm public
open import EBO.Notation.Descent public using (Trian; t<; T-cons; T-psi; T-sub; T-nil; TΩ; T-pred; tb; Gtri)
open import EBO.Notation.Branching using (VΩ; ωs; ωr; ωl; ωp; fΩ; vΩ; fΩ-eq; reg-eq; dom<)
open import EBO.Notation.IndexedClosure using (nf-W)
open import Data.List.Base public using ([]; _∷_; _++_; replicate)
open import Data.Sum.Base public using (inj₁; inj₂)
open import Data.Product.Base public using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality public using (_≡_; refl; cong; trans; sym; subst)

gate-NF : ∀ {x a r e} → Trian [] x a → r ≤ᵀ e → NF e → NF x →
          NF (Ψ r a ∷ []) → NF (Ψ e x ∷ [])
gate-NF v l en nx n = nf-ψ en nx
  (Gtri v (λ i → nfp-g (nf-hd n) (G-mono l i)) GB[])

Ωs<→ : ∀ {j k} → Ωs j <ᵀ Ωs k → j <ᵀ k
Ωs<→ {j} {k} p = <-≤ (<-sucT j) (<sucT k (hd<Ω p))

cap : ∀ {x k j} → NF x → x <ᵀ Ωs k → VΩ x j → j <ᵀ k
cap n l (ωs {x} v) = cap (nf-tl n) (<ᵀ-trans (tail< x _ (nf-le n) (nf-tl n)) l) v
cap {k = k} n l (ωr e) = Ωs<→ (subst (_<ᵀ Ωs k) (sym (reg-eq e)) l)
cap {k = k} {j} n l (ωl _ v) =
  <-≤ (<ᵀ-trans (<-sucT j) (dom< (nfp-u (nf-hd n)) v)) (<sucT k (hd<Ω l))
cap {k = k} {j} n l (ωp _ p v) = <-≤ (<-≤ (<-sucT j) (Pen→≤ _ _ p)) (<sucT k (hd<Ω l))

C : T → T → T
C i t = Ψ i t ∷ []

record Band (d bound X A : T) : Set where
  constructor band
  field
    cut : Trian [] X A
    low : NF A → bound ≤ᵀ X
    vis : NF A → ∀ {q θ} → q ≤ᵀ d → [] <ᵀ θ → GB q X θ → GB q d θ
    normal : NF A → NF X
open Band public

Gap Edge : T → T → T → Set
Gap d = Band d (Ωs d)
Edge d = Band d (Ωt d)

gb-pre : ∀ P {q X θ} → GB q (P ++ X) θ → GB q X θ
gb-pre P g h = g (G-++ʳ P h)

gb-ψ : ∀ e {q X θ} → q ≤ᵀ e → GB q (C e X) θ → GB q X θ
gb-ψ e l g h = g (gp (gc l h))

gap-pre : ∀ P {d M X A} → Band d M X A → Band d M (P ++ X) (P ++ A)
gap-pre [] k = k
gap-pre (x ∷ P) {d} {M} {X} {A} k = band (T-cons x (cut h))
  (λ n → inj₁ (≤-< (low h (nf-tl n)) (tail< x _ (nf-le (nf n)) (nf-tl (nf n)))))
  (λ n l p g → vis h (nf-tl n) l p (λ i → g (gtl i)))
  nf
  where
  h = gap-pre P k
  nf : NF (x ∷ (P ++ A)) → NF (x ∷ (P ++ X))
  nf n = n∷ (nf-hd n) (hd-lt (nf-le n) (t< (cut h))) (normal h (nf-tl n))

gap-ψ : ∀ e {d z X A} → d <ᵀ e → z ≤ᵀ e →
        Band d (Ωt z) X A → Band d (Ωt z) (C e X) (C e A)
gap-ψ e l m k = band (T-psi e (cut k))
  (λ n → ≤-trans′ (Ωt-mono m) (Ω≤ e _ []))
  (λ n u p g → vis k (nfp-a (nf-hd n)) u p (gb-ψ e (inj₁ (≤-< u l)) g))
  (λ n → gate-NF (cut k) (inj₂ refl) (nfp-u (nf-hd n)) (normal k (nfp-a (nf-hd n))) n)

gap-Ω : ∀ {d z X A} → Band d (Ωt z) X A → Band d (Ωt z) (Ωt X) (Ωt A)
gap-Ω {d} {z} k = band (T-sub (cut k))
  (λ n → inj₁ (hd< (lv< (<-≤ (<Ωt z) (low k (nfp-u (nf-hd n)))))))
  (λ n l p g → vis k (nfp-u (nf-hd n)) l p (λ i → g (into-head (nf n) i)))
  nf
  where nf = λ n → nf-Ω (normal k (nfp-u (nf-hd n)))

interval-bound : ∀ {A k i X} → NF A → A <ᵀ Ωs k → Gap i X A → i <ᵀ k
interval-bound n l v = Ωs<→ (≤-< (low v n) (<ᵀ-trans (t< (cut v)) l))

below : ∀ i {θ} → C i θ <ᵀ Ωs i
below i = hd< (lv< (<-sucT i))

gap-edge : ∀ {i X A} → Gap i X A → Edge i X A
gap-edge {i} k = band (cut k)
  (λ n → inj₁ (<-≤ (below i) (low k n))) (vis k) (normal k)

edge : ∀ {A i} (v : VΩ A i) → Edge i (fΩ v (Ωt i)) A
edge (ωs {x} v) = gap-pre (x ∷ []) (edge v)
edge v@(ωr e) = band (T-sub (T-pred _ e)) (λ _ → inj₂ refl)
  (λ n l p g h → g (gp (gw l h))) (λ n → nf-W n v)
edge (ωl _ v) = gap-Ω (edge v)
edge (ωp {u} {μ = i} _ h v) = gap-ψ u l (inj₁ l) (edge v)
  where l = <-≤ (<-sucT i) (Pen→≤ _ _ h)

indexed-edge : ∀ {A i} → cofinality A ≡ cΩ i → Edge i (fsT A (Ωt i)) A
indexed-edge {A} {i} c = subst (λ X → Edge i X A) (sym (fΩ-eq (vΩ A c) (Ωt i))) (edge (vΩ A c))

middle : ∀ {d M Z k i} → Band d M Z k → Z ≤ᵀ i → i <ᵀ k →
         ∀ {q θ} → [] <ᵀ θ → GB q i θ → GB q Z θ
middle v (inj₂ refl) u p g = g
middle {i = i} v (inj₁ l) u {q} p g h with tb (cut v) q i l (inj₁ u) h
... | inj₁ (z , j , t) = ≤-< t (g j)
... | inj₂ (inj₁ refl) = p
... | inj₂ (inj₂ (z , () , t))

aggregate : ∀ {d M Z k i X A} → Band d M Z k → NF k → d <ᵀ i → Z ≤ᵀ i → i <ᵀ k →
             Edge i X A → Gap d X A
aggregate v nk di zi ik e = band (cut e)
  (λ n → ≤-trans′ (Ωt-mono (sucT≤ di)) (low e n))
  (λ n q p g → vis v nk q p (middle v zi ik p (vis e n (≤-trans′ q (inj₁ di)) p g)))
  (normal e)
