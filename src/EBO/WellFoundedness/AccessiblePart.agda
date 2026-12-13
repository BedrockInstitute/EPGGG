{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Varying the cut or the generating set in C and its accessible part 𝒲.
module EBO.WellFoundedness.AccessiblePart where

open import Level using (Level)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; swap)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (refl)

open import EBO.Notation.Terms hiding (lt; eq; gt)
open import EBO.Notation.NormalForm
open import EBO.WellFoundedness.DistinguishedSets using (Pred; C; cl; c0; c+; cΩ; cψ; M; τ; 𝒲; sup; C-all)

private variable
  ℓ ℓ′ : Level

module _ {A : Pred ℓ} {B : Pred ℓ′} {k : T} (f : ∀ {z} → z <ᵀ Ωt k → A z → B z) where
  C-cong : ∀ {y} → C A k y → C B k y
  C-cong (cl a p)     = cl (f p a) p
  C-cong c0           = c0
  C-cong (c+ x y)     = c+ (C-cong x) (C-cong y)
  C-cong (cΩ w)       = cΩ (C-cong w)
  C-cong (cψ q w c)   = cψ q (C-cong w) (C-cong c)

module _ {A : Pred ℓ} where
  C-up : ∀ {k k′ y} → k ≤ᵀ k′ → NF y → y <ᵀ Ωt k → C A k y → C A k′ y
  C-up kk ny p (cl a q)            = cl a (<-≤ q (Ωt-mono kk))
  C-up kk ny p c0                  = c0
  C-up kk ny p (c+ {ψ v e} dx dys) =
    c+ (C-up kk (nf-h ny) (<ᵀ-trans h<s p) dx) (C-up kk (nf-tl ny) (<ᵀ-trans (t<s ny) p) dys)
  C-up {k} kk ny p (cΩ dw)         = cΩ (C-up kk (nfp-u (nf-hd ny)) (<ᵀ-trans (hd<Ω p) (<Ωt k)) dw)
  C-up kk ny p (cψ q _ _)          = ⊥-elim (<ᵀ-irrefl (≤-< q (hd<Ω p)))

  C-hs : ∀ {v e ds} → C A v (ψ v e ∷ ds) → C A v v
  C-hs (cl _ p)     = ⊥-elim (noleaf p)
  C-hs (c+ dx _)    = C-hs dx
  C-hs (cΩ dv)      = dv
  C-hs (cψ _ dv _)  = dv

  inv+ : ∀ {v e y ys} → C A v (ψ v e ∷ y ∷ ys) → C A v (ψ v e ∷ []) × C A v (y ∷ ys)
  inv+ (cl _ p)    = ⊥-elim (noleaf p)
  inv+ (c+ dx dys) = dx , dys

  C-lift : ∀ {k y} → hs y ≤ᵀ k → (y <ᵀ Ωt k → A y) → C A (hs y) y → C A k y
  C-lift (inj₁ p)    a _ = cl (a (hs<Ω p)) (hs<Ω p)
  C-lift (inj₂ refl) _ c = c

decΩ : ∀ k v e ys → ((ψ v e ∷ ys) <ᵀ Ωt k) ⊎ (k ≤ᵀ v)
decΩ k v e ys with dec≤ (Ωt k) (ψ v e ∷ ys)
... | inj₁ q = inj₂ (Ω≤→ q)
... | inj₂ p = inj₁ p

module _ {A : Pred ℓ} (h : ∀ {y} → A y → M A y) where
  antiT : ∀ {k k′} y → k ≤ᵀ k′ → C A k′ y → C A k y
  antiP : ∀ {k k′} v e → k ≤ᵀ k′ → C A k′ (ψ v e ∷ []) → C A k (ψ v e ∷ [])
  antiN : ∀ {k} v e → k ≤ᵀ v → C A v (ψ v e ∷ []) → C A k (ψ v e ∷ [])

  antiT [] _ _ = c0
  antiT (ψ v e ∷ []) q d = antiP v e q d
  antiT {k} (ψ v e ∷ tl@(_ ∷ _)) q (cl a p) =
    [ cl a , (λ kv → c+ (antiN v e kv (proj₁ (inv+ (h a)))) (antiT tl kv (proj₂ (inv+ (h a))))) ]′ (decΩ k v e tl)
  antiT (ψ v e ∷ tl@(_ ∷ _)) q (c+ dx dys) = c+ (antiP v e q dx) (antiT tl q dys)

  antiP {k} v e q (cl a p)   = [ cl a , (λ kv → antiN v e kv (h a)) ]′ (decΩ k v e [])
  antiP v [] q (cΩ dv)       = cΩ (antiT v q dv)
  antiP v e q (cψ q′ dv dc)  = cψ (≤-trans′ q q′) (antiT v q dv) (antiT e q dc)

  antiN v e _ (cl _ p)      = ⊥-elim (noleaf p)
  antiN v [] kv (cΩ dv)     = cΩ (antiT v kv dv)
  antiN v e kv (cψ _ dv dc) = cψ kv (antiT v kv dv) (antiT e kv dc)

  C-anti : ∀ {k k′ y} → k ≤ᵀ k′ → C A k′ y → C A k y
  C-anti q d = antiT _ q d

module _ {A : Pred ℓ} where
  0∈𝒲 : 𝒲 A []
  0∈𝒲 = sup n[] c0 (λ { (_ , _ , ()) })

  𝒲-NF : ∀ {a} → 𝒲 A a → NF a
  𝒲-NF (sup n _ _) = n

  𝒲-M : ∀ {a} → 𝒲 A a → M A a
  𝒲-M (sup _ m _) = m

  𝒲-τ : ∀ {a y} → 𝒲 A a → τ A a y → 𝒲 A y
  𝒲-τ (sup _ _ f) t = f t

  𝒲-ind : ∀ {ℓ″} {B : Pred ℓ″} → (∀ {a} → 𝒲 A a → (∀ {y} → τ A a y → B y) → B a) → ∀ {a} → 𝒲 A a → B a
  𝒲-ind st w@(sup _ _ f) = st w (λ t → 𝒲-ind st (f t))

  W-hs : ∀ {v e ds} → 𝒲 A (ψ v e ∷ ds) → 𝒲 A v
  W-hs {v} {e} {ds} w = 𝒲-τ w (nfp-u (nf-hd (𝒲-NF w)) , C-hs (𝒲-M w) , idx< v e ds)

  W-hd : ∀ {v e y ys} → 𝒲 A (ψ v e ∷ y ∷ ys) → 𝒲 A (ψ v e ∷ [])
  W-hd w = 𝒲-τ w (nf-h (𝒲-NF w) , proj₁ (inv+ (𝒲-M w)) , h<s)

  W-tl : ∀ {v e y ys} → 𝒲 A (ψ v e ∷ y ∷ ys) → 𝒲 A (y ∷ ys)
  W-tl w = 𝒲-τ w (nf-tl (𝒲-NF w) , proj₂ (inv+ (𝒲-M w)) , t<s (𝒲-NF w))

Agree : T → Pred ℓ → Pred ℓ′ → Set _
Agree c A B = ∀ {z} → z <ᵀ c → (A z → B z) × (B z → A z)

flip : ∀ {c} {A : Pred ℓ} {B : Pred ℓ′} → Agree c A B → Agree c B A
flip ag p = swap (ag p)

𝒲-cong : ∀ {l y} {A : Pred ℓ} {B : Pred ℓ′} → Agree (Ωt l) A B → hs y ≤ᵀ l → 𝒲 A y → 𝒲 B y
𝒲-cong {l = l} {y} ag yl (sup n m f) =
  sup n (C-cong (λ p → proj₁ (ag (lt p))) m)
        (λ (nz , cz , z<) → 𝒲-cong ag (≤-trans′ (hs-mono (inj₁ z<)) yl)
                                    (f (nz , C-cong (λ p → proj₂ (ag (lt p))) cz , z<)))
  where
    lt : ∀ {z} → z <ᵀ Ωt (hs y) → z <ᵀ Ωt l
    lt p = <-≤ p (Ωt-mono yl)

𝒲-cong≤ : ∀ {c y} {A : Pred ℓ} {B : Pred ℓ′} → Agree c A B → y ≤ᵀ c → 𝒲 A y → 𝒲 B y
𝒲-cong≤ {y = []} _ _ _ = 0∈𝒲
𝒲-cong≤ {y = ψ v e ∷ ys} ag yc w = 𝒲-cong (λ p → ag (<-≤ (<-≤ p (Ω≤ v e ys)) yc)) (inj₂ refl) w

C-cong-at : ∀ {a y} {A : Pred ℓ} {B : Pred ℓ′} → Agree a A B → C A (hs a) y → C B (hs a) y
C-cong-at {a = []} {y} _ _ = C-all y
C-cong-at {a = ψ v e ∷ as} ag d = C-cong (λ p → proj₁ (ag (<-≤ p (Ω≤ v e as)))) d
