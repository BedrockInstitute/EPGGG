{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Closure of 𝒲 A below Ω_{l+1} under sums, Ω and ψ, after 4.17.
module EBO.WellFoundedness.Closure where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)

open import EBO.Notation.Terms hiding (lt; eq; gt)
open import EBO.Notation.NormalForm
open import EBO.WellFoundedness.DistinguishedSets using (Pred; C; cl; c0; c+; cΩ; cψ; M; τ; 𝒲; sup)
open import EBO.WellFoundedness.AccessiblePart

module ClosedBelow {ℓ} (A : Pred ℓ) (h : ∀ {y} → A y → M A y) (l : T) (E : Agree (Ωt l) A (𝒲 A)) where

  K : T
  K = Ωs l

  -- For l′ ≤ l the set C A l′ contains every element of 𝒲 A (4.7 (b)).
  side : ∀ {k y} → 𝒲 A y → k ≤ᵀ l → C A k y
  side {k} {y} w kl with tri (hs y) k
  ... | inj₁ p           = cl (proj₂ (E (<-≤ (hs<Ω p) (Ωt-mono kl))) w) (hs<Ω p)
  ... | inj₂ (inj₁ refl) = 𝒲-M w
  ... | inj₂ (inj₂ p)    = C-anti h (inj₁ p) (𝒲-M w)

  leaf : ∀ {k z} → k ≤ᵀ l → z <ᵀ Ωt k → A z → 𝒲 A z
  leaf kl p = proj₁ (E (<-≤ p (Ωt-mono kl)))

  W-+ : ∀ {v e ys} → 𝒲 A (ψ v e ∷ []) → 𝒲 A ys → NF (ψ v e ∷ ys) → (ψ v e ∷ ys) <ᵀ K → 𝒲 A (ψ v e ∷ ys)
  W-+ {ys = []} wx _ _ _ = wx
  W-+ {v} {e} {ψ w a ∷ ys} wx wy@(sup _ _ f) n k = sup n (c+ (𝒲-M wx) (side wy (lvl k))) τ⊆
    where
      τ⊆ : ∀ {d} → τ A (ψ v e ∷ ψ w a ∷ ys) d → 𝒲 A d
      τ⊆ (_ , _ , []<)                     = 0∈𝒲
      τ⊆ (nd , cd , hd< p)                 = 𝒲-τ wx (nd , cd , hd< p)
      τ⊆ {ψ _ _ ∷ []} (_ , _ , tl< _)      = wx
      τ⊆ {ψ _ _ ∷ _ ∷ _} (nd , cd , tl< q) =
        W-+ wx (f (nf-tl nd , C-anti h (sub≤ (nf-le n)) (proj₂ (inv+ cd)) , q)) nd (<ᵀ-trans (tl< q) k)

  W-Ω : ∀ {b} → 𝒲 A b → b ≤ᵀ l → 𝒲 A (Ωt b)
  W-Ω = 𝒲-ind {B = λ b → b ≤ᵀ l → 𝒲 A (Ωt b)} step
    where
      step : ∀ {b} → 𝒲 A b → (∀ {y} → τ A b y → y ≤ᵀ l → 𝒲 A (Ωt y)) → b ≤ᵀ l → 𝒲 A (Ωt b)
      step {b} wb ih bl = sup (nf-Ω (𝒲-NF wb)) (cΩ (side wb bl)) (λ (nd , cd , p) → go nd cd p)
        where
          ΩK : Ωt b <ᵀ K
          ΩK = lvl⁻ bl
          go : ∀ {d} → NF d → C A b d → d <ᵀ Ωt b → 𝒲 A d
          go nd (cl a p) _              = leaf bl p a
          go nd c0 _                    = 0∈𝒲
          go nd (c+ {ψ _ _} dx dys) p   =
            W-+ (go (nf-h nd) dx (<ᵀ-trans h<s p)) (go (nf-tl nd) dys (<ᵀ-trans (t<s nd) p)) nd (<ᵀ-trans p ΩK)
          go nd (cΩ dw) p               =
            ih (nfp-u (nf-hd nd) , C-anti h (hs≤ b) dw , hd<Ω p) (≤-trans′ (inj₁ (hd<Ω p)) bl)
          go nd (cψ q _ _) p            = ⊥-elim (≤¬> q (hd<Ω p))

  W-suc : ∀ {t} → 𝒲 A t → sucT t <ᵀ K → 𝒲 A (sucT t)
  W-suc {t = []} _ _ = W-Ω 0∈𝒲 ([]≤ l)
  W-suc {ψ _ _ ∷ []} w k = W-+ w (W-Ω 0∈𝒲 ([]≤ l)) (nf-suc (𝒲-NF w)) k
  W-suc {ψ _ _ ∷ _ ∷ _} w k =
    W-+ (W-hd w) (W-suc (W-tl w) (<ᵀ-trans (t<s (nf-suc (𝒲-NF w))) k)) (nf-suc (𝒲-NF w)) k

  under : ∀ {ℓ′} {Z : Pred ℓ′} → (∀ {z} → Z z → z <ᵀ K → 𝒲 A z)
        → ∀ {d} → NF d → C Z (sucT l) d → d <ᵀ K → 𝒲 A d
  under zw nd (cl a p) _            = zw a p
  under zw nd c0 _                  = 0∈𝒲
  under zw nd (c+ {ψ _ _} dx dys) p =
    W-+ (under zw (nf-h nd) dx (<ᵀ-trans h<s p)) (under zw (nf-tl nd) dys (<ᵀ-trans (t<s nd) p)) nd p
  under zw nd (cΩ dv) p             = W-Ω (under zw (nfp-u (nf-hd nd)) dv (≤→<Ωs (lvl p))) (lvl p)
  under zw nd (cψ q _ _) p          = ⊥-elim (≤¬> q (hd<Ω p))

  W-ψ : ∀ {y} → 𝒲 A y → hs y ≤ᵀ l → ∀ {w} → 𝒲 A w → w ≤ᵀ l → NF (ψ w y ∷ []) → 𝒲 A (ψ w y ∷ [])
  W-ψ = 𝒲-ind {B = Q} step
    where
      Q : Pred ℓ
      Q y = hs y ≤ᵀ l → ∀ {w} → 𝒲 A w → w ≤ᵀ l → NF (ψ w y ∷ []) → 𝒲 A (ψ w y ∷ [])
      step : ∀ {y} → 𝒲 A y → (∀ {c} → τ A y c → Q c) → Q y
      step {y} wy ih yl {w} ww wl nf =
        sup nf (cψ (inj₂ refl) (side ww wl) (side wy wl))
               (λ (nu , cu , u<) → star nu cu (lt⇒GB nu u<) (<ᵀ-trans u< (lvl⁻ wl)))
        where
          yK : y <ᵀ K
          yK = lvl⁻ yl
          star : ∀ {u} → NF u → C A w u → GB w u y → u <ᵀ K → 𝒲 A u
          star nu (cl a p) g k = leaf wl p a
          star nu c0 g k = 0∈𝒲
          star nu (c+ {ψ _ _} dx dys) g k =
            W-+ (star (nf-h nu) dx (λ { (gp i) → g (gp i) ; (gtl ()) }) (<ᵀ-trans h<s k))
                (star (nf-tl nu) dys (λ i → g (gtl i)) (<ᵀ-trans (t<s nu) k)) nu k
          star nu (cΩ {w = v} dv) g k = W-Ω (star nv dv gv (≤→<Ωs (lvl k))) (lvl k)
            where
              nv = nfp-u (nf-hd nu)
              gv : GB w v y
              gv with dec≤ v w
              ... | inj₁ vw = λ i → ⊥-elim (noG-le nv vw i)
              ... | inj₂ wv = λ i → g (gp (gw (inj₁ wv) i))
          star nu (cψ {w = v} {c = c} wv dv dc) g k =
            ih (nc , side wc yl , c<y) (≤-trans′ (hs-mono (inj₁ c<y)) yl) wv′ (lvl k) nu
            where
              nc = nfp-a (nf-hd nu)
              c<y = g (gp (gh wv))
              wv′ = star (nfp-u (nf-hd nu)) dv (λ i → g (gp (gw wv i))) (≤→<Ωs (lvl k))
              wc  = star nc dc (λ i → g (gp (gc wv i))) (<ᵀ-trans c<y yK)
