{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Each coefficient of the argument lies below the first branch used by the collapse.
module EBO.Notation.CoefficientBound where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (suc; _+_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; m≤m+n; m≤n+m; +-suc; +-identityʳ; +-cancelˡ-≤;
                                       1+n≰n; +-monoʳ-≤; +-monoˡ-≤; ≤-pred)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import EBO.Notation.FundamentalSequences
open import EBO.Notation.NormalForm
open import EBO.Notation.Branching
open import EBO.Notation.Descent using (cons-btw; psi-btw; irrᴾ)

sz1 : ∀ u a → size (ψ u a ∷ []) ≡ suc (size u + size a)
sz1 u a = +-identityʳ (suc (size u + size a))

sz-hd : ∀ p q s → suc (size p + size q) ≤ size (ψ p q ∷ s)
sz-hd p q s = m≤m+n (suc (size p + size q)) (size s)

sz-ne : ∀ {u} → NE u → 1 ≤ size u
sz-ne {ψ w c ∷ xs} ne = s≤s z≤n

szP-pos : ∀ x → 1 ≤ sizeP x
szP-pos (ψ u a) = s≤s z≤n

suc≤+ : ∀ m {n} → 1 ≤ n → suc m ≤ m + n
suc≤+ m {n} h = subst (_≤ m + n) (trans (+-suc m 0) (cong suc (+-identityʳ m))) (+-monoʳ-≤ m h)

ss : ∀ m n → suc (suc (m + n)) ≡ m + suc (suc n)
ss m n = sym (trans (+-suc m (suc n)) (cong suc (+-suc m n)))

-- n ≥ m contradicts n+2 ≤ m+1.
ctr : ∀ {m n k} → m ≤ n → suc (suc n) ≤ k → k ≡ suc m → ⊥
ctr {m} mn h refl = 1+n≰n (≤-trans (s≤s (s≤s mn)) h)

≤-≡ : ∀ {a b c} → a ≤ b → b ≡ c → a ≤ c
≤-≡ h refl = h

ne-c1 : ∀ {u} → cof u ≡ c1 → NE u
ne-c1 {_ ∷ _} _ = ne

ne-Ω : ∀ {u μ} → cof u ≡ cΩ μ → NE u
ne-Ω {_ ∷ _} _ = ne

size-fΩ : ∀ {V ν} (w : VΩ V ν) → suc (size (fΩ w (Ωt ν))) ≡ size V
size-fΩ (ωs {x = x} w) = trans (sym (+-suc (sizeP x) _)) (cong (sizeP x +_) (size-fΩ w))
size-fΩ (ωr {u = u} e) =
  trans (cong suc (sz1 (pred u) [])) (trans (cong (λ m → suc (m + 0)) (sym su)) (sym (sz1 u [])))
  where
  su : size u ≡ suc (size (pred u))
  su = trans (cong size (sym (pred-suc u e))) (size-sucT (pred u))
size-fΩ (ωl {u = u} {μ = ν} e w) =
  trans (cong suc (sz1 (fΩ w (Ωt ν)) [])) (trans (cong (λ m → suc (m + 0)) (size-fΩ w)) (sym (sz1 u [])))
size-fΩ (ωp {u = u} {b} {μ = ν} be pen w) =
  trans (cong suc (sz1 u (fΩ w (Ωt ν))))
    (trans (cong suc (sym (+-suc (size u) _)))
      (trans (cong (λ m → suc (size u + m)) (size-fΩ w)) (sym (sz1 u b))))

node2 : ∀ {u z w c} → NE w → InG u z (ψ w c ∷ []) → suc (suc (size z)) ≤ size (ψ w c ∷ [])
node2 {w = w} {c} nw i = ≤-≡ (go i) (sym (sz1 w c)) where
  go : ∀ {z} → InG _ z (ψ w c ∷ []) → suc (suc (size z)) ≤ suc (size w + size c)
  go (gp (gh _))   = s≤s (+-monoˡ-≤ (size c) (sz-ne nw))
  go (gp (gw _ p)) = s≤s (≤-trans (G-size p) (m≤m+n (size w) (size c)))
  go (gp (gc _ p)) = s≤s (≤-trans (G-size p) (m≤n+m (size c) (size w)))
  go (gtl ())

G-size2 : ∀ {V ν u z} → VΩ V ν → InG u z V → suc (suc (size z)) ≤ size V
G-size2 (ωs {x = x} {y} {ys} w) (gp p)  = ≤-trans (s≤s (GP-size p)) (suc≤+ (sizeP x) (sz-ne {y ∷ ys} ne))
G-size2 (ωs {x = x} {y} {ys} w) (gtl p) = ≤-trans (s≤s (G-size p)) (+-monoˡ-≤ (size (y ∷ ys)) (szP-pos x))
G-size2 (ωr e) i = node2 (ne-c1 e) i
G-size2 (ωl e w) i = node2 (ne-Ω e) i
G-size2 (ωp {u = u} {μ = ν} be pen w) i = node2 (pen-ne ν u pen) i

not-self′ : ∀ {x x′ c₁} → x ≡ x′ → (x ∷ c₁) <ᵀ (x′ ∷ []) → ⊥
not-self′ e (hd< p) = irrᴾ e p
not-self′ e (tl< ())

no-small : ∀ {V ν} (w : VΩ V ν) y → suc (suc (size y)) ≤ size V → fΩ w (Ωt ν) <ᵀ y → y <ᵀ V → ⊥
no-small (ωs {x = x} {y = y′} {ys = ys} w) y sz q r with cons-btw q (inj₁ r)
... | c₀ , refl , q₀ , inj₂ refl = <ᵀ-irrefl r
... | c₀ , refl , q₀ , inj₁ r₀ =
  no-small w c₀ (+-cancelˡ-≤ (sizeP x) _ _ (subst (_≤ sizeP x + size (y′ ∷ ys)) (ss (sizeP x) (size c₀)) sz)) q₀ r₀
-- For Ω_u with u = ν+1, a term in between has leading index ν and is too large.
no-small (ωr e) y sz q (hd< (ar< ()))
no-small (ωr e) y sz q (tl< ())
no-small (ωr {u = u} e) (ψ p q′ ∷ s) sz (hd< (lv< νp)) (hd< (lv< pu))
  with <sucT (pred u) (subst (p <ᵀ_) (sym (pred-suc u e)) pu)
... | inj₁ pν   = <ᵀ-asym νp pν
... | inj₂ refl = <ᵀ-irrefl νp
no-small (ωr {u = u} e) (ψ p q′ ∷ s) sz (hd< (ar< _)) (hd< (lv< pu)) =
  ctr (≤-trans (s≤s (m≤m+n (size (pred u)) (size q′))) (sz-hd (pred u) q′ s)) sz (reg-sz u e)
  where
  reg-sz : ∀ u → cof u ≡ c1 → size (ψ u [] ∷ []) ≡ suc (suc (size (pred u)))
  reg-sz u e = trans (sz1 u []) (cong suc (trans (+-identityʳ (size u))
                 (trans (cong size (sym (pred-suc u e))) (size-sucT (pred u)))))
no-small (ωr {u = u} e) (ψ p q′ ∷ s) sz (tl< _) (hd< (lv< pu)) =
  ctr (≤-trans (s≤s (m≤m+n (size (pred u)) (size q′))) (sz-hd (pred u) q′ s)) sz
      (trans (sz1 u []) (cong suc (trans (+-identityʳ (size u))
        (trans (cong size (sym (pred-suc u e))) (size-sucT (pred u))))))
-- For Ω_u with u a limit, the leading index of a term in between lies between u[W] and u.
no-small (ωl e w) y sz q (hd< (ar< ()))
no-small (ωl e w) y sz q (tl< ())
no-small (ωl {u = u} {μ = ν} e w) (ψ p q′ ∷ s) sz (hd< (lv< fp)) (hd< (lv< pu)) =
  no-small w p (≤-pred (≤-trans (s≤s (s≤s (≤-trans (s≤s (m≤m+n (size p) (size q′))) (sz-hd p q′ s))))
                                (≤-≡ sz (trans (sz1 u []) (cong suc (+-identityʳ (size u)))))))
           fp pu
no-small (ωl {u = u} {μ = ν} e w) (ψ p q′ ∷ s) sz (hd< (ar< _)) (hd< (lv< pu)) =
  ctr (≤-trans (subst (_≤ suc (size (fΩ w (Ωt ν)) + size q′)) (size-fΩ w)
                      (s≤s (m≤m+n (size (fΩ w (Ωt ν))) (size q′))))
               (sz-hd (fΩ w (Ωt ν)) q′ s))
      sz (trans (sz1 u []) (cong suc (+-identityʳ (size u))))
no-small (ωl {u = u} {μ = ν} e w) (ψ p q′ ∷ s) sz (tl< _) (hd< (lv< pu)) =
  ctr (≤-trans (subst (_≤ suc (size (fΩ w (Ωt ν)) + 0)) (size-fΩ w)
                      (s≤s (m≤m+n (size (fΩ w (Ωt ν))) 0)))
               (sz-hd (fΩ w (Ωt ν)) [] s))
      sz (trans (sz1 u []) (cong suc (+-identityʳ (size u))))
-- For ψ_u(b), a term in between starts with ψ_u(c₀), where c₀ lies between b[W] and b.
no-small (ωp {u = u} {b} {μ = ν} be pen w) y sz q r with psi-btw (inj₁ q) (inj₁ r)
... | c₀ , c₁ , refl , l₀ , inj₂ refl = not-self′ refl r
... | c₀ , c₁ , refl , inj₂ refl , inj₁ cb =
  ctr (sz-hd u (fΩ w (Ωt ν)) c₁) sz
      (trans (sz1 u b) (cong suc (trans (cong (size u +_) (sym (size-fΩ w))) (+-suc (size u) _))))
... | c₀ , c₁ , refl , inj₁ fc , inj₁ cb =
  no-small w c₀ (+-cancelˡ-≤ (size u) _ _ (subst (_≤ size u + size b) (ss (size u) (size c₀))
                   (≤-pred (≤-trans (s≤s (s≤s (sz-hd u c₀ c₁))) (≤-≡ sz (sz1 u b))))))
           fc cb

bach : ∀ {A B ν} → NF (ψ A B ∷ []) → (w : VΩ B ν) → ∀ {x} → InG A x B → x <ᵀ fΩ w (Ωt ν)
bach {ν = ν} n w {x} i with tri x (fΩ w (Ωt ν))
... | inj₁ p = p
... | inj₂ (inj₁ refl) = ⊥-elim (1+n≰n (subst (suc (suc (size x)) ≤_) (sym (size-fΩ w)) (G-size2 w i)))
... | inj₂ (inj₂ q) = ⊥-elim (no-small w x (G-size2 w i) q (nfp-g (nf-hd n) i))
