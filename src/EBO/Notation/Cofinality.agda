{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Every smaller normal form is overtaken by a countable fundamental sequence.
-- For a term-indexed family, gate isolates the coefficient that the index must exceed.
module EBO.Notation.Cofinality where

open import Data.List.Base using ([]; _∷_; replicate)
open import Data.Nat.Base using (ℕ; zero; suc; s≤s) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties using (≤-trans; ≤-refl)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import EBO.Notation.FundamentalSequences
open import EBO.Notation.NormalForm
open import EBO.Notation.Branching
open import EBO.Notation.IndexedClosure using (NFΩ)

data Gate (ν c : T) (F : T → Set) : Set where
  free : (∀ θ → F θ) → Gate ν c F
  need : ∀ {z} → InG ν z c → (∀ {θ} → z <ᵀ θ → F θ) → Gate ν c F

mapGate : ∀ {ν c d F G} → (∀ {z} → InG ν z c → InG ν z d) →
          (∀ {θ} → F θ → G θ) → Gate ν c F → Gate ν d G
mapGate h f (free g) = free λ θ → f (g θ)
mapGate h f (need i g) = need (h i) λ l → f (g l)

regular : ∀ {c ν} → c <ᵀ Ωs ν → Gate ν c (λ θ → c <ᵀ (ψ ν θ ∷ []))
regular []< = free λ _ → []<
regular {ν = ν} (hd< (lv< l)) with <sucT ν l
... | inj₁ p = free λ _ → hd< (lv< p)
... | inj₂ refl = need (gp (gh (inj₂ refl))) λ r → hd< (ar< r)

gate : ∀ {b ν c} (v : VΩ b ν) → NF c → c <ᵀ b →
       Gate ν c (λ θ → c <ᵀ fΩ v (ψ ν θ ∷ []))
gate (ωs v) n []< = free λ _ → []<
gate (ωs v) n (hd< l) = free λ _ → hd< l
gate (ωs v) n (tl< l) = mapGate gtl tl< (gate v (nf-tl n) l)
gate {c = c} (ωr e) n l = regular (subst (c <ᵀ_) (sym (reg-eq e)) l)
gate (ωl e v) n []< = free λ _ → []<
gate (ωl e v) n (hd< (lv< l)) =
  mapGate (into-head n) (λ r → hd< (lv< r)) (gate v (nfp-u (nf-hd n)) l)
gate (ωp e h v) n []< = free λ _ → []<
gate (ωp e h v) n (hd< (lv< l)) = free λ _ → hd< (lv< l)
gate {ν = ν} (ωp e h v) n (hd< (ar< l)) =
  mapGate (λ i → gp (gc (inj₁ (<-≤ (<-sucT ν) (Pen→≤ _ _ h))) i))
    (λ r → hd< (ar< r)) (gate v (nfp-a (nf-hd n)) l)

fill : ∀ {ν c F θ} → Gate ν c F → GB ν c θ → F θ
fill (free f) g = f _
fill (need i f) g = f (g i)

indexed-cofinal : ∀ {κ h i θ} → cof κ ≡ cΩ h → NF κ → NF (ψ h θ ∷ []) → NF i →
          i <ᵀ κ → GB h i θ → NF (fsT κ (ψ h θ ∷ [])) × (i <ᵀ fsT κ (ψ h θ ∷ []))
indexed-cofinal {κ} {h} {θ = θ} c nk ny ni l g rewrite fΩ-eq (vΩ κ c) (ψ h θ ∷ []) =
  NFΩ nk (vΩ κ c) ny (hd< (lv< (<-sucT h))) , fill (gate (vΩ κ c) ni l) g

chain : ∀ m {b ν c} (v : VΩ b ν) → size c ≤ℕ m → NF c → c <ᵀ b → GB ν c b →
        Σ ℕ λ n → c <ᵀ fΩ v (γ v n)
chain m v h n l g with gate v n l
... | free f = 0 , f []
... | need i f with m | ≤-trans (G-size i) h
...   | zero | ()
...   | suc j | s≤s k with chain j v k (G-NF n i) (g i) (λ b → g (G-trans b i))
...     | r , p = suc r , f p

repb : ∀ x {vs} → NF vs → HdLe x vs → Σ ℕ λ m → vs <ᵀ replicate (suc m) x
repb x n[] _ = 0 , []<
repb x (n∷ _ _ _) (inj₁ p) = 0 , hd< p
repb x nvs@(n∷ _ _ nys) (inj₂ refl) with repb x nys (nf-le nvs)
... | m , r = suc m , tl< r

cofinal : ∀ {u v} (w : Vω u) → NF v → v <ᵀ u → Σ ℕ λ n → v <ᵀ fω w n
cofinal (ws w) n []< = 0 , []<
cofinal (ws w) n (hd< q) = 0 , hd< q
cofinal (ws w) n (tl< q) with cofinal w (nf-tl n) q
... | j , r = j , tl< r
cofinal (wl _ w) n []< = 0 , []<
cofinal (wl _ w) n (hd< (lv< q)) with cofinal w (nfp-u (nf-hd n)) q
... | j , r = j , hd< (lv< r)
cofinal (w4 e) n []< = 1 , []<
cofinal (w4 e) n (hd< (lv< q)) = 1 , hd< (lv< q)
cofinal (w4 {u} {b} e) n (hd< (ar< {a = a} q))
  with <sucT (pred b) (subst (a <ᵀ_) (sym (pred-suc b e)) q)
... | inj₁ r = 1 , hd< (ar< r)
... | inj₂ refl with repb (ψ u a) (nf-tl n) (nf-le n)
...   | j , r = suc (suc j) , tl< r
cofinal (w5 _ w) n []< = 0 , []<
cofinal (w5 _ w) n (hd< (lv< q)) = 0 , hd< (lv< q)
cofinal (w5 _ w) n (hd< (ar< q)) with cofinal w (nfp-a (nf-hd n)) q
... | j , r = j , hd< (ar< r)
cofinal (w6 _ _ v) n []< = 0 , []<
cofinal (w6 _ _ v) n (hd< (lv< q)) = 0 , hd< (lv< q)
cofinal (w6 {u} {ν = ν} _ e v) n (hd< (ar< {a = a} q))
  with chain (size a) v ≤-refl (nfp-a (nf-hd n)) q
         (λ i → <ᵀ-trans (nfp-g (nf-hd n) (G-mono (gt→≤ ν u e) i)) q)
... | j , r = j , hd< (ar< r)

cof-ω : ∀ u → cof u ≡ cω → ∀ {v} → NF v → v <ᵀ u → Σ ℕ λ n → v <ᵀ fsn u n
cof-ω u e n l with cofinal (vω u e) n l
... | j , r = j , subst (_ <ᵀ_) (sym (fω-eq (vω u e) j)) r
