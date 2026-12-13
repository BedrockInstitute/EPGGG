{-# OPTIONS --safe --without-K --lossy-unification #-}
-- A strictly descending labelling by normal forms gives a strict upper bound
-- as soon as the label at the root lies below a countable term.
module EBO.UpperBound.Marking where

open import EBO.Comparison
import EBO.Statement as B
open import EBO.Notation.Terms using (T; ψ; pred; Ωs; EBOψ; _<ᵀ_; lv<; hd<; ar<; tl<)
open import EBO.Notation.Tower using (nf-row; upper-index)
open import EBO.Notation.NormalForm
open import EBO.Notation.FundamentalSequences using (pred-suc)
open import EBO.Notation.Branching using (cof0; ne)
open import EBO.Notation.CountableClosure using (cl-fsn-NF)
open import EBO.Notation.Cofinality using (cof-ω)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)

data Mark : BrouwerTree → T → Set where
  mz : ∀ {s} → Mark B.zero s
  ms : ∀ {s x t} → NF t → t <ᵀ s → Mark x t → Mark (B.suc x) s
  ml : ∀ {s f} → (∀ n → Σ T λ t → NF t × t <ᵀ s × Mark (f n) t) → Mark (B.lim f) s

Fits : BrouwerTree → T → Set
Fits x r = ∀ {s y} → NF s → s ⇓ y → r ≤ᵀ s → x ≼ y

strict : ∀ {x r s y} → NF r → Fits x r → NF s → s ⇓ y → r <ᵀ s → B.suc x ≼ y
strict {s = []} _ _ _ (u0 _) ()
strict {s = _ ∷ _} _ _ _ (u0 e) _ = ⊥-elim (cof0 _ ne e)
strict {r = r} {s} nr f ns (u1 e h) p =
  s≼s (f (nf-pred ns) h (<sucT (pred s) (subst (r <ᵀ_) (sym (pred-suc s e)) p)))
strict {s = s} nr f ns (uω e h) p with cof-ω s e nr p
... | n , q = ≼l n (strict nr f (cl-fsn-NF ns e n) (h n) q)

fit : ∀ {x r} → Mark x r → Fits x r
fit mz ns h p = z≼
fit (ms nt q d) ns h p = strict nt (fit d) ns h (<-≤ q p)
fit (ml b) ns h p = l≼ λ n →
  let t , nt , q , d = b n in fit d ns h (inj₁ (<-≤ q p))

ctbl-raw : ∀ {t} → NF t → t <ᵀ Ωs [] → Ctbl t
ctbl-raw n[] _ = c[]
ctbl-raw {ψ u a ∷ ts} n (hd< (ar< ()))
ctbl-raw {ψ u a ∷ ts} n (tl< ())
ctbl-raw {ψ u a ∷ ts} n p@(hd< (lv< q)) with <sucT [] q
... | inj₁ ()
... | inj₂ refl = c∷ (ctbl-raw (nf-tl n)
    (<ᵀ-trans (tail< (ψ [] a) ts (nf-le n) (nf-tl n)) p))

Ranked : BrouwerTree → Set
Ranked x = Σ T λ r → NF r × Ctbl r × Mark x r

UnderTower : BrouwerTree → Set
UnderTower x = Σ ℕ λ k → ∀ {y} → EBOψ k ⇓ y → B.suc x ≼ y

below : ∀ {x r} → NF r → Ctbl r → Mark x r → UnderTower x
below nr c d with upper-index c
... | k , p = k , λ h → strict nr (fit d) (nf-row k) h p
