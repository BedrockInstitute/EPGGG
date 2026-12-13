{-# OPTIONS --safe --without-K #-}
-- The order on normal forms is well founded. Closure and descent of the
-- branches turn that fact into the specific HC derivations required by Bounds.
module EBO.WellFoundedness where

open import EBO.Notation as N using (HC; h0; h1; hω; CollapsedTowerHC)
open import EBO.Notation.Encoding using (code; cof-code; pred-code; fs-code; ψ₀-tower-code)
open import EBO.Notation.NormalForm using (NF; Ctbl; c∷; c[]; nf-pred; Ctbl-pred)
open import EBO.Notation.Descent using (t<; T-pred)
open import EBO.Notation.CountableClosure using (cl-fsn-NF; trian-fsn; Ctbl-fsn; Ctbl-cof)
open import EBO.Notation.Tower using (nf-row)
open import EBO.WellFoundedness.NormalForms using (Acc′; acc; wf)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Empty using (⊥-elim)

private
  expand : ∀ t {s} → s ≡ code t → NF s → Ctbl s → Acc′ s → HC t
  expand t refl normal small (acc descend) with N.cof t in tag | cof-code t
  ... | N.c0   | _ = h0 tag
  ... | N.c1   | e =
    let nf = nf-pred normal
    in h1 tag (expand (N.pred t) (pred-code t) nf (Ctbl-pred small) (descend nf (t< (T-pred _ e))))
  ... | N.cω   | e = hω tag λ n →
    let nf = cl-fsn-NF normal e n
    in expand (N.fs t n) (fs-code t n) nf (Ctbl-fsn small e n) (descend nf (t< (trian-fsn normal e n)))
  ... | N.cΩ k | e = ⊥-elim (Ctbl-cof small e)

hereditarily-countable : ∀ t {s} → s ≡ code t → NF s → Ctbl s → HC t
hereditarily-countable t eq normal small = expand t eq normal small (wf normal)

witness : CollapsedTowerHC
witness n = hereditarily-countable (N.ψ₀ N.Λ[ n ]) (ψ₀-tower-code n) (nf-row n) (c∷ c[])
