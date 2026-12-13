{-# OPTIONS --safe --without-K #-}
-- The judgement t ⇓ x says that x unfolds the list-coded term t.
-- Both bounds use the trees and comparison relation of the statement.
module EBO.Comparison where

open import EBO.Statement as B public using (BrouwerTree; _≼_; z≼; s≼s; ≼l; l≼;
  realiseTree; realiseTerm; realiseNotation)
open import EBO.Notation using (HC; h0; h1; hω; CollapsedTowerHC)
open import EBO.Notation.FundamentalSequences using (T; cof; c0; c1; cω; pred; fsn; EBOψ)
open import EBO.Notation.Encoding using (code; kind; cof-code; pred-code; fs-code; ψ₀-tower-code)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)

infix 4 _⇓_
data _⇓_ (t : T) : BrouwerTree → Set where
  u0 : cof t ≡ c0 → t ⇓ B.zero
  u1 : ∀ {x} → cof t ≡ c1 → pred t ⇓ x → t ⇓ B.suc x
  uω : ∀ {f} → cof t ≡ cω → (∀ n → fsn t n ⇓ f n) → t ⇓ B.lim f

unfold : ∀ {t u} → u ≡ code t → (p : HC t) → u ⇓ realiseTerm p
unfold {t} refl (h0 e)   = u0 (trans (cof-code t) (cong kind e))
unfold {t} refl (h1 e p) = u1 (trans (cof-code t) (cong kind e)) (unfold (pred-code t) p)
unfold {t} refl (hω e f) = uω (trans (cof-code t) (cong kind e)) λ n → unfold (fs-code t n) (f n)

unfold-tower : ∀ (h : CollapsedTowerHC) n → EBOψ n ⇓ realiseTerm (h n)
unfold-tower h n = unfold (ψ₀-tower-code n) (h n)

below-limit : ∀ {f y} → B.lim f ≼ y → ∀ n → f n ≼ y
below-limit (l≼ p) n = p n
below-limit (≼l m p) n = ≼l m (below-limit p n)

mutual
  raise-right : ∀ {x y} → x ≼ y → x ≼ B.suc y
  raise-right {B.zero} _ = z≼
  raise-right {B.suc x} p = s≼s (drop-successor p)
  raise-right {B.lim f} p = l≼ λ n → raise-right {f n} (below-limit p n)

  drop-successor : ∀ {x y} → B.suc x ≼ y → x ≼ y
  drop-successor (s≼s p) = raise-right p
  drop-successor (≼l n p) = ≼l n (drop-successor p)
