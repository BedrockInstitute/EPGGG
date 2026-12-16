{-# OPTIONS --safe --without-K --lossy-unification #-}
-- The value obtained by expanding fundamental sequences is the order type.
-- For a countable normal form t with value x, the theorem `rank` says that x is the
-- least upper bound of y+1 over all normal forms s < t with value y. This is the
-- recursion that defines order type. `order-type` is the same statement for all
-- countable normal forms together, whose bound is the reference value in Bounds.
module EBO.OrderType where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

import EBO.Statement as B
open import EBO.Comparison
open import EBO.Notation using (CollapsedTowerHC)
open import EBO.Notation.Cofinality using (cof-ω)
open import EBO.Notation.CountableClosure using (cl-fsn-NF; trian-fsn)
open import EBO.Notation.Descent using (t<; T-pred)
open import EBO.Notation.Encoding using (decode; code-decode)
open import EBO.Notation.FundamentalSequences
open import EBO.Notation.NormalForm
open import EBO.Notation.Order
open import EBO.Notation.Tower using (nf-row; upper-index)
open import EBO.WellFoundedness using (hereditarily-countable)

-- x is the least upper bound of y+1 over the normal forms s in P with value y.
record Supremum (P : T → Set) (x : BrouwerTree) : Set where
  field
    above : ∀ {s y} → NF s → P s → s ⇓ y → B.suc y ≼ x
    least : ∀ z → (∀ {s y} → NF s → P s → s ⇓ y → B.suc y ≼ z) → x ≼ z

value-unique : ∀ {t x y} → t ⇓ x → t ⇓ y → x ≼ y
value-unique (u0 _) _ = z≼
value-unique (u1 _ p) (u1 _ q) = s≼s (value-unique p q)
value-unique (uω _ f) (uω _ g) = l≼ λ n → ≼l n (value-unique (f n) (g n))
value-unique (u1 e _) (u0 d) with () ← subst (_≡ c0) e d
value-unique (u1 e _) (uω d _) with () ← subst (_≡ cω) e d
value-unique (uω e _) (u0 d) with () ← subst (_≡ c0) e d
value-unique (uω e _) (u1 d _) with () ← subst (_≡ c1) e d

cofA≢c0 : ∀ u c → cofA u c ≡ c0 → ⊥
cofA≢c0 u (cΩ k) e with cmpᵀ (sucT k) u
cofA≢c0 u (cΩ k) () | lt
cofA≢c0 u (cΩ k) () | eq
cofA≢c0 u (cΩ k) () | gt

cofψ0-c0 : ∀ u c → cofψ0 u c ≡ c0 → c ≡ c0
cofψ0-c0 u c0 _ = refl

only-zero : ∀ t → cof t ≡ c0 → t ≡ []
only-zero [] _ = refl
only-zero (_ ∷ xs@(_ ∷ _)) e with () ← only-zero xs e
only-zero (ψ u (y ∷ ys) ∷ []) e = ⊥-elim (cofA≢c0 u (cof (y ∷ ys)) e)
only-zero (ψ u@(_ ∷ _) [] ∷ []) e with () ← only-zero u (cofψ0-c0 u (cof u) e)

rank-above : ∀ {t x} → NF t → t ⇓ x → ∀ {s y} → NF s → s <ᵀ t → s ⇓ y → B.suc y ≼ x
rank-above {t} nt (u0 e) ns l q with refl ← only-zero t e with () ← l
rank-above {t} nt (u1 e p) ns l q with <sucT (pred t) (subst (_ <ᵀ_) (sym (pred-suc t e)) l)
... | inj₁ r = raise-right (rank-above (nf-pred nt) p ns r q)
... | inj₂ refl = s≼s (value-unique q p)
rank-above {t} nt (uω e f) ns l q with cof-ω t e ns l
... | n , r = ≼l n (rank-above (cl-fsn-NF nt e n) (f n) ns r q)

rank : ∀ {t x} → NF t → t ⇓ x → Supremum (_<ᵀ t) x
rank nt v = record { above = rank-above nt v ; least = least v } where
  least : ∀ {x} → _ ⇓ x → ∀ z → (∀ {s y} → NF s → s <ᵀ _ → s ⇓ y → B.suc y ≼ z) → x ≼ z
  least (u0 _) z h = z≼
  least (u1 e p) z h = h (nf-pred nt) (t< (T-pred _ e)) p
  least (uω e f) z h = l≼ λ n → drop-successor (h (cl-fsn-NF nt e n) (t< (trian-fsn nt e n)) (f n))

-- Every countable normal form has a value, so neither supremum omits a term.
has-value : ∀ {t} → NF t → Ctbl t → Σ BrouwerTree (t ⇓_)
has-value {t} nt ct = _ , unfold (sym (code-decode t)) (hereditarily-countable (decode t) (sym (code-decode t)) nt ct)

countable-head : ∀ {a xs} → NF (ψ [] a ∷ xs) → Ctbl (ψ [] a ∷ xs)
countable-head {xs = []} _ = c∷ c[]
countable-head {xs = ψ u b ∷ ys} n with sub≤ (nf-le n)
... | inj₂ refl = c∷ (countable-head (nf-tl n))

below-countable : ∀ {s t} → NF s → Ctbl t → s <ᵀ t → Ctbl s
below-countable _ _ []< = c[]
below-countable n (c∷ _) (hd< (ar< _)) = countable-head n
below-countable n (c∷ _) (tl< _) = countable-head n

order-type : ∀ h → Supremum Ctbl (realiseNotation h)
order-type h = record
  { above = λ ns cs q → let n , l = upper-index cs in ≼l n (rank-above (nf-row n) (unfold-tower h n) ns l q)
  ; least = λ z b → l≼ λ n → drop-successor (b (nf-row n) (c∷ c[]) (unfold-tower h n)) }
