{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Each finite stage of the collapsed notation tower is supported by the one closed tree.
module EBO.LowerBound where

open import EBO.LowerBound.Collapse
open import EBO.Notation.Terms using (ΩTower; EBOψ)
open import EBO.Notation.Tower using (nf-ΩT; nf-row)
open import EBO.Notation using (CollapsedTowerHC)
open import EBO.Comparison
open import EBO.Tree.Naturals using (toStandard; from-to)
open import EBO.Tree using (towerStep; tower; ψ₀; Λ)
open EBO.Tree.BigNumber using (fromStandard)

next-level : ∀ m {k} → NF k → Level m k → Level (towerStep m) (Ωt k)
next-level m n l = in-component (at-omega n l λ c p → read-support m p m {[]} level-zero)

tower-level : ∀ n → Level (tower (fromStandard (sn n))) (ΩTower (sn n))
tower-level zn = in-component (at-limit (cof-Ωs []) n[] level-zero λ y ny lt c p →
  read-support zero p zero {[]} level-zero)
tower-level (sn n) = next-level (tower (fromStandard (sn n))) (nf-ΩT (sn n)) (tower-level n)

Λ-level : ∀ n → Level Λ (ΩTower n)
Λ-level zn = in-component (S nothing , next-level zero n[] level-zero)
Λ-level (sn n) = in-component (fromStandard (sn n) , tower-level n)

Λ-support : ∀ n → Supports Λ (ΩTower n) (just (Ω Λ))
Λ-support zn = omega Λ n[] level-zero
Λ-support (sn n) = omega Λ (nf-ΩT n) (Λ-level n)

tower-support : ∀ n → Supports zero (EBOψ n) (ψ₀ Λ)
tower-support n = push Λ (Λ-support n) (Ω-starts Λ) []
  (matched (floor-Ω-starts Λ) (λ p ni li _ → floor-Ω-starts Λ p ni li))
  zero (Ω zero) (omega zero) [] n[] level-zero (successor empty) (nf-row n)

-- At level zero, weakening along a subtree path is sound for ordinal comparison.
move : ∀ {x y : Ord zero} {a} → x ⋖ y → a ≼ realiseTree x → a ≼ realiseTree y
move next p = raise-right p
move {a = a} (nth {f} n) p = ≼l (toStandard n)
  (subst (λ u → a ≼ realiseTree (f u)) (sym (from-to n)) p)
move (join q r) p = move r (move q p)

sound : ∀ {a t x} → Supports zero a t → a ⇓ x → x ≼ realiseTree t
sound empty (u0 _) = z≼
sound (successor p) (u0 _) = z≼
sound (successor {a = a} p) (u1 _ q) = s≼s (sound p (subst (_⇓ _) (pred-s a) q))
sound (successor {a = a} p) (uω e _) with trans (sym (cof-s a)) e
... | ()
sound (limit e p) (u0 _) = z≼
sound (limit e p) (u1 e′ _) with trans (sym e) e′
... | ()
sound (limit e p) (uω _ q) = l≼ λ n → sound (p n) (q n)
sound (weaken p e) q = move e (sound p q)

tower-lower : ∀ (h : CollapsedTowerHC) n → realiseTerm (h n) ≼ realiseTree (ψ₀ Λ)
tower-lower h n = sound (tower-support n) (unfold-tower h n)

lower : ∀ h → realiseNotation h ≼ realiseTree (ψ₀ Λ)
lower h = l≼ (tower-lower h)
