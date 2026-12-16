{-# OPTIONS --safe --without-K --lossy-unification #-}
-- The feedback orbit starts at zero. Its next index carries the support
-- of the preceding branch collapsed at the indexing subscript.
module EBO.LowerBound.Feedback where

open import EBO.Tree using (overStrictExtensions)
open import EBO.LowerBound.Operations public
open import EBO.Tree.Starts as Local public
  using (Starts; Ω-starts; start-at; ψ[_∣_]; ψ[_]; ψ-at≤; Φ; fold-Ω; component-starts)
open import Data.Container.Morphism using () renaming (id to id⇒)

Floor : ∀ m → Starts m → Set
Floor m B = ∀ p → Covers (at< m p) (start-at m B p)
floor-Ω-starts : ∀ j → Floor j (Ω-starts j)
floor-Ω-starts j p = subst (Covers (at< j p)) (sym (read-carry j (just p) (Ω (at< j p)))) (omega (at< j p))

along : ∀ m t B b p β {u} → Supports (at< b p) u (Φ m B (at< b p) (read≤ b (just p) β) t) →
        Supports (at< b p) u (just (read≤ b (just p) (ψ[ b ∣ just p ] m t B β)))
along m t B b p β {u} =
  subst (λ w → Supports (at< b p) u (just w)) (sym (Local.read-ψ b (just p) m t B β))

module Orbit (m : Ord∞) (B : Starts m) (p : Occurrence< m) (g : Fibre< m p → Ord m) where
  D = at< m p
  addr = Local.feedback-index m B p g
  deliver : ∀ n {y} → Supports D y (Φ m B D (start-at m B p) (g (addr n))) → SupportsAt m p y (addr (S n))
  deliver n {y} d = at-position m (just p)
    (sym (carry-read m (just p) (ψ[ m ∣ just p ] m (g (addr n)) B (B p))))
    (SupportsAt m p y) (inject m p (along m (g (addr n)) B m p (B p) d))

  module _ (a : Ord∞) (β : Ord⁺ a) where
    G = λ z → ψ[ a ] m (g z) B β
    seq = λ n → G (addr n)
    kept = overStrictExtensions m a (p , λ z → G (just z)) a (id⇒ _)

    keep-in : ∀ {y} → Supports a y kept → Supports a y (Φ m B a β (just (limᵢ (p , g))))
    keep-in = left-support a (just (Σω seq))

    chain-in : ∀ n {y} → Supports a y (just (seq n)) → Supports a y (Φ m B a β (just (limᵢ (p , g))))
    chain-in n d = right-support a kept (series a seq n d)
open Orbit public using (deliver; addr; chain-in)

change : ∀ m (B : Starts m) a (β : Ord⁺ a) {t t′ : Ord m} → t ⋖ t′ →
  ∀ {U} → Supports a U (Φ m B a β t) → Supports a U (Φ m B a β t′)
change m B a β next d = weaken d (nth nothing)
change m B a β (nth {f} n) d = series a (λ i → ψ[ a ] m (f i) B β) n d
change m B a β (root {i = p} {g}) d = chain-in m B p g a β nothing d
change m@(sup s h) B a β (left {x} {c} {y}) d =
  change (h c) (component-starts h B x c) a (ψ[ a ] m x B β) (origin y) d
change m@(sup s h) B a β (lift {x} {c} l) d =
  change (h c) (component-starts h B x c) a (ψ[ a ] m x B β) l d
change m B a β (join l r) d = change m B a β r (change m B a β l d)

seed : ∀ m (B : Starts m) a (β : Ord⁺ a) t {U} → Supports a U (just β) → Supports a U (Φ m B a β t)
seed m B a β nothing d = d
seed m B a β (just y) d = change m B a β (origin y) d

floor-component : ∀ {s} (h : ⟦ s ⟧ → Ord∞) (B : Starts (sup∞ s h)) x c
            → Floor (sup∞ s h) B → Floor (h c) (component-starts h B x c)
floor-component {s} h B x c bB q nj lj = along m x B m p (B p)
  (seed m B (at< m p) (start-at m B p) x (bB p nj lj))
  where
  m = sup∞ s h
  p = viaBranch c (just q)

floor-seed : ∀ m B a β t → Covers a β → Covers a (ψ[ a ] m t B β)
floor-seed m B a β t cover n l = seed m B a β t (cover n l)

floor-first : ∀ m B p g → Floor m B → ∀ {d} → NF d → LevelAt m p d →
              SupportsAt m p (Ωt d) (addr m B p g (S nothing))
floor-first m B p g bB nd ld = deliver m B p g nothing
  (seed m B (at< m p) (start-at m B p) (g nothing) (bB p nd (level-at m p ld)))
