{-# OPTIONS --safe --without-K --lossy-unification #-}
-- The traversal of the target supplies the retained limits. Orbit supplies
-- the other summand, and also the first index used in the interval case.
module EBO.LowerBound.Retention where

open import EBO.Tree using (overStrictExtensions; overExtensions; limAlong)
open import EBO.LowerBound.Feedback public
open import EBO.Notation.Cofinality using (cof-ω; indexed-cofinal)
import Data.Maybe.Base as M
open import Data.Container.Core using (_⇒_)
open import Data.Container.Morphism using (_∘_) renaming (id to id⇒)
open import Data.Unit.Base using (tt)

select : ∀ {i} → NF i → ∀ {Component Predecessor : T → Set} {R : Set} →
         (∀ {k} → NF k → i <ᵀ k → Component k → R) →
         (∀ {j} → NF j → i ≤ᵀ j → Predecessor j → R) →
         ∀ {k} → NF k → i <ᵀ k → Lev Component Predecessor k → R
select ni f g n () level-zero
select ni f g n l (level-suc {i = j} h) = g (suc-nf n) (<sucT j l) h
select ni f g n l (level-limit {k} h c) with cof-ω k h ni l
... | m , le = select ni f g (cl-fsn-NF n h m) le (c m)
select ni f g n l (in-component c) = f n l c

record On {a : Ord∞} {H : Set} (V : At (Maybe H)) (r : Occurrence< a)
          (u : Position (NonemptyPaths a) r → H) : Set where
  constructor on
  field
    enter : ∀ {d} → proj₁ V d → LevelAt a r d
    back : ∀ {d z} → SupportsAt a r d z → proj₂ V d (M.map u z)
open On

Along< : ∀ a j → NonemptyPaths j ⇒ NonemptyPaths a → Set
Along< a j ι = ∀ q → On {a} (slot j q) (shape ι q) (position ι {q})

Along≤ : ∀ a j → Paths j ⇒ NonemptyPaths a → Set
Along≤ a j ι = ∀ q → On {a} (info j q) (shape ι q) (position ι {q})

module Request (b : Ord∞) (p : Occurrence< b) (a : Ord∞) (G : Fibre< b p → Ord⁺ a) where
  ret : ∀ j → Ord j → Ord⁺ a
  ret j z = G (just (ψ[ b ∣ just p ] j z (Ω-starts j) (Ω-starts b p)))

  R : ∀ j → Paths j ⇒ NonemptyPaths a → Ord a
  R j ι = just (limAlong ι (ret j))

  Only : ∀ j → NonemptyPaths j ⇒ NonemptyPaths a → Ord a
  Only = overStrictExtensions b a (p , λ z → G (just z))

  All : ∀ j → Paths j ⇒ NonemptyPaths a → Ord⁺ a
  All = overExtensions b a (p , λ z → G (just z))

  Direct : T → T → Set
  Direct i A = ∀ j u → On {a} (info j nothing) (shape u nothing) (position u {nothing}) →
               Level j i → Supports a A (R j u)

  Ground : T → Set
  Ground X = ∀ j z → Supports a X (just (ret j z))

  module Row (i X A : T) (ni : NF i) (na : NF A)
             (e : Edge i X A) (g : Ground X) (f : Direct i A) where

    Strict : Ord∞ → Set
    Strict j = ∀ ι → Along< a j ι → ∀ {k} → NF k → i <ᵀ k → Level j k → Supports a A (Only j ι)

    Weak : Ord∞ → Set
    Weak j = ∀ ι → Along≤ a j ι → ∀ {k} → NF k → i ≤ᵀ k → Level j k → Supports a A (just (All j ι))

    first : ∀ j ι → Supports a X (just (All j ι))
    first j ι = right-support a (Only j (ι ∘ strict-inclusion j)) (weaken (g j _) root)

    include-root : ∀ j → Strict j → Weak j
    include-root j h ι law n (inj₁ l) m =
      left-support a (R j ι) (h (ι ∘ strict-inclusion j) (λ q → law (just q)) n l m)
    include-root j h ι law n (inj₂ refl) m = right-support a (Only j (ι ∘ strict-inclusion j)) (f j ι (law nothing) m)

    module Indexed (j : Ord∞) (h : Ord j → Ord∞)
           (ri : Weak j) (rc : ∀ c → Weak (h c))
           (ι : NonemptyPaths (sup∞ (higher∞ j) h) ⇒ NonemptyPaths a) (law : Along< a (sup∞ (higher∞ j) h) ι) where
      u = ι ∘ ι-domain {j} {h}
      mark = law (viaDomain nothing)
      ys = λ c → All (h c) (ι ∘ ι-component {higher∞ j} {h} c)
      Y = λ c → just (ys c)
      tail = just (All j u)
      output = Supports a A (Only (sup∞ (higher∞ j) h) ι)

      via : ∀ c {d} → NF d → i ≤ᵀ d → Level (h c) d → Supports a A (Y c)
      via c n l = rc c (ι ∘ ι-component {higher∞ j} {h} c) (λ q → law (viaBranch c q)) n l

      intro0 : Supports a A (Y nothing) → output
      intro0 z = left-support a tail (weaken z root)

      introW : ∀ {d} → NF d → Level j d → (∀ c → Supports j (Ωt d) c → Supports a A (Y c)) → output
      introW nd ld t = left-support a tail (at-start nd (enter mark ld) (λ z s → t _ (back mark s)))

      by-index : ∀ {d} → NF d → Level j d → i ≤ᵀ d → output
      by-index nd ld l = right-support a (just (limAlong u ys)) (ri u (λ q → law (viaDomain q)) nd l ld)

      introK : ∀ {d} → Gap d X A → NF d → Level j d →
               (∀ θ → [] <ᵀ θ → NF (C d θ) → GB d X θ → ∀ c → Supports j (C d θ) c → Supports a A (Y c)) →
               output
      introK v nd ld t = left-support a tail (interval v nd (enter mark ld)
        (λ z → first (h (M.map (position u {nothing}) z)) (ι ∘ ι-component {higher∞ j} {h} _))
        (λ θ p₀ n l z w → t θ p₀ n l _ (back mark w)))

      lowerRow : ∀ {k} → NF k → i <ᵀ k →
           Branch (Ord j) (Level j) (Supports j) (λ v c → Level (h c) v) nothing k → output
      lowerRow nk ik (at-zero l) = intro0 (via nothing nk (inj₁ ik) l)
      lowerRow nk ik (at-omega nd ld t) = introW nd ld (λ c w → via c nk (inj₁ ik) (t c w))
      lowerRow {k} nk ik (at-limit {d = d} cfk nd ld hN) with dec≤ i d
      ... | inj₁ l = by-index nd ld l
      ... | inj₂ di with dec≤ i (fsT k (Ωt d))
      ...   | inj₁ l = introW nd ld (λ c w → via c (normal (indexed-edge cfk) nk) l
               (hN (Ωt d) (nf-Ω nd) (below d) c w))
      ...   | inj₂ l = introK (aggregate (indexed-edge cfk) nk di (inj₁ l) ik e) nd ld hit
        where
        hit : ∀ θ → [] <ᵀ θ → NF (C d θ) → GB d X θ → ∀ c → Supports j (C d θ) c → Supports a A (Y c)
        hit θ p₀ ny gb c w =
          let z = indexed-cofinal cfk nk ny ni ik (vis e na (inj₁ di) p₀ gb)
          in via c (proj₁ z) (inj₁ (proj₂ z)) (hN (C d θ) ny (below d) c w)
      lowerRow nk ik (at-interval {d = d} {X = Z} v nd ld hz hk) with dec≤ i d
      ... | inj₁ l = by-index nd ld l
      ... | inj₂ di with dec≤ i Z
      ...   | inj₁ l = intro0 (via nothing (normal v nk) l (hz nothing))
      ...   | inj₂ l = introK (aggregate v nk di (inj₁ l) ik e) nd ld
              (λ θ p₀ ny gb c w → via c nk (inj₁ ik)
                (hk θ p₀ ny (middle v (inj₁ l) ik p₀ (vis e na (inj₁ di) p₀ gb)) c w))

    solve : ∀ j → Strict j
    solve zero ι law = select ni (λ _ _ ()) (λ _ _ ())
    solve (sup 𝟏 h) ι law = select ni (λ n l → go n (inj₁ l)) go
      where
      go = include-root (h tt) (solve (h tt)) (ι ∘ ι-component {𝟏} {h} tt) (λ q → law (viaBranch tt q))
    solve (sup ω h) ι law = select ni
      (λ n l → λ { (m , v) → series a (λ w → All (h w) (ι ∘ ι-component {ω} {h} w)) m
         (include-root (h m) (solve (h m)) (ι ∘ ι-component {ω} {h} m)
           (λ q → law (viaBranch m q)) n (inj₁ l) v) }) (λ _ _ ())
    solve (sup (higher∞ j) h) ι law = select ni
      (Indexed.lowerRow j h (include-root j (solve j)) (λ c → include-root (h c) (solve (h c))) ι law)
      (λ _ _ ())

    here : ∀ {k} → NF k → i <ᵀ k → Level a k → Supports a A (Only a (id⇒ _))
    here = solve a (id⇒ _) (λ p → on (λ x → x) (λ {d} → map-id (SupportsAt a p d)))

Returns : T → Set
Returns k = ∀ j D → Level D k → ∀ y → NF y → y <ᵀ Ωs k →
            ∀ z → Supports j y z → Supports D y (fold-Ω j D z)

module Retain (m : Ord∞) (B : Starts m) (p : Occurrence< m) (g : Fibre< m p → Ord m)
              (a : Ord∞) (β : Ord⁺ a) {k i A : T}
              (nk : NF k) (la : Level a k) (ni : NF i) (li : LevelAt m p i) (lt : i <ᵀ k)
              (n : NF A) (rec : Returns i) where
  open Orbit m B p g
  module R = Request m p a (G a β)
  ld = level-at m p li
  arg = λ j z → just (ψ[ m ∣ just p ] j z (Ω-starts j) (Ω-starts m p))
  send : ∀ j z {y} → Supports D y (fold-Ω j D z) → SupportsAt m p y (arg j z)
  send j z {y} d = at-position m (just p) (ψ-at≤ m (just p) j z (Ω-starts j) (Ω D))
    (SupportsAt m p y) (inject m p d)

  goal = Supports a A (Φ m B a β (just (limᵢ (p , g))))

  keep-indexed : cofinality A ≡ cΩ i →
    (∀ y → NF y → y <ᵀ Ωs i → ∀ z → SupportsAt m p y z → Supports a (fsT A y) (just (G a β z))) → goal
  keep-indexed c f = keep-in a β (R.Row.here i _ A ni n (indexed-edge c) floor′ direct nk lt la)
    where
    floor′ : R.Ground (fsT A (Ωt i))
    floor′ j z = f (Ωt i) (nf-Ω ni) (below i) _
      (send j z (seed j (Ω-starts j) D (Ω D) z (omega D ni ld)))
    direct : R.Direct i A
    direct j u mark v = indexed c ni (enter mark v) λ y ny l z w →
      f y ny l _ (send j (M.map (position u {nothing}) z) (rec j D ld y ny l _ (back mark w)))

  keep-interval : ∀ {X} → Gap i X A → (∀ z → Supports a X (just (G a β z))) →
    (∀ θ → [] <ᵀ θ → NF (C i θ) → GB i X θ → ∀ z → SupportsAt m p (C i θ) z →
      Supports a A (just (G a β z))) → goal
  keep-interval {X} v h f = keep-in a β (R.Row.here i X A ni n (gap-edge v) floor′ direct nk lt la)
    where
    floor′ : R.Ground X
    floor′ j z = h (arg j z)
    direct : R.Direct i A
    direct j u mark l = interval v ni (enter mark l)
      (λ z → floor′ j (M.map (position u {nothing}) z)) λ θ t ny gb z w →
      f θ t ny gb _ (send j (M.map (position u {nothing}) z)
        (rec j D ld (C i θ) ny (below i) _ (back mark w)))
open Retain public using (keep-indexed; keep-interval)
