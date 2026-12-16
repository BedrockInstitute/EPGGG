{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Conversion preserves support below a fixed bound. With matching starts,
-- the collapse then preserves support at the corresponding ψ-term.
module EBO.LowerBound.Collapse where

import EBO.Tree
open EBO.Tree.BigNumber using (fromStandard)
open import EBO.LowerBound.Retention public
open import EBO.Notation.Branching using (γ-eq; γ<)
open import EBO.Notation.CountableClosure using (trian-fsn; tow)
open import EBO.WellFoundedness.NormalForms using (Acc′; acc; wf)
open import Data.Unit.Base using (tt)

T-left : ∀ p {x a} → Trian [] x a → Trian [] (p ++ x) (p ++ a)
T-left [] v = v
T-left (y ∷ p) v = T-cons y (T-left p v)

nf-left : ∀ P {X} → NF (P ++ X) → NF P
nf-left [] n = n[]
nf-left (x ∷ []) n = n∷ (nf-hd n) tt n[]
nf-left (x ∷ y ∷ P) n = n∷ (nf-hd n) (nf-le n) (nf-left (y ∷ P) (nf-tl n))

left-bd : ∀ P X {k} → (P ++ X) <ᵀ Ωs k → P <ᵀ Ωs k
left-bd [] X l = []<
left-bd (x ∷ P) X (hd< l) = hd< l

ψ-left : ∀ r P X → NF (C r (P ++ X)) → NF (C r P)
ψ-left r P [] n = subst (λ y → NF (C r y)) (++-identityʳ P) n
ψ-left r P (x ∷ X) n = gate-NF c (inj₂ refl) (nfp-u (nf-hd n)) (nf-left P (nfp-a (nf-hd n))) n
  where
  c = subst (λ u → Trian [] u (P ++ (x ∷ X))) (++-identityʳ P) (T-left P (T-nil []<))

branch< : ∀ {A i y} → cofinality A ≡ cΩ i → y <ᵀ Ωs i → fsT A y <ᵀ A
branch< {A} {y} c l = subst (_<ᵀ A) (sym (fΩ-eq (vΩ A c) y)) (t< (TΩ (vΩ A c) l))

nf-γ : ∀ {r A i} → NF (C r A) → cofinality A ≡ cΩ i → r ≤ᵀ i → ∀ n → NF (γT A i n)
nf-γ {A} n c l j =
  subst NF (sym (γ-eq (vΩ A c) j)) (proj₁ (tow n (vΩ A c) l j))

γ-bound : ∀ {A i} → cofinality A ≡ cΩ i → ∀ n → γT A i n <ᵀ Ωs i
γ-bound {A} {i} c n = subst (_<ᵀ Ωs i) (sym (γ-eq (vΩ A c) n)) (γ< (vΩ A c) n)

module Bounded (k : T) (nk : NF k)
               (rec : ∀ {i} → NF i → i <ᵀ k → Returns i) where
  convert-below : ∀ m {U t} → Supports m U t → ∀ B → Floor m B → ∀ a → Level a k → ∀ β → Covers a β →
       ∀ P → Supports a P (just β) → NF (P ++ U) → (P ++ U) <ᵀ Ωs k →
       Supports a (P ++ U) (Φ m B a β t)
  convert-below m {t} empty B bB a la β cov P d n l = transport (++-identityʳ P) (seed m B a β t d)
  convert-below m (successor {t} {a = U} h) B bB a la β cov P d n l = transport (sym e)
    (weaken (add-support a
      (convert-below m h B bB a la β cov P d (nf-left V n′) (left-bd V [1] {k} l′))
      (seed m B a β t (cov n[] level-zero))) (nth (S nothing)))
    where
    V = P ++ U
    [1] = Ωt []
    e = ++-assoc P U [1]
    n′ = subst NF (sym e) n
    l′ = subst (_<ᵀ Ωs k) (sym e) l
  convert-below m (limit {a = U} c h) B bB a la β cov P d n l = limit c′ λ j → transport (e j)
    (convert-below m (h j) B bB a la β cov P d (subst NF (e j) (cl-fsn-NF n c′ j))
      (subst (_<ᵀ Ωs k) (e j) (<ᵀ-trans (t< (trian-fsn n c′ j)) l)))
    where
    c′ = cof++ω P U c
    e = λ j → fsn++ P U j c
  convert-below m (weaken h lt) B bB a la β cov P d n l =
    change m B a β lt (convert-below m h B bB a la β cov P d n l)
  convert-below m@(sup s f) (append {t = x} {c} {a = U} {b = V} h w) B bB a la β cov P d n l =
    transport (sym e) (convert-below (f c) w (component-starts f B x c) (floor-component f B x c bB)
      a la (ψ[ a ] m x B β) (floor-seed m B a β x cov) (P ++ U)
      (convert-below m h B bB a la β cov P d (nf-left (P ++ U) n′) (left-bd (P ++ U) V {k} l′))
      n′ l′)
    where
    e = ++-assoc P U V
    n′ = subst NF (sym e) n
    l′ = subst (_<ᵀ Ωs k) (sym e) l
  convert-below m (at-start {p} {g} ni li h) B bB a la β cov P d n l = chain-in m B p g a β (S nothing)
    (convert-below m (h _ (floor-first m B p g bB ni li)) B bB a la β cov P d n l)
  convert-below m (indexed {p} {g} {d = i} {a = U} c ni li h) B bB a la β cov P d n l =
    keep-indexed m B p g a β nk la ni li lt n (rec ni lt) c′ branch
    where
    c′ = cof++Ω P U c
    lt = cap n l (vΩ (P ++ U) c′)
    branch : ∀ y → NF y → y <ᵀ Ωs i → ∀ z → SupportsAt m p y z →
             Supports a (fsT (P ++ U) y) (Φ m B a β (g z))
    branch y ny ly z dy = transport e (convert-below m (h y ny ly z dy) B bB a la β cov P d
      (subst NF e (normal-Ω n c′ ny ly))
      (subst (_<ᵀ Ωs k) e (<ᵀ-trans (branch< c′ ly) l)))
      where e = fsT++ P U y c
  convert-below m (interval {p} {g} {a = U} v ni li h w) B bB a la β cov P d n l =
    keep-interval m B p g a β nk la ni li lt n (rec ni lt) v′
      (λ z → convert-below m (h z) B bB a la β cov P d (normal v′ n) (<ᵀ-trans (t< (cut v′)) l))
      (λ θ t ny gb z u → convert-below m (w θ t ny (gb-pre P gb) z u) B bB a la β cov P d n l)
    where
    v′ = gap-pre P v
    lt = interval-bound {k = k} n l v′

convert : ∀ k → NF k → Acc′ k → Returns k
convert k nk (acc rs) j D ld y ny l z d =
  Bounded.convert-below k nk (λ ni lt → convert _ ni (rs ni lt))
    j d (Ω-starts j) (floor-Ω-starts j) D ld (Ω D) (omega D) [] empty ny l

returned : ∀ {k} → NF k → Returns k
returned {k} nk = convert k nk (wf nk)

record Match (m : Ord∞) (B : Starts m) (P : T) : Set where
  constructor matched
  field
    ground : Floor m B
    hit : ∀ p {i} → NF i → Level (at< m p) i → NF (C i P) →
          Supports (at< m p) (C i P) (just (start-at m B p))
open Match

snoc-rep : ∀ n (x : PT) → (replicate n x ++ x ∷ []) ≡ replicate (sn n) x
snoc-rep zn x = refl
snoc-rep (sn n) x = cong (x ∷_) (snoc-rep n x)

copies : ∀ a (β : Ord⁺ a) x → Supports a (x ∷ []) (just β) →
         ∀ n → Supports a (replicate n x) (just (Σω (λ _ → β)))
copies a β x d zn = empty
copies a β x d (sn n) = weaken (prefix n) (nth (fromStandard n))
  where
  prefix : ∀ j → Supports a (replicate (sn j) x) (partialSum (λ _ → just β) (fromStandard j))
  prefix zn = d
  prefix (sn j) = transport (sym (snoc-rep (sn j) x)) (add-support a (prefix j) d)

succ-row : ∀ a (β : Ord⁺ a) r V → Supports a (C r V) (just β) →
           Supports a (C r (sucT V)) (just (Σω (λ _ → β)))
succ-row a β r V d = limit (cof-ψ1 r (sucT V) (cof-s V)) λ j →
  transport (trans (fsn-ψ1 r (sucT V) j (cof-s V))
    (cong (λ t → replicate j (Ψ r t)) (pred-s V))) (copies a β (Ψ r V) d j)

push : ∀ m {U t} → Supports m U t → ∀ B P → Match m B P →
       ∀ a β → Covers a β → ∀ r → NF r → Level a r → Supports a (C r P) (just β) →
       NF (C r (P ++ U)) → Supports a (C r (P ++ U)) (Φ m B a β t)
push m {t} empty B P mb a β cov r nr lr d n =
  transport (cong (C r) (++-identityʳ P)) (seed m B a β t d)
push m (successor {t} {a = U} h) B P mb a β cov r nr lr d n = transport (sym e)
  (succ-row a (ψ[ a ] m t B β) r V (push m h B P mb a β cov r nr lr d nv))
  where
  V = P ++ U
  e = cong (C r) (++-assoc P U (Ωt []))
  nv = ψ-left r V (Ωt []) (subst NF (sym e) n)
push m (limit {a = U} c h) B P mb a β cov r nr lr d n = limit c′ λ j →
  transport (e j) (push m (h j) B P mb a β cov r nr lr d
    (subst NF (e j) (cl-fsn-NF n c′ j)))
  where
  c″ = cof++ω P U c
  c′ = cof-ψω r (P ++ U) c″
  e = λ j → trans (fsn-ψω r (P ++ U) j c″) (cong (C r) (fsn++ P U j c))
push m (weaken h l) B P mb a β cov r nr lr d n =
  change m B a β l (push m h B P mb a β cov r nr lr d n)
push m@(sup s f) (append {t = x} {c} {a = U} {b = V} h w) B P mb a β cov r nr lr d n =
  transport (sym e) (push (f c) w (component-starts f B x c) (P ++ U)
    (matched (floor-component f B x c (ground mb)) match-at)
    a (ψ[ a ] m x B β) (floor-seed m B a β x cov) r nr lr
    (push m h B P mb a β cov r nr lr d (ψ-left r (P ++ U) V n′)) n′)
  where
  e = cong (C r) (++-assoc P U V)
  n′ = subst NF (sym e) n
  match-at : ∀ z {i} → NF i → Level (at< (f c) z) i → NF (C i (P ++ U)) →
             Supports (at< (f c) z) (C i (P ++ U)) (just (start-at (f c) (component-starts f B x c) z))
  match-at z {i} ni li nx = along m x B m p (B p)
      (push m h B P mb (at< m p) (start-at m B p) (ground mb p) i ni li
        (hit mb p ni li (ψ-left i P U nx)) nx)
    where p = viaBranch c (just z)
push m (at-start {p} {g} ni li h) B P mb a β cov r nr lr d n =
  chain-in m B p g a β (S nothing) (push m (h _ (floor-first m B p g (ground mb) ni li))
    B P mb a β cov r nr lr d n)
push m (indexed {p} {g} {d = i} {a = U} c ni li h) B P mb a β cov r nr lr d n
  with collapse-case r (P ++ U) (cof++Ω P U c)
... | retained lt ca eq = keep-indexed m B p g a β nr lr ni li lt n (returned ni) ca branch
  where
  A = C r (P ++ U)
  branch : ∀ y → NF y → y <ᵀ Ωs i → ∀ z → SupportsAt m p y z →
           Supports a (fsT A y) (Φ m B a β (g z))
  branch y ny ly z dy = transport e (push m (h y ny ly z dy) B P mb a β cov r nr lr d
    (subst NF e (normal-Ω n ca ny ly)))
    where e = trans (eq y) (cong (C r) (fsT++ P U y c))
... | iterated le ca eq = limit ca λ j → transport (e j)
  (chain-in m B p g a β (fromStandard (sn j)) (push m (h (γ j) (ng j) (lg j) (z j) (address j))
    B P mb a β cov r nr lr d (subst NF (e j) (cl-fsn-NF n ca j))))
  where
  D = at< m p
  ld = level-at m p li
  c′ = cof++Ω P U c
  γ = γT (P ++ U) i
  ng = nf-γ n c′ le
  lg = γ-bound c′
  z = λ j → addr m B p g (fromStandard (sn j))
  e = λ j → trans (eq j) (cong (C r) (fsT++ P U (γ j) c))
  address : ∀ j → SupportsAt m p (γ j) (z j)
  address zn = floor-first m B p g (ground mb) ni li
  address (sn j) = deliver m B p g (fromStandard (sn j)) (transport e′
    (push m (h (γ j) (ng j) (lg j) (z j) (address j))
      B P mb D (start-at m B p) (ground mb p) i ni ld (hit mb p ni ld (ψ-left i P (fsT U (γ j)) ny)) ny))
    where
    e′ = cong (C i) (fsT++ P U (γ j) c)
    ny = subst NF e′ (ng (sn j))
push m (interval {p} {g} {d = i} {a = U} {X} v ni li h w) B P mb a β cov r nr lr d n with dec≤ r i
... | inj₂ lt = keep-interval m B p g a β nr lr ni li lt n (returned ni) va
    (λ z → push m (h z) B P mb a β cov r nr lr d (normal va n))
    (λ θ t ny gb z u → push m (w θ t ny (gb-pre P (gb-ψ r (inj₁ lt) gb)) z u)
      B P mb a β cov r nr lr d n)
  where va = gap-ψ r lt (sucT≤ lt) (gap-pre P v)
... | inj₁ le = chain-in m B p g a β (S nothing)
  (push m (w (P ++ X) pos ny (gb-pre P (nfp-g (nf-hd ny))) _ address)
    B P mb a β cov r nr lr d n)
  where
  D = at< m p
  ld = level-at m p li
  v′ = gap-pre P v
  nu = nfp-a (nf-hd n)
  ny = gate-NF (cut v′) le ni (normal v′ nu) n
  pos = <-≤ []< (low v′ nu)
  address : SupportsAt m p (C i (P ++ X)) (addr m B p g (S nothing))
  address = deliver m B p g nothing
    (push m (h nothing) B P mb D (start-at m B p) (ground mb p) i ni ld
      (hit mb p ni ld (ψ-left i P X ny)) ny)
