{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Insert one collapse between the higher and lower parts of two environments.
-- Its cap bounds all smaller visible ranks at the target by a single principal term.
module EBO.UpperBound.Extension where

open import EBO.UpperBound.PendingCollapses
open import EBO.UpperBound.Environment as E
  using (env; key; Holds; holds; anchor; licenses; Visible; Credit; unscope)
open import Data.Sum.Base using (swap)

save : ∀ {n} → Schedule n → Constraint
save [] = localT bot
save (r ∷ rs) = localT (ψ (level r) (cap r)) & save rs

baseSave : ∀ {n} (rs : Schedule n) → BaseOK n (save rs)
baseSave [] = tt
baseSave (r ∷ rs) = tt , baseSave rs

writeSave : ∀ {n} {rs : Schedule n} {z : Pending n} → Valid rs →
            Every rs (λ r → Prior r z) → isSat z (save rs)
writeSave stop _ = in0
writeSave {rs = r ∷ rs} {z} (more h _ v) k =
  let b = k hd in in-ψ (ψ-head (positive r) h) (fresh b) (saved b) (lower b) ,
                  writeSave {z = z} v (λ p → k (tl p))

readSave : ∀ {n} {rs : Schedule n} {z : Pending n} → Valid rs → isSat z (save rs) →
           ∀ {r} → At r rs → level z ≺ level r → Prior r z
readSave {rs = r ∷ rs} (more h _ _) (i , _) hd p =
  let a , l , g = unseal (ψ-head (positive r) h) (weak p) i in prior p l a g
readSave (more _ _ v) (_ , k) (tl p) l = readSave v k p l

module Insert {n} (xs ys : Schedule n) (v : Valid (xs ++ ys)) (a m t : Rank) (f : Constraint)
  (l : a ⊑ m) (h : U m ≺ t) (g : Views (xs ++ ys) a)
  (o : Holds (env n (xs ++ ys) v) m f) (c : Allowed (xs ++ ys) t)
  (higher : Every xs (λ r → a ≺ level r)) (lower′ : Every ys (λ r → level r ⊑ a)) where

  old = divide xs ys v c
  B = run xs t
  listT = f & localT a & localT B & save xs
  startT = ⊑-≺ (U-mono l) h
  initial = ≺-trans (pos (s a)) startT
  new : Pending n
  new = cut a (cost a listT) B (≺-trans startT (sizeOK c))
    (⊑-≺ (bot-le _) (proj₂ (restrict (validH old) (weak initial) (λ _ → in0) (onH old)) initial))
    (runSmall (validH old) (onH old))
  Γ = cap new
  δ = Γ +ᴿ limit n
  C = ψ a Γ
  Y = ψ a δ
  requirement = lock n & listT & localT C & localT Y
  payT : isSat new listT
  payT = pay listT (previous new)

  generated : ∀ {z : Pending n} → level z ⊑ a → isSat z listT → Has z Γ
  generated {z} p e = inPlus (proj₂ (estimate listT p (positive z) e))
    (in-ψ (topH new) (inD n (positive z)) (proj₁ (proj₂ (proj₂ e))) (≺-trans (slim new) (aboveK z)))

  self = generated {new} ⊑-refl payT
  room-δ = grow Γ (pos (d n))
  cGood = ψ-head (positive new) self
  yGood = ψ-head (≺-trans (positive new) room-δ)
    (inUp (weak room-δ) (inPlus self (inL n (positive new))))
  amt K : Rank → Rank
  amt j = Γ +ᴿ s j
  K j = ψ a (amt j)
  kGood : ∀ {j} → j ⊑ a → Head a (amt j)
  kGood {j} p = ψ-head (≺-⊑ (positive new) (left Γ (s j)))
    (inUp (left Γ (s j)) (inPlus self (inS (positive new) (inLo p))))
  between : ∀ {j} → j ⊑ a → amt j ≺ δ
  between p = strict Γ (≺-trans (⊑-≺ (s-mono p) (belowW (s a))) (short new))

  req : Every ys (λ z → isSat z listT)
  req {r = z} p = licenses o (back xs p) (⊑-trans (lower′ p) l) , g (back xs p) , seen (onL old) p ,
    writeSave {z = z} (validH old) (λ i → cross old i p)

  cover : ∀ {rs : Schedule n} → Valid rs → Every rs (λ z → level z ⊑ a) →
          Every rs (λ z → isSat z listT) → Pay rs B → Every rs (λ z → Γ ≺ cap z)
  cover stop _ _ _ ()
  cover {z ∷ rs} (more _ k _) p e b i = below i where
    topBound = room z (proj₁ (estimate listT (p hd) (positive z) (e hd)))
      (ψ-lt (topH new) (topH z) (proj₁ b))
    below : Every (z ∷ rs) (λ r → Γ ≺ cap r)
    below hd = topBound
    below (tl j) = ≺-trans topBound (lower (k j))

  satisfies : Every ys (λ z → isSat z requirement)
  satisfies {r = z} p =
    let b = cover (validL old) lower′ req (spent (onL old)) p
        seenA = g (back xs p)
        i = generated {z} (lower′ p) (req p)
    in tt , req p , in-ψ cGood seenA i b ,
       in-ψ yGood seenA (inPlus i (inL n (positive z))) (room z b (hi z))

  covered : Holds (env n (xs ++ ys) v) a requirement
  covered = holds (refl , (anchor o , tt , tt , baseSave xs) , tt , tt)
    (cat {P = λ z → level z ⊑ a → isSat z requirement} xs ys
      (λ i p → ⊥-elim (absurd p (higher i))) (λ i _ → satisfies i))

  unpack : ∀ {q u} → q ⊑ a → Sat q u requirement → In q u a × Tame q u Γ
  unpack p (_ , _ , i , _) = unseal cGood p i
  enough : ∀ {q u} → q ⊑ a → Sat q u requirement → δ ≺ u
  enough p (_ , _ , _ , i) = proj₁ (proj₂ (unseal yGood p i))

  knownK : ∀ {w j} → Holds w a requirement → j ⊑ a → Visible w j → Visible w (K j)
  knownK {w} {j} e p d′ = unscope {w} {a} {K j} (ψ-top (kGood p)) (holds tt λ {r = z} i q →
    let b = licenses e i q
        va , _ , vg = unpack q b
    in in-ψ (kGood p) va (inPlus vg (inS (positive z) (d′ i))) (≺-trans (between p) (enough q b)))

  module Merge (zs us : Schedule n) (w : Valid (zs ++ us))
    (top : Every zs (λ z → a ⊑ level z)) (low : Every us (λ z → level z ≺ a))
    (keep : Holds (env n (zs ++ us) w) a requirement) (ready : Allowed (zs ++ us) (U a)) where

    incoming = divide zs us w ready
    bank : Every us (λ z → isSat z requirement)
    bank p = licenses keep (back zs p) (weak (low p))
    beforeLow : Every us (Prior new)
    beforeLow p = let i , b , k = unpack (weak (low p)) (bank p) in prior (low p) b i k
    tailOK = more self beforeLow (validL incoming)

    allPrior : ∀ {r z} → At r xs → At z (new ∷ us) → Prior r z
    allPrior p hd = readSave {z = new} (validH old) (proj₂ (proj₂ (proj₂ payT))) p (higher p)
    allPrior {z = z} p (tl k) = readSave {z = z} (validH old)
      (proj₂ (proj₂ (proj₂ (proj₁ (proj₂ (bank k)))))) p (≺-trans (low k) (higher p))

    u = env n (xs ++ new ∷ us) (combineV (validH old) tailOK allPrior)
    original : Holds u m f
    original = holds (anchor o) (cat {P = λ z → level z ⊑ m → isSat z f} xs (new ∷ us)
      (λ p → licenses o (front ys p))
      λ { hd _ → proj₁ payT ; (tl k) _ → proj₁ (proj₁ (proj₂ (bank k))) })

    send : ∀ {j b} → j ≺ a → Holds (env n (zs ++ us) w) j b → Holds u j b
    send {j} {b} p e = holds (anchor e) (cat {P = λ z → level z ⊑ j → isSat z b} xs (new ∷ us)
      (λ i q → ⊥-elim (absurd q (≺-trans p (higher i))))
      λ { hd q → ⊥-elim (absurd q p) ; (tl k) q → licenses e (back zs k) q })

    bring : ∀ {b} → Holds u a b → Holds (env n (zs ++ us) w) a b
    bring {b} e = holds (anchor e) (cat {P = λ z → level z ⊑ a → isSat z b} zs us
      (λ i q → extendSat b (top i) (weak (proj₁ (proj₂ (unpack q (licenses keep (front us i) q)))))
                          (licenses e (back xs hd) ⊑-refl))
      (λ i → licenses e (back xs (tl i))))

    stays : Every zs (Stable (Y ≺_))
    stays {r = z} i {x} e j _ _ with cmp (level z) a
    ... | inj₁ q = ψ-lex yGood (π-head {r = z} e j) (top i)
      (≺-⊑ (enough q (licenses keep (front us i) q)) (left (cap z) x))
    ... | inj₂ q = ≺-trans (≺-⊑ (ψ-top yGood) (U-W q))
      (ψ-floor (π-head {r = z} e j) (≺-⊑ (positive z) (left (cap z) x)))
    aboveY = preserve (Y ≺_) (validH incoming) (onH incoming) stays (ψ-top yGood)

    smaller : ∀ {x} → x ≺ t → Visible u x → Credit u x
    smaller {x} p vis = allowed vis (≺-trans p (sizeOK c))
      (appendPay xs (new ∷ us) {x} (spent (proj₁ fh)) (proj₂ fh p , spent fl))
      where
      vh : Views xs x
      vh i = vis (front (new ∷ us) i)
      fh = restrict (validH old) (weak p) vh (onH old)
      delivered : Views (new ∷ us) (run xs x)
      delivered {r} i = preserve (Has r) (validH old) (proj₁ fh)
        (λ j e k b → π-see e k b (allPrior j i)) (vis (back xs i))
      slim′ = runSmall (validH old) (proj₁ fh)
      ySmall = ψ-lt (π-head {r = new} self (delivered hd)) yGood (strict Γ slim′)
      fl = proj₁ (restrict (validL incoming) (weak (≺-trans ySmall aboveY))
                  (advance tailOK delivered slim′) (onL incoming))

    opaque
      unfolding E.See E.Fit
      reply : E.Transfer a m t C f (env n (zs ++ us) w)
      reply = record
        { u = u
        ; old = original
        ; smaller = smaller
        ; send = send
        ; bring = bring
        ; bound = λ p d′ → ψ-bound cGood p (d′ (back xs hd))
        }

  aligned : ∀ w → key w ≡ n → Holds w a requirement → Credit w (U a) →
            E.Transfer a m t C f w
  aligned (env .n rs w) refl keep ready with
    partition _ _ (λ z → cmp a (level z)) (λ p q → ≺-trans (older p) q) rs w
  ... | zs , us , refl , top , low = Merge.reply zs us w top low keep ready

  opaque
    unfolding E.See E.Fit
    extension : E.Extension (env n (xs ++ ys) v) a m t f
    extension = record
      { C = C
      ; Y = Y
      ; K = K
      ; small = ψ-top yGood
      ; pc = ψ-atom cGood
      ; py = ψ-atom yGood
      ; pk = λ p → ψ-atom (kGood p)
      ; floor = weak (ψ-floor cGood (positive new))
      ; ck = λ {j} p → ψ-lt cGood (kGood p) (grow Γ (⊑-≺ (bot-le j) (below-successor j)))
      ; ky = λ p → ψ-lt (kGood p) yGood (between p)
      ; rise = λ p q → ψ-lt (kGood (⊑-trans (weak p) q)) (kGood q) (strict Γ (s-lt p))
      ; condition = requirement
      ; satisfied = covered
      ; seeA = λ {w} e → unscope {w} {a} {a} (≺-trans (belowW a) (W-U a)) (holds tt
          λ p q → proj₁ (proj₂ (proj₁ (proj₂ (licenses e p q)))))
      ; seeC = λ {w} e → unscope {w} {a} {C} (ψ-top cGood) (holds tt
          λ p q → proj₁ (proj₂ (proj₂ (licenses e p q))))
      ; seeY = λ {w} e → unscope {w} {a} {Y} (ψ-top yGood) (holds tt
          λ p q → proj₂ (proj₂ (proj₂ (licenses e p q))))
      ; seeK = knownK
      ; transfer = λ {w} e → aligned w (proj₁ (anchor e)) e
      }

opaque
  unfolding E.See E.Fit
  extend : ∀ {w a m t f} → a ⊑ m → U m ≺ t → E.See w a → Holds w m f → E.Fit w t →
           E.Extension w a m t f
  extend {w = env n rs v} {a} {m} {t} {f} l h g o c with
    partition _ _ (λ r → swap (cmp (level r) a)) (λ p q → ⊑-trans (weak (older p)) q) rs v
  ... | xs , ys , refl , k , r = Insert.extension xs ys v a m t f l h g o c k r
