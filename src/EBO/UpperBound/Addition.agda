{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Ordinal addition on ranks discards the final summands absorbed on the right.
-- Only its laws are needed to estimate the ranks of sums and partial sums.
module EBO.UpperBound.Addition where

open import EBO.UpperBound.RankOrder
open import Data.Sum.Base using (map₁)
import EBO.Notation.Terms as E

private
  cmp : ∀ x y → (x ≤ᴾ y) ⊎ (y <ᴾ x)
  cmp x y with E.cmpᴾ x y in e
  ... | E.lt = inj₁ (inj₁ (lt→<ᴾ x y e))
  ... | E.eq = inj₁ (inj₂ (eq→≡ᴾ x y e))
  ... | E.gt = inj₂ (gt→<ᴾ x y e)

  bad : ∀ {x y} → x ≤ᴾ y → y <ᴾ x → ⊥
  bad (inj₁ e) p = <ᴾ-irrefl (<ᴾ-trans e p)
  bad (inj₂ refl) p = <ᴾ-irrefl p

  ins : PT → T → T
  ins x [] = x ∷ []
  ins x (y ∷ ys) with cmp y x
  ... | inj₁ _ = x ∷ y ∷ ys
  ... | inj₂ _ = y ∷ ys

  infixl 6 _+ᵀ_
  _+ᵀ_ : T → T → T
  [] +ᵀ b = b
  (x ∷ xs) +ᵀ b = ins x (xs +ᵀ b)

  keep : ∀ x xs → HdLe x xs → ins x xs ≡ x ∷ xs
  keep x [] h = refl
  keep x (y ∷ ys) h with cmp y x
  ... | inj₁ _ = refl
  ... | inj₂ p = ⊥-elim (bad h p)

  drop : ∀ {x y} → x <ᴾ y → ∀ ys → ins x (y ∷ ys) ≡ y ∷ ys
  drop {x} {y} p ys with cmp y x
  ... | inj₁ q = ⊥-elim (bad q p)
  ... | inj₂ _ = refl

  nf-ins : ∀ {x xs} → NFP x → NF xs → NF (ins x xs)
  nf-ins {x} {xs = []} n _ = n∷ n tt n[]
  nf-ins {x} {y ∷ ys} n t with cmp y x
  ... | inj₁ p = n∷ n p t
  ... | inj₂ _ = t

  nf-add : ∀ {a b} → NF a → NF b → NF (a +ᵀ b)
  nf-add n[] t = t
  nf-add (n∷ n _ m) t = nf-ins n (nf-add m t)

  double : ∀ {x y} → x <ᴾ y → ∀ zs → ins x (ins y zs) ≡ ins y zs
  double p [] = drop p []
  double {x} {y} p (z ∷ zs) with cmp z y
  ... | inj₁ _ = drop p (z ∷ zs)
  ... | inj₂ q = drop (<ᴾ-trans p q) zs

  ins-add : ∀ x b c → ins x b +ᵀ c ≡ ins x (b +ᵀ c)
  ins-add x [] c = refl
  ins-add x (y ∷ ys) c with cmp y x
  ... | inj₁ _ = refl
  ... | inj₂ p = sym (double p (ys +ᵀ c))

  assocᵀ : ∀ a b c → (a +ᵀ b) +ᵀ c ≡ a +ᵀ (b +ᵀ c)
  assocᵀ [] b c = refl
  assocᵀ (x ∷ xs) b c = trans (ins-add x (xs +ᵀ b) c) (cong (ins x) (assocᵀ xs b c))

  zeroᵀ : ∀ {a} → NF a → a +ᵀ [] ≡ a
  zeroᵀ n[] = refl
  zeroᵀ {x ∷ xs} (n∷ _ h m) = trans (cong (ins x) (zeroᵀ m)) (keep x xs h)

  suc-ins : ∀ x b → ins x (sucT b) ≡ sucT (ins x b)
  suc-ins x [] = keep x (𝟏 ∷ []) (one≤ᴾ x)
  suc-ins x (y ∷ ys) with cmp y x
  ... | inj₁ _ = refl
  ... | inj₂ _ = refl

  add-sᵀ : ∀ a b → a +ᵀ sucT b ≡ sucT (a +ᵀ b)
  add-sᵀ [] b = refl
  add-sᵀ (x ∷ xs) b = trans (cong (ins x) (add-sᵀ xs b)) (suc-ins x (xs +ᵀ b))

  ins-strict : ∀ x {a b} → a <ᵀ b → ins x a <ᵀ ins x b
  ins-strict x {b = y ∷ ys} []< with cmp y x
  ... | inj₁ _ = tl< []<
  ... | inj₂ p = hd< p
  ins-strict x {y ∷ ys} {z ∷ zs} (hd< p) with cmp y x | cmp z x
  ... | inj₁ _ | inj₁ _ = tl< (hd< p)
  ... | inj₁ _ | inj₂ q = hd< q
  ... | inj₂ q | inj₁ r = ⊥-elim (bad r (<ᴾ-trans q p))
  ... | inj₂ _ | inj₂ _ = hd< p
  ins-strict x {y ∷ ys} (tl< p) with cmp y x
  ... | inj₁ _ = tl< (tl< p)
  ... | inj₂ _ = tl< p

  strictᵀ : ∀ a {b c} → b <ᵀ c → a +ᵀ b <ᵀ a +ᵀ c
  strictᵀ [] p = p
  strictᵀ (x ∷ xs) p = ins-strict x (strictᵀ xs p)

  lift≤ : ∀ (f : T → T) → (∀ {x y} → x <ᵀ y → f x <ᵀ f y) → ∀ {x y} → x ≤ᵀ y → f x ≤ᵀ f y
  lift≤ f h (inj₁ p) = inj₁ (h p)
  lift≤ f h (inj₂ refl) = inj₂ refl

  ins-right : ∀ x {b} → NF b → b ≤ᵀ ins x b
  ins-right x n[] = inj₁ []<
  ins-right x {y ∷ ys} n with cmp y x
  ... | inj₁ p = inj₁ (tail< x (y ∷ ys) p n)
  ... | inj₂ _ = inj₂ refl

  rightᵀ : ∀ {a b} → NF a → NF b → b ≤ᵀ a +ᵀ b
  rightᵀ n[] n = inj₂ refl
  rightᵀ {x ∷ xs} (n∷ _ _ m) n = ≤-trans′ (rightᵀ m n) (ins-right x (nf-add m n))

  leftᵀ : ∀ {a} → NF a → ∀ b → a ≤ᵀ a +ᵀ b
  leftᵀ m [] = inj₂ (sym (zeroᵀ m))
  leftᵀ {a} m (y ∷ ys) = inj₁ (≤-< (inj₂ (sym (zeroᵀ m))) (strictᵀ a []<))

  choose : ∀ x b {v} → v ≡ ins x b → (v ≡ b) ⊎ (Σ T λ t → v ≡ (x ∷ t))
  choose x [] p = inj₂ ([] , p)
  choose x (y ∷ ys) p with cmp y x
  ... | inj₁ _ = inj₂ ((y ∷ ys) , p)
  ... | inj₂ _ = inj₁ p

  shape : ∀ {x xs} → NF (x ∷ xs) → ∀ b →
          (((x ∷ xs) +ᵀ b) ≡ b) ⊎ (Σ T λ t → ((x ∷ xs) +ᵀ b) ≡ (x ∷ t))
  shape {x} {xs = []} m b = choose x b refl
  shape {x} {z ∷ zs} m b with shape (nf-tl m) b
  ... | inj₂ (t , p) = inj₂ ((z ∷ t) , trans (cong (ins x) p) (keep x (z ∷ t) (nf-le m)))
  ... | inj₁ p = choose x b (cong (ins x) p)

  monoˡ : ∀ {a b c} → NF a → NF b → NF c → a <ᵀ b → a +ᵀ c ≤ᵀ b +ᵀ c
  monoˡ m n l []< = rightᵀ n l
  monoˡ {x ∷ xs} {y ∷ ys} {c} m n l (hd< p) with shape m c
  ... | inj₁ e = ≤-trans′ (inj₂ e) (rightᵀ n l)
  ... | inj₂ (t , e) = ≤-trans′ (inj₂ e) (inj₁ (<-≤ (hd< p) (leftᵀ n c)))
  monoˡ {x ∷ xs} m n l (tl< p) = lift≤ (ins x) (ins-strict x) (monoˡ (nf-tl m) (nf-tl n) l p)

  monoᵀ : ∀ {a a′ b b′} → NF a → NF a′ → NF b → a ≤ᵀ a′ → b ≤ᵀ b′ →
          a +ᵀ b ≤ᵀ a′ +ᵀ b′
  monoᵀ {a′ = a} m n l (inj₁ p) q =
    ≤-trans′ (monoˡ m n l p) (lift≤ (a +ᵀ_) (strictᵀ a) q)
  monoᵀ {a} m n l (inj₂ refl) q = lift≤ (a +ᵀ_) (strictᵀ a) q

  closedᵀ : ∀ {a b z t} → NF a → a <ᵀ (z ∷ []) → b <ᵀ (z ∷ t) → a +ᵀ b <ᵀ (z ∷ t)
  closedᵀ m []< q = q
  closedᵀ {b = b} m (hd< p) q with shape m b
  ... | inj₁ e = ≤-< (inj₂ e) q
  ... | inj₂ (t , e) = ≤-< (inj₂ e) (hd< p)
  closedᵀ m (tl< ()) q

  g-ins : ∀ {q z} x xs → InG q z (ins x xs) → InGP q z x ⊎ InG q z xs
  g-ins x [] (gp p) = inj₁ p
  g-ins x (y ∷ ys) p with cmp y x
  ... | inj₂ _ = inj₂ p
  ... | inj₁ _ with p
  ...   | gp v = inj₁ v
  ...   | gtl v = inj₂ v

  g-add : ∀ {q z} a b → InG q z (a +ᵀ b) → InG q z a ⊎ InG q z b
  g-add [] b p = inj₂ p
  g-add (x ∷ xs) b p with g-ins x (xs +ᵀ b) p
  ... | inj₁ v = inj₁ (gp v)
  ... | inj₂ v = map₁ gtl (g-add xs b v)

  gl : ∀ {x y} → raw x ≡ raw y → Equivalent x y
  gl e = le (inj₂ e) , le (inj₂ (sym e))

  Safe : T → PT → Set
  Safe t z = ∀ {p b} → NF p → p <ᵀ t → b <ᵀ (z ∷ []) → p +ᵀ b <ᵀ t

  extend : ∀ x {y t z} → NF (y ∷ t) → HdLe x (y ∷ t) →
           Safe (y ∷ t) z → Safe (x ∷ y ∷ t) z
  extend x n h ih m []< q = <ᵀ-trans (ih n[] []< q) (tail< x _ h n)
  extend x n h ih m (hd< p) q =
    closedᵀ m (hd< p) (<ᵀ-trans (ih n[] []< q) (tail< x _ h n))
  extend x n h ih m (tl< p) q =
    <-≤ (ins-strict x (ih (nf-tl m) p q)) (inj₂ (keep x _ h))

  prepend : ∀ x {t z} → NF t → [] <ᵀ t → Safe t z → Safe (ins x t) z
  prepend x {y ∷ t} n _ ih with cmp y x
  ... | inj₁ h = extend x n h ih
  ... | inj₂ _ = ih

  last : ∀ {a z} → NF a → NF (z ∷ []) → Safe (a +ᵀ (z ∷ [])) z
  last n[] _ = closedᵀ
  last {x ∷ xs} (n∷ _ _ n) nz =
    prepend x (nf-add n nz) (<-≤ []< (rightᵀ n nz)) (last n nz)

  protect : ∀ {p q b z} → NF p → NF q → NF z → (Σ PT λ y → z ≡ y ∷ []) →
            p <ᵀ q +ᵀ z → b <ᵀ z → p +ᵀ b <ᵀ q +ᵀ z
  protect p q z (_ , refl) = last q z p

infixl 6 _+ᴿ_
opaque
  _+ᴿ_ : Rank → Rank → Rank
  x +ᴿ y = code (raw x +ᵀ raw y) (nf-add (nf x) (nf y))

  right : ∀ x y → y ⊑ x +ᴿ y
  right x y = le (rightᵀ (nf x) (nf y))

  left : ∀ x y → x ⊑ x +ᴿ y
  left x y = le (leftᵀ (nf x) (raw y))

  mono : ∀ {x x′ y y′} → x ⊑ x′ → y ⊑ y′ → x +ᴿ y ⊑ x′ +ᴿ y′
  mono {x} {x′} {y} p q = le (monoᵀ (nf x) (nf x′) (nf y) (unle p) (unle q))

  strict : ∀ x {y y′} → y ≺ y′ → x +ᴿ y ≺ x +ᴿ y′
  strict x p = lt (strictᵀ (raw x) (unlt p))

  assoc : ∀ x y z → Equivalent ((x +ᴿ y) +ᴿ z) (x +ᴿ (y +ᴿ z))
  assoc x y z = gl (assocᵀ (raw x) (raw y) (raw z))

  add-s : ∀ x y → Equivalent (x +ᴿ s y) (s (x +ᴿ y))
  add-s x y = gl (add-sᵀ (raw x) (raw y))

  closed : ∀ {x y z} → principal z → x ≺ z → y ≺ z → x +ᴿ y ≺ z
  closed {x} {y} {z} e p q = lt (close (raw z) e (unlt p) (unlt q))
    where
    close : ∀ t → (Σ PT λ h → t ≡ (h ∷ [])) → raw x <ᵀ t → raw y <ᵀ t → (raw x +ᵀ raw y) <ᵀ t
    close .(_ ∷ []) (_ , refl) = closedᵀ (nf x)

  add-G : ∀ x y {q z} → InG q z (raw (x +ᴿ y)) → InG q z (raw x) ⊎ InG q z (raw y)
  add-G x y = g-add (raw x) (raw y)

  under : ∀ {p q x y} → principal y → p ≺ q +ᴿ y → x ≺ y → p +ᴿ x ≺ q +ᴿ y
  under {p} {q} {x} {y} e l r = lt (protect (nf p) (nf q) (nf y) e (unlt l) (unlt r))
