{-# OPTIONS --safe --without-K --lossy-unification #-}
-- The greatest coefficient at a subscript bounds all the others.
-- The predicate In q h x means that every coefficient of x at q lies below h.
module EBO.UpperBound.Coefficients where

open import EBO.UpperBound.RankOrder public
open import EBO.UpperBound.Addition public
open import EBO.Notation.Tower using (nf-ΩT)
open import Data.Nat.Base as Nat using (zero; suc)
open import Data.Sum.Base using (map₂; [_,_]′)

cmp : ∀ x y → x ⊑ y ⊎ y ≺ x
cmp x y with dec≤ (raw x) (raw y)
... | inj₁ h = inj₁ (le h)
... | inj₂ h = inj₂ (lt h)

absurd : ∀ {x y} → x ⊑ y → y ≺ x → ⊥
absurd (le p) (lt q) = ≤¬> p q

record Peak (P : T → Set) : Set where
  constructor peak
  field
    val : Rank
    hits : raw val ≡ [] ⊎ P (raw val)
    above : ∀ {z} → P z → z ≤ᵀ raw val
open Peak public

combine : ∀ {P Q R} → Peak P → Peak Q →
          (∀ {z} → P z → R z) → (∀ {z} → Q z → R z) → (∀ {z} → R z → P z ⊎ Q z) → Peak R
combine p q f g h with cmp (val p) (val q)
... | inj₁ a = peak (val q) (map₂ g (hits q)) λ i →
  [ (λ j → ≤-trans′ (above p j) (unle a)) , above q ]′ (h i)
... | inj₂ a = peak (val p) (map₂ f (hits p)) λ i →
  [ above p , (λ j → ≤-trans′ (above q j) (inj₁ (unlt a))) ]′ (h i)

mutual
  peakG : ∀ q {x} → NF x → Peak (λ z → InG q z x)
  peakG q n[] = peak bot (inj₁ refl) λ ()
  peakG q (n∷ p l n) = combine (peakP q p) (peakG q n) gp gtl λ where
    (gp k) → inj₁ k
    (gtl k) → inj₂ k

  peakP : ∀ q {x} → NFP x → Peak (λ z → InGP q z x)
  peakP q (nψ {u} {a} n m h) with dec≤ q u
  ... | inj₂ e = peak bot (inj₁ refl) λ where
    (gh l) → ⊥-elim (≤¬> l e)
    (gw l _) → ⊥-elim (≤¬> l e)
    (gc l _) → ⊥-elim (≤¬> l e)
  ... | inj₁ l = combine ptr both (λ {refl → gh l}) attach (λ where
    (gh _) → inj₁ refl
    (gw _ x) → inj₂ (inj₁ x)
    (gc _ x) → inj₂ (inj₂ x))
    where
    ptr : Peak (λ z → z ≡ a)
    ptr = peak (code a m) (inj₂ refl) λ {refl → inj₂ refl}
    both : Peak (λ z → InG q z u ⊎ InG q z a)
    both = combine (peakG q n) (peakG q m) inj₁ inj₂ (λ x → x)
    attach : ∀ {z} → InG q z u ⊎ InG q z a → InGP q z (Ψ u a)
    attach (inj₁ x) = gw l x
    attach (inj₂ x) = gc l x

record In (q h x : Rank) : Set where
  constructor gen
  field
    get : GB (raw q) (raw x) (raw h)
open In public

in0 : ∀ {q h} → In q h bot
in0 = gen GB[]

inLow : ∀ {q h x} → x ≺ W q → In q h x
inLow {x = x} e = gen λ i → ⊥-elim (noG-Ω (nf x) (unlt e) i)

inLo : ∀ {q h x} → x ⊑ q → In q h x
inLo {q} e = inLow (⊑-≺ e (belowW q))

inW : ∀ {q h x} → bot ≺ h → In q h x → In q h (W x)
inW p g = gen λ where
  (gp (gh _)) → unlt p
  (gp (gw _ i)) → get g i
  (gp (gc _ ()))
  (gtl ())

inS : ∀ {q h x} → bot ≺ h → In q h x → In q h (s x)
inS {q} {h} {x} p g = gen (go (raw x) (get g)) where
  go : ∀ t → GB (raw q) t (raw h) → GB (raw q) (sucT t) (raw h)
  go [] l = get (inW {q} {h} {bot} p in0)
  go (_ ∷ t) l (gp i) = l (gp i)
  go (_ ∷ t) l (gtl i) = go t (λ j → l (gtl j)) i

inUp : ∀ {q h i x} → h ⊑ i → In q h x → In q i x
inUp l g = gen λ z → <-≤ (get g z) (unle l)

inEq : ∀ {q h x y} → raw x ≡ raw y → In q h x → In q h y
inEq {q} {h} {x} {y} e g = gen (subst (λ t → GB (raw q) t (raw h)) e (get g))

costG : Rank → Rank → Rank
costG q x = val (peakG (raw q) (nf x))

paidG : ∀ {q h x} → costG q x ≺ h → In q h x
paidG {q} {x = x} e = gen λ i → ≤-< (above (peakG (raw q) (nf x)) i) (unlt e)

quoteG : ∀ {q h x a} → q ⊑ a → bot ≺ h → In q h x → costG a x ≺ h × In q h (costG a x)
quoteG {q} {h} {x} {a} l p g with hits (peakG (raw a) (nf x))
... | inj₁ e = lt (subst (_<ᵀ raw h) (sym e) (unlt p)) , inEq (sym e) in0
... | inj₂ i = lt (get g i′) , gen (λ j → get g (G-trans j i′))
  where i′ = G-mono (unle l) i

d : Nat.ℕ → Rank
d n = code (ΩTower n) (nf-ΩT n)
limit : Nat.ℕ → Rank
limit n = W (d n)

inD : ∀ {q h} n → bot ≺ h → In q h (d n)
inD zero p = inW p in0
inD (suc n) p = inW p (inD n p)

ψ : Rank → Rank → Rank
ψ a x with cmp x (costG a x)
... | inj₁ _ = W a
... | inj₂ e = code (Ψ (raw a) (raw x) ∷ []) (nf-ψ (nf a) (nf x) (get (paidG {a} {x} {x} e)))

data Head (a x : Rank) : Set where
  head : raw (ψ a x) ≡ (Ψ (raw a) (raw x) ∷ []) → Head a x

ψ-head : ∀ {a x} → bot ≺ x → In a x x → Head a x
ψ-head {a} {x} p i = head go where
  go : raw (ψ a x) ≡ Ψ (raw a) (raw x) ∷ []
  go with cmp x (costG a x)
  ... | inj₁ e = ⊥-elim (absurd e (proj₁ (quoteG ⊑-refl p i)))
  ... | inj₂ _ = refl

ψ-atom : ∀ {a x} → Head a x → principal (ψ a x)
ψ-atom (head e) = _ , e

ψ-top : ∀ {a x} → Head a x → ψ a x ≺ U a
ψ-top {a} {x} (head e) = lt (subst (_<ᵀ raw (U a)) (sym e) (hd< (lv< (unlt (below-successor a)))))

ψ-floor : ∀ {a x} → Head a x → bot ≺ x → W a ≺ ψ a x
ψ-floor {a} {x} (head e) p = lt (subst (raw (W a) <ᵀ_) (sym e) (hd< (ar< (unlt p))))

ψ-lex : ∀ {a x b y} → Head a x → Head b y → a ⊑ b → x ≺ y → ψ a x ≺ ψ b y
ψ-lex {a} {x} {b} {y} (head e) (head f) p h =
  lt (subst (raw (ψ a x) <ᵀ_) (sym f)
    (subst (_<ᵀ (Ψ (raw b) (raw y) ∷ [])) (sym e) (hd< (go (unle p)))))
  where
  go : ∀ {u v} → u ≤ᵀ v → Ψ u (raw x) <ᴾ Ψ v (raw y)
  go (inj₁ l) = lv< l
  go (inj₂ refl) = ar< (unlt h)

ψ-lt : ∀ {a x y} → Head a x → Head a y → x ≺ y → ψ a x ≺ ψ a y
ψ-lt u v = ψ-lex u v ⊑-refl

ψ-bound : ∀ {a x z} → Head a x → z ≺ U a → In a x z → z ≺ ψ a x
ψ-bound {a} {x} {z} (head e) p g =
  lt (subst (raw z <ᵀ_) (sym e) (GB⇒lt (unlt p) (get g)))

in-ψ : ∀ {q h a x} → Head a x → In q h a → In q h x → x ≺ h → In q h (ψ a x)
in-ψ {q} {h} {a} {x} (head e) i g p = gen (subst (λ t → GB (raw q) t (raw h)) (sym e) λ where
  (gp (gh _)) → unlt p
  (gp (gw _ k)) → get i k
  (gp (gc _ k)) → get g k
  (gtl ()))

inPlus : ∀ {q h x y} → In q h x → In q h y → In q h (x +ᴿ y)
inPlus {x = x} {y} u v = gen λ i → [ get u , get v ]′ (add-G x y i)

grow : ∀ p {y} → bot ≺ y → p ≺ p +ᴿ y
grow p l = ⊑-≺ (left p bot) (strict p l)

inL : ∀ {q h} n → bot ≺ h → In q h (limit n)
inL n l = inW l (inD n l)
