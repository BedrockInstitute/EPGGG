{-# OPTIONS --safe --without-K --lossy-unification #-}
-- A valid schedule lists pending collapses with decreasing indices and increasing caps.
module EBO.UpperBound.PendingCollapses where

import Data.Nat.Base as Nat
open import EBO.UpperBound.Budget public
open import Data.List.Base public using (List)

Schedule : Nat.ℕ → Set
Schedule n = List (Pending n)

open import Data.List.Membership.Propositional public using () renaming (_∈_ to At)
open import Data.List.Relation.Unary.Any public using (here) renaming (there to tl)
open import Data.List.Membership.Propositional.Properties public using (∈-++⁺ˡ)
  renaming (∈-++⁺ʳ to back; ∈-++⁻ to whereAt)
pattern hd = here refl

Every : ∀ {n} → Schedule n → (Pending n → Set) → Set
Every rs P = ∀ {r} → At r rs → P r

record Prior {n} (r z : Pending n) : Set where
  constructor prior
  field
    older : level z ≺ level r
    lower : cap r ≺ cap z
    fresh : Has z (level r)
    saved : Has z (cap r)
open Prior public

data Valid {n} : Schedule n → Set where
  stop : Valid []
  more : ∀ {r rs} → Has r (cap r) → Every rs (Prior r) → Valid rs → Valid (r ∷ rs)

Views : ∀ {n} → Schedule n → Rank → Set
Views rs x = Every rs (λ r → Has r x)

π : ∀ {n} → Pending n → Rank → Rank
π r x = ψ (level r) (cap r +ᴿ x)

π-head : ∀ {n} {r : Pending n} {x} → Has r (cap r) → Has r x → Head (level r) (cap r +ᴿ x)
π-head {r = r} {x} h g = ψ-head (≺-⊑ (positive r) (left (cap r) x))
  (inUp (left (cap r) x) (inPlus h g))

π-small : ∀ {n} {r : Pending n} {x} → Has r (cap r) → Has r x → π r x ≺ limit n
π-small {r = r} h g = ≺-trans (ψ-top (π-head {r = r} h g)) (short r)

π-see : ∀ {n} {r z : Pending n} {x} → Has r (cap r) → Has r x →
       x ≺ limit n → Prior r z → Has z x → Has z (π r x)
π-see {r = r} {z} h g l k e = in-ψ (π-head {r = r} h g) (fresh k)
  (inPlus (saved k) e) (room z (lower k) (≺-trans l (hi z)))

ψ-mono : ∀ {a x y} → Head a x → Head a y → x ⊑ y → ψ a x ⊑ ψ a y
ψ-mono g h (le (inj₁ p)) = weak (ψ-lt g h (lt p))
ψ-mono {a} (head e) (head f) (le (inj₂ p)) =
  le (inj₂ (trans e (trans (cong (λ t → Ψ (raw a) t ∷ []) p) (sym f))))

run : ∀ {n} → Schedule n → Rank → Rank
run [] x = x
run (r ∷ rs) x = run rs (π r x)

Pay : ∀ {n} → Schedule n → Rank → Set
Pay [] x = ⊤
Pay (r ∷ rs) x = x ≺ budget r × Pay rs (π r x)

record Allowed {n} (rs : Schedule n) (x : Rank) : Set where
  constructor allowed
  field
    seen : Views rs x
    sizeOK : x ≺ limit n
    spent : Pay rs x
open Allowed public

advance : ∀ {n} {r : Pending n} {rs x} → Valid (r ∷ rs) → Views (r ∷ rs) x →
          x ≺ limit n → Views rs (π r x)
advance (more h b v) g l p = π-see h (g hd) l (b p) (g (tl p))

advanceF : ∀ {n} {r : Pending n} {rs x} → Valid (r ∷ rs) → Allowed (r ∷ rs) x → Allowed rs (π r x)
advanceF {r = r} v@(more h b d′) (allowed g l p) =
  allowed (advance v g l) (π-small {r = r} h (g hd)) (proj₂ p)

restrict : ∀ {n} {rs : Schedule n} {x y} → Valid rs → x ⊑ y → Views rs x → Allowed rs y →
           Allowed rs x × (x ≺ y → run rs x ≺ run rs y)
restrict stop p g f = allowed g (⊑-≺ p (sizeOK f)) tt , λ q → q
restrict {rs = r ∷ rs} v@(more h b v′) p g f =
  let leftH = π-head {r = r} h (g hd)
      rightH = π-head {r = r} h (seen f hd)
      bound = ⊑-≺ p (sizeOK f)
      next , lt′ = restrict v′ (ψ-mono leftH rightH (mono ⊑-refl p))
                            (advance v g bound) (advanceF v f)
  in allowed g bound (⊑-≺ p (proj₁ (spent f)) , spent next) ,
     λ q → lt′ (ψ-lt leftH rightH (strict (cap r) q))

Stable : ∀ {n} → (Rank → Set) → Pending n → Set
Stable {n} P r = ∀ {x} → Has r (cap r) → Has r x → x ≺ limit n → P x → P (π r x)

preserve : ∀ {n} {rs : Schedule n} {x} (P : Rank → Set) → Valid rs → Allowed rs x →
           Every rs (Stable P) → P x → P (run rs x)
preserve P stop _ _ p = p
preserve P v@(more h _ v′) f step p = preserve P v′ (advanceF v f)
  (λ i → step (tl i)) (step hd h (seen f hd) (sizeOK f) p)

runSmall : ∀ {n} {rs : Schedule n} {x} → Valid rs → Allowed rs x → run rs x ≺ limit n
runSmall {n} v f = preserve (_≺ limit n) v f
  (λ {r} _ h g _ _ → π-small {r = r} h g) (sizeOK f)

module _ {n : Nat.ℕ} where
  front : ∀ {r} {xs : Schedule n} ys → At r xs → At r (xs ++ ys)
  front ys p = ∈-++⁺ˡ p

  cat : ∀ {P : Pending n → Set} (xs ys : Schedule n) → Every xs P → Every ys P → Every (xs ++ ys) P
  cat xs ys f g p with whereAt xs {ys} p
  ... | inj₁ x = f x
  ... | inj₂ x = g x

  record Parts (xs ys : Schedule n) (t : Rank) : Set where
    constructor parts
    field
      validH : Valid xs
      validL : Valid ys
      onH : Allowed xs t
      onL : Allowed ys (run xs t)
      cross : ∀ {r z} → At r xs → At z ys → Prior r z

  divide : ∀ (xs ys : Schedule n) {x} → Valid (xs ++ ys) → Allowed (xs ++ ys) x → Parts xs ys x
  divide [] ys v f = parts stop v (allowed (λ ()) (sizeOK f) tt) f (λ ())
  divide (r ∷ xs) ys v@(more h k u) f with divide xs ys u (advanceF v f)
  ... | parts l w a b c = parts (more h (λ p → k (front ys p)) l) w
    (allowed (λ p → seen f (front ys p)) (sizeOK f) (proj₁ (spent f) , spent a)) b
    λ { hd q → k (back xs q) ; (tl p) q → c p q }

  combineV : ∀ {xs ys : Schedule n} → Valid xs → Valid ys →
             (∀ {r z} → At r xs → At z ys → Prior r z) → Valid (xs ++ ys)
  combineV stop v h = v
  combineV {r ∷ xs} {ys} (more b g u) v h =
    more b (cat {P = Prior r} xs ys g (h hd)) (combineV u v (λ p q → h (tl p) q))

  appendPay : ∀ (xs ys : Schedule n) {x} → Pay xs x → Pay ys (run xs x) → Pay (xs ++ ys) x
  appendPay [] ys _ g = g
  appendPay (r ∷ xs) ys {x} (p , f) g = p , appendPay xs ys {π r x} f g

  partition : ∀ (P Q : Pending n → Set) → (∀ r → P r ⊎ Q r) →
              (∀ {r z} → Prior r z → Q r → Q z) → ∀ rs → Valid rs →
              Σ (Schedule n) λ xs → Σ (Schedule n) λ ys →
              (rs ≡ xs ++ ys) × Every xs P × Every ys Q
  partition P Q dec down [] stop = [] , [] , refl , (λ ()) , (λ ())
  partition P Q dec down (r ∷ rs) (more h k v) with dec r
  ... | inj₂ l = [] , r ∷ rs , refl , (λ ()) , (λ { hd → l ; (tl p) → down (k p) l })
  ... | inj₁ l with partition P Q dec down rs v
  ...   | xs , ys , eq , f , g =
      (r ∷ xs) , ys , cong (r ∷_) eq , (λ { hd → l ; (tl p) → f p }) , g

open Parts public
