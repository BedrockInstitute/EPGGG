{-# OPTIONS --safe --without-K --lossy-unification #-}
-- Ranks for constructors, addition, Ω and the action of a tree on a subscript.
module EBO.UpperBound.Operations where

open import EBO.UpperBound.Rank public

zero-level : ∀ {w} → Level zero w bot
zero-level = seal (pack empty λ _ → see0 , λ _ → tt)

zero-rank : ∀ L {w b} → See w b → HasRank L w b bot nothing
zero-rank L {b = b} sb = rank-tree {L = L} (pos (s b)) sb see0
  (pack empty λ _ _ → zero-node)

successor-rank : ∀ {L w b X x} → HasRank L w b X x → HasRank L w b (s X) (just (S⁺ x))
successor-rank {X = X} t = rank-tree (limU (rank-bound t)) (see-level t) (seeS (rank-visible t))
  (mapB (λ u _ → suc-node (below-successor X) u) (localT t))

lift-rank : ∀ {w b a X Y r h i x y} → a ≺ b →
      HasRank (sup∞ r h) w b X x → HasRank (h i) w a Y (just y) →
      HasRank (sup∞ r h) w b (s X +ᴿ s Y) (just (x +↑[ i ] y))
lift-rank {b = b} {i = i} p t u = rank-tree
  (closed (single (s b)) (limU (rank-bound t)) (limU (≺-trans (rank-bound u) (U-lt p))))
  (see-level t) (seeAdd (seeS (rank-visible t)) (seeS (rank-visible u)))
  (mapB (λ k _ → lift-node {i = i} p ⊑-refl (proj₁ k) (proj₂ k))
    (pairB (localT t) (liftB (weak p) (localT u))))

SumRank : Rank → Set
SumRank Y = ∀ {L w b X x y} → HasRank L w b X x → HasRank L w b Y y → HasRank L w b (X +ᴿ Y) (x + y)

add : ∀ {Y} → (∀ {Z} → Z ≺ Y → SumRank Z) → SumRank Y
add {Y} ih {L} {w} {b} {X} {x} {y} tx ty =
  rank-tree (closed (single (s b)) (rank-bound tx) (rank-bound ty))
      (see-level tx) (seeAdd (rank-visible tx) (rank-visible ty))
      (mapB (λ h f → part (proj₁ h) (open-tree f (proj₂ h)) f) (pairB (localT tx) (localT ty)))
  where
  part : ∀ {v z} → HasRank L v b X x → Step L v b Y z → Ready v b →
         Step L v b (X +ᴿ Y) (x + z)
  part t zero-node f = raise (left X Y) (open-tree f t)
  part t (suc-node l p) f = suc-node (strict X l) (ih l t p)
  part t (limit-node k) f = limit-node λ n →
    let Z , l , p = k n in (X +ᴿ Z) , strict X l , ih l t p
  part t (indexed-node d r e k) f = indexed-node d (⊑-trans r (right X Y)) e λ z h →
    let Z , l , p = k z h in (X +ᴿ Z) , strict X l , ih l t p
  part t (lift-node {Y = V} {Z = Z} d r p q) f = lift-node d
    (⊑-trans (mono (proj₂ (add-s X V)) ⊑-refl)
      (⊑-trans (proj₁ (assoc X (s V) (s Z))) (mono ⊑-refl r)))
    (ih (≺-⊑ (below-successor V) (⊑-trans (left (s V) (s Z)) r)) t p) q

add-ranks : ∀ {L w b X Y x y} → HasRank L w b X x → HasRank L w b Y y →
        HasRank L w b (X +ᴿ Y) (x + y)
add-ranks {Y = Y} = rank-induction {A = SumRank} (λ Z → add {Z}) Y

sum : ∀ {L w b X x y} → principal X → Bounded L w b X x → Bounded L w b X y →
      Bounded L w b X (x + y)
sum a (_ , p , t) (_ , q , u) = _ , closed a p q , add-ranks t u

partial : ∀ {L w b X} → principal X → (f : ℕ → Ord L) → (∀ i → Bounded L w b X (f i)) →
          ∀ n → Bounded L w b X (partialSum f n)
partial a f u nothing = u nothing
partial a f u n@(sup 𝟏 h) = sum a (partial a f u (h tt)) (u n)

OmegaRank : Rank → Set
OmegaRank b = ∀ {L w} → Level L w b → HasRank L w b (W b) (just (Ω L))

raised : ∀ {w b c r h i Y y} → See w b → c ≺ b → HasRank (h i) w c Y (just y) →
         Bounded (sup∞ r h) w b (W b) (just (nothing +↑[ i ] y))
raised {b = b} {c} {r} {h} {i} {Y} v l t =
  (s bot +ᴿ s Y) ,
  ≺-⊑ (closed (single (s c)) (limU (pos (s c))) (limU (rank-bound t))) (U-W l) ,
  lift-rank {r = r} {h = h} {i = i} l (zero-rank (sup∞ r h) v) t

row : ∀ {b} → (∀ {c} → c ≺ b → OmegaRank c) → ∀ L {w} → See w b →
      View L b w → Step L w b (W b) (just (Ω L))
row {b} ih zero v _ = suc-node (pos b) (zero-rank zero v)
row {b} ih (sup 𝟏 h) v (d , l , a) =
  indexed-node l (U-W l) a λ z t → raised {r = 𝟏} {h = h} {i = tt} v l
    (successor-rank (coe≤-root (h tt) (HasRank (h tt) _ d _) t))
row {b} ih (sup ω h) v ranks =
  limit-node (partial {L = sup∞ ω h} (single b) (λ i → just (nothing +↑[ i ] Ω (h i)))
     λ i → let c , l , p = ranks i in raised {r = ω} {h = h} {i = i} v l (ih l p))
row {b} ih (sup (higher∞ k) h) v (d , l , a , ranks) =
  indexed-node l (U-W l) a λ z t →
    let c , e , p = ranks _ (coe≤-root k (HasRank k _ d _) t)
    in raised {r = higher∞ k} {h = h} {i = coe≤ k {nothing} z} v e (ih e p)

make : ∀ b → (∀ {c} → c ≺ b → OmegaRank c) → OmegaRank b
make b ih {L} t = rank-tree (W-U b) (level-visible t) (seeW (level-visible t))
  (mapB (λ t′ f → row ih L (level-visible t′) (open-level f t′)) (local-level t))

omega : ∀ {L w b} → Level L w b → HasRank L w b (W b) (just (Ω L))
omega {b = b} = rank-induction {A = OmegaRank} make b

grow : ∀ L {w a b} → a ⊑ b → View L a w → View L b w
grow zero q _ = tt
grow (sup 𝟏 h) q (c , e , p) = c , ≺-⊑ e q , p
grow (sup ω h) q f i = let c , e , p = f i in c , ≺-⊑ e q , p
grow (sup (higher∞ k) h) q (d , l , p , f) = d , ≺-⊑ l q , p , λ z t →
  let c , e , v = f z t in c , ≺-⊑ e q , v

SubscriptRank : Rank → Set
SubscriptRank X = ∀ {L J w b r x} → b ⊑ r → Level J w r → HasRank L w b X x →
           Level (J +[ L ] x) w (r +ᴿ X)

read-one : ∀ X → (∀ {Y} → Y ≺ X → SubscriptRank Y) → SubscriptRank X
read-one X ih {L} {J} {w} {b} {r} {x} br a t = rank-level (seeAdd (level-visible a) (rank-visible t))
  (mapB (λ h f → readRow (proj₁ h) (open-tree (down lo (see-level (proj₂ h)) f) (proj₂ h)) f)
    (pairB (liftB (left r X) (local-level a)) (liftB lo (localT t))))
  where
  lo = ⊑-trans br (left r X)
  readRow : ∀ {v M x} → Level J v r → Step M v b X x → Ready v (r +ᴿ X) →
        View (J +[ M ] x) (r +ᴿ X) v
  readRow u zero-node f = grow J (left r X) (open-level (down (left r X) (level-visible u) f) u)
  readRow u (suc-node l p) f = _ , strict r l , ih l br u p
  readRow u (limit-node k) f i = let _ , l , p = k i in _ , strict r l , ih l br u p
  readRow {M = M} u (indexed-node {p} l _ e k) f =
    let portP = locate M (just p)
    in _ , ≺-⊑ l lo , sendL portP e , λ i t →
      let _ , q , h = k _ (pull portP t) in _ , strict r q , ih q br u h
  readRow {M = M@(sup _ h)} u (lift-node {x} {i} {y} {Y = Y} {Z} l q v z) f =
    let ly = ≺-⊑ (below-successor Y) (⊑-trans (left (s Y) (s Z)) q)
        lz = ≺-⊑ (below-successor Z) (⊑-trans (right (s Y) (s Z)) q)
        limit = ⊑-trans (proj₁ (assoc r Y Z))
          (mono ⊑-refl (⊑-trans (mono (weak (below-successor Y)) (weak (below-successor Z))) q))
        rhs = ih lz (⊑-trans (weak l) (⊑-trans br (left r Y))) (ih ly br u v) z
    in grow ((J +[ M ] x) +[ h i ] just y) limit (open-level (down limit (level-visible rhs) f) rhs)
  readRow {M = zero} _ (lift-node {i = ()} _ _ _ _) _

subscript-rank : ∀ {X} → SubscriptRank X
subscript-rank {X} = rank-induction {A = SubscriptRank} read-one X
