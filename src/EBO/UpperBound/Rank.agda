{-# OPTIONS --safe --without-K --lossy-unification #-}
-- A rank is visible in its environment and decreases along the branches
-- for which the corresponding index has a rank.
module EBO.UpperBound.Rank where

open import EBO.UpperBound.Environment public
open import EBO.Tree.Occurrences public
open import Data.Container.Core public using (_⇒_; _▷_)
open import Data.Container.Morphism public using (_∘_) renaming (id to id⇒)
open import Data.Nat.GeneralisedArithmetic public using () renaming (fold to iterate)
open import Function.Base public using (id)
open SignatureTree using (arity; _[_])
open import EBO.WellFoundedness.NormalForms using (Acc′; acc; wf)

module _ {ℓ} {A : Rank → Set ℓ} where
  rank-induction : (∀ x → (∀ {y} → y ≺ x → A y) → A x) → ∀ x → A x
  rank-induction f x = go x (wf (nf x))
    where
    go : ∀ z → Acc′ (raw z) → A z
    go z (acc ih) = f z λ {y} p → go y (ih (nf y) (unlt p))

record Site (X : Set) : Set₁ where
  constructor site
  field
    level : Env → Rank → Set
    tree : Env → Rank → Rank → X → Set
open Site

data Seal (L : Subscript) (b : Rank) (F : Env → Set) (w : Env) : Set where
  seal : Box w b (λ v → See v b × (Ready v b → F v)) → Seal L b F w

module _ (L : Subscript) (slot : ∀ p → Site (Fibre< L p))
         (componentRank : ∀ i → Env → Rank → Rank → Tree (signatureTree L [ i ]) → Set) where
  mutual
    data Cert (w : Env) (b X : Rank) (x : Ord L) : Set where
      ranked : X ≺ U b → Box w b (λ v → See v b × See v X ×
                        (Ready v b → Node v b X x)) → Cert w b X x

    data Node (w : Env) (b X : Rank) : Ord L → Set where
      zero-node : Node w b X nothing
      suc-node : ∀ {x Y} → Y ≺ X → Cert w b Y x → Node w b X (just (suc x))
      limit-node : ∀ {f} .{r} → (∀ n → Σ Rank λ Y → Y ≺ X × Cert w b Y (f n)) →
           Node w b X (just (lim f r))
      indexed-node : ∀ {p g d} → d ≺ b → U d ⊑ X → level (slot p) w d →
           (∀ z {Z} → tree (slot p) w d Z z → Σ Rank λ Y → Y ≺ X × Cert w b Y (g z)) →
           Node w b X (just (limᵢ (p , g)))
      lift-node : ∀ {x i y c Y Z} → c ≺ b → s Y ⊕ s Z ⊑ X → Cert w b Y x → componentRank i w c Z (just y) →
           Node w b X (just (x +↑[ i ] y))

mutual
  Level : Subscript → Env → Rank → Set
  Level L w b = Seal L b (View L b) w

  View : Subscript → Rank → Env → Set
  View zero b w = ⊤
  View (sup 𝟏 h) b w = Σ Rank λ c → c ≺ b × Level (h tt) w c
  View (sup ω h) b w = ∀ i → Σ Rank λ c → c ≺ b × Level (h i) w c
  View (sup (ord k) h) b w = Σ Rank λ d → d ≺ b × Level k w d ×
    (∀ z {Z} → HasRank k w d Z z → Σ Rank λ c → c ≺ b × Level (h z) w c)

  HasRank : (L : Subscript) → Env → Rank → Rank → Ord L → Set
  HasRank L = Cert L (port< L) (componentRank L)
  componentRank : ∀ L i → Env → Rank → Rank → Tree (signatureTree L [ i ]) → Set
  componentRank (sup r h) i = HasRank (h i)

  port< : ∀ L p → Site (Fibre< L p)
  port< (sup r h) (inj₂ (i , p)) = port≤ (h i) p
  port< (sup (ord k) h) (inj₁ p) = port≤ k p

  port≤ : ∀ L p → Site (Fibre≤ L p)
  port≤ L nothing = site (Level L) (HasRank L)
  port≤ L (just p) = port< L p

Step : ∀ L → Env → Rank → Rank → Ord L → Set
Step L = Node L (port< L) (componentRank L)

Bounded : ∀ L → Env → Rank → Rank → Ord L → Set
Bounded L w b X x = Σ Rank λ Y → Y ≺ X × HasRank L w b Y x

lower : ∀ {L w b X R x} → X ≺ R → Bounded L w b X x → Bounded L w b R x
lower q (Z , u , t) = Z , ≺-trans u q , t

Rankable : ∀ L → Env → Rank → Ord L → Set
Rankable L w b x = Σ Rank λ Y → HasRank L w b Y x

record Pass {X Y} (l : Site X) (r : Site Y) (k : Y → X) : Set where
  constructor pass
  field
    sendL : ∀ {w b} → level l w b → level r w b
    pull : ∀ {w b Z z} → tree r w b Z z → tree l w b Z (k z)
open Pass public

locate : ∀ L p → Pass (port≤ L p) (site (Level (at≤ L p)) (HasRank (at≤ L p))) (coe≤ L {p})
locate L nothing = pass id id
locate (sup r h) (just (inj₂ (i , p))) = locate (h i) p
locate (sup (ord k) h) (just (inj₁ p)) = locate k p

level-visible : ∀ {L w b} → Level L w b → See w b
level-visible (seal p) = proj₁ (here p)

open-level : ∀ {L w b} → Ready w b → Level L w b → View L b w
open-level f (seal p) = proj₂ (here p) f

local-level : ∀ {L w b} → Level L w b → Box w b (λ v → Level L v b)
local-level (seal (pack p k)) = pack p λ q → seal (pack q k)

rank-bound : ∀ {L w b X x} → HasRank L w b X x → X ≺ U b
rank-bound (ranked h _) = h

see-level : ∀ {L w b X x} → HasRank L w b X x → See w b
see-level (ranked h p) = proj₁ (here p)

rank-visible : ∀ {L w b X x} → HasRank L w b X x → See w X
rank-visible (ranked h p) = proj₁ (proj₂ (here p))

open-tree : ∀ {L w b X x} → Ready w b → HasRank L w b X x → Step L w b X x
open-tree f (ranked h p) = proj₂ (proj₂ (here p)) f

localT : ∀ {L w b X x} → HasRank L w b X x → Box w b (λ v → HasRank L v b X x)
localT (ranked h (pack p k)) = pack p λ q → ranked h (pack q k)

own-level : ∀ {w b} → See w b → Box w b (λ v → See v b)
own-level {b = b} = local {x = b} (≺-trans (belowW b) (W-U b))

rank-level : ∀ {L w b} → See w b →
        Box w b (λ v → Ready v b → View L b v) → Level L w b
rank-level sb v = seal (pairB (own-level sb) v)

rank-tree : ∀ {L w b X x} → X ≺ U b → See w b → See w X →
        Box w b (λ v → Ready v b → Step L v b X x) → HasRank L w b X x
rank-tree u sb sx v = ranked u (pairB (own-level sb) (pairB (local u sx) v))

raise : ∀ {L w b X Y x} → X ⊑ Y → Step L w b X x → Step L w b Y x
raise e zero-node = zero-node
raise e (suc-node p t) = suc-node (≺-⊑ p e) t
raise e (limit-node f) = limit-node λ n → let z , q , t = f n in z , ≺-⊑ q e , t
raise e (indexed-node p r l f) = indexed-node p (⊑-trans r e) l λ z h →
  let y , q , t = f z h in y , ≺-⊑ q e , t
raise e (lift-node p r t u) = lift-node p (⊑-trans r e) t u
