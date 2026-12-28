{-# OPTIONS --safe --guardedness #-}
module DualTail1 where

open import Data.Nat
open import Data.Fin using (Fin; zero; suc)
open import Data.Product

open import Function using (id)
open import Data.Vec as Vec using (Vec; []; _∷_)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise; []; _∷_)
open import Auxiliary.VecProperties using (map-unique)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types.Direction

open import Types.IND1 as IND hiding (GType; Type; SType; _≈_; _≈'_; dualS; dualG; dualV; suspended)
import Types.COI as COI
open import Types.Tail1

private
  variable
    n k : ℕ

-- instead of unrolling and substituting, we maintain a stack of bodies of recursive types

data Stack {GType : ℕ → Set} : ℕ → Set where
  ε : Stack 0
  ⟪_,_⟫ : Stack {GType} n → GType (suc n) → Stack (suc n)

-- obtain an entry from the stack
-- technically m = n - i, but we don't need to know

get : ∀ {GType} (i : Fin n) → Stack {GType} n → Σ ℕ λ m → Stack {GType} m × GType (suc m)
get zero ⟪ σ , x ⟫ = _ , (σ , x)
get (suc i) ⟪ σ , x ⟫ = get i σ

-- the dual of a stack

dual-stack : Stack {GType} n → Stack  {GType} n
dual-stack ε = ε
dual-stack ⟪ σ , g ⟫ = ⟪ dual-stack σ , dualG g ⟫

-- relate a stack entry to the corresponding entry on the dual stack

get-dual-stack : (x : Fin n) (σ : Stack n) →
  get x (dual-stack σ) ≡ map id (map dual-stack dualG) (get x σ)
get-dual-stack zero ⟪ σ , x ⟫ = refl
get-dual-stack (suc x) ⟪ σ , x₁ ⟫ = get-dual-stack x σ

-- stacked version of general mapping of inductive session type to COI

ind2coiS : Stack {IND.GType} n → IND.SType n → COI.SType
ind2coiG : Stack {IND.GType} n → IND.GType n → COI.STypeF COI.SType
ind2coiV : Stack {IND.GType} n → Vec (IND.SType n) k → Vec COI.SType k
ind2coiT : Stack {IND.GType} n → IND.TType n → COI.Type
ind2coiDualS : Stack {IND.GType} n → IND.SType n → COI.SType
ind2coiDualG : Stack {IND.GType} n → IND.GType n → COI.STypeF COI.SType
ind2coiDualV : Stack {IND.GType} n → Vec (IND.SType n) k → Vec COI.SType k

COI.SType.force (ind2coiS σ (gdd G)) = ind2coiG σ G
COI.SType.force (ind2coiS σ (rec G)) = ind2coiG ⟪ σ , G ⟫ G
COI.SType.force (ind2coiS σ (var x)) with get x σ
... | m , σ' , gxs = ind2coiG ⟪ σ' , gxs ⟫ gxs
COI.SType.force (ind2coiS σ (IND.suspended S)) =
  COI.SType.force (ind2coiDualS σ S)

COI.SType.force (ind2coiDualS σ (gdd G)) = ind2coiDualG σ G
COI.SType.force (ind2coiDualS σ (rec G)) = ind2coiDualG ⟪ σ , G ⟫ G
COI.SType.force (ind2coiDualS σ (var x)) with get x σ
... | m , σ' , G = ind2coiDualG ⟪ σ' , G ⟫ G
COI.SType.force (ind2coiDualS σ (IND.suspended S)) =
  COI.SType.force (ind2coiS σ S)

ind2coiDualG σ (transmit d T S) =
  COI.transmit (dual-dir d) (ind2coiT σ T) (ind2coiDualS σ S)
ind2coiDualG σ (choice d alt) = COI.choice (dual-dir d) (ind2coiDualV σ alt)
ind2coiDualG σ end = COI.end

ind2coiDualV σ [] = []
ind2coiDualV σ (s ∷ ss) = ind2coiDualS σ s ∷ ind2coiDualV σ ss

ind2coiG σ (transmit d T S) = COI.transmit d (ind2coiT σ T) (ind2coiS σ S)
ind2coiG σ (choice d alt) = COI.choice d (ind2coiV σ alt)
ind2coiG σ end = COI.end

ind2coiV σ [] = []
ind2coiV σ (s ∷ ss) = ind2coiS σ s ∷ ind2coiV σ ss

ind2coiT σ TUnit = COI.TUnit
ind2coiT σ TInt = COI.TInt
ind2coiT σ (TPair T T₁) = COI.TPair (ind2coiT σ T) (ind2coiT σ T₁)
ind2coiT σ (TFun T T₁) = COI.TFun (ind2coiT σ T) (ind2coiT σ T₁)
ind2coiT σ (TChan S) = COI.TChan (ind2coiS σ S)

-- The recursive traversals above keep guarded calls visible to Agda.
-- These equations allow nonrecursive clients to use the standard Vec API.
ind2coiV-map : (σ : Stack {IND.GType} n) (xs : Vec (IND.SType n) k) →
  ind2coiV σ xs ≡ Vec.map (ind2coiS σ) xs
ind2coiV-map σ = map-unique (ind2coiS σ) (ind2coiV σ) refl (λ _ _ → refl)

ind2coiDualV-map : (σ : Stack {IND.GType} n) (xs : Vec (IND.SType n) k) →
  ind2coiDualV σ xs ≡ Vec.map (ind2coiDualS σ) xs
ind2coiDualV-map σ = map-unique (ind2coiDualS σ) (ind2coiDualV σ) refl (λ _ _ → refl)

-- mapping tail recursive session types to coinductive session types
-- relies on a stack to unfold variables on the fly

tail2coiT : Type → COI.Type
tail2coiS : Stack {GType} n → SType n → COI.SType
tail2coiG : Stack {GType} n → GType n → COI.STypeF COI.SType
tail2coiV : Stack {GType} n → Vec (SType n) k → Vec COI.SType k
tail2coiDualS : Stack {GType} n → SType n → COI.SType
tail2coiDualG : Stack {GType} n → GType n → COI.STypeF COI.SType
tail2coiDualV : Stack {GType} n → Vec (SType n) k → Vec COI.SType k

tail2coiT TUnit = COI.TUnit
tail2coiT TInt = COI.TInt
tail2coiT (TPair t t₁) = COI.TPair (tail2coiT t) (tail2coiT t₁)
tail2coiT (TFun t t₁) = COI.TFun (tail2coiT t) (tail2coiT t₁)
tail2coiT (TChan s) = COI.TChan (ind2coiS ε s)

COI.SType.force (tail2coiS σ (gdd g)) = tail2coiG σ g
COI.SType.force (tail2coiS σ (rec g)) = tail2coiG ⟪ σ , g ⟫ g
COI.SType.force (tail2coiS σ (var x))
  with get x σ
... | m , σ' , gxs = tail2coiG ⟪ σ' , gxs ⟫ gxs
COI.SType.force (tail2coiS σ (suspended S)) =
  COI.SType.force (tail2coiDualS σ S)

COI.SType.force (tail2coiDualS σ (gdd G)) = tail2coiDualG σ G
COI.SType.force (tail2coiDualS σ (rec G)) = tail2coiDualG ⟪ σ , G ⟫ G
COI.SType.force (tail2coiDualS σ (var x)) with get x σ
... | m , σ' , G = tail2coiDualG ⟪ σ' , G ⟫ G
COI.SType.force (tail2coiDualS σ (suspended S)) =
  COI.SType.force (tail2coiS σ S)

tail2coiDualG σ (transmit d T S) =
  COI.transmit (dual-dir d) (tail2coiT T) (tail2coiDualS σ S)
tail2coiDualG σ (choice d alt) = COI.choice (dual-dir d) (tail2coiDualV σ alt)
tail2coiDualG σ end = COI.end

tail2coiDualV σ [] = []
tail2coiDualV σ (s ∷ ss) = tail2coiDualS σ s ∷ tail2coiDualV σ ss

tail2coiG σ (transmit d t s) = COI.transmit d (tail2coiT t) (tail2coiS σ s)
tail2coiG σ (choice d alt) = COI.choice d (tail2coiV σ alt)
tail2coiG σ end = COI.end

tail2coiV σ [] = []
tail2coiV σ (s ∷ ss) = tail2coiS σ s ∷ tail2coiV σ ss


-- get coinductive bisimulation in scope

_≈_ = COI._≈_
_≈'_ = COI._≈'_

-- main proposition

dual-tailS : (σ : Stack {GType} n) (s : SType n) →
  COI.dual (tail2coiS σ s) ≈ tail2coiS (dual-stack σ) (dualS s)
dual-tailG : (σ : Stack {GType} n) (g : GType n) →
  COI.dualF (tail2coiG σ g) ≈' tail2coiG (dual-stack σ) (dualG g)
dual-tailV : (σ : Stack {GType} n) (xs : Vec (SType n) k) →
  Pointwise COI.Equiv (COI.dualV (tail2coiV σ xs)) (tail2coiV (dual-stack σ) (dualV xs))
dual-tailDualS : (σ : Stack {GType} n) (s : SType n) →
  COI.dual (tail2coiDualS σ s) ≈ tail2coiDualS (dual-stack σ) (dualS s)
dual-tailDualG : (σ : Stack {GType} n) (g : GType n) →
  COI.dualF (tail2coiDualG σ g) ≈' tail2coiDualG (dual-stack σ) (dualG g)
dual-tailDualV : (σ : Stack {GType} n) (xs : Vec (SType n) k) →
  Pointwise COI.Equiv (COI.dualV (tail2coiDualV σ xs)) (tail2coiDualV (dual-stack σ) (dualV xs))

COI.Equiv.force (dual-tailS σ (gdd g)) = dual-tailG σ g
COI.Equiv.force (dual-tailS σ (rec g)) = dual-tailG ⟪ σ , g ⟫ g
COI.Equiv.force (dual-tailS σ (var x))
  rewrite get-dual-stack x σ
  with get x σ
... | m , σ' , g = dual-tailG ⟪ σ' , g ⟫ g
COI.Equiv.force (dual-tailS σ (suspended S)) =
  COI.Equiv.force (dual-tailDualS σ S)

dual-tailG σ (transmit d t s) = COI.eq-transmit (dual-dir d) COI.≈ᵗ-refl (dual-tailS σ s)
dual-tailG σ (choice d alt) = COI.eq-choice (dual-dir d) (dual-tailV σ alt)
dual-tailG σ end = COI.eq-end

dual-tailV σ [] = []
dual-tailV σ (s ∷ ss) = dual-tailS σ s ∷ dual-tailV σ ss

COI.Equiv.force (dual-tailDualS σ (gdd G)) = dual-tailDualG σ G
COI.Equiv.force (dual-tailDualS σ (rec G)) = dual-tailDualG ⟪ σ , G ⟫ G
COI.Equiv.force (dual-tailDualS σ (var x))
  rewrite get-dual-stack x σ
  with get x σ
... | m , σ' , G = dual-tailDualG ⟪ σ' , G ⟫ G
COI.Equiv.force (dual-tailDualS σ (suspended S)) =
  COI.Equiv.force (dual-tailS σ S)

dual-tailDualG σ (transmit d T S) rewrite dual-dir-inv d =
  COI.eq-transmit d COI.≈ᵗ-refl (dual-tailDualS σ S)
dual-tailDualG σ (choice d alt) rewrite dual-dir-inv d =
  COI.eq-choice d (dual-tailDualV σ alt)
dual-tailDualG σ end = COI.eq-end

dual-tailDualV σ [] = []
dual-tailDualV σ (s ∷ ss) = dual-tailDualS σ s ∷ dual-tailDualV σ ss

-- corrolary for SType 0

dual-tail : ∀ s → COI.dual (tail2coiS ε s) ≈ tail2coiS ε (dualS s)
dual-tail = dual-tailS ε
