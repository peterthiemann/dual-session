{-# OPTIONS --safe --guardedness #-}
module Types.COI where

open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types.Direction
  using (Dir; SND; RCV; dual-dir; dual-dir-inv)

private
  variable
    m n : ℕ
    d d₁ d₂ d₃ : Dir

--------------------------------------------------------------------
-- session types coinductively

mutual
  data Type : Set where
    TUnit TInt : Type
    TPair : Type → Type → Type
    TFun : Type → Type → Type
    TChan : SType → Type
  
  data STypeF (S : Set) : Set where
    transmit : (d : Dir) (t : Type) (s : S) → STypeF S
    choice : (d : Dir) {m : ℕ} (alt : Vec S m) → STypeF S
    end : STypeF S

  record SType : Set where
    coinductive 
    constructor delay
    field force : STypeF SType

open SType

private
  variable
    t t₁ t₂ t₃ t₁' t₂' t₃' : Type
    s s₁ s₂ s₃ : SType
    s' s₁' s₂' s₃' : STypeF SType

-- type equivalence
data EquivT (R : SType → SType → Set) : Type → Type → Set where
  eq-unit : EquivT R TUnit TUnit
  eq-int  : EquivT R TInt TInt
  eq-pair : EquivT R t₁ t₁' → EquivT R t₂ t₂' → EquivT R (TPair t₁ t₂) (TPair t₁' t₂')
  eq-fun  : EquivT R t₁ t₁' → EquivT R t₂ t₂' → EquivT R (TFun t₁ t₂) (TFun t₁' t₂')
  eq-chan : R s₁ s₂ → EquivT R (TChan s₁) (TChan s₂)

-- session type equivalence
data EquivF (R : SType → SType → Set) : STypeF SType → STypeF SType → Set where
  eq-transmit : (d : Dir) → EquivT R t₁ t₂ → R s₁ s₂ → EquivF R (transmit d t₁ s₁) (transmit d t₂ s₂)
  eq-choice : ∀ {alt alt' : Vec SType m} → (d : Dir) → Pointwise R alt alt' → EquivF R (choice d alt) (choice d alt')
  eq-end : EquivF R end end

-- Equivalence shapes are functorial in their continuation relation.
mapEquivT :
  {R Q : SType → SType → Set} →
  (∀ {s₁ s₂} → R s₁ s₂ → Q s₁ s₂) →
  EquivT R t₁ t₂ →
  EquivT Q t₁ t₂
mapEquivT rel eq-unit = eq-unit
mapEquivT rel eq-int = eq-int
mapEquivT rel (eq-pair t₁≈t₂ t₁'≈t₂') =
  eq-pair (mapEquivT rel t₁≈t₂) (mapEquivT rel t₁'≈t₂')
mapEquivT rel (eq-fun t₁≈t₂ t₁'≈t₂') =
  eq-fun (mapEquivT rel t₁≈t₂) (mapEquivT rel t₁'≈t₂')
mapEquivT rel (eq-chan s₁≈s₂) = eq-chan (rel s₁≈s₂)

mapEquivF :
  {R Q : SType → SType → Set} →
  (∀ {s₁ s₂} → R s₁ s₂ → Q s₁ s₂) →
  EquivF R s₁' s₂' →
  EquivF Q s₁' s₂'
mapEquivF rel (eq-transmit d t₁≈t₂ s₁≈s₂) =
  eq-transmit d (mapEquivT rel t₁≈t₂) (rel s₁≈s₂)
mapEquivF rel (eq-choice d alts) =
  eq-choice d (PW.map rel alts)
mapEquivF rel eq-end = eq-end

-- Structural transitivity lifts any transitive continuation relation.
transEquivT :
  {R : SType → SType → Set} →
  (∀ {s₁ s₂ s₃} → R s₁ s₂ → R s₂ s₃ → R s₁ s₃) →
  EquivT R t₁ t₂ →
  EquivT R t₂ t₃ →
  EquivT R t₁ t₃
transEquivT trans eq-unit eq-unit = eq-unit
transEquivT trans eq-int eq-int = eq-int
transEquivT trans (eq-pair t₁≈t₂ t₁'≈t₂') (eq-pair t₂≈t₃ t₂'≈t₃') =
  eq-pair (transEquivT trans t₁≈t₂ t₂≈t₃) (transEquivT trans t₁'≈t₂' t₂'≈t₃')
transEquivT trans (eq-fun t₁≈t₂ t₁'≈t₂') (eq-fun t₂≈t₃ t₂'≈t₃') =
  eq-fun (transEquivT trans t₁≈t₂ t₂≈t₃) (transEquivT trans t₁'≈t₂' t₂'≈t₃')
transEquivT trans (eq-chan s₁≈s₂) (eq-chan s₂≈s₃) =
  eq-chan (trans s₁≈s₂ s₂≈s₃)

transEquivF :
  {R : SType → SType → Set} →
  (∀ {s₁ s₂ s₃} → R s₁ s₂ → R s₂ s₃ → R s₁ s₃) →
  EquivF R s₁' s₂' →
  EquivF R s₂' s₃' →
  EquivF R s₁' s₃'
transEquivF trans (eq-transmit d t₁≈t₂ s₁≈s₂)
                  (eq-transmit .d t₂≈t₃ s₂≈s₃) =
  eq-transmit d (transEquivT trans t₁≈t₂ t₂≈t₃) (trans s₁≈s₂ s₂≈s₃)
transEquivF trans (eq-choice d s₁≈s₂) (eq-choice .d s₂≈s₃) =
  eq-choice d (PW.trans trans s₁≈s₂ s₂≈s₃)
transEquivF trans eq-end eq-end = eq-end

record Equiv (s₁ : SType) (s₂ : SType) : Set where
  coinductive
  field force : EquivF Equiv (force s₁) (force s₂)

open Equiv

_≈_ = Equiv
_≈'_ = EquivF Equiv
_≈ᵗ_ = EquivT Equiv

-- Close a one-step equivalence coalgebra coinductively.  The structural
-- traversals live here so clients do not have to duplicate them, while the
-- recursive calls remain visible to Agda's guardedness checker.
-- In particular, the vector traversals in the corecursive proofs below
-- cannot simply be replaced by higher-order Pointwise operations.
module CloseEquiv
    (R : SType → SType → Set)
    (step : ∀ {s₁ s₂} → R s₁ s₂ → EquivF R (force s₁) (force s₂))
  where

  close : ∀ {s₁ s₂} → R s₁ s₂ → s₁ ≈ s₂
  closeT : ∀ {t₁ t₂} → EquivT R t₁ t₂ → t₁ ≈ᵗ t₂
  closeF : ∀ {s₁' s₂'} → EquivF R s₁' s₂' → s₁' ≈' s₂'
  closeV : {xs ys : Vec SType m} → Pointwise R xs ys → Pointwise Equiv xs ys

  force (close rel) = closeF (step rel)

  closeT eq-unit = eq-unit
  closeT eq-int = eq-int
  closeT (eq-pair t₁≈t₂ t₁'≈t₂') =
    eq-pair (closeT t₁≈t₂) (closeT t₁'≈t₂')
  closeT (eq-fun t₁≈t₂ t₁'≈t₂') =
    eq-fun (closeT t₁≈t₂) (closeT t₁'≈t₂')
  closeT (eq-chan s₁≈s₂) = eq-chan (close s₁≈s₂)

  closeF (eq-transmit d t₁≈t₂ s₁≈s₂) =
    eq-transmit d (closeT t₁≈t₂) (close s₁≈s₂)
  closeF (eq-choice d alts) = eq-choice d (closeV alts)
  closeF eq-end = eq-end

  closeV [] = []
  closeV (p ∷ ps) = close p ∷ closeV ps

-- reflexivity
≈ᵗ-refl : t ≈ᵗ t
≈-refl : s ≈ s
≈'-refl : s' ≈' s'
≈ᵛ-refl : {xs : Vec SType m} → Pointwise Equiv xs xs

force (≈-refl {s}) = ≈'-refl

≈'-refl {transmit d t s} = eq-transmit d ≈ᵗ-refl ≈-refl
≈'-refl {choice d alt} = eq-choice d ≈ᵛ-refl
≈'-refl {end} = eq-end

≈ᵛ-refl {xs = []} = []
≈ᵛ-refl {xs = x ∷ xs} = ≈-refl ∷ ≈ᵛ-refl

≈ᵗ-refl {TUnit} = eq-unit
≈ᵗ-refl {TInt} = eq-int
≈ᵗ-refl {TPair t t₁} = eq-pair ≈ᵗ-refl ≈ᵗ-refl
≈ᵗ-refl {TFun t t₁} = eq-fun ≈ᵗ-refl ≈ᵗ-refl
≈ᵗ-refl {TChan x} = eq-chan ≈-refl

-- symmetry
≈-symm : s₁ ≈ s₂ → s₂ ≈ s₁
≈'-symm : s₁' ≈' s₂' → s₂' ≈' s₁'
≈ᵛ-symm : {xs ys : Vec SType m} → Pointwise Equiv xs ys → Pointwise Equiv ys xs
≈ᵗ-symm : t₁ ≈ᵗ t₂ → t₂ ≈ᵗ t₁

force (≈-symm s₁≈s₂) = ≈'-symm (force s₁≈s₂)

≈'-symm (eq-transmit d x x₁) = eq-transmit d (≈ᵗ-symm x) (≈-symm x₁)
≈'-symm (eq-choice d x) = eq-choice d (≈ᵛ-symm x)
≈'-symm eq-end = eq-end

≈ᵛ-symm [] = []
≈ᵛ-symm (p ∷ ps) = ≈-symm p ∷ ≈ᵛ-symm ps

≈ᵗ-symm eq-unit = eq-unit
≈ᵗ-symm eq-int = eq-int
≈ᵗ-symm (eq-pair t₁≈t₂ t₁≈t₃) = eq-pair (≈ᵗ-symm t₁≈t₂) (≈ᵗ-symm t₁≈t₃)
≈ᵗ-symm (eq-fun t₁≈t₂ t₁≈t₃) = eq-fun (≈ᵗ-symm t₁≈t₂) (≈ᵗ-symm t₁≈t₃)
≈ᵗ-symm (eq-chan x) = eq-chan (≈-symm x)

-- transitivity
≈-trans : s₁ ≈ s₂ → s₂ ≈ s₃ → s₁ ≈ s₃
≈'-trans : s₁' ≈' s₂' → s₂' ≈' s₃' → s₁' ≈' s₃'
≈ᵛ-trans : {xs ys zs : Vec SType m} → Pointwise Equiv xs ys → Pointwise Equiv ys zs → Pointwise Equiv xs zs
≈ᵗ-trans : t₁ ≈ᵗ t₂ → t₂ ≈ᵗ t₃ → t₁ ≈ᵗ t₃

force (≈-trans s₁≈s₂ s₂≈s₃) = ≈'-trans (force s₁≈s₂) (force s₂≈s₃)

≈'-trans (eq-transmit d tt₁ ss₁) (eq-transmit .d tt₂ ss₂) = eq-transmit d (≈ᵗ-trans tt₁ tt₂) (≈-trans ss₁ ss₂)
≈'-trans (eq-choice d x) (eq-choice .d x₁) = eq-choice d (≈ᵛ-trans x x₁)
≈'-trans eq-end eq-end = eq-end

≈ᵛ-trans [] [] = []
≈ᵛ-trans (p ∷ ps) (q ∷ qs) = ≈-trans p q ∷ ≈ᵛ-trans ps qs

≈ᵗ-trans eq-unit eq-unit = eq-unit
≈ᵗ-trans eq-int eq-int = eq-int
≈ᵗ-trans (eq-pair t₁≈ᵗt₂ t₁≈ᵗt₃) (eq-pair t₂≈ᵗt₃ t₂≈ᵗt₄) = eq-pair (≈ᵗ-trans t₁≈ᵗt₂ t₂≈ᵗt₃) (≈ᵗ-trans t₁≈ᵗt₃ t₂≈ᵗt₄)
≈ᵗ-trans (eq-fun t₁≈ᵗt₂ t₁≈ᵗt₃) (eq-fun t₂≈ᵗt₃ t₂≈ᵗt₄) = eq-fun (≈ᵗ-trans t₁≈ᵗt₂ t₂≈ᵗt₃) (≈ᵗ-trans t₁≈ᵗt₃ t₂≈ᵗt₄)
≈ᵗ-trans (eq-chan ss₁) (eq-chan ss₂) = eq-chan (≈-trans ss₁ ss₂)

-------------------------------------------------------------------
-- duality
dual : SType → SType
dualF : STypeF SType → STypeF SType
dualV : Vec SType m → Vec SType m

force (dual s) = dualF (force s)

dualF (transmit d t s) = transmit (dual-dir d) t (dual s)
dualF (choice d alt) = choice (dual-dir d) (dualV alt)
dualF end = end

dualV [] = []
dualV (s ∷ ss) = dual s ∷ dualV ss

----------------------------------------------------------------------
-- properties

dual-involution : ∀ s → s ≈ dual (dual s)
dual-involutionF : ∀ s' → s' ≈' dualF (dualF s')
dual-involutionV : (xs : Vec SType m) → Pointwise Equiv xs (dualV (dualV xs))

force (dual-involution s) = dual-involutionF (force s)

dual-involutionF (transmit d t s)
  rewrite dual-dir-inv d = eq-transmit d ≈ᵗ-refl (dual-involution s)
dual-involutionF (choice d alt)
  rewrite dual-dir-inv d = eq-choice d (dual-involutionV alt)
dual-involutionF end = eq-end

dual-involutionV [] = []
dual-involutionV (s ∷ ss) = dual-involution s ∷ dual-involutionV ss

----------------------------------------------------------------------
-- relational duality
data DualD : Dir → Dir → Set where
  dual-sr : DualD SND RCV
  dual-rs : DualD RCV SND

-- session type duality
data DualF (R : SType → SType → Set) : STypeF SType → STypeF SType → Set where
  dual-transmit : DualD d₁ d₂ → t₁ ≈ᵗ t₂ → R s₁ s₂ → DualF R (transmit d₁ t₁ s₁) (transmit d₂ t₂ s₂)
  dual-choice : ∀ {alt alt' : Vec SType m} → DualD d₁ d₂ → Pointwise R alt alt' → DualF R (choice d₁ alt) (choice d₂ alt')
  dual-end : DualF R end end

record Dual (s₁ : SType) (s₂ : SType) : Set where
  coinductive
  field force : DualF Dual (force s₁) (force s₂)

-- open Dual

_⊥_ = Dual
_⊥'_ = DualF Dual
-- _≈ᵗ_ = EquivT Equiv

-- symmetric

DualD-symm : DualD d₁ d₂ → DualD d₂ d₁
DualD-symm dual-sr = dual-rs
DualD-symm dual-rs = dual-sr

⊥-symm : s₁ ⊥ s₂ → s₂ ⊥ s₁
⊥'-symm : s₁' ⊥' s₂' → s₂' ⊥' s₁'
⊥ᵛ-symm : {xs ys : Vec SType m} → Pointwise Dual xs ys → Pointwise Dual ys xs

Dual.force (⊥-symm s₁⊥s₂) = ⊥'-symm (Dual.force s₁⊥s₂)

⊥'-symm (dual-transmit x x₁ x₂) = dual-transmit (DualD-symm x) (≈ᵗ-symm x₁) (⊥-symm x₂)
⊥'-symm (dual-choice x x₁) = dual-choice (DualD-symm x) (⊥ᵛ-symm x₁)
⊥'-symm dual-end = dual-end

⊥ᵛ-symm [] = []
⊥ᵛ-symm (p ∷ ps) = ⊥-symm p ∷ ⊥ᵛ-symm ps

-- involutory
DualD-inv : DualD d₁ d₂ → DualD d₂ d₃ → d₁ ≡ d₃
DualD-inv dual-sr dual-rs = refl
DualD-inv dual-rs dual-sr = refl

⊥-inv : s₁ ⊥ s₂ → s₂ ⊥ s₃ → s₁ ≈ s₃
⊥'-inv : s₁' ⊥' s₂' → s₂' ⊥' s₃' → s₁' ≈' s₃'
⊥ᵛ-inv : {xs ys zs : Vec SType m} → Pointwise Dual xs ys → Pointwise Dual ys zs → Pointwise Equiv xs zs

force (⊥-inv s₁⊥s₂ s₂⊥s₃) = ⊥'-inv (Dual.force s₁⊥s₂) (Dual.force s₂⊥s₃)

⊥'-inv (dual-transmit dd₁ tt₁ ss₁) (dual-transmit dd₂ tt₂ ss₂) rewrite DualD-inv dd₁ dd₂ = eq-transmit _ (≈ᵗ-trans tt₁ tt₂) (⊥-inv ss₁ ss₂)
⊥'-inv (dual-choice dd₁ ss₁) (dual-choice dd₂ ss₂) rewrite DualD-inv dd₁ dd₂ = eq-choice _ (⊥ᵛ-inv ss₁ ss₂)
⊥'-inv dual-end dual-end = eq-end

⊥ᵛ-inv [] [] = []
⊥ᵛ-inv (p ∷ ps) (q ∷ qs) = ⊥-inv p q ∷ ⊥ᵛ-inv ps qs

-----------------------------------------------------------------------
-- relational duality vs functional duality

-- soundness

dual-soundD : DualD d (dual-dir d)
dual-soundD {SND} = dual-sr
dual-soundD {RCV} = dual-rs

dual-soundS : s ⊥ dual s
dual-soundF : s' ⊥' dualF s'
dual-soundV : {xs : Vec SType m} → Pointwise Dual xs (dualV xs)

Dual.force dual-soundS = dual-soundF

dual-soundF {transmit d t s} = dual-transmit dual-soundD ≈ᵗ-refl dual-soundS
dual-soundF {choice d alt} = dual-choice dual-soundD (dual-soundV {xs = alt})
dual-soundF {end} = dual-end

dual-soundV {xs = []} = []
dual-soundV {xs = s ∷ ss} = dual-soundS ∷ dual-soundV

-- completeness

dual-completeD : DualD d₁ d₂ → d₁ ≡ dual-dir d₂
dual-completeD dual-sr = refl
dual-completeD dual-rs = refl

dual-completeS : s₁ ⊥ s₂ → s₁ ≈ dual s₂
dual-completeF : s₁' ⊥' s₂' → s₁' ≈' dualF s₂'
dual-completeV : {xs ys : Vec SType m} → Pointwise Dual xs ys → Pointwise Equiv xs (dualV ys)

force (dual-completeS s₁⊥s₂) = dual-completeF (Dual.force s₁⊥s₂)

dual-completeF (dual-transmit dd tt ss) rewrite dual-completeD dd = eq-transmit _ tt (dual-completeS ss)
dual-completeF (dual-choice dd x₁) rewrite dual-completeD dd = eq-choice _ (dual-completeV x₁)
dual-completeF dual-end = eq-end

dual-completeV [] = []
dual-completeV (p ∷ ps) = dual-completeS p ∷ dual-completeV ps
