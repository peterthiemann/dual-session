{-# OPTIONS --safe --guardedness #-}
module LazyDuality where

open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types.Direction
open import Types.IND1
open import Types.IND1 public using (dualS; dualG; dualV)
import DualTail1 as DT
import Types.COI as COI

private
  variable
    n m : ℕ
    T : Type n
    S : SType n
    G : GType n
    alt : Vec (SType n) m

-- The head equations are now definitional equalities. A suspended dual is
-- a constructor of SType, so no additional axioms about that datatype are
-- needed.
dual-gdd :
  {n : ℕ} {G : GType n} →
  dualS (gdd G) ≡ gdd (dualG G)
dual-gdd = refl

dual-transmit :
  {n : ℕ} {d : Dir} {T : Type n} {S : SType n} →
  dualG (transmit d T S) ≡ transmit (dual-dir d) T (dualS S)
dual-transmit = refl

dual-choice :
  {n m : ℕ} {d : Dir} {alt : Vec (SType n) m} →
  dualG (choice d alt) ≡ choice (dual-dir d) (dualV alt)
dual-choice = refl

dual-end :
  {n : ℕ} →
  dualG {n = n} (end {n = n}) ≡ end {n = n}
dual-end = refl

----------------------------------------------------------------------
-- Observational lazy duality

-- One observation unfolds each closed endpoint to its next guarded action.
-- Payloads are compared up to the existing type equivalence; directions must
-- be opposite; continuations are related coinductively.
data LazyDualG
    (Rel : SType 0 → SType 0 → Set) :
    GType 0 → GType 0 → Set where
  ld-transmit :
    {d₁ d₂ : Dir} {T₁ T₂ : Type 0} {S₁ S₂ : SType 0} →
    COI.DualD d₁ d₂ →
    EquivT Equiv T₁ T₂ →
    Rel S₁ S₂ →
    LazyDualG Rel (transmit d₁ T₁ S₁) (transmit d₂ T₂ S₂)

  ld-choice :
    {d₁ d₂ : Dir} {m : ℕ}
    {alt₁ alt₂ : Vec (SType 0) m} →
    COI.DualD d₁ d₂ →
    Pointwise Rel alt₁ alt₂ →
    LazyDualG Rel (choice d₁ alt₁) (choice d₂ alt₂)

  ld-end :
    LazyDualG Rel end end

record LazyDual (S₁ S₂ : SType 0) : Set where
  coinductive
  field
    observe : LazyDualG LazyDual (unfold S₁) (unfold S₂)

infix 4 _⊥ld_ _⊥ld'_

_⊥ld_ : SType 0 → SType 0 → Set
_⊥ld_ = LazyDual

_⊥ld'_ : GType 0 → GType 0 → Set
_⊥ld'_ = LazyDualG LazyDual

-- Observational lazy duality is symmetric.
⊥ld-symm : {S₁ S₂ : SType 0} → S₁ ⊥ld S₂ → S₂ ⊥ld S₁
⊥ld'-symm : {G₁ G₂ : GType 0} → G₁ ⊥ld' G₂ → G₂ ⊥ld' G₁
⊥ldᵛ-symm : {xs ys : Vec (SType 0) m} → Pointwise LazyDual xs ys → Pointwise LazyDual ys xs

LazyDual.observe (⊥ld-symm p) =
  ⊥ld'-symm (LazyDual.observe p)

⊥ld'-symm (ld-transmit dualD eqT p) =
  ld-transmit (COI.DualD-symm dualD) (≈ᵗ-symm eqT) (⊥ld-symm p)
⊥ld'-symm (ld-choice dualD ps) =
  ld-choice (COI.DualD-symm dualD) (⊥ldᵛ-symm ps)
⊥ld'-symm ld-end =
  ld-end

⊥ldᵛ-symm [] = []
⊥ldᵛ-symm (p ∷ ps) = ⊥ld-symm p ∷ ⊥ldᵛ-symm ps

----------------------------------------------------------------------
-- Involution of observational lazy duality

⊥ld-inv :
  {S₁ S₂ S₃ : SType 0} →
  S₁ ⊥ld S₂ → S₂ ⊥ld S₃ → S₁ ≈ S₃
⊥ld'-inv :
  {G₁ G₂ G₃ : GType 0} →
  G₁ ⊥ld' G₂ → G₂ ⊥ld' G₃ → G₁ ≈' G₃
⊥ldᵛ-inv : {xs ys zs : Vec (SType 0) m} →
  Pointwise LazyDual xs ys → Pointwise LazyDual ys zs → Pointwise Equiv xs zs

Equiv.force (⊥ld-inv S₁⊥S₂ S₂⊥S₃) =
  ⊥ld'-inv (LazyDual.observe S₁⊥S₂) (LazyDual.observe S₂⊥S₃)

⊥ld'-inv (ld-transmit dd₁ T₁≈T₂ S₁⊥S₂)
          (ld-transmit dd₂ T₂≈T₃ S₂⊥S₃)
  rewrite COI.DualD-inv dd₁ dd₂ =
  eq-transmit _ (≈ᵗ-trans T₁≈T₂ T₂≈T₃) (⊥ld-inv S₁⊥S₂ S₂⊥S₃)
⊥ld'-inv (ld-choice dd₁ S₁⊥S₂) (ld-choice dd₂ S₂⊥S₃)
  rewrite COI.DualD-inv dd₁ dd₂ =
  eq-choice _ (⊥ldᵛ-inv S₁⊥S₂ S₂⊥S₃)
⊥ld'-inv ld-end ld-end =
  eq-end

⊥ldᵛ-inv [] [] = []
⊥ldᵛ-inv (p ∷ ps) (q ∷ qs) = ⊥ld-inv p q ∷ ⊥ldᵛ-inv ps qs

----------------------------------------------------------------------
-- Small exploration examples

send-end : SType 0
send-end = gdd (transmit SND TInt (gdd end))

send-end-dual :
  dualS send-end ≡ gdd (transmit RCV TInt (gdd end))
send-end-dual = refl

end-⊥ld-end : gdd end ⊥ld gdd end
LazyDual.observe end-⊥ld-end = ld-end

send-function-end : SType 0
send-function-end =
  gdd (transmit SND (TFun TInt TUnit) (gdd end))

receive-function-end : SType 0
receive-function-end =
  gdd (transmit RCV (TFun TInt TUnit) (gdd end))

send-function-end-⊥ld-receive-function-end :
  send-function-end ⊥ld receive-function-end
LazyDual.observe send-function-end-⊥ld-receive-function-end =
  ld-transmit COI.dual-sr ≈ᵗ-refl end-⊥ld-end

offer-two-alt : Vec (SType 0) 2
offer-two-alt = gdd end ∷ send-end ∷ []

offer-two : SType 0
offer-two = gdd (choice RCV offer-two-alt)

offer-two-dual :
  dualS offer-two ≡ gdd (choice SND (dualV offer-two-alt))
offer-two-dual = refl

offer-two-dual-zero :
  lookup (dualV offer-two-alt) zero ≡ gdd end
offer-two-dual-zero = refl

offer-two-dual-one :
  lookup (dualV offer-two-alt) (suc zero) ≡ gdd (transmit RCV TInt (gdd end))
offer-two-dual-one = refl

-- The Bernardi-Hennessy counterexample shape, μX.?X.X.
-- The dual constructor suspends the recursive type intact.
bh-shape : SType 0
bh-shape = rec (transmit RCV (TChan (var zero)) (var zero))

bh-stops-at-μ :
  dualS bh-shape ≡ suspended bh-shape
bh-stops-at-μ = refl

-- If the body is exposed explicitly, the communication is dualized
-- and the variable remains suspended.
bh-body-dual :
  dualG {n = suc zero} (transmit RCV (TChan (var zero)) (var zero)) ≡
  transmit SND (TChan (var zero)) (dualS {n = suc zero} (var zero))
bh-body-dual = refl

-- Double duality at a communication head leaves two suspended duals on
-- the continuation. Global observational involution is proved above.
dual-transmit-twice :
  dualG (dualG (transmit d T S)) ≡ transmit d T (dualS (dualS S))
dual-transmit-twice {d = d} rewrite dual-dir-inv d = refl

----------------------------------------------------------------------
-- Ground-truth connection

-- The two modes of the stack interpretation exchange roles under duality.
-- Prove both directions together to handle arbitrarily nested suspensions.
groundRaw : (σ : DT.Stack {GType} n) (S : SType n) →
  COI.dual (DT.ind2coiS σ S) COI.≈ DT.ind2coiDualS σ S
groundRawG : (σ : DT.Stack {GType} n) (G : GType n) →
  COI.dualF (DT.ind2coiG σ G) COI.≈' DT.ind2coiDualG σ G
groundRawInv : (σ : DT.Stack {GType} n) (S : SType n) →
  COI.dual (DT.ind2coiDualS σ S) COI.≈ DT.ind2coiS σ S
groundRawInvG : (σ : DT.Stack {GType} n) (G : GType n) →
  COI.dualF (DT.ind2coiDualG σ G) COI.≈' DT.ind2coiG σ G
groundRawV : (σ : DT.Stack {GType} n) (xs : Vec (SType n) m) →
  Pointwise COI.Equiv (COI.dualV (DT.ind2coiV σ xs)) (DT.ind2coiDualV σ xs)
groundRawInvV : (σ : DT.Stack {GType} n) (xs : Vec (SType n) m) →
  Pointwise COI.Equiv (COI.dualV (DT.ind2coiDualV σ xs)) (DT.ind2coiV σ xs)

COI.Equiv.force (groundRaw σ (gdd G)) = groundRawG σ G
COI.Equiv.force (groundRaw σ (rec G)) = groundRawG (DT.⟪ σ , G ⟫) G
COI.Equiv.force (groundRaw (DT.⟪ σ , G ⟫) (var zero)) =
  groundRawG (DT.⟪ σ , G ⟫) G
COI.Equiv.force (groundRaw (DT.⟪ σ , G ⟫) (var (suc x))) =
  COI.Equiv.force (groundRaw σ (var x))
COI.Equiv.force (groundRaw σ (suspended S)) =
  COI.Equiv.force (groundRawInv σ S)

groundRawG σ (transmit d T S) =
  COI.eq-transmit (dual-dir d) COI.≈ᵗ-refl (groundRaw σ S)
groundRawG σ (choice d alt) =
  COI.eq-choice (dual-dir d) (groundRawV σ alt)
groundRawG σ end = COI.eq-end

groundRawV σ [] = []
groundRawV σ (x ∷ xs) = groundRaw σ x ∷ groundRawV σ xs

COI.Equiv.force (groundRawInv σ (gdd G)) = groundRawInvG σ G
COI.Equiv.force (groundRawInv σ (rec G)) = groundRawInvG (DT.⟪ σ , G ⟫) G
COI.Equiv.force (groundRawInv (DT.⟪ σ , G ⟫) (var zero)) =
  groundRawInvG (DT.⟪ σ , G ⟫) G
COI.Equiv.force (groundRawInv (DT.⟪ σ , G ⟫) (var (suc x))) =
  COI.Equiv.force (groundRawInv σ (var x))
COI.Equiv.force (groundRawInv σ (suspended S)) =
  COI.Equiv.force (groundRaw σ S)

groundRawInvG σ (transmit d T S) rewrite dual-dir-inv d =
  COI.eq-transmit d COI.≈ᵗ-refl (groundRawInv σ S)
groundRawInvG σ (choice d alt) rewrite dual-dir-inv d =
  COI.eq-choice d (groundRawInvV σ alt)
groundRawInvG σ end = COI.eq-end

groundRawInvV σ [] = []
groundRawInvV σ (x ∷ xs) = groundRawInv σ x ∷ groundRawInvV σ xs

-- A raw suspended constructor denotes the coinductive dual.
ground-suspended : (σ : DT.Stack {GType} n) (S : SType n) →
  COI.dual (DT.ind2coiS σ S) COI.≈ DT.ind2coiS σ (suspended S)
COI.Equiv.force (ground-suspended σ S) = COI.Equiv.force (groundRaw σ S)

groundS :
  (σ : DT.Stack {GType} n) (S : SType n) →
  COI.dual (DT.ind2coiS σ S) COI.≈ DT.ind2coiS σ (dualS S)
groundG :
  (σ : DT.Stack {GType} n) (G : GType n) →
  COI.dualF (DT.ind2coiG σ G) COI.≈' DT.ind2coiG σ (dualG G)
groundV : (σ : DT.Stack {GType} n) (xs : Vec (SType n) m) →
  Pointwise COI.Equiv (COI.dualV (DT.ind2coiV σ xs)) (DT.ind2coiV σ (dualV xs))

COI.Equiv.force (groundS σ (gdd G)) =
  groundG σ G
groundS σ (rec G) = ground-suspended σ (rec G)
groundS σ (var x) = ground-suspended σ (var x)
groundS σ (suspended S) = ground-suspended σ (suspended S)

groundG σ (transmit d T S) =
  COI.eq-transmit (dual-dir d) COI.≈ᵗ-refl (groundS σ S)
groundG σ (choice d alt) =
  COI.eq-choice (dual-dir d) (groundV σ alt)
groundG σ end =
  COI.eq-end

groundV σ [] = []
groundV σ (x ∷ xs) = groundS σ x ∷ groundV σ xs

ground :
  (S : SType 0) →
  COI.dual (DT.ind2coiS DT.ε S) COI.≈ DT.ind2coiS DT.ε (dualS S)
ground = groundS DT.ε
