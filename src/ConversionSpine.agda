{-# OPTIONS --safe #-}
module ConversionSpine where

open import Data.Fin using (Fin; zero; suc; lift)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-identityʳ)
import Data.Vec.Functional as VF using (Vector; _∷_; map)
import Data.Vec.Functional.Properties as VFₚ using (∷-cong)
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; _≗_; refl; cong; sym; trans)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Negation using (contraposition)

private
  variable
    n m : ℕ

-- Erase payloads and directions, and collapse choices and end to stop.
-- Keep recursive binders, variables, transmission steps and suspended duals.
-- The conversion rules below also admit non-guarded binders, making this
-- an overapproximation of the guarded finite conversion calculus.
data Spine (n : ℕ) : Set where
  stop : Spine n
  next : Spine n → Spine n
  rec : Spine (suc n) → Spine n
  var : Fin n → Spine n
  suspend : Spine n → Spine n

Ren : ℕ → ℕ → Set
Ren n m = VF.Vector (Fin m) n

liftRen : Ren n m → Ren (suc n) (suc m)
liftRen = lift 1

rename : Ren n m → Spine n → Spine m
rename ρ stop = stop
rename ρ (next S) = next (rename ρ S)
rename ρ (rec S) = rec (rename (liftRen ρ) S)
rename ρ (var x) = var (ρ x)
rename ρ (suspend S) = suspend (rename ρ S)

Sub : ℕ → ℕ → Set
Sub n m = VF.Vector (Spine m) n

liftSub : Sub n m → Sub (suc n) (suc m)
liftSub σ = var zero VF.∷ VF.map (rename suc) σ

substS : Sub n m → Spine n → Spine m
substS σ stop = stop
substS σ (next S) = next (substS σ S)
substS σ (rec S) = rec (substS (liftSub σ) S)
substS σ (var x) = σ x
substS σ (suspend S) = suspend (substS σ S)

subst0 : Spine n → Sub (suc n) n
subst0 S = S VF.∷ var

data Conv {n : ℕ} : Spine n → Spine n → Set where
  conv-refl : ∀ {S} → Conv S S
  conv-symm : ∀ {S R} → Conv S R → Conv R S
  conv-trans : ∀ {S R Q} → Conv S R → Conv R Q → Conv S Q
  conv-dual : ∀ {S R} → Conv S R → Conv (suspend S) (suspend R)
  conv-unroll : ∀ {S} → Conv (rec S) (substS (subst0 (rec S)) S)
  conv-next : ∀ {S R} → Conv S R → Conv (next S) (next R)
  conv-dual-stop : Conv (suspend stop) stop
  conv-dual-next : ∀ {S} → Conv (suspend (next S)) (next (suspend S))

-- A trace either reaches an erased head, exits through a free variable
-- after k transmissions, or enters a cycle of k transmissions.
data Trace (n : ℕ) : Set where
  stopped : Trace n
  exit : ℕ → Fin n → Trace n
  cycle : ℕ → Trace n

prepend : ℕ → Trace n → Trace n
prepend k stopped = stopped
prepend k (exit l x) = exit (k + l) x
prepend k (cycle l) = cycle l

bind : Trace (suc n) → Trace n
bind stopped = stopped
bind (exit k zero) = cycle k
bind (exit k (suc x)) = exit k x
bind (cycle k) = cycle k

trace : Spine n → Trace n
trace stop = stopped
trace (next S) = prepend 1 (trace S)
trace (rec S) = bind (trace S)
trace (var x) = exit 0 x
trace (suspend S) = trace S

renameTrace : Ren n m → Trace n → Trace m
renameTrace ρ stopped = stopped
renameTrace ρ (exit k x) = exit k (ρ x)
renameTrace ρ (cycle k) = cycle k

rename-prepend : (ρ : Ren n m) (t : Trace n) →
  renameTrace ρ (prepend 1 t) ≡ prepend 1 (renameTrace ρ t)
rename-prepend ρ stopped = refl
rename-prepend ρ (exit k x) = refl
rename-prepend ρ (cycle k) = refl

rename-bind : (ρ : Ren n m) (t : Trace (suc n)) →
  bind (renameTrace (liftRen ρ) t) ≡ renameTrace ρ (bind t)
rename-bind ρ stopped = refl
rename-bind ρ (exit k zero) = refl
rename-bind ρ (exit k (suc x)) = refl
rename-bind ρ (cycle k) = refl

trace-rename : (ρ : Ren n m) (S : Spine n) →
  trace (rename ρ S) ≡ renameTrace ρ (trace S)
trace-rename ρ stop = refl
trace-rename ρ (next S) rewrite trace-rename ρ S =
  sym (rename-prepend ρ (trace S))
trace-rename ρ (rec S) rewrite trace-rename (liftRen ρ) S =
  rename-bind ρ (trace S)
trace-rename ρ (var x) = refl
trace-rename ρ (suspend S) = trace-rename ρ S

TraceSub : ℕ → ℕ → Set
TraceSub n m = VF.Vector (Trace m) n

liftTrace : TraceSub n m → TraceSub (suc n) (suc m)
liftTrace θ = exit 0 zero VF.∷ VF.map (renameTrace suc) θ

substTrace : TraceSub n m → Trace n → Trace m
substTrace θ stopped = stopped
substTrace θ (exit k x) = prepend k (θ x)
substTrace θ (cycle k) = cycle k

prepend-zero : (t : Trace n) → prepend 0 t ≡ t
prepend-zero stopped = refl
prepend-zero (exit k x) = refl
prepend-zero (cycle k) = refl

subst-prepend : (θ : TraceSub n m) (t : Trace n) →
  substTrace θ (prepend 1 t) ≡ prepend 1 (substTrace θ t)
subst-prepend θ stopped = refl
subst-prepend θ (exit k x) with θ x
... | stopped = refl
... | exit l y = refl
... | cycle l = refl
subst-prepend θ (cycle k) = refl

subst-bind : (θ : TraceSub n m) (t : Trace (suc n)) →
  bind (substTrace (liftTrace θ) t) ≡ substTrace θ (bind t)
subst-bind θ stopped = refl
subst-bind θ (exit k zero) rewrite +-identityʳ k = refl
subst-bind θ (exit k (suc x)) with θ x
... | stopped = refl
... | exit l y = refl
... | cycle l = refl
subst-bind θ (cycle k) = refl

lift-trace : {σ : Sub n m} {θ : TraceSub n m} →
  trace ∘ σ ≗ θ →
  trace ∘ liftSub σ ≗ liftTrace θ
lift-trace {σ = σ} {θ = θ} eq =
  VFₚ.∷-cong {xs = trace ∘ liftSub σ} {ys = liftTrace θ} refl
    (λ x → trans (trace-rename suc (σ x)) (cong (renameTrace suc) (eq x)))

trace-subst : (σ : Sub n m) (θ : TraceSub n m) →
  trace ∘ σ ≗ θ →
  (S : Spine n) → trace (substS σ S) ≡ substTrace θ (trace S)
trace-subst σ θ eq stop = refl
trace-subst σ θ eq (next S) rewrite trace-subst σ θ eq S =
  sym (subst-prepend θ (trace S))
trace-subst σ θ eq (rec S)
  rewrite trace-subst (liftSub σ) (liftTrace θ) (lift-trace eq) S =
  subst-bind θ (trace S)
trace-subst σ θ eq (var x) = trans (eq x) (sym (prepend-zero (θ x)))
trace-subst σ θ eq (suspend S) = trace-subst σ θ eq S

unrollTrace : Trace n → TraceSub (suc n) n
unrollTrace t = t VF.∷ exit 0

unroll-trace : (t : Trace (suc n)) →
  substTrace (unrollTrace (bind t)) t ≡ bind t
unroll-trace stopped = refl
unroll-trace (exit k zero) = refl
unroll-trace (exit k (suc x)) rewrite +-identityʳ k = refl
unroll-trace (cycle k) = refl

trace-unroll : (S : Spine (suc n)) →
  trace (substS (subst0 (rec S)) S) ≡ trace (rec S)
trace-unroll S = trans
  (trace-subst (subst0 (rec S)) (unrollTrace (trace (rec S)))
    (VFₚ.∷-cong {xs = trace ∘ subst0 (rec S)}
      {ys = unrollTrace (trace (rec S))} refl (λ _ → refl)) S)
  (unroll-trace (trace S))

-- Every finite conversion preserves the trace, hence the cycle length.
conv-preserves-trace : ∀ {S R : Spine n} → Conv S R → trace S ≡ trace R
conv-preserves-trace conv-refl = refl
conv-preserves-trace (conv-symm p) = sym (conv-preserves-trace p)
conv-preserves-trace (conv-trans p q) =
  trans (conv-preserves-trace p) (conv-preserves-trace q)
conv-preserves-trace (conv-dual p) = conv-preserves-trace p
conv-preserves-trace (conv-unroll {S = S}) = sym (trace-unroll S)
conv-preserves-trace (conv-next p) = cong (prepend 1) (conv-preserves-trace p)
conv-preserves-trace conv-dual-stop = refl
conv-preserves-trace conv-dual-next = refl

one-step-loop : Spine 0
one-step-loop = rec (next (var zero))

two-step-loop : Spine 0
two-step-loop = rec (next (next (var zero)))

different-periods : cycle {0} 1 ≢ cycle 2
different-periods ()

not-convertible : ¬ Conv (suspend one-step-loop) two-step-loop
not-convertible = contraposition conv-preserves-trace different-periods
