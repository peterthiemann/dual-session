{-# OPTIONS --safe --guardedness #-}
module ConversionCompletenessCounterexample where

open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ)
import Data.Nat as Nat using (suc)
open import Function using (_∘_)
import Data.Vec.Functional.Properties as VFₚ using (∷-cong)
open import Relation.Binary.PropositionalEquality using (_≡_; _≗_; refl; cong; trans)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Negation using (contraposition)
open import Types.Direction using (SND; RCV)
import Types.IND1 as IND
import Types.COI as COI
import Conversion as Conv
import LazyDuality as Lazy
import LazyDualSoundness as LDS
import ConversionLazyDualSoundness as CLDS
import ConversionSpine as Spine

----------------------------------------------------------------------
-- Counterexample to completeness of conversion for lazy duality

-- The left endpoint receives forever.
recv-loop : IND.SType 0
recv-loop =
  IND.rec (IND.transmit RCV IND.TUnit (IND.var zero))

-- The right endpoint sends forever, but its syntactic period contains two
-- sends before returning to the recursive variable.
send-loop₂ : IND.SType 0
send-loop₂ =
  IND.rec
    (IND.transmit SND IND.TUnit
      (IND.gdd (IND.transmit SND IND.TUnit (IND.var zero))))

send-loop₁ : IND.SType 0
send-loop₁ =
  IND.rec (IND.transmit SND IND.TUnit (IND.var zero))

-- Conversion can expose one send from the lazy dual of recv-loop.
dual-recv-loop-step :
  Conv.ConvS
    (Lazy.dualS recv-loop)
    (IND.gdd (IND.transmit SND IND.TUnit (Lazy.dualS recv-loop)))
dual-recv-loop-step =
  Conv.conv-dual Conv.conv-unroll

-- Conversion can expose two sends from send-loop₂.
send-loop₂-step :
  Conv.ConvS
    send-loop₂
    (IND.gdd
      (IND.transmit SND IND.TUnit
        (IND.gdd (IND.transmit SND IND.TUnit send-loop₂))))
send-loop₂-step =
  Conv.conv-unroll

-- Coinductively, recv-loop is dual to send-loop₂: after one receive/send
-- step, the same obligation reappears with one extra unfolding on the right.
mutual
  recv-loop⊥ld-send-loop₂ :
    recv-loop Lazy.⊥ld send-loop₂
  Lazy.LazyDual.observe recv-loop⊥ld-send-loop₂ =
    Lazy.ld-transmit
      COI.dual-rs
      IND.eq-unit
      recv-loop⊥ld-send-loop₂'

  recv-loop⊥ld-send-loop₂' :
    recv-loop Lazy.⊥ld IND.gdd (IND.transmit SND IND.TUnit send-loop₂)
  Lazy.LazyDual.observe recv-loop⊥ld-send-loop₂' =
    Lazy.ld-transmit
      COI.dual-rs
      IND.eq-unit
      recv-loop⊥ld-send-loop₂

recv-loop⊥coi-send-loop₂ :
  Conv.semS recv-loop COI.⊥ Conv.semS send-loop₂
recv-loop⊥coi-send-loop₂ =
  LDS.ld-sound recv-loop⊥ld-send-loop₂

----------------------------------------------------------------------
-- Finite conversion preserves the transmission spine.

private
  variable
    n m : ℕ

eraseS : IND.SType n → Spine.Spine n
eraseG : IND.GType n → Spine.Spine n

eraseS (IND.gdd G) = eraseG G
eraseS (IND.rec G) = Spine.rec (eraseG G)
eraseS (IND.var x) = Spine.var x
eraseS (IND.suspended S) = Spine.suspend (eraseS S)

eraseG (IND.transmit d T S) = Spine.next (eraseS S)
eraseG (IND.choice d alt) = Spine.stop
eraseG IND.end = Spine.stop

erase-renameS : (ρ : IND.Ren n m) (ρ' : Spine.Ren n m) →
  ρ ≗ ρ' →
  (S : IND.SType n) →
  eraseS (IND.renameS ρ S) ≡ Spine.rename ρ' (eraseS S)
erase-renameG : (ρ : IND.Ren n m) (ρ' : Spine.Ren n m) →
  ρ ≗ ρ' →
  (G : IND.GType n) →
  eraseG (IND.renameG ρ G) ≡ Spine.rename ρ' (eraseG G)

erase-renameS ρ ρ' eq (IND.gdd G) = erase-renameG ρ ρ' eq G
erase-renameS ρ ρ' eq (IND.rec G) =
  cong Spine.rec (erase-renameG (IND.liftRen ρ) (Spine.liftRen ρ')
    (VFₚ.∷-cong {xs = IND.liftRen ρ} {ys = Spine.liftRen ρ'} refl
      (λ x → cong suc (eq x))) G)
erase-renameS ρ ρ' eq (IND.var x) = cong Spine.var (eq x)
erase-renameS ρ ρ' eq (IND.suspended S) =
  cong Spine.suspend (erase-renameS ρ ρ' eq S)

erase-renameG ρ ρ' eq (IND.transmit d T S) =
  cong Spine.next (erase-renameS ρ ρ' eq S)
erase-renameG ρ ρ' eq (IND.choice d alt) = refl
erase-renameG ρ ρ' eq IND.end = refl

erase-lift : {σ : IND.Sub n m} {θ : Spine.Sub n m} →
  eraseS ∘ σ ≗ θ →
  eraseS ∘ IND.liftSub σ ≗ Spine.liftSub θ
erase-lift {σ = σ} {θ = θ} eq =
  VFₚ.∷-cong {xs = eraseS ∘ IND.liftSub σ} {ys = Spine.liftSub θ} refl
    (λ x → trans (erase-renameS suc suc (λ _ → refl) (σ x))
      (cong (Spine.rename suc) (eq x)))

erase-substS : (σ : IND.Sub n m) (θ : Spine.Sub n m) →
  eraseS ∘ σ ≗ θ →
  (S : IND.SType n) → eraseS (IND.substS σ S) ≡ Spine.substS θ (eraseS S)
erase-substG : (σ : IND.Sub n m) (θ : Spine.Sub n m) →
  eraseS ∘ σ ≗ θ →
  (G : IND.GType n) → eraseG (IND.substG σ G) ≡ Spine.substS θ (eraseG G)

erase-substS σ θ eq (IND.gdd G) = erase-substG σ θ eq G
erase-substS σ θ eq (IND.rec G) =
  cong Spine.rec (erase-substG (IND.liftSub σ) (Spine.liftSub θ)
    (erase-lift {σ = σ} eq) G)
erase-substS σ θ eq (IND.var x) = eq x
erase-substS σ θ eq (IND.suspended S) =
  cong Spine.suspend (erase-substS σ θ eq S)

erase-substG σ θ eq (IND.transmit d T S) =
  cong Spine.next (erase-substS σ θ eq S)
erase-substG σ θ eq (IND.choice d alt) = refl
erase-substG σ θ eq IND.end = refl

erase-unroll : (G : IND.GType (Nat.suc n)) →
  eraseS (IND.unroll G) ≡
  Spine.substS (Spine.subst0 (Spine.rec (eraseG G))) (eraseG G)
erase-unroll G =
  erase-substG (IND.subst0 (IND.rec G)) (Spine.subst0 (Spine.rec (eraseG G)))
    (VFₚ.∷-cong {xs = eraseS ∘ IND.subst0 (IND.rec G)}
      {ys = Spine.subst0 (Spine.rec (eraseG G))} refl (λ _ → refl)) G

-- The smart dual constructor performs some of the explicit conversion
-- rules immediately. Those steps are also valid in the spine calculus.
erase-dualS : (S : IND.SType n) →
  Spine.Conv (Spine.suspend (eraseS S)) (eraseS (Lazy.dualS S))
erase-dualG : (G : IND.GType n) →
  Spine.Conv (Spine.suspend (eraseG G)) (eraseG (Lazy.dualG G))

erase-dualS (IND.gdd G) = erase-dualG G
erase-dualS (IND.rec G) = Spine.conv-refl
erase-dualS (IND.var x) = Spine.conv-refl
erase-dualS (IND.suspended S) = Spine.conv-refl

erase-dualG (IND.transmit d T S) =
  Spine.conv-trans Spine.conv-dual-next (Spine.conv-next (erase-dualS S))
erase-dualG (IND.choice d alt) = Spine.conv-dual-stop
erase-dualG IND.end = Spine.conv-dual-stop

erase-conv : ∀ {S R : IND.SType n} →
  Conv.ConvS S R → Spine.Conv (eraseS S) (eraseS R)
erase-conv Conv.conv-refl = Spine.conv-refl
erase-conv (Conv.conv-symm p) = Spine.conv-symm (erase-conv p)
erase-conv (Conv.conv-trans p q) = Spine.conv-trans (erase-conv p) (erase-conv q)
erase-conv (Conv.conv-dual {S = S} {R = R} p) =
  Spine.conv-trans (Spine.conv-symm (erase-dualS S))
    (Spine.conv-trans (Spine.conv-dual (erase-conv p)) (erase-dualS R))
erase-conv (Conv.conv-suspended p) = Spine.conv-dual (erase-conv p)
erase-conv (Conv.conv-suspend-reduce {S = S}) = erase-dualS S
erase-conv (Conv.conv-unroll {G = G}) rewrite erase-unroll G = Spine.conv-unroll
erase-conv (Conv.conv-transmit p q) = Spine.conv-next (erase-conv q)
erase-conv (Conv.conv-choice p) = Spine.conv-refl
erase-conv Conv.conv-end = Spine.conv-refl
erase-conv Conv.conv-dual-end = Spine.conv-refl
erase-conv Conv.conv-dual-transmit = Spine.conv-refl
erase-conv Conv.conv-dual-choice = Spine.conv-refl

not-convertible : ¬ Conv.ConvS (Lazy.dualS recv-loop) send-loop₂
not-convertible = contraposition erase-conv Spine.not-convertible

-- The raw suspension and the smart dual coincide at this recursive root.
raw-not-convertible : ¬ Conv.ConvS (IND.suspended recv-loop) send-loop₂
raw-not-convertible = not-convertible

dual-equivalent :
  Conv.semS (Lazy.dualS recv-loop) COI.≈ Conv.semS send-loop₂
dual-equivalent = CLDS.ld-complete-dualS-coi recv-loop⊥ld-send-loop₂
