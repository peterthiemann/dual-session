{-# OPTIONS --safe --guardedness #-}
module Examples where

open import Data.Bool using (Bool; true; false)
open import Data.Fin using (Fin; zero; suc)
open import Data.Bool.Properties using (not-¬)
import Data.Nat as Nat
open import Function using (id; _∘_)
open import Data.Vec using (Vec; []; _∷_)
import Data.Vec.Functional as VF using (insertAt)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)

open import Types.Direction
import Types.IND1 as IND
import Types.COI as COI
import Types.Tail1 as Tail
import Conversion as Conv
import ConversionCompletenessCounterexample as ConvCE
import MessageClosure as MC
import LazyDuality as Lazy
import LazyDualSoundness as LDS

private
  variable
    n k : Nat.ℕ

----------------------------------------------------------------------
-- Message-closure examples extracted from the legacy Krause development.

send-self : IND.SType 0
send-self =
  IND.rec (IND.transmit SND (IND.TChan (IND.var zero)) (IND.var zero))

send-self-closure :
  MC.mclosureS send-self ≡
  Tail.rec (Tail.transmit SND (Tail.TChan send-self) (Tail.var zero))
send-self-closure = refl

send-self-twice : IND.SType 0
send-self-twice =
  IND.rec
    (IND.transmit SND (IND.TChan (IND.var zero))
      (IND.gdd (IND.transmit SND (IND.TChan (IND.var zero)) (IND.var zero))))

send-self-twice-closure :
  MC.mclosureS send-self-twice ≡
  Tail.rec
    (Tail.transmit SND (Tail.TChan send-self-twice)
      (Tail.gdd (Tail.transmit SND (Tail.TChan send-self-twice) (Tail.var zero))))
send-self-twice-closure = refl

nested-self : IND.SType 0
nested-self =
  IND.rec
    (IND.transmit SND (IND.TChan (IND.var zero))
      (IND.rec (IND.transmit SND (IND.TChan (IND.var zero)) (IND.var zero))))

nested-self-closure :
  MC.mclosureS nested-self ≡
  Tail.rec
    (Tail.transmit SND (Tail.TChan nested-self)
      (Tail.rec (Tail.transmit SND (Tail.TChan send-self) (Tail.var zero))))
nested-self-closure = refl

----------------------------------------------------------------------
-- Lazy-duality examples.

lazy-send-end :
  Lazy.dualS Lazy.send-end ≡ IND.gdd (IND.transmit RCV IND.TInt (IND.gdd IND.end))
lazy-send-end = Lazy.send-end-dual

lazy-offer-two :
  Lazy.dualS Lazy.offer-two ≡
  IND.gdd (IND.choice SND (Lazy.dualV Lazy.offer-two-alt))
lazy-offer-two = Lazy.offer-two-dual

lazy-bh :
  Lazy.dualS Lazy.bh-shape ≡
  IND.suspended Lazy.bh-shape
lazy-bh = Lazy.bh-stops-at-μ

lazy-bh-body :
  Lazy.dualG {n = Nat.suc Nat.zero}
    (IND.transmit RCV (IND.TChan (IND.var zero)) (IND.var zero)) ≡
  IND.transmit SND (IND.TChan (IND.var zero)) (Lazy.dualS {n = Nat.suc Nat.zero} (IND.var zero))
lazy-bh-body = Lazy.bh-body-dual

----------------------------------------------------------------------
-- Regression checks for finite branch vectors, including recursive choices.

module VectorChoiceExamples where
  offer-loop : IND.SType 0
  offer-loop = IND.rec (IND.choice RCV (IND.var zero ∷ IND.gdd IND.end ∷ []))

  select-loop : IND.SType 0
  select-loop = IND.rec (IND.choice SND (IND.var zero ∷ IND.gdd IND.end ∷ []))

  offer-unroll :
    Conv.ConvS offer-loop (IND.gdd (IND.choice RCV (offer-loop ∷ IND.gdd IND.end ∷ [])))
  offer-unroll = Conv.conv-unroll

  offer-dual-select : offer-loop Lazy.⊥ld select-loop
  Lazy.LazyDual.observe offer-dual-select =
    Lazy.ld-choice COI.dual-rs (offer-dual-select ∷ Lazy.end-⊥ld-end ∷ [])

  offer-dual-select-coi : Conv.semS offer-loop COI.⊥ Conv.semS select-loop
  offer-dual-select-coi = LDS.ld-sound offer-dual-select

  offer-involution : offer-loop IND.≈ offer-loop
  offer-involution = Lazy.⊥ld-inv offer-dual-select (Lazy.⊥ld-symm offer-dual-select)

  empty-offer-dual :
    IND.gdd (IND.choice RCV []) Lazy.⊥ld IND.gdd (IND.choice SND [])
  Lazy.LazyDual.observe empty-offer-dual = Lazy.ld-choice COI.dual-rs []

  empty-conversion :
    Conv.ConvS {n = 0} (IND.gdd (IND.choice RCV [])) (IND.gdd (IND.choice RCV []))
  empty-conversion = Conv.conv-choice []

----------------------------------------------------------------------
-- Counterexample to the converse of conversion soundness.
--
-- The conversion rules are sound with respect to the coinductive semantics,
-- but they do not derive every coinductive equality between regular trees.
-- These aliases expose the counterexample from
-- ConversionCompletenessCounterexample through the Examples module used by
-- the paper.

module ConversionCounterexample where

  recv-loop : IND.SType 0
  recv-loop = ConvCE.recv-loop

  send-loop2 : IND.SType 0
  send-loop2 = ConvCE.send-loop₂

  dual-recv-loop-step :
    Conv.ConvS
      (Lazy.dualS recv-loop)
      (IND.gdd (IND.transmit SND IND.TUnit (Lazy.dualS recv-loop)))
  dual-recv-loop-step = ConvCE.dual-recv-loop-step

  send-loop2-step :
    Conv.ConvS
      send-loop2
      (IND.gdd
        (IND.transmit SND IND.TUnit
          (IND.gdd (IND.transmit SND IND.TUnit send-loop2))))
  send-loop2-step = ConvCE.send-loop₂-step

  recv-loop-dual-send-loop2 :
    recv-loop Lazy.⊥ld send-loop2
  recv-loop-dual-send-loop2 = ConvCE.recv-loop⊥ld-send-loop₂

  recv-loop-dual-send-loop2-coi :
    Conv.semS recv-loop COI.⊥ Conv.semS send-loop2
  recv-loop-dual-send-loop2-coi = ConvCE.recv-loop⊥coi-send-loop₂

----------------------------------------------------------------------
-- Counterexample extracted from the legacy DualSubst development.

module SubstitutionDualCounterexample where

  singleSub : Fin (Nat.suc n) → IND.SType n → IND.Sub (Nat.suc n) n
  singleSub i s = VF.insertAt IND.var i s

  subst1S : Fin (Nat.suc n) → IND.SType n → IND.SType (Nat.suc n) → IND.SType n
  subst1S i s = IND.substS (singleSub i s)

  apply-substT : (IND.SType n → IND.SType n) → IND.TType n → IND.TType n
  apply-substT σ IND.TUnit = IND.TUnit
  apply-substT σ IND.TInt = IND.TInt
  apply-substT σ (IND.TPair T T₁) = IND.TPair (apply-substT σ T) (apply-substT σ T₁)
  apply-substT σ (IND.TFun T T₁) = IND.TFun (apply-substT σ T) (apply-substT σ T₁)
  apply-substT σ (IND.TChan S) = IND.TChan (σ S)

  dualG : IND.GType n → (IND.SType n → IND.SType n) → IND.GType n
  dualS : IND.SType n → (IND.SType n → IND.SType n) → IND.SType n
  dualV : Vec (IND.SType n) k → (IND.SType n → IND.SType n) → Vec (IND.SType n) k

  dualS (IND.gdd G) σ = IND.gdd (dualG G σ)
  dualS (IND.rec G) σ =
    IND.rec (dualG G (IND.weaken1S ∘ σ ∘ subst1S zero (IND.rec G)))
  dualS (IND.var x) σ = IND.var x
  dualS (IND.suspended S) σ = IND.suspended (dualS S σ)

  dualG (IND.transmit d T S) σ =
    IND.transmit (dual-dir d) (apply-substT σ T) (dualS S σ)
  dualG (IND.choice d alt) σ =
    IND.choice (dual-dir d) (dualV alt σ)
  dualG IND.end σ =
    IND.end

  dualV [] σ = []
  dualV (x ∷ xs) σ = dualS x σ ∷ dualV xs σ

  dual₀S : IND.SType n → IND.SType n
  dual₀S S = dualS S id

  bh : IND.SType 0
  bh =
    IND.rec (IND.transmit RCV (IND.TChan (IND.var zero)) (IND.var zero))

  bh-dual :
    dual₀S bh ≡ IND.rec (IND.transmit SND (IND.TChan (IND.weaken1S bh)) (IND.var zero))
  bh-dual = refl

  bh-dual-dual :
    dual₀S (dual₀S bh) ≡ IND.rec (IND.transmit RCV (IND.TChan (IND.weaken1S bh)) (IND.var zero))
  bh-dual-dual = refl

  payload0 : IND.SType 0 → IND.SType 1
  payload0 (IND.rec (IND.transmit d (IND.TChan S) k)) = S
  payload0 _ = IND.var zero

  is-recS : IND.SType n → Bool
  is-recS (IND.rec G) = true
  is-recS _ = false

  true≢false : true ≢ false
  true≢false = not-¬ {x = true} refl

  bh-not-involutive : dual₀S (dual₀S bh) ≢ bh
  bh-not-involutive eq = true≢false (cong is-recS (cong payload0 eq))
