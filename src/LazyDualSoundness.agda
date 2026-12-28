{-# OPTIONS --safe --guardedness #-}
module LazyDualSoundness where

open import Data.Nat using (ℕ)
open import Data.Vec using (Vec)
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)
open import Data.Product using (_,_)
open import Function using (_on_; id)
open import Relation.Binary.Construct.Composition using (_;_)
open import Auxiliary.VecProperties using (map⁻)
import Types.IND1 as IND
import Types.COI as COI
import DualTail1 as DT
import LazyDuality as Lazy
import Conversion as Conv

private
  variable
    m : ℕ
    T U V : IND.Type 0
    S R Q : IND.SType 0
    G H : IND.GType 0
    G₁ : IND.GType 1
    F K L M : COI.STypeF COI.SType
    X Y Z W : COI.SType
    xs ys zs ws : Vec COI.SType m
    ss rs : Vec (IND.SType 0) m

----------------------------------------------------------------------
-- Transport of coinductive duality along coinductive equivalence

⊥-resp-≈ :
  X COI.≈ Y →
  Z COI.≈ W →
  Y COI.⊥ Z →
  X COI.⊥ W
⊥'-resp-≈ :
  COI.EquivF COI.Equiv F K →
  COI.EquivF COI.Equiv L M →
  COI.DualF COI.Dual K L →
  COI.DualF COI.Dual F M
⊥ᵛ-resp-≈ :
  Pointwise COI.Equiv xs ys →
  Pointwise COI.Equiv zs ws →
  Pointwise COI.Dual ys zs →
  Pointwise COI.Dual xs ws

COI.Dual.force (⊥-resp-≈ X≈Y Z≈Q Y⊥Z) =
  ⊥'-resp-≈
    (COI.Equiv.force X≈Y)
    (COI.Equiv.force Z≈Q)
    (COI.Dual.force Y⊥Z)

⊥'-resp-≈
  (COI.eq-transmit d T≈U S≈R)
  (COI.eq-transmit d' T'≈U' S'≈R')
  (COI.dual-transmit dualD U≈T' R⊥S') =
  COI.dual-transmit
    dualD
    (COI.≈ᵗ-trans T≈U (COI.≈ᵗ-trans U≈T' T'≈U'))
    (⊥-resp-≈ S≈R S'≈R' R⊥S')
⊥'-resp-≈
  (COI.eq-choice d S≈R)
  (COI.eq-choice d' S'≈R')
  (COI.dual-choice dualD R⊥S') =
  COI.dual-choice dualD (⊥ᵛ-resp-≈ S≈R S'≈R' R⊥S')
⊥'-resp-≈ COI.eq-end COI.eq-end COI.dual-end =
  COI.dual-end

⊥ᵛ-resp-≈ [] [] [] = []
⊥ᵛ-resp-≈ (p ∷ ps) (q ∷ qs) (r ∷ rs) =
  ⊥-resp-≈ p q r ∷ ⊥ᵛ-resp-≈ ps qs rs

----------------------------------------------------------------------
-- Syntactic equivalence is sound for the stack interpretation

unfold-sound :
  (S : IND.SType 0) →
  DT.ind2coiS DT.ε S COI.≈ DT.ind2coiS DT.ε (IND.gdd (IND.unfold S))

COI.Equiv.force (unfold-sound (IND.gdd G)) =
  COI.≈'-refl
COI.Equiv.force (unfold-sound (IND.rec G)) =
  Conv.subst-soundG (Conv.root G) G
unfold-sound (IND.suspended S) =
  COI.≈-trans
    (COI.≈-symm (Lazy.ground-suspended DT.ε S))
    (COI.≈-trans (Conv.dual-cong (unfold-sound S))
      (Lazy.groundS DT.ε (IND.gdd (IND.unfold S))))

data EqRel : COI.SType → COI.SType → Set where
  eq-state :
    S IND.≈ R →
    EqRel (DT.ind2coiS DT.ε S) (DT.ind2coiS DT.ε R)

  eq-known :
    X COI.≈ Y →
    EqRel X Y

  eq-trans :
    EqRel X Y →
    EqRel Y Z →
    EqRel X Z

eq-step :
  EqRel X Y →
  COI.EquivF EqRel (COI.SType.force X) (COI.SType.force Y)
eq-stepG :
  G IND.≈' H →
  COI.EquivF EqRel (DT.ind2coiG DT.ε G) (DT.ind2coiG DT.ε H)
eq-stepT :
  IND.EquivT IND.Equiv T U →
  COI.EquivT EqRel
    (DT.ind2coiT DT.ε T)
    (DT.ind2coiT DT.ε U)
eq-stepV : Pointwise IND.Equiv ss rs →
  Pointwise EqRel (DT.ind2coiV DT.ε ss) (DT.ind2coiV DT.ε rs)

eq-step (eq-known p) =
  COI.mapEquivF eq-known (COI.Equiv.force p)
eq-step (eq-trans p q) =
  COI.transEquivF eq-trans (eq-step p) (eq-step q)
eq-step (eq-state {S = S} {R = R} S≈R) =
  COI.transEquivF eq-trans
    (COI.mapEquivF eq-known (COI.Equiv.force (unfold-sound S)))
    (COI.transEquivF eq-trans
      (eq-stepG (IND.Equiv.force S≈R))
      (COI.mapEquivF eq-known (COI.≈'-symm (COI.Equiv.force (unfold-sound R)))))

eq-stepG (IND.eq-transmit d T≈U S≈R) =
  COI.eq-transmit d (eq-stepT T≈U) (eq-state S≈R)
eq-stepG (IND.eq-choice d S≈R) =
  COI.eq-choice d (eq-stepV S≈R)
eq-stepG IND.eq-end =
  COI.eq-end

eq-stepV {ss = ss} {rs = rs} p
  rewrite DT.ind2coiV-map DT.ε ss | DT.ind2coiV-map DT.ε rs =
  PW.map⁺ eq-state p

eq-stepT IND.eq-unit =
  COI.eq-unit
eq-stepT IND.eq-int =
  COI.eq-int
eq-stepT (IND.eq-pair T≈U V≈W) =
  COI.eq-pair (eq-stepT T≈U) (eq-stepT V≈W)
eq-stepT (IND.eq-fun T≈U V≈W) =
  COI.eq-fun (eq-stepT T≈U) (eq-stepT V≈W)
eq-stepT (IND.eq-chan S≈R) =
  COI.eq-chan (eq-state S≈R)

module EqClose = COI.CloseEquiv EqRel eq-step

equiv-soundS :
  S IND.≈ R →
  DT.ind2coiS DT.ε S COI.≈ DT.ind2coiS DT.ε R
equiv-soundS S≈R =
  EqClose.close (eq-state S≈R)

equiv-soundG :
  G IND.≈' H →
  DT.ind2coiG DT.ε G COI.≈' DT.ind2coiG DT.ε H
equiv-soundG G≈H =
  EqClose.closeF (eq-stepG G≈H)

equiv-soundT :
  IND.EquivT IND.Equiv T U →
  COI.EquivT COI.Equiv
    (DT.ind2coiT DT.ε T)
    (DT.ind2coiT DT.ε U)
equiv-soundT T≈U =
  EqClose.closeT (eq-stepT T≈U)

----------------------------------------------------------------------
-- Soundness of lazy duality

data LdRel : COI.SType → COI.SType → Set where
  ld-state :
    S Lazy.⊥ld R →
    LdRel (DT.ind2coiS DT.ε S) (DT.ind2coiS DT.ε R)

  ld-transport :
    X COI.≈ Y →
    LdRel Y Z →
    Z COI.≈ W →
    LdRel X W

ld-respF :
  COI.EquivF COI.Equiv F K →
  COI.EquivF COI.Equiv L M →
  COI.DualF LdRel K L →
  COI.DualF LdRel F M
ld-respV :
  Pointwise COI.Equiv xs ys →
  Pointwise COI.Equiv zs ws →
  Pointwise LdRel ys zs →
  Pointwise LdRel xs ws
ld-respF
  (COI.eq-transmit d T≈U S≈R)
  (COI.eq-transmit d' T'≈U' S'≈R')
  (COI.dual-transmit dualD U≈T' R⊥S') =
  COI.dual-transmit
    dualD
    (COI.≈ᵗ-trans T≈U (COI.≈ᵗ-trans U≈T' T'≈U'))
    (ld-transport S≈R R⊥S' S'≈R')
ld-respF
  (COI.eq-choice d S≈R)
  (COI.eq-choice d' S'≈R')
  (COI.dual-choice dualD R⊥S') =
  COI.dual-choice dualD
    (ld-respV S≈R S'≈R' R⊥S')
ld-respF COI.eq-end COI.eq-end COI.dual-end =
  COI.dual-end

ld-respV ps qs rs =
  PW.trans (λ { (_ , p , r) q → ld-transport p r q })
    (PW.trans {R = COI.Equiv ; LdRel} (λ p r → _ , p , r) ps rs) qs

ld-step :
  LdRel X Y →
  COI.DualF LdRel (COI.SType.force X) (COI.SType.force Y)
ld-stepG :
  Lazy.LazyDualG Lazy.LazyDual G H →
  COI.DualF LdRel (DT.ind2coiG DT.ε G) (DT.ind2coiG DT.ε H)
ld-stepV : Pointwise Lazy.LazyDual ss rs →
  Pointwise LdRel (DT.ind2coiV DT.ε ss) (DT.ind2coiV DT.ε rs)

ld-step (ld-state {S = S} {R = R} S⊥R) =
  ld-respF
    (COI.Equiv.force (unfold-sound S))
    (COI.≈'-symm (COI.Equiv.force (unfold-sound R)))
    (ld-stepG (Lazy.LazyDual.observe S⊥R))
ld-step (ld-transport X≈Y Y⊥Z Z≈W) =
  ld-respF
    (COI.Equiv.force X≈Y)
    (COI.Equiv.force Z≈W)
    (ld-step Y⊥Z)

ld-stepG (Lazy.ld-transmit dualD T≈U S⊥R) =
  COI.dual-transmit dualD (equiv-soundT T≈U) (ld-state S⊥R)
ld-stepG (Lazy.ld-choice dualD S⊥R) =
  COI.dual-choice dualD (ld-stepV S⊥R)
ld-stepG Lazy.ld-end =
  COI.dual-end

ld-stepV {ss = ss} {rs = rs} p
  rewrite DT.ind2coiV-map DT.ε ss | DT.ind2coiV-map DT.ε rs =
  PW.map⁺ ld-state p

ld-close :
  LdRel X Y →
  X COI.⊥ Y
ld-closeF :
  COI.DualF LdRel F K →
  COI.DualF COI.Dual F K
ld-closeV : Pointwise LdRel xs ys → Pointwise COI.Dual xs ys

COI.Dual.force (ld-close rel) =
  ld-closeF (ld-step rel)

ld-closeF (COI.dual-transmit dualD T≈U S⊥R) =
  COI.dual-transmit dualD T≈U (ld-close S⊥R)
ld-closeF (COI.dual-choice dualD S⊥R) =
  COI.dual-choice dualD (ld-closeV S⊥R)
ld-closeF COI.dual-end =
  COI.dual-end

ld-closeV [] = []
ld-closeV (p ∷ ps) = ld-close p ∷ ld-closeV ps

ld-sound :
  S Lazy.⊥ld R →
  DT.ind2coiS DT.ε S COI.⊥ DT.ind2coiS DT.ε R
ld-sound S⊥R =
  ld-close (ld-state S⊥R)

ld-soundG :
  Lazy.LazyDualG Lazy.LazyDual G H →
  DT.ind2coiG DT.ε G COI.⊥' DT.ind2coiG DT.ε H
ld-soundG G⊥H =
  ld-closeF (ld-stepG G⊥H)

----------------------------------------------------------------------
-- Completeness of syntactic equivalence for the stack interpretation

EqCompleteRel : IND.SType 0 → IND.SType 0 → Set
EqCompleteRel = COI.Equiv on Conv.semS

eqc-state :
  DT.ind2coiS DT.ε S COI.≈ DT.ind2coiS DT.ε R →
  EqCompleteRel S R
eqc-state = id

eqc-step :
  EqCompleteRel S R →
  IND.EquivG EqCompleteRel (IND.unfold S) (IND.unfold R)
eqc-stepG :
  COI.EquivF COI.Equiv (DT.ind2coiG DT.ε G) (DT.ind2coiG DT.ε H) →
  IND.EquivG EqCompleteRel G H
eqc-stepT :
  COI.EquivT COI.Equiv (DT.ind2coiT DT.ε T) (DT.ind2coiT DT.ε U) →
  IND.EquivT EqCompleteRel T U
eqc-stepV : {ss rs : Vec (IND.SType 0) m} →
  Pointwise COI.Equiv (DT.ind2coiV DT.ε ss) (DT.ind2coiV DT.ε rs) →
  Pointwise EqCompleteRel ss rs

eqc-step {S = S} {R = R} S≈R =
  eqc-stepG
    (COI.Equiv.force
      (COI.≈-trans
        (COI.≈-symm (unfold-sound S))
        (COI.≈-trans S≈R (unfold-sound R))))

eqc-stepG
  {G = IND.transmit d T S}
  {H = IND.transmit .d U R}
  (COI.eq-transmit .d T≈U S≈R) =
  IND.eq-transmit d (eqc-stepT T≈U) (eqc-state S≈R)
eqc-stepG
  {G = IND.choice d alt}
  {H = IND.choice .d alt'}
  (COI.eq-choice .d S≈R) =
  IND.eq-choice d (eqc-stepV {ss = alt} {rs = alt'} S≈R)
eqc-stepG
  {G = IND.end}
  {H = IND.end}
  COI.eq-end =
  IND.eq-end

eqc-stepV {ss = ss} {rs = rs} p
  rewrite DT.ind2coiV-map DT.ε ss | DT.ind2coiV-map DT.ε rs =
  map⁻ {f = Conv.semS} {g = Conv.semS} ss rs p

eqc-stepT {T = IND.TUnit} {U = IND.TUnit} COI.eq-unit =
  IND.eq-unit
eqc-stepT {T = IND.TInt} {U = IND.TInt} COI.eq-int =
  IND.eq-int
eqc-stepT
  {T = IND.TPair T U}
  {U = IND.TPair T' U'}
  (COI.eq-pair T≈T' U≈U') =
  IND.eq-pair (eqc-stepT T≈T') (eqc-stepT U≈U')
eqc-stepT
  {T = IND.TFun T U}
  {U = IND.TFun T' U'}
  (COI.eq-fun T≈T' U≈U') =
  IND.eq-fun (eqc-stepT T≈T') (eqc-stepT U≈U')
eqc-stepT
  {T = IND.TChan S}
  {U = IND.TChan R}
  (COI.eq-chan S≈R) =
  IND.eq-chan (eqc-state S≈R)

eqc-close :
  EqCompleteRel S R →
  S IND.≈ R
eqc-closeG :
  IND.EquivG EqCompleteRel G H →
  G IND.≈' H
eqc-closeT :
  IND.EquivT EqCompleteRel T U →
  IND.EquivT IND.Equiv T U
eqc-closeV : Pointwise EqCompleteRel ss rs → Pointwise IND.Equiv ss rs

IND.Equiv.force (eqc-close rel) =
  eqc-closeG (eqc-step rel)

eqc-closeG (IND.eq-transmit d T≈U S≈R) =
  IND.eq-transmit d (eqc-closeT T≈U) (eqc-close S≈R)
eqc-closeG (IND.eq-choice d S≈R) =
  IND.eq-choice d (eqc-closeV S≈R)
eqc-closeG IND.eq-end =
  IND.eq-end

eqc-closeV [] = []
eqc-closeV (p ∷ ps) = eqc-close p ∷ eqc-closeV ps

eqc-closeT IND.eq-unit =
  IND.eq-unit
eqc-closeT IND.eq-int =
  IND.eq-int
eqc-closeT (IND.eq-pair T≈U V≈W) =
  IND.eq-pair (eqc-closeT T≈U) (eqc-closeT V≈W)
eqc-closeT (IND.eq-fun T≈U V≈W) =
  IND.eq-fun (eqc-closeT T≈U) (eqc-closeT V≈W)
eqc-closeT (IND.eq-chan S≈R) =
  IND.eq-chan (eqc-close S≈R)

equiv-completeS :
  DT.ind2coiS DT.ε S COI.≈ DT.ind2coiS DT.ε R →
  S IND.≈ R
equiv-completeS S≈R =
  eqc-close (eqc-state S≈R)

equiv-completeG :
  DT.ind2coiG DT.ε G COI.≈' DT.ind2coiG DT.ε H →
  G IND.≈' H
equiv-completeG G≈H =
  eqc-closeG (eqc-stepG G≈H)

equiv-completeT :
  COI.EquivT COI.Equiv
    (DT.ind2coiT DT.ε T)
    (DT.ind2coiT DT.ε U) →
  IND.EquivT IND.Equiv T U
equiv-completeT T≈U =
  eqc-closeT (eqc-stepT T≈U)

----------------------------------------------------------------------
-- Completeness of lazy duality

LdCompleteRel : IND.SType 0 → IND.SType 0 → Set
LdCompleteRel = COI.Dual on Conv.semS

ldc-state :
  DT.ind2coiS DT.ε S COI.⊥ DT.ind2coiS DT.ε R →
  LdCompleteRel S R
ldc-state = id

ldc-step :
  LdCompleteRel S R →
  Lazy.LazyDualG LdCompleteRel (IND.unfold S) (IND.unfold R)
ldc-stepG :
  DT.ind2coiG DT.ε G COI.⊥' DT.ind2coiG DT.ε H →
  Lazy.LazyDualG LdCompleteRel G H
ldc-stepV : {ss rs : Vec (IND.SType 0) m} →
  Pointwise COI.Dual (DT.ind2coiV DT.ε ss) (DT.ind2coiV DT.ε rs) →
  Pointwise LdCompleteRel ss rs

ldc-step {S = S} {R = R} S⊥R =
  ldc-stepG
    (COI.Dual.force
      (⊥-resp-≈
        (COI.≈-symm (unfold-sound S))
        (unfold-sound R)
        S⊥R))

ldc-stepG
  {G = IND.transmit d T S}
  {H = IND.transmit d' U R}
  (COI.dual-transmit dualD T≈U S⊥R) =
  Lazy.ld-transmit dualD (equiv-completeT T≈U) (ldc-state S⊥R)
ldc-stepG
  {G = IND.choice d alt}
  {H = IND.choice d' alt'}
  (COI.dual-choice dualD S⊥R) =
  Lazy.ld-choice dualD (ldc-stepV {ss = alt} {rs = alt'} S⊥R)
ldc-stepG
  {G = IND.end}
  {H = IND.end}
  COI.dual-end =
  Lazy.ld-end

ldc-stepV {ss = ss} {rs = rs} p
  rewrite DT.ind2coiV-map DT.ε ss | DT.ind2coiV-map DT.ε rs =
  map⁻ {f = Conv.semS} {g = Conv.semS} ss rs p

ldc-close :
  LdCompleteRel S R →
  S Lazy.⊥ld R
ldc-closeG :
  Lazy.LazyDualG LdCompleteRel G H →
  Lazy.LazyDualG Lazy.LazyDual G H
ldc-closeV : Pointwise LdCompleteRel ss rs → Pointwise Lazy.LazyDual ss rs

Lazy.LazyDual.observe (ldc-close rel) =
  ldc-closeG (ldc-step rel)

ldc-closeG (Lazy.ld-transmit dualD T≈U S⊥R) =
  Lazy.ld-transmit dualD T≈U (ldc-close S⊥R)
ldc-closeG (Lazy.ld-choice dualD S⊥R) =
  Lazy.ld-choice dualD (ldc-closeV S⊥R)
ldc-closeG Lazy.ld-end =
  Lazy.ld-end

ldc-closeV [] = []
ldc-closeV (p ∷ ps) = ldc-close p ∷ ldc-closeV ps

ld-complete :
  DT.ind2coiS DT.ε S COI.⊥ DT.ind2coiS DT.ε R →
  S Lazy.⊥ld R
ld-complete S⊥R =
  ldc-close (ldc-state S⊥R)

ld-completeG :
  DT.ind2coiG DT.ε G COI.⊥' DT.ind2coiG DT.ε H →
  Lazy.LazyDualG Lazy.LazyDual G H
ld-completeG G⊥H =
  ldc-closeG (ldc-stepG G⊥H)
