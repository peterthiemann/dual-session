{-# OPTIONS --safe --guardedness #-}
module Types.IND1 where

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as ℕₚ using (+-comm)
open import Data.Fin using (Fin; zero; suc; inject₁; _≤_; lift; punchIn; _↑ˡ_)

open import Data.Vec as Vec using (Vec; []; _∷_)
import Data.Vec.Functional as VF using (Vector; _∷_; map)
import Data.Vec.Functional.Properties as VFₚ using (∷-cong)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise; []; _∷_)
open import Auxiliary.FinProperties using (punchIn-punchIn; ↑ˡ-punchIn)
open import Auxiliary.VecProperties using (map-unique)

open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; _≗_)
open import Function using (_∘_)

open import Types.Direction using (Dir; SND; dual-dir)

private
  variable
    k l m n : ℕ

----------------------------------------------------------------------
-- session type inductively with explicit rec
-- without polarized variables

mutual
  data Type n : Set where
    TUnit TInt : Type n
    TPair : (T₁ : Type n) (T₂ : Type n) → Type n
    TFun : (T₁ : Type n) (T₂ : Type n) → Type n
    TChan : (S : SType n) → Type n

  data SType n : Set where
    gdd : (G : GType n) → SType n
    rec : (G : GType (suc n) ) → SType n
    var : (x : Fin n) → SType n
    suspended : SType n → SType n

  data GType n : Set where
    transmit : (d : Dir) (T : Type n) (S : SType n) → GType n
    choice : (d : Dir) {m : ℕ} (alt : Vec (SType n) m) → GType n
    end : GType n

TType = Type

-- Smart lazy duality. Recursive binders and variables remain suspended.
-- The mutually recursive vector traversals here and in renaming and
-- substitution expose the structural decrease to Agda's termination checker.
dualS : SType n → SType n
dualG : GType n → GType n
dualV : Vec (SType n) m → Vec (SType n) m

dualS (gdd G) = gdd (dualG G)
dualS (rec G) = suspended (rec G)
dualS (var x) = suspended (var x)
dualS (suspended S) = suspended (suspended S)

dualG (transmit d T S) = transmit (dual-dir d) T (dualS S)
dualG (choice d alt) = choice (dual-dir d) (dualV alt)
dualG end = end

dualV [] = []
dualV (x ∷ xs) = dualS x ∷ dualV xs

----------------------------------------------------------------------
-- renamings and substitutions

Ren : ℕ → ℕ → Set
Ren n m = VF.Vector (Fin m) n

Sub : ℕ → ℕ → Set
Sub n m = VF.Vector (SType m) n

liftRen : Ren n m → Ren (suc n) (suc m)
liftRen = lift 1

-- Renamings supply indices; substitutions supply session types. Only the
-- interpretation of a variable and the action under a binder differ.
record Substitution (V : ℕ → Set) : Set where
  constructor mkSubstitution
  Env : ℕ → ℕ → Set
  Env n m = VF.Vector (V m) n

  field
    embed : V m → SType m
    lift-env : Env n m → Env (suc n) (suc m)
    lift-cong : {ρ τ : Env n m} → ρ ≗ τ → lift-env ρ ≗ lift-env τ

  applyS : Env n m → SType n → SType m
  applyG : Env n m → GType n → GType m
  applyT : Env n m → TType n → TType m
  applyV : Env n m → Vec (SType n) k → Vec (SType m) k

  applyS ρ (gdd gst) = gdd (applyG ρ gst)
  applyS ρ (rec gst) = rec (applyG (lift-env ρ) gst)
  applyS ρ (var x) = embed (ρ x)
  applyS ρ (suspended S) = suspended (applyS ρ S)

  applyG ρ (transmit d t s) = transmit d (applyT ρ t) (applyS ρ s)
  applyG ρ (choice d alt) = choice d (applyV ρ alt)
  applyG ρ end = end

  applyV ρ [] = []
  applyV ρ (x ∷ xs) = applyS ρ x ∷ applyV ρ xs

  applyT ρ TUnit = TUnit
  applyT ρ TInt = TInt
  applyT ρ (TPair ty ty₁) = TPair (applyT ρ ty) (applyT ρ ty₁)
  applyT ρ (TFun ty ty₁) = TFun (applyT ρ ty) (applyT ρ ty₁)
  applyT ρ (TChan x) = TChan (applyS ρ x)

  -- The explicit traversal is needed for termination checking above.
  -- Outside the recursive group it agrees with the standard vector map.
  applyV-map : (ρ : Env n m) (xs : Vec (SType n) k) →
    applyV ρ xs ≡ Vec.map (applyS ρ) xs
  applyV-map ρ = map-unique (applyS ρ) (applyV ρ) refl (λ _ _ → refl)

  -- Pointwise agreement suffices, including under recursive binders.
  apply-congS : {ρ τ : Env n m} → ρ ≗ τ → (S : SType n) → applyS ρ S ≡ applyS τ S
  apply-congG : {ρ τ : Env n m} → ρ ≗ τ → (G : GType n) → applyG ρ G ≡ applyG τ G
  apply-congT : {ρ τ : Env n m} → ρ ≗ τ → (T : Type n) → applyT ρ T ≡ applyT τ T
  apply-congV : {ρ τ : Env n m} → ρ ≗ τ → (xs : Vec (SType n) k) → applyV ρ xs ≡ applyV τ xs

  apply-congS eq (gdd G) = cong gdd (apply-congG eq G)
  apply-congS eq (rec G) = cong rec (apply-congG (lift-cong eq) G)
  apply-congS eq (var x) = cong embed (eq x)
  apply-congS eq (suspended S) = cong suspended (apply-congS eq S)
  apply-congG eq (transmit d T S) = cong₂ (transmit d) (apply-congT eq T) (apply-congS eq S)
  apply-congG eq (choice d xs) = cong (choice d) (apply-congV eq xs)
  apply-congG eq end = refl
  apply-congT eq TUnit = refl
  apply-congT eq TInt = refl
  apply-congT eq (TPair T U) = cong₂ TPair (apply-congT eq T) (apply-congT eq U)
  apply-congT eq (TFun T U) = cong₂ TFun (apply-congT eq T) (apply-congT eq U)
  apply-congT eq (TChan S) = cong TChan (apply-congS eq S)
  apply-congV eq [] = refl
  apply-congV eq (x ∷ xs) = cong₂ _∷_ (apply-congS eq x) (apply-congV eq xs)

indexSub : Substitution Fin
indexSub = mkSubstitution var liftRen λ {ρ = ρ} {τ} eq →
  VFₚ.∷-cong {xs = liftRen ρ} {ys = liftRen τ} refl (λ x → cong suc (eq x))

open Substitution indexSub public using ()
  renaming (applyS to renameS; applyG to renameG; applyT to renameT; applyV to renameV
           ; applyV-map to renameV-map
           ; apply-congS to rename-congS; apply-congG to rename-congG
           ; apply-congT to rename-congT; apply-congV to rename-congV)

rename-composeS : (ρ : Ren n m) (τ : Ren m l) (S : SType n) →
  renameS τ (renameS ρ S) ≡ renameS (τ ∘ ρ) S
rename-composeG : (ρ : Ren n m) (τ : Ren m l) (G : GType n) →
  renameG τ (renameG ρ G) ≡ renameG (τ ∘ ρ) G
rename-composeT : (ρ : Ren n m) (τ : Ren m l) (T : Type n) →
  renameT τ (renameT ρ T) ≡ renameT (τ ∘ ρ) T
rename-composeV : (ρ : Ren n m) (τ : Ren m l) (xs : Vec (SType n) k) →
  renameV τ (renameV ρ xs) ≡ renameV (τ ∘ ρ) xs

rename-composeS ρ τ (gdd G) = cong gdd (rename-composeG ρ τ G)
rename-composeS ρ τ (rec G) =
  cong rec (trans (rename-composeG (liftRen ρ) (liftRen τ) G)
    (rename-congG (VFₚ.∷-cong
      {xs = liftRen τ ∘ liftRen ρ} {ys = liftRen (τ ∘ ρ)} refl (λ _ → refl)) G))
rename-composeS ρ τ (var x) = refl
rename-composeS ρ τ (suspended S) = cong suspended (rename-composeS ρ τ S)
rename-composeG ρ τ (transmit d T S) =
  cong₂ (transmit d) (rename-composeT ρ τ T) (rename-composeS ρ τ S)
rename-composeG ρ τ (choice d xs) = cong (choice d) (rename-composeV ρ τ xs)
rename-composeG ρ τ end = refl
rename-composeT ρ τ TUnit = refl
rename-composeT ρ τ TInt = refl
rename-composeT ρ τ (TPair T U) = cong₂ TPair (rename-composeT ρ τ T) (rename-composeT ρ τ U)
rename-composeT ρ τ (TFun T U) = cong₂ TFun (rename-composeT ρ τ T) (rename-composeT ρ τ U)
rename-composeT ρ τ (TChan S) = cong TChan (rename-composeS ρ τ S)
rename-composeV ρ τ [] = refl
rename-composeV ρ τ (x ∷ xs) = cong₂ _∷_ (rename-composeS ρ τ x) (rename-composeV ρ τ xs)

liftSub : Sub n m → Sub (suc n) (suc m)
liftSub σ = var zero VF.∷ VF.map (renameS suc) σ

sessionSub : Substitution SType
sessionSub = mkSubstitution (λ S → S) liftSub λ {ρ = σ} {τ} eq →
  VFₚ.∷-cong {xs = liftSub σ} {ys = liftSub τ} refl (λ x → cong (renameS suc) (eq x))

open Substitution sessionSub public using ()
  renaming (applyS to substS; applyG to substG; applyT to substT; applyV to substV
           ; applyV-map to substV-map
           ; apply-congS to subst-congS; apply-congG to subst-congG
           ; apply-congT to subst-congT; apply-congV to subst-congV)

-- Substitute an arbitrary session type for the newest variable.
subst0 : SType n → Sub (suc n) n
subst0 S = S VF.∷ var

-- Expose the guarded head of a recursive type, either as a guarded type or
-- embedded back into the session-type syntax.
unrollG : GType (suc n) → GType n
unrollG G = substG (subst0 (rec G)) G

unroll : GType (suc n) → SType n
unroll G = gdd (unrollG G)

----------------------------------------------------------------------
-- weakening as renaming

weakenRen : (n : ℕ) → Ren m (m + n)
weakenRen n = _↑ˡ n

weakenS : (n : ℕ) → SType m → SType (m + n)
weakenG : (n : ℕ) → GType m → GType (m + n)
weakenT : (n : ℕ) → TType m → TType (m + n)

weakenS n s = renameS (weakenRen n) s
weakenG n g = renameG (weakenRen n) g
weakenT n t = renameT (weakenRen n) t

weaken1 : SType m → SType (suc m)
weaken1{m} stm with weakenS 1 stm
... | r rewrite ℕₚ.+-comm m 1 = r

module CheckWeaken where
  s0 : SType 0
  s0 = rec (transmit SND TUnit (var zero))
  s1 : SType 1
  s1 = rec (transmit SND TUnit (var zero))
  s2 : SType 2
  s2 = rec (transmit SND TUnit (var zero))

  check-weakenS1 : weakenS 1 s0 ≡ s1
  check-weakenS1 = cong rec (cong (transmit SND TUnit) refl)

  check-weakenS2 : weakenS 2 s0 ≡ s2
  check-weakenS2 = cong rec (cong (transmit SND TUnit) refl)

insertRen : Fin (suc n) → Ren n (suc n)
insertRen = punchIn

weaken1'N : Fin (suc n) → Fin n → Fin (suc n)
weaken1'N = insertRen

weaken1'S : Fin (suc n) → SType n → SType (suc n)
weaken1'G : Fin (suc n) → GType n → GType (suc n)
weaken1'T : Fin (suc n) → TType n → TType (suc n)

weaken1'S i s = renameS (weaken1'N i) s
weaken1'G i g = renameG (weaken1'N i) g
weaken1'T i t = renameT (weaken1'N i) t

weaken1S : SType n → SType (suc n)
weaken1G : GType n → GType (suc n)
weaken1T : Type n → Type (suc n)

weaken1S = weaken1'S zero
weaken1G = weaken1'G zero
weaken1T = weaken1'T zero

module CheckWeaken1' where
  sxy : ∀ n → Fin (suc n) → SType n
  sxy n x = rec (transmit SND TUnit (var x))

  s00 : SType 0
  s00 = sxy 0 zero
  s10 : SType 1
  s10 = sxy 1 zero
  s11 : SType 1
  s11 = sxy 1 (suc zero)
  s22 : SType 2
  s22 = sxy 2 (suc (suc zero))

  check-weaken-s01 : weaken1'S zero s00 ≡ s10
  check-weaken-s01 = refl

  check-weaken-s1-s2 : weaken1'S zero s11 ≡ s22
  check-weaken-s1-s2 = refl

  check-weaken-s21 : weaken1'S (suc zero) (sxy 2 (suc zero)) ≡ sxy 3 (suc zero)
  check-weaken-s21 = refl
--------------------------------------------------------------------

-- The two weakening laws depend only on how renaming acts on the syntax.
record Renaming (A : ℕ → Set) : Set where
  constructor mkRenaming
  field
    rename : Ren n m → A n → A m
    rename-cong : {ρ τ : Ren n m} → ρ ≗ τ → (x : A n) → rename ρ x ≡ rename τ x
    rename-compose : (ρ : Ren n m) (τ : Ren m l) (x : A n) →
      rename τ (rename ρ x) ≡ rename (τ ∘ ρ) x

  -- A commuting square of finite-index maps induces one on syntax.
  rename-square :
    {ρ : Ren n m} {τ : Ren m l} {ρ′ : Ren n k} {τ′ : Ren k l} →
    τ ∘ ρ ≗ τ′ ∘ ρ′ → (x : A n) → rename τ (rename ρ x) ≡ rename τ′ (rename ρ′ x)
  rename-square {ρ = ρ} {τ} {ρ′} {τ′} eq x =
    trans (rename-compose ρ τ x)
      (trans (rename-cong eq x) (sym (rename-compose ρ′ τ′ x)))

  weak-weak : (i j : Fin (suc n)) → j ≤ i → (x : A n) →
    rename (punchIn (suc i)) (rename (punchIn j) x) ≡
    rename (punchIn (inject₁ j)) (rename (punchIn i) x)
  weak-weak i j le = rename-square (punchIn-punchIn i j le)

  weaken1-weaken : (m : ℕ) (j : Fin (suc n)) (x : A n) →
    rename (weakenRen m) (rename (punchIn j) x) ≡
    rename (punchIn (weakenRen m j)) (rename (weakenRen m) x)
  weaken1-weaken m j = rename-square (↑ˡ-punchIn m j)

renamingS : Renaming SType
renamingS = mkRenaming renameS rename-congS rename-composeS

renamingG : Renaming GType
renamingG = mkRenaming renameG rename-congG rename-composeG

renamingT : Renaming Type
renamingT = mkRenaming renameT rename-congT rename-composeT

renamingV : (k : ℕ) → Renaming (λ n → Vec (SType n) k)
renamingV k = mkRenaming renameV rename-congV rename-composeV

open Renaming renamingS public using ()
  renaming (weak-weak to weak-weakS; weaken1-weaken to weaken1-weakenS)
open Renaming renamingG public using ()
  renaming (weak-weak to weak-weakG; weaken1-weaken to weaken1-weakenG)
open Renaming renamingT public using ()
  renaming (weak-weak to weak-weakT; weaken1-weaken to weaken1-weakenT)

module _ {k : ℕ} where
  open Renaming (renamingV k) public using ()
    renaming (weak-weak to weak-weakV; weaken1-weaken to weaken1-weakenV)

--------------------------------------------------------------------
-- single closed substitution as a simultaneous substitution

singleSub0 : Fin (suc n) → SType 0 → Sub (suc n) n
singleSub0 {n} zero st0 = subst0 (weakenS n st0)
singleSub0 {suc n} (suc i) st0 = liftSub (singleSub0 {n} i st0)

-- All syntactic categories use the same environment for a closed replacement.
private
  st-subst : {A : ℕ → Set} → (Sub (suc n) n → A (suc n) → A n) →
    A (suc n) → Fin (suc n) → SType 0 → A n
  st-subst apply x i S = apply (singleSub0 i S) x

st-substS : SType (suc n) → Fin (suc n) → SType 0 → SType n
st-substS = st-subst {A = SType} substS

st-substG : GType (suc n) → Fin (suc n) → SType 0 → GType n
st-substG = st-subst {A = GType} substG

st-substT : Type (suc n) → Fin (suc n) → SType 0 → Type n
st-substT = st-subst {A = Type} substT

--------------------------------------------------------------------

trivial-subst-var : (x : Fin n) (ist₁ ist₂ : SType 0)
  → st-substS (var (suc x)) zero ist₁ ≡ st-substS (var (suc x)) zero ist₂
trivial-subst-var x ist1 ist2 = refl

trivial-subst-var' : (i : Fin n) (ist₁ ist₂ : SType 0)
  → st-substS (var zero) (suc i) ist₁ ≡ st-substS (var zero) (suc i) ist₂
trivial-subst-var' {suc n} i ist1 ist2 = refl

--------------------------------------------------------------------
-- equivalence
variable
  t t₁ t₂ t₃ t₁' t₂' : Type n
  s s₁ s₂ s₃ : SType n
  g g₁ g₂ g₃ : GType n

unfold : SType 0 → GType 0
unfold (gdd gst) = gst
unfold (rec gst) = unrollG gst
unfold (suspended S) = dualG (unfold S)

-- type equivalence
data EquivT (R : SType n → SType n → Set) : Type n → Type n → Set where
  eq-unit : EquivT R TUnit TUnit
  eq-int  : EquivT R TInt TInt
  eq-pair : EquivT R t₁ t₁' → EquivT R t₂ t₂' → EquivT R (TPair t₁ t₂) (TPair t₁' t₂')
  eq-fun  : EquivT R t₁ t₁' → EquivT R t₂ t₂' → EquivT R (TFun t₁ t₂) (TFun t₁' t₂')
  eq-chan : R s₁ s₂ → EquivT R (TChan s₁) (TChan s₂)

-- session type equivalence
data EquivG (R : SType n → SType n → Set) : GType n → GType n → Set where
  eq-transmit : (d : Dir) → EquivT R t₁ t₂ → R s₁ s₂ → EquivG R (transmit d t₁ s₁) (transmit d t₂ s₂)
  eq-choice : ∀ {alt alt' : Vec (SType n) m} → (d : Dir) → Pointwise R alt alt' → EquivG R (choice d alt) (choice d alt')
  eq-end : EquivG R end end

record Equiv (s₁ s₂ : SType 0) : Set where
  coinductive
  field force : EquivG Equiv (unfold s₁) (unfold s₂)

open Equiv

_≈_ = Equiv
_≈'_ = EquivG Equiv
_≈ᵗ_ = EquivT Equiv

-- reflexive

-- Likewise, the vector cases keep the guarded recursive calls visible.

≈-refl : s ≈ s
≈'-refl : g ≈' g
≈ᵗ-refl : t ≈ᵗ t
≈ᵛ-refl : {xs : Vec (SType 0) m} → Pointwise Equiv xs xs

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

-- symmetric

≈-symm : s₁ ≈ s₂ → s₂ ≈ s₁
≈'-symm : g₁ ≈' g₂ → g₂ ≈' g₁
≈ᵗ-symm : t₁ ≈ᵗ t₂ → t₂ ≈ᵗ t₁
≈ᵛ-symm : {xs ys : Vec (SType 0) m} → Pointwise Equiv xs ys → Pointwise Equiv ys xs

force (≈-symm s₁≈s₂) = ≈'-symm (force s₁≈s₂)

≈'-symm (eq-transmit d x x₁) = eq-transmit d (≈ᵗ-symm x) (≈-symm x₁)
≈'-symm (eq-choice d x) = eq-choice d (≈ᵛ-symm x)
≈'-symm eq-end = eq-end

≈ᵛ-symm [] = []
≈ᵛ-symm (p ∷ ps) = ≈-symm p ∷ ≈ᵛ-symm ps

≈ᵗ-symm eq-unit = eq-unit
≈ᵗ-symm eq-int = eq-int
≈ᵗ-symm (eq-pair t₁≈ᵗt₂ t₁≈ᵗt₃) = eq-pair (≈ᵗ-symm t₁≈ᵗt₂) (≈ᵗ-symm t₁≈ᵗt₃)
≈ᵗ-symm (eq-fun t₁≈ᵗt₂ t₁≈ᵗt₃) = eq-fun (≈ᵗ-symm t₁≈ᵗt₂) (≈ᵗ-symm t₁≈ᵗt₃)
≈ᵗ-symm (eq-chan x) = eq-chan (≈-symm x)

-- transitive

≈-trans : s₁ ≈ s₂ → s₂ ≈ s₃ → s₁ ≈ s₃
≈'-trans : g₁ ≈' g₂ → g₂ ≈' g₃ → g₁ ≈' g₃
≈ᵗ-trans : t₁ ≈ᵗ t₂ → t₂ ≈ᵗ t₃ → t₁ ≈ᵗ t₃
≈ᵛ-trans : {xs ys zs : Vec (SType 0) m} → Pointwise Equiv xs ys → Pointwise Equiv ys zs → Pointwise Equiv xs zs

force (≈-trans s₁≈s₂ s₂≈s₃) =
  ≈'-trans (force s₁≈s₂) (force s₂≈s₃)

≈'-trans (eq-transmit d t₁≈t₂ s₁≈s₂)
         (eq-transmit .d t₂≈t₃ s₂≈s₃) =
  eq-transmit d (≈ᵗ-trans t₁≈t₂ t₂≈t₃) (≈-trans s₁≈s₂ s₂≈s₃)
≈'-trans (eq-choice d s₁≈s₂) (eq-choice .d s₂≈s₃) =
  eq-choice d (≈ᵛ-trans s₁≈s₂ s₂≈s₃)
≈'-trans eq-end eq-end = eq-end

≈ᵛ-trans [] [] = []
≈ᵛ-trans (p ∷ ps) (q ∷ qs) = ≈-trans p q ∷ ≈ᵛ-trans ps qs

≈ᵗ-trans eq-unit eq-unit = eq-unit
≈ᵗ-trans eq-int eq-int = eq-int
≈ᵗ-trans (eq-pair t₁≈t₂ t₁'≈t₂') (eq-pair t₂≈t₃ t₂'≈t₃') =
  eq-pair (≈ᵗ-trans t₁≈t₂ t₂≈t₃) (≈ᵗ-trans t₁'≈t₂' t₂'≈t₃')
≈ᵗ-trans (eq-fun t₁≈t₂ t₁'≈t₂') (eq-fun t₂≈t₃ t₂'≈t₃') =
  eq-fun (≈ᵗ-trans t₁≈t₂ t₂≈t₃) (≈ᵗ-trans t₁'≈t₂' t₂'≈t₃')
≈ᵗ-trans (eq-chan s₁≈s₂) (eq-chan s₂≈s₃) =
  eq-chan (≈-trans s₁≈s₂ s₂≈s₃)
