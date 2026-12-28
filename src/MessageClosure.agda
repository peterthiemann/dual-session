{-# OPTIONS --safe --guardedness #-}
module MessageClosure where

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Vec using (Vec; []; _∷_)
import Data.Vec.Functional as VF using (_∷_; map)

open import Types.IND1 as IND
import Types.Tail1 as Tail

private
  variable
    m n k : ℕ

-- message closure guarantees that the type of each message in a session type is closed

upS : SType m → SType (suc m)
upG : GType m → GType (suc m)
upT : Type m → Type (suc m)
upV : Vec (SType m) k → Vec (SType (suc m)) k

upS (gdd G) = gdd (upG G)
upS (rec G) = rec (upG G)
upS (var x) = var (suc x)
upS (suspended S) = suspended (upS S)

upG (transmit d T S) = transmit d (upT T) (upS S)
upG (choice d alt) = choice d (upV alt)
upG end = end

upV [] = []
upV (x ∷ xs) = upS x ∷ upV xs

upT TUnit = TUnit
upT TInt = TInt
upT (TPair t t₁) = TPair (upT t) (upT t₁)
upT (TFun t t₁) = TFun (upT t) (upT t₁)
upT (TChan S) = TChan (upS S)

shift : (Fin (m + n) → SType m) → (Fin (suc m + n) → SType (suc m))
shift σ = var zero VF.∷ VF.map upS σ

applyT : (Fin (m + n) → SType m) → TType (m + n) → TType m
applyS : (Fin (m + n) → SType m) → SType (m + n) → SType m
applyG : (Fin (m + n) → SType m) → GType (m + n) → GType m
applyV : (Fin (m + n) → SType m) → Vec (SType (m + n)) k → Vec (SType m) k

applyT σ TUnit = TUnit
applyT σ TInt = TInt
applyT {m = m} {n = n} σ (TPair T T₁) =
  TPair (applyT {m = m} {n = n} σ T) (applyT {m = m} {n = n} σ T₁)
applyT {m = m} {n = n} σ (TFun T T₁) =
  TFun (applyT {m = m} {n = n} σ T) (applyT {m = m} {n = n} σ T₁)
applyT {m = m} {n = n} σ (TChan x) =
  TChan (applyS {m = m} {n = n} σ x)

applyS {m = m} {n = n} σ (gdd gst) =
  gdd (applyG {m = m} {n = n} σ gst)
applyS {m = m} {n = n} σ (rec gst) =
  rec (applyG {m = suc m} {n = n} (shift {m = m} {n = n} σ) gst)
applyS σ (var x) = σ x 
applyS {m = m} {n = n} σ (suspended S) =
  suspended (applyS {m = m} {n = n} σ S)

applyG {m = m} {n = n} σ (transmit d t s) =
  transmit d (applyT {m = m} {n = n} σ t) (applyS {m = m} {n = n} σ s)
applyG {m = m} {n = n} σ (choice d alt) =
  choice d (applyV {m = m} {n = n} σ alt)
applyG σ end = end

applyV σ [] = []
applyV {m = m} {n = n} σ (x ∷ xs) =
  applyS {m = m} {n = n} σ x ∷ applyV {m = m} {n = n} σ xs

injectT : TType 0 → Tail.Type

injectT TUnit = Tail.TUnit
injectT TInt = Tail.TInt
injectT (TPair t t₁) = Tail.TPair (injectT t) (injectT t₁)
injectT (TFun t t₁) = Tail.TFun (injectT t) (injectT t₁)
injectT (TChan S) = Tail.TChan S

ext : (Fin n → SType 0) → SType n → (Fin (suc n) → SType 0)

ext σ S = applyS σ S VF.∷ σ

mcloS : (Fin n → SType 0) → SType n → Tail.SType n
mcloG : (Fin n → SType 0) → GType n → Tail.GType n
mcloV : (Fin n → SType 0) → Vec (SType n) k → Vec (Tail.SType n) k

mcloS σ (gdd gst) = Tail.gdd (mcloG σ gst)
mcloS σ (rec gst) = Tail.rec (mcloG (ext σ (rec gst)) gst)
mcloS σ (var x) = Tail.var x
mcloS σ (suspended S) = Tail.suspended (mcloS σ S)

mcloG σ (transmit d t s) = Tail.transmit d (injectT (applyT σ t)) (mcloS σ s)
mcloG σ (choice d alt) = Tail.choice d (mcloV σ alt)
mcloG σ end = Tail.end

mcloV σ [] = []
mcloV σ (x ∷ xs) = mcloS σ x ∷ mcloV σ xs

mclosureS : SType 0 → Tail.SType 0
mclosureS = mcloS IND.var

mclosureG : GType 0 → Tail.GType 0
mclosureG = mcloG IND.var
