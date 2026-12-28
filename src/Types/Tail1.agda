{-# OPTIONS --safe --guardedness #-}
module Types.Tail1 where

open import Data.Fin using (Fin)
open import Data.Nat using (ℕ; suc)
open import Data.Vec using (Vec; []; _∷_)

open import Types.Direction using (Dir; dual-dir)
import Types.IND1 as IND using (SType)

private
  variable
    m n : ℕ

-- session types restricted to tail recursion
-- can be recognized by type of TChan constructor

data Type : Set
data SType (n : ℕ) : Set
data GType (n : ℕ) : Set

data Type where
  TUnit TInt : Type
  TPair : (t₁ t₂ : Type) → Type
  TFun : (t₁ t₂ : Type) → Type
  TChan : (s : IND.SType 0) → Type

data SType n where
  gdd : (g : GType n) → SType n
  rec : (g : GType (suc n)) → SType n
  var : (x : Fin n) → SType n
  suspended : SType n → SType n

data GType n where
  transmit : (d : Dir) (t : Type) (s : SType n) → GType n
  choice : (d : Dir) {m : ℕ} (alt : Vec (SType n) m) → GType n
  end : GType n

-- naive definition of duality for tail recursive session types
-- message types are ignored as they are closed

dualS : SType n → SType n
dualG : GType n → GType n
dualV : Vec (SType n) m → Vec (SType n) m

dualS (gdd g) = gdd (dualG g)
dualS (rec g) = rec (dualG g)
dualS (var x) = var x
dualS (suspended S) = suspended (dualS S)

dualG (transmit d t s) = transmit (dual-dir d) t (dualS s)
dualG (choice d alt) = choice (dual-dir d) (dualV alt)
dualG end = end

dualV [] = []
dualV (s ∷ ss) = dualS s ∷ dualV ss
