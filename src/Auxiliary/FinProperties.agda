{-# OPTIONS --safe #-}
module Auxiliary.FinProperties where

open import Data.Nat using (ℕ; suc; s≤s)
open import Data.Fin using (Fin; zero; suc; _≤_; inject₁; punchIn; _↑ˡ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

private
  variable
    n : ℕ

-- Inserting at j shifts the later insertion point i by one.
punchIn-punchIn : (i j : Fin (suc n)) → j ≤ i → (x : Fin n) →
  punchIn (suc i) (punchIn j x) ≡ punchIn (inject₁ j) (punchIn i x)
punchIn-punchIn i       zero    _        x       = refl
punchIn-punchIn (suc i) (suc j) (s≤s le) zero    = refl
punchIn-punchIn (suc i) (suc j) (s≤s le) (suc x) = cong suc (punchIn-punchIn i j le x)

-- Extending the bound on the right preserves the insertion point.
↑ˡ-punchIn : (m : ℕ) (j : Fin (suc n)) (x : Fin n) →
  punchIn j x ↑ˡ m ≡ punchIn (j ↑ˡ m) (x ↑ˡ m)
↑ˡ-punchIn m zero    x       = refl
↑ˡ-punchIn m (suc j) zero    = refl
↑ˡ-punchIn m (suc j) (suc x) = cong suc (↑ˡ-punchIn m j x)
