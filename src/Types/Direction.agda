{-# OPTIONS --safe #-}
module Types.Direction where

open import Data.Bool using () public
  renaming (true to SND; false to RCV)
open import Data.Bool using (Bool; not)
open import Data.Bool.Properties using (not-involutive)
open import Relation.Binary.PropositionalEquality using (_≡_)

----------------------------------------------------------------------
-- direction

Dir : Set
Dir = Bool

variable
  d d₁ d₂ d₃ : Dir

-- dual
dual-dir : Dir → Dir
dual-dir = not

dual-dir-inv : (d : Dir) → dual-dir (dual-dir d) ≡ d
dual-dir-inv = not-involutive
