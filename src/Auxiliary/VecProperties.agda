{-# OPTIONS --safe #-}
module Auxiliary.VecProperties where

open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; []; _∷_; map)
import Data.Vec.Properties as Vecₚ using (lookup-map; map-∘; foldr-universal; map-is-foldr)
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise)
import Data.Vec.Relation.Binary.Pointwise.Extensional as EPW using (ext; extensional⇒inductive)
open import Level using (Level)
open import Function using (_∘_)
open import Relation.Binary.Core using (REL)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst₂; trans; sym)

private
  variable
    a b c d ℓ : Level
    A : Set a
    B : Set b
    C : Set c
    D : Set d
    n : ℕ

-- A separately defined traversal with the map equations is equal to map.
-- This connects termination-checker-friendly recursive traversals to the
-- standard vector lemmas without needing rewriting or extensionality.
-- It is an instance of the universality of foldr.
map-unique :
  (f : A → B) (F : ∀ {n} → Vec A n → Vec B n) →
  F [] ≡ [] →
  (∀ {n} x (xs : Vec A n) → F (x ∷ xs) ≡ f x ∷ F xs) →
  (xs : Vec A n) → F xs ≡ map f xs
map-unique {B = B} f F nil cons xs =
  trans (Vecₚ.foldr-universal (Vec B) (λ x ys → f x ∷ ys) F nil cons xs)
        (sym (Vecₚ.map-is-foldr f xs))

-- A relation between the two images of each element lifts to the vectors
-- by Pointwise.map⁺ applied to pointwise reflexivity.
map-related : {R : REL B C ℓ} {f : A → B} {g : A → C} →
  (∀ x → R (f x) (g x)) → (xs : Vec A n) →
  Pointwise R (map f xs) (map g xs)
map-related p xs =
  PW.map⁺ {_∼₁_ = _≡_} (λ { refl → p _ }) (PW.refl refl {x = xs})

-- Compose two traversals known to implement map, using map-∘.
map-compose : {f : A → B} {g : B → C} {xs : Vec A n} {ys : Vec B n} {zs : Vec C n} →
  ys ≡ map f xs → zs ≡ map g ys → zs ≡ map (g ∘ f) xs
map-compose {f = f} {g = g} {xs = xs} refl refl =
  sym (Vecₚ.map-∘ g f xs)

-- Converse of Pointwise.map⁺: pull a relation on mapped vectors back to
-- their inputs. Use the library's lookup and extensional/inductive bridge.
map⁻ : {R : REL C D ℓ} {f : A → C} {g : B → D} →
  (xs : Vec A n) (ys : Vec B n) →
  Pointwise R (map f xs) (map g ys) →
  Pointwise (λ x y → R (f x) (g y)) xs ys
map⁻ {R = R} {f = f} {g = g} xs ys ps =
  EPW.extensional⇒inductive
    (EPW.ext (λ i →
      subst₂ R (Vecₚ.lookup-map i f xs) (Vecₚ.lookup-map i g ys) (PW.lookup ps i)))
