{-# OPTIONS --safe --guardedness #-}
module ConversionLazyDualSoundness where

open import Function.Bundles using () renaming (_⇔_ to _↔_; mk⇔ to iff) public

import Types.IND1 as IND
import Types.COI as COI
import LazyDuality as Lazy
import Conversion as Conv
open Conv using (semS)
import LazyDualSoundness as LDS

private
  variable
    S R : IND.SType 0

----------------------------------------------------------------------
-- Conversion to the lazy-dual term implies observational lazy duality

conv-dual-sound-coi :
  Conv.ConvS (Lazy.dualS S) R →
  semS S COI.⊥ semS R
conv-dual-sound-coi {S = S} Sdual≈R =
  LDS.⊥-resp-≈
    COI.≈-refl
    (COI.≈-trans (Lazy.ground S) (Conv.convS-sound Sdual≈R))
    COI.dual-soundS

conv-dual-sound-ld :
  Conv.ConvS (Lazy.dualS S) R →
  S Lazy.⊥ld R
conv-dual-sound-ld Sdual≈R =
  LDS.ld-complete (conv-dual-sound-coi Sdual≈R)

----------------------------------------------------------------------
-- Observational lazy duality implies equivalence to the lazy-dual term

ld-complete-dualS-coi :
  S Lazy.⊥ld R →
  semS (Lazy.dualS S) COI.≈ semS R
ld-complete-dualS-coi {S = S} S⊥R =
  COI.≈-trans
    (COI.≈-symm (Lazy.ground S))
    (COI.≈-symm (COI.dual-completeS (COI.⊥-symm (LDS.ld-sound S⊥R))))

ld-complete-dualS-≈ :
  S Lazy.⊥ld R →
  Lazy.dualS S IND.≈ R
ld-complete-dualS-≈ S⊥R =
  LDS.equiv-completeS (ld-complete-dualS-coi S⊥R)

ld-sound-dualS-coi :
  semS (Lazy.dualS S) COI.≈ semS R →
  semS S COI.⊥ semS R
ld-sound-dualS-coi {S = S} dualS≈R =
  LDS.⊥-resp-≈
    COI.≈-refl
    (COI.≈-trans (Lazy.ground S) dualS≈R)
    COI.dual-soundS

ld-sound-dualS-≈ :
  Lazy.dualS S IND.≈ R →
  S Lazy.⊥ld R
ld-sound-dualS-≈ dualS≈R =
  LDS.ld-complete (ld-sound-dualS-coi (LDS.equiv-soundS dualS≈R))

----------------------------------------------------------------------
-- Master comparison

coi-dual-complete :
  semS S COI.⊥ semS R →
  COI.dual (semS S) COI.≈ semS R
coi-dual-complete S⊥R =
  COI.≈-symm (COI.dual-completeS (COI.⊥-symm S⊥R))

coi-dual-sound :
  COI.dual (semS S) COI.≈ semS R →
  semS S COI.⊥ semS R
coi-dual-sound dualS≈R =
  LDS.⊥-resp-≈ COI.≈-refl dualS≈R COI.dual-soundS

functional-to-lazy-coi :
  COI.dual (semS S) COI.≈ semS R →
  semS (Lazy.dualS S) COI.≈ semS R
functional-to-lazy-coi {S = S} dualS≈R =
  COI.≈-trans (COI.≈-symm (Lazy.ground S)) dualS≈R

lazy-to-functional-coi :
  semS (Lazy.dualS S) COI.≈ semS R →
  COI.dual (semS S) COI.≈ semS R
lazy-to-functional-coi {S = S} lazy≈R =
  COI.≈-trans (Lazy.ground S) lazy≈R

record MasterComparison (S R : IND.SType 0) : Set where
  field
    ld-coi :
      (S Lazy.⊥ld R) ↔
      (semS S COI.⊥ semS R)

    ld-functional :
      (S Lazy.⊥ld R) ↔
      (COI.dual (semS S) COI.≈ semS R)

    ld-lazy-coi :
      (S Lazy.⊥ld R) ↔
      (semS (Lazy.dualS S) COI.≈ semS R)

    ld-lazy-syntax :
      (S Lazy.⊥ld R) ↔
      (Lazy.dualS S IND.≈ R)

master-comparison :
  MasterComparison S R
master-comparison =
  record
    { ld-coi =
        iff LDS.ld-sound LDS.ld-complete

    ; ld-functional =
        iff
          (λ S⊥R → coi-dual-complete (LDS.ld-sound S⊥R))
          (λ dualS≈R → LDS.ld-complete (coi-dual-sound dualS≈R))

    ; ld-lazy-coi =
        iff
          ld-complete-dualS-coi
          (λ lazy≈R → LDS.ld-complete (ld-sound-dualS-coi lazy≈R))

    ; ld-lazy-syntax =
        iff ld-complete-dualS-≈ ld-sound-dualS-≈
    }
