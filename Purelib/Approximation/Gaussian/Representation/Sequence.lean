module
public import Purelib.Approximation.Gaussian.Representation.Basic

public import Purelib.Approximation.Gaussian.Sequence
import Init.Prelude
import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Basic
import Purelib.Data.Gaussian.Basic

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Sequence

section
@[expose] public section

/-!
# Finite enclosure representations and direct translations

This module instantiates the generic protocol for rational balls, rational
boxes, boxed raw CCL prefixes, finite fast-Cauchy indices, and states of an
arbitrary progressive enclosure process.
-/

namespace Purelib.Approximation.Gaussian.Representation.Sequence
open Purelib.Data.Gaussian.Basic.Canonical

namespace Ball
end Ball

/-- Finite indices of one fast-Cauchy approximation. Later indices refine earlier ones because their explicitly
witnessed tails are smaller. -/
def approximationRepresentation (approximation :
  ApproximationData) :
    Approximation.Gaussian.Representation where
  Observation := Nat
  Possible index value := approximation.Possible index value
  witness index := approximation.sample index
  Refines inner outer := outer ≤ inner
  precisionSq index := approximation.radiusSq index
  boundary := .closed
  laws := by
    exact
      { witness_possible := fun index => approximation.sample_possible index
        refines_refl := fun _ => Nat.le_refl _
        refines_trans := fun innerMiddle middleOuter => middleOuter.trans innerMiddle
        possible_persists := fun refines possible =>
          approximation.possible_persists refines possible
        precisionSq_nonneg := fun index => approximation.radiusSq_nonneg index }
end Purelib.Approximation.Gaussian.Representation.Sequence

end
