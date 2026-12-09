module

public import Purelib.Curves.Superelliptic.Charts.Infinity.CollarExterior
import Purelib.Geometry.Rational.Box.Square.Reciprocal.RimContact
public import Purelib.Geometry.Rational.Polygon.Boundary

/-! # The original collar edge input at a shared selected ray -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar

open Purelib.Geometry.Rational
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Polygon.Boundary (Contact)

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets} {boundary : Boundary curve sheet}

/-- The original collar outer-edge programs agree at an exact common selected ray.

The cap selections retain their side and clock. The exact directed
contact uses the collar's own successor join at a corner.
-/
public theorem outerEdgeInput_eq_of_shared_ray (collar : Collar boundary) {point : Canonical}
    (first last : Box.Square.ExteriorSelection boundary.radius point) :
    Contact (by decide : 0 < 4) first.1 last.1 first.2.val.2 last.2.val.2 ∧
      collar.outerEdgeInput first.1 first.2.val.2 = collar.outerEdgeInput last.1 last.2.val.2 := by
  have contact := first.contact boundary.radius_positive last
  refine ⟨contact, ?_⟩
  rcases contact with ⟨same, clocks⟩ | ⟨next, left, right⟩ | ⟨previous, left, right⟩
  · exact congrArg₂ collar.outerEdgeInput same clocks
  · rewrite [left, right, ← next]
    exact collar.outerEdgeInput_join first.1
  · rewrite [left, right, ← previous]
    exact (collar.outerEdgeInput_join last.1).symm

end Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar
