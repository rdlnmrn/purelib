module

import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection
import Purelib.Geometry.Space.Sphere.Implicit
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection
meta import Purelib.Geometry.Space.Sphere.Implicit
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Retained slope bounds on original tetrahedral fibers -/

namespace TestPurelib.Geometry.ImplicitDirectionalRange

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Polynomial.Multivariate (Sparse)

/-- The coarse direction alone resolves the original linear crossing. -/
private def coarsePays : Bool :=
  let box : Box := ⟨fun _ => ⟨0, 1, by decide⟩⟩
  let equation : Sparse Rational 3 := (Sparse.atom 0).sub (Sparse.constant (1 / 2))
  match TetrahedronInspection.inspect equation box 0 with
  | .mixed _ attempt =>
    attempt.correlatedSlope.isNone && attempt.endpointSlope.isNone &&
      decide (attempt.slope.lower = 1 ∧ attempt.slope.upper = 1)
  | _ => false

#guard coarsePays

/-- The representative projection retains its earlier exact payment without building endpoint projections. -/
private def representativePays : Bool :=
  let box : Box := ⟨fun _ => ⟨0, 1, by decide⟩⟩
  let z : Sparse Rational 3 := Sparse.atom 2
  let base := ((Sparse.atom 0).sub (Sparse.atom 1)).add (Sparse.constant (1 / 2))
  let equation := base.add ((Sparse.constant (1 / 100)).mul (z.mul z))
  match TetrahedronInspection.inspect equation box 1 with
  | .mixed _ attempt =>
    attempt.correlatedSlope.isSome && attempt.endpointSlope.isNone &&
      decide (attempt.slope.lower = 49 / 50 ∧ attempt.slope.upper = 51 / 50)
  | _ => false

#guard representativePays

/-- The original shell tetrahedron needs correlation of the two full labeled faces for a positive slope. -/
private def endpointsPay : Bool :=
  let shell : Box := ⟨fun axis => if axis.val = 2
    then ⟨1 / 2, 3, by decide⟩ else ⟨-3, -1 / 2, by decide⟩⟩
  match TetrahedronInspection.inspect Sphere.equation shell 4 with
  | .mixed _ attempt =>
    match attempt.correlatedSlope, attempt.endpointSlope with
    | some earlier, some endpoints => decide (attempt.coarseSlope.lower = 0 ∧ earlier.val.lower = -35 ∧
      endpoints.val.lower = 5 / 2 ∧ endpoints.val.upper = 30 ∧
      attempt.slope.lower = 5 / 2 ∧ attempt.slope.upper = 30)
    | _, _ => false
  | _ => false

#guard endpointsPay

/-- A full sphere clock starting at the origin still has a zero lower secant floor. -/
private def originObstruction : Bool :=
  let box : Box := ⟨fun _ => ⟨-2, 0, by decide⟩⟩
  let observed := TetrahedronInspection.inspect Sphere.equation box 0
  match observed with
  | .mixed _ attempt =>
    attempt.endpointSlope.isSome && decide (attempt.slope.lower = 0) && !decide observed.Resolved
  | _ => false

#guard originObstruction

end TestPurelib.Geometry.ImplicitDirectionalRange
