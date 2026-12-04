module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
import Purelib.Geometry.Space.Tetrahedron.Fiber.Bracket
import Purelib.Polynomial.Multivariate.Evaluation

/-! # Exact agreement of finite samples on the same original directed implicit fiber -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Fiber)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {firstPrepared : Prepared firstInput equation} {lastPrepared : Prepared lastInput equation}
  {firstFace : Fin firstPrepared.flat.faceCount} {lastFace : Fin lastPrepared.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational}
  {first : FaceLift firstPrepared firstFace firstWeights} {last : FaceLift lastPrepared lastFace lastWeights}

/-- Independent original lifts on the same oriented physical segment retain the same finite root reading.

Both signed clocks evaluate the original polynomial along that single
segment. Their equal-depth brackets and ambient point coordinates agree
even when the parent tetrahedra and complementary faces differ.
-/
public theorem agrees_of_fiber_endpoints {depth : Nat} (left : first.CrossingSample depth)
    (right : last.CrossingSample depth)
    (endpoints :
      let firstVertices := (firstInput.partition.leaves.get (divNat first.cell)).tetrahedronVertices (modNat first.cell)
      let lastVertices := (lastInput.partition.leaves.get (divNat last.cell)).tetrahedronVertices (modNat last.cell)
      let firstFiber := first.point.fiber first.readings.label first.mixed
      let lastFiber := last.point.fiber last.readings.label last.mixed
      firstFiber.first.position firstVertices = lastFiber.first.position lastVertices ∧
        firstFiber.last.position firstVertices = lastFiber.last.position lastVertices) :
    left.bracket.interval = right.bracket.interval ∧ ∀ axis, left.point axis = right.point axis := by
  let firstVertices := (firstInput.partition.leaves.get (divNat first.cell)).tetrahedronVertices (modNat first.cell)
  let lastVertices := (lastInput.partition.leaves.get (divNat last.cell)).tetrahedronVertices (modNat last.cell)
  let firstFiber := first.point.fiber first.readings.label first.mixed
  let lastFiber := last.point.fiber last.readings.label last.mixed
  let firstSigns := first.admitted.faceSigns
  let lastSigns := last.admitted.faceSigns
  have brackets := Fiber.bracket_agrees firstFiber lastFiber firstVertices lastVertices (spatialEval equation)
    endpoints.1 endpoints.2
    (firstSigns.negative firstFiber.first firstFiber.first_off)
    (firstSigns.positive firstFiber.last firstFiber.last_off)
    (lastSigns.negative lastFiber.first lastFiber.first_off)
    (lastSigns.positive lastFiber.last lastFiber.last_off) depth
  have same : left.bracket.interval = right.bracket.interval := by
    rw [left.bracket_eq, right.bracket_eq, first.crossing_eq, last.crossing_eq,
      first.admitted.faceSigns.crossing_eq, last.admitted.faceSigns.crossing_eq]
    exact brackets.1
  refine ⟨same, fun axis => ?_⟩
  have clocks := congrArg (fun interval => interval.lower) same
  rw [left.bracket_eq, right.bracket_eq] at clocks
  rw [left.sample_eq axis, right.sample_eq axis, first.sample_position, last.sample_position,
    endpoints.1, endpoints.2, clocks]

/-- Both retained derivative orders at equal physical samples read the same actual ambient polynomial jet.

The two derivative caches keep their original partition indices. The
equality uses the exact original differentiated polynomials coordinatewise.
-/
public theorem jet_eq_of_point_eq {firstDepth lastDepth : Nat} (left : first.CrossingSample firstDepth)
    (right : last.CrossingSample lastDepth)
    {firstRanges : DerivativeRanges equation (firstInput.partition.leaves.get (divNat first.cell))}
    {lastRanges : DerivativeRanges equation (lastInput.partition.leaves.get (divNat last.cell))}
    (firstJet : PolynomialJet firstRanges) (lastJet : PolynomialJet lastRanges) (normal : Fin 3)
    (same : ∀ axis, left.point axis = right.point axis) :
    PolynomialJet.gradient firstRanges normal left.point = PolynomialJet.gradient lastRanges normal right.point ∧
      firstJet.hessian normal left.point = lastJet.hessian normal right.point := by
  have read (poly : Sparse Rational 3) : poly.eval left.point = poly.eval right.point :=
    poly.eval_congr left.point right.point same
  constructor
  · rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
    exact Vector3.ext (read _) (read _) (read _)
  · rw [firstJet.hessian_original, lastJet.hessian_original]
    exact Matrix3.ext (read _) (read _) (read _) (read _) (read _) (read _) (read _) (read _) (read _)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample
