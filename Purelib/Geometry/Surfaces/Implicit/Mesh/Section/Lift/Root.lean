module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.SharedFace
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Exact rational roots of original lifted implicit faces -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

namespace FaceLift

/-- An exact clock zero belongs to every retained bracket of its original oriented fiber. -/
public theorem CrossingSample.contains_zero {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) {clock : Rational} (inside : 0 ≤ clock ∧ clock ≤ 1)
    (zero : lifted.fiber.restrict lifted.vertices (spatialEval equation) clock = 0) :
    sample.bracket.interval.Contains clock := by
  let value := lifted.fiber.restrict lifted.vertices (spatialEval equation) clock
  have small : -(0 : Rational) ≤ value ∧ value ≤ 0 :=
    ⟨(show (0 : Rational) = -0 by ring1) ▸ zero.ge, zero.le⟩
  have close := lifted.admitted.crossingNear lifted.point lifted.mixed clock inside 0 le_rfl small depth
  rw [sample.bracket_eq, lifted.crossing_eq]
  let saved := Interval.Bisection.Bracket.latest
    ((lifted.admitted.faceSigns.crossing lifted.point lifted.mixed).refine depth)
  have vanish := Fraction.Field.zero_div_direct lifted.attempt.clockFloor
  have lower : saved.interval.lower - 0 / lifted.attempt.clockFloor = saved.interval.lower :=
    (congrArg (fun value => saved.interval.lower - value) vanish).trans (by ring1)
  have upper : saved.interval.upper + 0 / lifted.attempt.clockFloor = saved.interval.upper :=
    (congrArg (fun value => saved.interval.upper + value) vanish).trans (by ring1)
  exact ⟨lower ▸ close.1, upper ▸ close.2⟩

/-- The original retained fiber can contain at most one exact rational clock zero.

The proof uses the width of the actual refined interval and applies to
sign-separated fibers with nonmonotone restrictions.
-/
public theorem clock_eq_of_zeros (lifted : FaceLift prepared index weights) {first last : Rational}
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1)
    (firstZero : lifted.fiber.restrict lifted.vertices (spatialEval equation) first = 0)
    (lastZero : lifted.fiber.restrict lifted.vertices (spatialEval equation) last = 0) : first = last := by
  by_cases equal : first = last
  · exact equal
  let gap := Fraction.abs (first - last)
  have positive : 0 < gap := Bounds.Abs.abs_pos_direct (fun zero => equal
    (calc first = (first - last) + last := by ring1
          _ = last := (congrArg (fun difference => difference + last) zero).trans (by ring1)))
  have halfPositive : 0 < gap / 2 := Field.div_pos_direct positive (by decide +kernel)
  let tolerance := (gap / 2) ^ 2
  let depth := lifted.crossing.sufficientDepth 1 tolerance
  let sample := lifted.crossingSample depth
  have paid := lifted.crossing.sufficientDepth_small 1 tolerance (by decide +kernel)
    (Arithmetic.exact_rational_sq_pos halfPositive.ne')
  rw [one_mul, ← sample.bracket_eq] at paid
  have width := (Arithmetic.nonnegative_le_of_sq_le_sq halfPositive.le paid).trans_lt (Field.half_lt_self positive)
  have fits := sample.bracket.interval.abs_sub_le_width
    (sample.contains_zero firstInside firstZero) (sample.contains_zero lastInside lastZero)
  exact (width.2 fits).elim

/-- An exact root on the original fiber projects to its original linear face point.

The global locator can return any incident tetrahedron required by its
original partition search. The checked shared-face geometry identifies
that projection with the original lifted point.
-/
public theorem locateFace_linearPosition_atTime (lifted : FaceLift prepared index weights)
    (point : Fin 3 → Rational) (inside : box.Contains point) (zero : equation.eval point = 0)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (spatial : (lifted.fiber.atTime time lower upper).position lifted.vertices = ⟨point 0, point 1, point 2⟩) :
    let located := prepared.locateFace point inside zero
    prepared.linearPosition located.index located.coordinates.val = prepared.linearPosition index weights := by
  have small : Fraction.abs (equation.eval point) < prepared.clearance.margin := by
    rw [zero, show Fraction.abs (0 : Rational) = 0 by decide +kernel]
    exact prepared.clearance.positive
  let exactLocation := prepared.locateFace point inside zero
  let nearLocation := prepared.locateNearFace point inside small
  have common := SectionVolume.FiberLocation.sharedLinearPosition prepared.checkedFaces prepared.proper
    exactLocation.original nearLocation.original
  exact exactLocation.linearPosition_eq.symm.trans (common.trans
    (nearLocation.linearPosition_eq.trans
      (lifted.locateNearFace_linearPosition_atTime time lower upper spatial inside small)))

end FaceLift

namespace LocatedFace

variable {point : Fin 3 → Rational}

/-- The forward location recovers the exact clock of the original point on its lifted face. -/
public def clock (located : LocatedFace prepared point) : Rational :=
  located.original.tetrahedron.barycentric.mass located.original.readings.label true

/-- The exact point uses an interior clock of the original oriented fiber. -/
public theorem clock_inside (located : LocatedFace prepared point) :
    0 < located.clock ∧ located.clock < 1 :=
  ⟨located.original.mixed.2, located.original.mixed.clock_lt_one⟩

/-- Reading the recognized face at its recovered clock gives back the original spatial point. -/
public theorem clock_position (located : LocatedFace prepared point) :
    (located.lift.fiber.atTime located.clock located.clock_inside.1.le located.clock_inside.2.le).position
      located.lift.vertices = ⟨point 0, point 1, point 2⟩ := by
  let original := located.original
  let localPoint := original.tetrahedron.barycentric
  let vertices := (input.partition.leaves.get original.leaf).tetrahedronVertices original.tetrahedron.index
  let fiber := localPoint.fiber original.readings.label original.mixed
  have read (coordinate : Vector3 Rational → Rational) :
      (fiber.atTime located.clock located.clock_inside.1.le located.clock_inside.2.le).affine
          (fun vertex => coordinate (vertices vertex)) =
        localPoint.affine (fun vertex => coordinate (vertices vertex)) :=
    sumFin_congr (fun vertex => congrArg (fun weight => weight * coordinate (vertices vertex))
      (localPoint.fiber_atTime_weight original.readings.label original.mixed vertex))
  have exactPosition :
      (fiber.atTime located.clock located.clock_inside.1.le located.clock_inside.2.le).position vertices =
        localPoint.position vertices :=
    Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)
  have endpoints := located.fiber_positions_eq
  rw [located.lift.fiber.atTime_position, ← endpoints.1, ← endpoints.2, ← fiber.atTime_position]
  exact exactPosition.trans original.tetrahedron.readback

/-- The original level-set equation vanishes at the exact recovered clock of a rational zero. -/
public theorem clock_zero (located : LocatedFace prepared point) (zero : equation.eval point = 0) :
    located.lift.fiber.restrict located.lift.vertices (spatialEval equation) located.clock = 0 := by
  rw [located.lift.fiber.restrict_atTime _ _ _ located.clock_inside.1.le located.clock_inside.2.le,
    located.clock_position, spatialEval_coordinates, zero]

/-- One linear point represents at most one exact rational zero of the original equation.

Either original zero may be located on a different incident tetrahedron
or triangle. Equality is coordinatewise and uses the common oriented
endpoints and uniqueness of the original clock.
-/
public theorem point_eq_of_linearPosition_eq {other : Fin 3 → Rational}
    (first : LocatedFace prepared point) (last : LocatedFace prepared other)
    (firstZero : equation.eval point = 0) (lastZero : equation.eval other = 0)
    (same : prepared.linearPosition first.index first.coordinates.val =
      prepared.linearPosition last.index last.coordinates.val) (axis : Fin 3) : point axis = other axis := by
  have endpoints := first.lift.fiber_positions_eq_of_linearPosition_eq last.lift same
  have secondZero : first.lift.fiber.restrict first.lift.vertices (spatialEval equation) last.clock = 0 := by
    rw [first.lift.fiber.restrict_eq_affine, endpoints.1, endpoints.2,
      ← last.lift.fiber.restrict_eq_affine last.lift.vertices (spatialEval equation) last.clock]
    exact last.clock_zero lastZero
  have clocks := first.lift.clock_eq_of_zeros
    ⟨first.clock_inside.1.le, first.clock_inside.2.le⟩ ⟨last.clock_inside.1.le, last.clock_inside.2.le⟩
    (first.clock_zero firstZero) secondZero
  have coincides : (⟨point 0, point 1, point 2⟩ : Vector3 Rational) = ⟨other 0, other 1, other 2⟩ := by
    rw [← first.clock_position, ← last.clock_position,
      first.lift.fiber.atTime_position, last.lift.fiber.atTime_position, endpoints.1, endpoints.2, clocks]
  have read := congrArg (fun position => spatialCoordinate position axis) coincides
  rw [spatialCoordinate_assembled, spatialCoordinate_assembled] at read
  exact read

end LocatedFace

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
