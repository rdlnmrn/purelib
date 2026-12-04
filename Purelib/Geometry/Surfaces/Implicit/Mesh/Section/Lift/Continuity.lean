module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Refinement
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Lift
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Spatial
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Clock
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison
import Purelib.Tactic.Ring

/-! # Spatial continuity of original lifted samples across the checked linear section -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat
open Bounds.Abs (abs_mul_direct abs_sq_direct)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (FiberLocation)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face other : Fin prepared.flat.faceCount} {weights others : Fin 3 → Rational}

/-- Place the original affine section point in its own retained tetrahedral crossing. -/
@[expose] public def linearLocation (lifted : FaceLift prepared face weights) :
    FiberLocation prepared.sections (spatialCoordinate (prepared.linearPosition face weights)) :=
  let position := prepared.linearPosition face weights
  let represented : position = ⟨spatialCoordinate position 0, spatialCoordinate position 1,
    spatialCoordinate position 2⟩ := by cases position; rfl
  ⟨divNat lifted.cell, ⟨modNat lifted.cell, lifted.point, lifted.linearPosition_eq.trans represented⟩, lifted.retained⟩

/-- This retained source location has zero affine interpolant. -/
public theorem linearLocation_zero (lifted : FaceLift prepared face weights) :
    prepared.sections.affineValue ⟨lifted.linearLocation.leaf, lifted.linearLocation.tetrahedron⟩ = 0 :=
  lifted.linearZero

/-- Sampling the original placed affine point reads precisely the lift's original cached spatial sample. -/
public theorem linearLocation_sample (lifted : FaceLift prepared face weights) (depth : Nat) (axis : Fin 3) :
    lifted.linearLocation.lowerSample depth axis = (lifted.crossingSample depth).point axis := by
  let sample := lifted.crossingSample depth
  let values := (input.partition.leaves.get (divNat lifted.cell)).tetrahedronCoordinate (modNat lifted.cell) axis
  rw [lifted.linearLocation.lowerSample_eq depth axis]
  change (lifted.admitted.lowerSample lifted.point lifted.mixed depth).affine values = sample.point axis
  rw [lifted.admitted.lowerSample_affine, sample.point_eq, sample.barycentric_eq,
    lifted.fiber.atTime_affine _ sample.clock.1 sample.clock.2, sample.bracket_eq, lifted.crossing_eq]

/-- A short ambient segment between any two linear mesh points pays the true movement of their root samples.

The two supplied lifts may belong to different original triangles or
tetrahedra. The affine interpolant budget certifies a collar along the
whole segment. Its ordered clipped pieces pay the shared lift estimate.
-/
public theorem sampleDistance (first : FaceLift prepared face weights) (last : FaceLift prepared other others)
    (gap : Rational) (gapNonneg : 0 ≤ gap)
    (close : ∀ axis, Fraction.abs (spatialCoordinate (prepared.linearPosition other others) axis -
      spatialCoordinate (prepared.linearPosition face weights) axis) ≤ gap)
    (small : prepared.sections.affineGapRate * gap ≤ prepared.clearance.margin / 2)
    (depth : Nat) (axis : Fin 3) :
    Fraction.abs ((first.crossingSample depth).point axis - (last.crossingSample depth).point axis) ≤
      prepared.sections.liftGapRate prepared.clearance axis * gap +
        (1 / 2 : Rational) ^ depth * prepared.sections.liftDepthRate axis := by
  let start := spatialCoordinate (prepared.linearPosition face weights)
  let finish := spatialCoordinate (prepared.linearPosition other others)
  let source := first.linearLocation
  let target := last.linearLocation
  let domain : Interval := ⟨0, 1, by decide +kernel⟩
  let split := input.partition.splitSegment prepared.proper start finish source.insideBox target.insideBox
    domain (by decide +kernel) ⟨Basic.le_refl _, Basic.le_refl _⟩
  have atStart (axis : Fin 3) : start axis = Box.segmentPoint start finish domain.lower axis := by
    change start axis = start axis + (finish axis - start axis) * 0
    ring1
  have atFinish (axis : Fin 3) : finish axis = Box.segmentPoint start finish domain.upper axis := by
    change finish axis = start axis + (finish axis - start axis) * 1
    ring1
  have covered (time : Rational) (inside : domain.Contains time)
      (location : Tetrahedra.Location input.partition (Box.segmentPoint start finish time)) :
      Fraction.abs (prepared.sections.affineValue location) ≤ prepared.clearance.margin / 2 :=
    (prepared.sections.segment_affineCover prepared.checkedFaces prepared.proper source.insideBox target.insideBox
      ⟨source.leaf, source.tetrahedron⟩ first.linearLocation_zero gap gapNonneg close
      time inside.1 inside.2 location).trans small
  have distance := prepared.sections.segment_liftDistance prepared.sectionsReady prepared.proper prepared.clearance
    prepared.checkedFaces split source.insideBox target.insideBox ⟨Basic.le_refl _, Basic.le_refl _⟩ covered
    (source.ofEqualCoordinates atStart) (target.ofEqualCoordinates atFinish) gap gapNonneg close depth axis
  have width : domain.width = 1 := by decide +kernel
  rw [FiberLocation.ofEqualCoordinates_lowerSample, FiberLocation.ofEqualCoordinates_lowerSample, width, one_mul]
    at distance
  change Fraction.abs (first.linearLocation.lowerSample depth axis - last.linearLocation.lowerSample depth axis) ≤ _
    at distance
  rw [first.linearLocation_sample, last.linearLocation_sample] at distance
  exact distance

/-- Increasing the depth on one original fiber stays within its ambient axis width times the old clock uncertainty. -/
public theorem CrossingSample.refinementDistance {lifted : FaceLift prepared face weights}
    {earlier later : Nat} (first : lifted.CrossingSample earlier) (last : lifted.CrossingSample later)
    (ordered : earlier ≤ later) (axis : Fin 3) :
    Fraction.abs (last.point axis - first.point axis) ≤ (1 / 2 : Rational) ^ earlier * (box.axis axis).width := by
  have clock := first.clock_gap_sq_le last ordered
  rw [lifted.clock_width, one_pow, quarterRadius_eq_mul_pow, one_mul, ← Dyadic.half_pow_sq,
    ← abs_sq_direct] at clock
  have clockPaid := Arithmetic.nonnegative_le_of_sq_le_sq (Arithmetic.pow_nonneg_direct (by decide +kernel) _) clock
  let child := input.partition.leaves.get (divNat lifted.cell)
  let index := modNat lifted.cell
  have span := (child.axis axis).abs_sub_le_width (child.tetrahedron_contains index lifted.fiber.last axis)
    (child.tetrahedron_contains index lifted.fiber.first axis)
  have same : Fraction.abs (fiberDisplacement lifted.fiber lifted.vertices axis) ≤ (child.axis axis).width := by
    rw [fiberDisplacement_original]
    exact span
  have refined := input.partition.leaf_refines (List.getElem_mem (divNat lifted.cell).isLt) axis
  have width := Arithmetic.sub_le_sub_direct refined.2 refined.1
  rw [first.point_gap_eq last axis, abs_mul_direct]
  exact Arithmetic.mul_le_mul_direct clockPaid (same.trans width) (Arithmetic.abs_nonneg_direct _)
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.LocatedFace

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {point : Fin 3 → Rational}

/-- The raw ambient point and its retained root sample differ by its residual and actual bracket-width allowances.

The retained local clock floor is bounded below by the checked original
partition floor. The original box bounds every coordinate span.
-/
public theorem observationGap_le_halfPower (located : LocatedFace prepared point)
    (residual : Rational) (small : Fraction.abs (equation.eval point) ≤ residual)
    (floor depth : Nat) (sufficient : floor ≤ depth) (axis : Fin 3) :
    Fraction.abs (point axis - (located.lift.crossingSample depth).point axis) ≤
      ((1 / 2 : Rational) ^ floor + residual / prepared.sections.clockFloor) * (box.axis axis).width := by
  let sample := located.lift.crossingSample depth
  have sameInterval := (located.refined_bracket_agrees depth).1.trans
    (congrArg Bracket.interval sample.bracket_eq).symm
  have distance := located.sample_gap residual small depth axis
  dsimp only at sameInterval distance
  rw [sameInterval] at distance
  have clock := sample.width_le_halfPower floor sufficient
  let common := prepared.sections.clockFloor
  have commonPos : 0 < common := prepared.sections.clockFloor_pos prepared.sectionsReady
  have residualNonneg : 0 ≤ residual := (Arithmetic.abs_nonneg_direct _).trans small
  have quotient : residual / located.original.attempt.clockFloor ≤ residual / common :=
    Field.div_le_div_of_nonneg_left_direct residualNonneg commonPos located.original.clockFloor_ge
  have budgetNonneg : 0 ≤ (1 / 2 : Rational) ^ floor + residual / common :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le (Arithmetic.add_le_add_direct
      (Arithmetic.pow_nonneg_direct (by decide +kernel) _) (Field.div_nonneg_direct residualNonneg commonPos.le))
  let child := input.partition.leaves.get located.original.leaf
  have refined := input.partition.leaf_refines (List.getElem_mem located.original.leaf.isLt) axis
  have width : (child.axis axis).width ≤ (box.axis axis).width := Arithmetic.sub_le_sub_direct refined.2 refined.1
  change Fraction.abs (point axis - sample.point axis) ≤ _
  rw [sample.sample_eq axis]
  exact distance.trans (Arithmetic.mul_le_mul_direct (Arithmetic.add_le_add_direct clock quotient) width
    (child.axis axis).width_nonneg budgetNonneg)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.LocatedFace
