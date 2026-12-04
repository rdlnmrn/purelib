module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.Bernstein.Seam
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation.Scale
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation.Variation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Tactic.Ring

/-!
# Quantitative boundary residual on opposite Bernstein sides

The same original period grid weights both admitted metrics. A rational
relative scale aligns the two ambient normals, with a separate finite
period payment for that rescaling. The common original boundary jet
converts these normal allowances to a signed geodesic error.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace

open Purelib.Approximation.Rational.Bernstein
open Triangle.Quadratic (edgeNormal edgePeriodNormal_eq_read)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {depth : Nat} {proposal : MeshProposal prepared.flat.source}

/-- Read a coordinate of the spatial vector scaled by the same rational factor. -/
private theorem coordinate_scale (factor : Rational) (vector : Vector3 Rational) (axis : Fin 3) :
    spatialCoordinate (vector.scale factor) axis = factor * spatialCoordinate vector axis := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases all axis with rfl | rfl | rfl <;> rfl

/-- A positive change of normal scale has the original finite determinant-density defect. -/
private theorem scaledRead_gap_le (grid : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (unit : domain.Contains 1) {first last factor : Rational}
    (firstInside : domain.Contains first) (lastInside : domain.Contains last) (factorPositive : 0 < factor)
    (same : first = factor ^ 2 * last) :
    Fraction.abs (factor * grid.read first - grid.read last) ≤
      (2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower)) *
        (factor * last)⁻¹ := by
  have paid := grid.density_scale_error domain positive unit lastInside firstInside factorPositive same
  have denominator : 0 < factor * last := Arithmetic.mul_pos_direct factorPositive (positive.trans_le lastInside.1)
  have factorization :
      grid.density first - factor * grid.density last =
        (factor * grid.read first - grid.read last) * (factor * last) := by
    unfold Quadrature.density
    rw (occs := .pos [1]) [same]
    ring1
  have original :
      factor * grid.read first - grid.read last =
        (grid.density first - factor * grid.density last) * (factor * last)⁻¹ := by
    rw [factorization, mul_assoc, Fraction.Field.mul_inv_cancel _ denominator.ne', mul_one]
  rw [original, abs_mul_direct, abs_of_nonnegative (Field.inv_pos_direct denominator).le]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Field.inv_pos_direct denominator).le

/-- The coordinate allowance from the three actual side-normal quadrances and their finite rescaling defect. -/
@[expose] public def edgePeriodNormalAllowance (grid : Quadrature) (domain : Interval.Bounds)
    (source target : Vector3 Rational) (factor : Rational) (axis : Fin 3) : Rational :=
  let aligned := target.scale factor
  let reciprocal := (domain.lower / 2)⁻¹
  reciprocal * Fraction.abs (spatialCoordinate source axis - spatialCoordinate aligned axis) +
    Fraction.abs (spatialCoordinate aligned axis) * reciprocal ^ 2 *
      Fraction.abs (source.quadrance - aligned.quadrance) +
    Fraction.abs (spatialCoordinate target axis) *
      ((2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower)) *
        (factor * target.quadrance)⁻¹)

/-- A shared period grid bounds the discrepancy of two actual side normals after a positive rational alignment.

The first term pays the original ambient coordinate gap after scaling
the second normal. The second pays the change of the associated squared
norms. The final term is the finite quarter-grid defect of the positive
rescaling, using those same determinants.
-/
public theorem edgePeriodNormal_gap_le (first last : Triangle.Quadratic) (grid : Quadrature)
    (firstSide lastSide : Fin 3) (firstClock lastClock : Rational)
    (domain : Interval.Bounds) (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (factor : Rational) (factorPositive : 0 < factor)
    (firstInside : domain.Contains (edgeNormal first firstSide firstClock).quadrance)
    (lastInside : domain.Contains (edgeNormal last lastSide lastClock).quadrance)
    (alignedInside : domain.Contains (((edgeNormal last lastSide lastClock).scale factor).quadrance))
    (axis : Fin 3) :
    let source := edgeNormal first firstSide firstClock
    let target := edgeNormal last lastSide lastClock
    Fraction.abs (spatialCoordinate (first.edgePeriodNormal grid firstSide firstClock) axis -
        spatialCoordinate (last.edgePeriodNormal grid lastSide lastClock) axis) ≤
      edgePeriodNormalAllowance grid domain source target factor axis := by
  dsimp only [edgePeriodNormalAllowance]
  let source := edgeNormal first firstSide firstClock
  let target := edgeNormal last lastSide lastClock
  let aligned := target.scale factor
  let a := spatialCoordinate source axis
  let b := spatialCoordinate target axis
  let c := spatialCoordinate aligned axis
  let p := grid.read source.quadrance
  let q := grid.read target.quadrance
  let r := grid.read aligned.quadrance
  have aPaid := grid.abs_read_le positive unit.1 firstInside.1
  have rPaid := grid.read_secant positive unit.1 firstInside.1 alignedInside.1
  have alignment : c = factor * b := coordinate_scale factor target axis
  have square : aligned.quadrance = factor ^ 2 * target.quadrance := Vector3.quadrance_scale factor target
  have clockPaid := scaledRead_gap_le grid domain positive unit alignedInside lastInside factorPositive square
  rw [edgePeriodNormal_eq_read first grid firstSide firstClock (positive.trans_le firstInside.1),
    edgePeriodNormal_eq_read last grid lastSide lastClock (positive.trans_le lastInside.1),
    coordinate_scale, coordinate_scale]
  change Fraction.abs (p * a - q * b) ≤ _
  have split : p * a - q * b = (p * (a - c) + c * (p - r)) + b * (factor * r - q) := by
    rw [alignment]
    ring1
  rw [split]
  refine (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ((abs_add_le_direct _ _).trans ?_) ?_)
  · rw [abs_mul_direct, abs_mul_direct]
    apply Arithmetic.add_le_add_direct
    · exact Arithmetic.mul_le_mul_of_nonneg_right_direct aPaid (Arithmetic.abs_nonneg_direct _)
    · have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct rPaid (Arithmetic.abs_nonneg_direct c)
      exact paid.trans_eq (by ring1)
  · rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct clockPaid (Arithmetic.abs_nonneg_direct b)

/-- Bound the exact common-jet geodesic residual using the three weighted-normal coordinate allowances.

The original ambient turning numerator and squared speed come from
the retained first side, and the unit quarter of the original grid is
the single calibration for both directed readings.
-/
public theorem mate_geodesicCoefficient_calibrated_abs_le (mesh : SectionMesh proposal)
    (original paired : Corner mesh.owner) (matched : mesh.manifold.incidence.mate original = some paired)
    (left : BernsteinFace prepared original.face depth) (right : BernsteinFace prepared paired.face depth)
    {leftPartials : Field.Expressions left.controls.metric} {rightPartials : Field.Expressions right.controls.metric}
    (leftConnection : Connection.Expressions left.controls.metric leftPartials)
    (rightConnection : Connection.Expressions right.controls.metric rightPartials)
    (grid : Quadrature) (clock : Rational)
    (leftAdmitted : left.controls.metric.Admitted (Triangle.parameters.edge original.position clock))
    (rightAdmitted : right.controls.metric.Admitted (Triangle.parameters.edge paired.position (1 - clock)))
    (allowance : Fin 3 → Rational)
    (paid : ∀ axis,
      Fraction.abs (spatialCoordinate (left.controls.edgePeriodNormal grid original.position clock) axis -
        spatialCoordinate (right.controls.edgePeriodNormal grid paired.position (1 - clock)) axis) ≤ allowance axis) :
    let triangle := Triangle.parameters
    let velocity := left.controls.velocityOnEdge original.position clock
    let turning := velocity.cross (left.controls.accelerationOnEdge original.position)
    Fraction.abs ((triangle.edgeGeodesicCoefficient leftConnection grid original.position clock +
      triangle.edgeGeodesicCoefficient rightConnection grid paired.position (1 - clock)) / grid.read 1) ≤
      ((allowance 0 * Fraction.abs turning.t + allowance 1 * Fraction.abs turning.r) +
        allowance 2 * Fraction.abs turning.s) / velocity.quadrance / grid.read 1 := by
  dsimp only
  rw [mate_geodesicCoefficient_add mesh original paired matched left right leftConnection rightConnection
    grid clock leftAdmitted rightAdmitted]
  let velocity := left.controls.velocityOnEdge original.position clock
  let turning := velocity.cross (left.controls.accelerationOnEdge original.position)
  let first := left.controls.edgePeriodNormal grid original.position clock
  let last := right.controls.edgePeriodNormal grid paired.position (1 - clock)
  have speedPositive := (left.controls.metric.formAt (Triangle.parameters.edge original.position clock)).quadrance_pos
    ⟨leftAdmitted.2.1, leftAdmitted.2.2⟩ (Triangle.parameters.edgeDirection original.position)
    (Triangle.parameters.edgeDirection_ne_zero original.position)
  rw [left.controls.edge_quadrance] at speedPositive
  have quarterPositive : 0 < grid.read 1 := lt_of_lt_of_le (by decide +kernel) grid.one_le_read_one
  have reciprocalNonnegative : 0 ≤ velocity.quadrance⁻¹ := (Field.inv_pos_direct speedPositive).le
  change Fraction.abs ((first.sub last).dot turning / velocity.quadrance / grid.read 1) ≤ _
  repeat rw [Fraction.Field.div_eq_mul_inv_direct]
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative reciprocalNonnegative,
    abs_of_nonnegative (Field.inv_pos_direct quarterPositive).le]
  apply Arithmetic.mul_le_mul_of_nonneg_right_direct _ (Field.inv_pos_direct quarterPositive).le
  apply Arithmetic.mul_le_mul_of_nonneg_right_direct _ reciprocalNonnegative
  dsimp only [Vector3.dot, Vector3.sub]
  refine (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ((abs_add_le_direct _ _).trans ?_) ?_)
  · rw [abs_mul_direct, abs_mul_direct]
    exact Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (paid 0) (Arithmetic.abs_nonneg_direct _))
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (paid 1) (Arithmetic.abs_nonneg_direct _))
  · rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct (paid 2) (Arithmetic.abs_nonneg_direct _)

/-- Enclose the three actual squared norms and the unit reference in a common finite parameter band. -/
public def edgeNormalBand (first last : Vector3 Rational) (factor : Rational) : Interval.Bounds :=
  let source := first.quadrance
  let target := last.quadrance
  let aligned := (last.scale factor).quadrance
  ⟨min 1 (min source (min target aligned)), max 1 (max source (max target aligned)),
    (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩

/-- The actual norm band contains all its original inputs. -/
private theorem edgeNormalBand_contains (first last : Vector3 Rational) (factor : Rational) :
    let band := edgeNormalBand first last factor
    band.Contains 1 ∧ band.Contains first.quadrance ∧ band.Contains last.quadrance ∧
      band.Contains (last.scale factor).quadrance := by
  unfold edgeNormalBand
  exact ⟨⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩,
    ⟨(Basic.min_le_right _ _).trans (Basic.min_le_left _ _),
      (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)⟩,
    ⟨(Basic.min_le_right _ _).trans ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _)),
      (Basic.le_max_left _ _).trans ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _))⟩,
    ⟨(Basic.min_le_right _ _).trans ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _)),
      (Basic.le_max_right _ _).trans ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _))⟩⟩

/-- The band lower endpoint is strictly positive for two admitted charts and a positive alignment. -/
private theorem edgeNormalBand_positive (first last : Vector3 Rational) (factor : Rational)
    (sourcePositive : 0 < first.quadrance) (targetPositive : 0 < last.quadrance)
    (factorPositive : 0 < factor) : 0 < (edgeNormalBand first last factor).lower := by
  have aligned : 0 < (last.scale factor).quadrance := by
    rw [Vector3.quadrance_scale]
    exact Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct factorPositive 2) targetPositive
  exact Basic.lt_min (by decide +kernel) (Basic.lt_min sourcePositive (Basic.lt_min targetPositive aligned))

/-- Read the actual paid residual of one original mate with the band computed from its own normals.

Both charts and their admission proofs remain original. The factor
aligns the normal scales, and every allowance is computed from their
actual jets and the one retained period grid.
-/
public theorem mate_geodesicCoefficient_abs_le_aligned (mesh : SectionMesh proposal)
    (original paired : Corner mesh.owner) (matched : mesh.manifold.incidence.mate original = some paired)
    (left : BernsteinFace prepared original.face depth) (right : BernsteinFace prepared paired.face depth)
    {leftPartials : Field.Expressions left.controls.metric} {rightPartials : Field.Expressions right.controls.metric}
    (leftConnection : Connection.Expressions left.controls.metric leftPartials)
    (rightConnection : Connection.Expressions right.controls.metric rightPartials)
    (grid : Quadrature) (clock : Rational)
    (leftAdmitted : left.controls.metric.Admitted (Triangle.parameters.edge original.position clock))
    (rightAdmitted : right.controls.metric.Admitted (Triangle.parameters.edge paired.position (1 - clock)))
    (factor : Rational) (positive : 0 < factor) :
    let triangle := Triangle.parameters
    let velocity := left.controls.velocityOnEdge original.position clock
    let turning := velocity.cross (left.controls.accelerationOnEdge original.position)
    let first := left.controls.edgeNormal original.position clock
    let last := right.controls.edgeNormal paired.position (1 - clock)
    let band := edgeNormalBand first last factor
    let allowance := edgePeriodNormalAllowance grid band first last factor
    Fraction.abs ((triangle.edgeGeodesicCoefficient leftConnection grid original.position clock +
      triangle.edgeGeodesicCoefficient rightConnection grid paired.position (1 - clock)) / grid.read 1) ≤
      ((allowance 0 * Fraction.abs turning.t + allowance 1 * Fraction.abs turning.r) +
        allowance 2 * Fraction.abs turning.s) / velocity.quadrance / grid.read 1 := by
  dsimp only
  let source := left.controls.edgeNormal original.position clock
  let target := right.controls.edgeNormal paired.position (1 - clock)
  let band := edgeNormalBand source target factor
  have firstPositive : 0 < source.quadrance :=
    (left.controls.edgeNormal_quadrance original.position clock).symm ▸ leftAdmitted.2.2
  have lastPositive : 0 < target.quadrance :=
    (right.controls.edgeNormal_quadrance paired.position (1 - clock)).symm ▸ rightAdmitted.2.2
  have floor := edgeNormalBand_positive source target factor firstPositive lastPositive positive
  obtain ⟨unit, firstInside, lastInside, alignedInside⟩ := edgeNormalBand_contains source target factor
  exact mate_geodesicCoefficient_calibrated_abs_le mesh original paired matched left right
    leftConnection rightConnection grid clock leftAdmitted rightAdmitted
    (edgePeriodNormalAllowance grid band source target factor)
    (edgePeriodNormal_gap_le left.controls right.controls grid original.position paired.position clock (1 - clock)
      band floor unit factor positive firstInside lastInside alignedInside)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace
