module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Crossing
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Frame
import Purelib.Geometry.Plane.Metric.Bounds
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Affine corner scans and uniform angular bounds for the original sewn boundary -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.Integration.Partition renaming Interval → ClockInterval
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {accepted : prepared.Accepted}

/-- An actual native side scan excludes zero in that side's defined physical velocity. -/
private theorem sideRay_nonzero {corner : Corner layout.triangulation} (jet : EdgeJet layout corner)
    (scan : Comparison jet.tangentSource.edge 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩ : Pair Rational 1) ≠ 0 := by
  have defined := jet.first.tangentCurve_defined time (jet.defined time lower upper)
  have inside : jet.tangentSource.edge.start ≤ time ∧ time ≤ jet.tangentSource.edge.stop :=
    ⟨jet.tangentSource.edge_start.symm ▸ lower, jet.tangentSource.edge_stop.symm ▸ upper⟩
  have original := jet.tangentSource.point_nonzero_of_comparison 1 scan time inside defined
  rw [jet.first.tangentCurve_point] at original
  intro vanished
  exact original (Purelib.Data.Gaussian.Basic.ext
    (congrArg Pair.re vanished) (congrArg Pair.im vanished))

/-- The same two adjoining native side scans supply the nonzero original corner tangents. -/
public theorem cornerRays_nonzero (saved : BoundaryJets prepared accepted)
    (index : Fin layout.triangulation.boundary.length)
    (sides : ∀ index : Fin layout.triangulation.boundary.length,
      Comparison (saved.edges.get index).tangentSource.edge 1) :
    (⟨(saved.incomingRay index).x, (saved.incomingRay index).y⟩ : Pair Rational 1) ≠ 0 ∧
      (⟨(saved.outgoingRay index).x, (saved.outgoingRay index).y⟩ : Pair Rational 1) ≠ 0 :=
  let next := saved.boundary.traversal.forward index
  ⟨sideRay_nonzero (saved.edges.get index) (sides index) 1 (by decide +kernel) (by decide +kernel),
    sideRay_nonzero (saved.edges.get next) (sides next) 0 (by decide +kernel) (by decide +kernel)⟩

/-- Scan the exact original corner when both boundary rays are nonzero and the corner is non-antipodal.

The scan consumes the actual incoming and outgoing tangent lengths. Its
existing affine segment constructor uses either the original determinant
or a strictly signed pivot for a straight joint.
-/
public def nativeCornerScan (saved : BoundaryJets prepared accepted)
    (index : Fin layout.triangulation.boundary.length)
    (firstNonzero : (⟨(saved.incomingRay index).x, (saved.incomingRay index).y⟩ : Pair Rational 1) ≠ 0)
    (lastNonzero : (⟨(saved.outgoingRay index).x, (saved.outgoingRay index).y⟩ : Pair Rational 1) ≠ 0)
    (noReversal : (Direction.ofPair _ firstNonzero).opposite ≠ Direction.ofPair _ lastNonzero) :
    Comparison (saved.nativeCornerEdge index) 1 :=
  Comparison.ofNonoppositeRays (by decide +kernel) _ _ firstNonzero lastNonzero noReversal

/-- Polynomial row readings are the coordinate projections of a triangular pair reading. -/
private theorem triangularRows {original image : PolynomialEdge} (first mixed last time : Rational)
    (read : Path.value image 1 time = ⟨first * (Path.value original 1 time).re +
      mixed * (Path.value original 1 time).im, last * (Path.value original 1 time).im⟩) :
    image.realPart.eval time = first * original.realPart.eval time + mixed * original.imagPart.eval time ∧
      image.imagPart.eval time = 0 * original.realPart.eval time + last * original.imagPart.eval time := by
  refine ⟨congrArg (fun value : Pair Rational 1 => value.re) read, ?_⟩
  rw [Fraction.Field.zero_mul_direct, Fraction.Field.zero_add]
  exact congrArg (fun value : Pair Rational 1 => value.im) read

/-- The actual calibrated corner scan inherits clearance from its same native affine corner.

The exact coframe at the original joint is invertible by its two positive
diagonal entries. The target scanner uses the calibrated corner's own
cleared polynomials and unit-clock endpoints.
-/
public def calibratedCornerScan (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length)
    (admitted : metric.Admitted (saved.cornerPoint index))
    (native : Comparison (saved.nativeCornerEdge index) 1) :
    Comparison (saved.calibratedCornerSource metric grid index).edge 1 := by
  let form := metric.formAt (saved.cornerPoint index)
  let scale := grid.density form.determinant / grid.read 1
  let matrix : Matrix Rational := ⟨form.matrix.a, form.matrix.b, 0, scale⟩
  let image := saved.calibratedCornerSource metric grid index
  have invertible : matrix.determinant ≠ 0 :=
    ((Arithmetic.mul_pos_direct admitted.2.1 (Gram.calibratedScale_positive grid admitted.2.2)).trans_eq
      (by dsimp only [matrix, Matrix.determinant]; ring1)).ne'
  have unit := saved.nativeCorner_unit index native
  have rows (time : Rational) :
      image.edge.realPart.eval time = matrix.a * (saved.nativeCornerEdge index).realPart.eval time +
        matrix.b * (saved.nativeCornerEdge index).imagPart.eval time ∧
      image.edge.imagPart.eval time = matrix.c * (saved.nativeCornerEdge index).realPart.eval time +
        matrix.d * (saved.nativeCornerEdge index).imagPart.eval time :=
    triangularRows form.matrix.a form.matrix.b scale time (saved.calibratedCorner_value metric grid index time)
  refine native.compareLinearImageOfValues matrix invertible image.edge (unit.1.trans image.edge_start.symm)
    (unit.2.trans image.edge_stop.symm) (fun time _ => (rows time).1) (fun time _ => (rows time).2) ?_
  rw [unit.1, unit.2]
  decide +kernel

/-- The retained original affine corner has a positive metric norm floor derived from its native scanner.

The trace inequality converts the scanner's Euclidean squared-coordinate
floor to the original Gram quadrance at the physical joint.
-/
public def nativeCornerQuadranceFloor (saved : BoundaryJets prepared accepted)
    (metric : Field) (index : Fin layout.triangulation.boundary.length)
    (native : Comparison (saved.nativeCornerEdge index) 1) : Rational :=
  let form := metric.formAt (saved.cornerPoint index)
  form.determinant * native.retained_clearance.bound / form.trace

/-- Metric admission makes the original corner's retained quadrance floor strictly positive. -/
public theorem nativeCornerQuadranceFloor_positive (saved : BoundaryJets prepared accepted)
    (metric : Field) (index : Fin layout.triangulation.boundary.length)
    (admitted : metric.Admitted (saved.cornerPoint index))
    (native : Comparison (saved.nativeCornerEdge index) 1) :
    0 < saved.nativeCornerQuadranceFloor metric index native :=
  Field.div_pos_direct (Arithmetic.mul_pos_direct admitted.2.2 native.retained_clearance.positive)
    ((metric.formAt (saved.cornerPoint index)).trace_pos admitted.2)

/-- A retained Euclidean floor converts to a Gram quadrance floor by the original trace inequality. -/
private theorem metricFloor_le (form : Gram Rational) (positive : form.Positive) (point : Point Rational)
    (floor : Rational) (bound : floor ≤ point.x ^ 2 + point.y ^ 2) :
    form.determinant * floor / form.trace ≤ form.quadrance point := by
  have scaled := (Arithmetic.mul_le_mul_of_nonneg_left_direct bound positive.2.le).trans
    (form.determinant_squares_le_trace_quadrance point)
  exact (Field.div_le_iff_pos (form.trace_pos positive)).mpr (scaled.trans_eq (Fraction.Field.mul_comm _ _))

/-- The exact native path value transfers its scanner's squared-coordinate floor to that point. -/
private theorem pathFloor_le {edge : PolynomialEdge} (native : Comparison edge 1) (point : Point Rational)
    (time : Rational) (inside : native.interval.Contains time)
    (read : Path.value edge 1 time = ⟨point.x, point.y⟩) :
    native.retained_clearance.bound ≤ point.x ^ 2 + point.y ^ 2 := by
  have traced := native.retained_clearance.lower time inside
  change native.retained_clearance.bound ≤ (Path.value edge 1 time).re ^ 2 + (Path.value edge 1 time).im ^ 2 at traced
  rw [read] at traced
  exact traced

/-- The original corner quadrance stays between its retained scanner floor and the sum of its endpoint quadrances.

The bounds apply on the full native unit clock of the genuine affine
corner, including corners where the two tangent directions agree.
-/
public theorem nativeCornerQuadrance_bounds (saved : BoundaryJets prepared accepted)
    (metric : Field) (index : Fin layout.triangulation.boundary.length)
    (admitted : metric.Admitted (saved.cornerPoint index))
    (native : Comparison (saved.nativeCornerEdge index) 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let form := metric.formAt (saved.cornerPoint index)
    let first := saved.incomingRay index
    let last := saved.outgoingRay index
    let point := affineCombination (1 - time) first time last
    saved.nativeCornerQuadranceFloor metric index native ≤ form.quadrance point ∧
      form.quadrance point ≤ form.quadrance first + form.quadrance last := by
  let form := metric.formAt (saved.cornerPoint index)
  let first := saved.incomingRay index
  let last := saved.outgoingRay index
  let point := affineCombination (1 - time) first time last
  have unit := saved.nativeCorner_unit index native
  have inside : native.interval.Contains time := ⟨unit.1.symm ▸ lower, unit.2.symm ▸ upper⟩
  refine ⟨?_, form.quadrance_affine_upper admitted.2 first last time ⟨lower, upper⟩⟩
  have actual : native.retained_clearance.bound ≤ point.x ^ 2 + point.y ^ 2 :=
    pathFloor_le native point time inside (saved.nativeCorner_value index time)
  exact metricFloor_le form admitted.2 point native.retained_clearance.bound actual

/-- The actual calibrated corner position has the scanner's norm floor and an endpoint norm ceiling.

The two bounds hold on the whole unit clock. Unit denominator clearing
identifies the scanned polynomial values with the original framed positions.
-/
public theorem calibratedCornerNorm_bounds (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length)
    (framed : Comparison (saved.calibratedCornerSource metric grid index).edge 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let form := metric.formAt (saved.cornerPoint index)
    let source := saved.calibratedCornerSource metric grid index
    let first := form.calibratedDirection grid ⟨1, 0⟩ (saved.incomingRay index)
    let last := form.calibratedDirection grid ⟨1, 0⟩ (saved.outgoingRay index)
    framed.retained_clearance.bound ≤ (source.position 1 time).norm ∧
      (source.position 1 time).norm ≤ first.norm + last.norm := by
  let form := metric.formAt (saved.cornerPoint index)
  let source := saved.calibratedCornerSource metric grid index
  let first := form.calibratedDirection grid ⟨1, 0⟩ (saved.incomingRay index)
  let last := form.calibratedDirection grid ⟨1, 0⟩ (saved.outgoingRay index)
  let reading := source.position 1 time
  let point : Point Rational := ⟨reading.re, reading.im⟩
  have unit := Boundary.comparison_unit source framed
  have inside : framed.interval.Contains time := ⟨unit.1.symm ▸ lower, unit.2.symm ▸ upper⟩
  have readingActual : Path.value source.edge 1 time = ⟨point.x, point.y⟩ :=
    saved.calibratedCorner_position_value metric grid index time
  have affine : reading = Pair.scale (1 - time) first + Pair.scale time last :=
    (saved.calibratedCornerSource_jet metric grid index time).1.trans
      (form.calibratedDirection_affine grid ⟨1, 0⟩ (saved.incomingRay index) (saved.outgoingRay index) (1 - time) time)
  have normRead (pair : Pair Rational 1) : pair.re ^ 2 + pair.im ^ 2 = pair.norm := by
    dsimp only [Pair.norm]
    ring1
  refine ⟨(pathFloor_le framed point time inside readingActual).trans_eq (normRead reading), ?_⟩
  change reading.norm ≤ first.norm + last.norm
  rw [affine]
  exact Pair.norm_affine_le_endpoints (by decide +kernel) first last time lower upper

/-- The magnitude of the original affine corner's constant determinant divided by its metric floor. -/
public def cornerAngularUpper (saved : BoundaryJets prepared accepted)
    (metric : Field) (index : Fin layout.triangulation.boundary.length)
    (native : Comparison (saved.nativeCornerEdge index) 1) : Rational :=
  Fraction.abs (positionDeterminant (saved.incomingRay index) (saved.outgoingRay index)) /
    saved.nativeCornerQuadranceFloor metric index native

/-- The uniform bound uses the affine determinant and quadrance of the exact original corner. -/
public theorem cornerTurningForm_le (saved : BoundaryJets prepared accepted)
    (metric : Field) (index : Fin layout.triangulation.boundary.length)
    (admitted : metric.Admitted (saved.cornerPoint index))
    (native : Comparison (saved.nativeCornerEdge index) 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let form := metric.formAt (saved.cornerPoint index)
    let first := saved.incomingRay index
    let last := saved.outgoingRay index
    let point := affineCombination (1 - time) first time last
    let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
    Fraction.abs (form.turningForm point derivative) ≤ saved.cornerAngularUpper metric index native := by
  let form := metric.formAt (saved.cornerPoint index)
  let first := saved.incomingRay index
  let last := saved.outgoingRay index
  let point := affineCombination (1 - time) first time last
  let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
  let area := positionDeterminant first last
  let floor := saved.nativeCornerQuadranceFloor metric index native
  have positive := saved.nativeCornerQuadranceFloor_positive metric index admitted native
  have floorBound := (saved.nativeCornerQuadrance_bounds metric index admitted native time lower upper).1
  have determinant : positionDeterminant point derivative = area := by
    dsimp only [point, derivative, area, affineCombination, positionDeterminant]
    ring1
  change Fraction.abs (positionDeterminant point derivative / form.quadrance point) ≤ Fraction.abs area / floor
  rw [determinant, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct (positive.trans_le floorBound)).le]
  exact Field.div_le_div_of_nonneg_left_direct (Arithmetic.abs_nonneg_direct area) positive floorBound

/-- The stage-independent original corner rate pays its calibrated coefficient discrepancy. -/
public def cornerAngularBudget (saved : BoundaryJets prepared accepted)
    (metric : Field) (domain : Interval.Bounds) (index : Fin layout.triangulation.boundary.length)
    (native : Comparison (saved.nativeCornerEdge index) 1) : Rational :=
  saved.cornerAngularUpper metric index native * Quadrature.squareScale domain domain.lower * (2 * (1 + domain.upper))

/-- A positive determinant interval gives a nonnegative full corner comparison rate. -/
public theorem cornerAngularBudget_nonnegative (saved : BoundaryJets prepared accepted)
    (metric : Field) (domain : Interval.Bounds) (domainPositive : 0 < domain.lower)
    (index : Fin layout.triangulation.boundary.length) (admitted : metric.Admitted (saved.cornerPoint index))
    (native : Comparison (saved.nativeCornerEdge index) 1) :
    0 ≤ saved.cornerAngularBudget metric domain index native := by
  have ceiling := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (by decide +kernel : (0 : Rational) < 1) (domainPositive.trans_le domain.valid).le
  have floor := saved.nativeCornerQuadranceFloor_positive metric index admitted native
  have rate := Field.div_nonneg_direct (Arithmetic.abs_nonneg_direct
    (positionDeterminant (saved.incomingRay index) (saved.outgoingRay index))) floor.le
  exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct rate
    (Quadrature.squareScale_nonnegative domain domainPositive (Basic.le_refl _)))
    (Arithmetic.mul_nonneg_direct (by decide +kernel) ceiling.le)

/-- Every rational corner tag is paid by the same original determinant, quadrance and period budget.

The raw intrinsic corner and the sampled framed rate use the identical
original corner rays. The complete unit-clock native clearance is shared
at every rational tag and the period grid enters only through its stage rate.
-/
public theorem calibratedCornerSource_uniform_error_le (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (admitted : metric.Admitted (saved.cornerPoint index))
    (covered : domain.Contains (metric.formAt (saved.cornerPoint index)).determinant)
    (native : Comparison (saved.nativeCornerEdge index) 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Fraction.abs (((saved.calibratedCornerSource metric grid index).turningCoefficient 1 time).re -
      saved.cornerCoefficient metric grid index time / grid.read 1) ≤
      (1 / 2 : Rational) ^ grid.depth * saved.cornerAngularBudget metric domain index native := by
  let form := metric.formAt (saved.cornerPoint index)
  let first := saved.incomingRay index
  let last := saved.outgoingRay index
  let point := affineCombination (1 - time) first time last
  let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
  let width := (1 / 2 : Rational) ^ grid.depth
  let square := Quadrature.squareScale domain domain.lower
  let ceiling := 2 * (1 + domain.upper)
  have positive := saved.nativeCornerQuadranceFloor_positive metric index admitted native
  have floorBound := (saved.nativeCornerQuadrance_bounds metric index admitted native time lower upper).1
  have nonzero : point ≠ ⟨0, 0⟩ := by
    intro vanished
    have actual : 0 < form.quadrance point := positive.trans_le floorBound
    rw [vanished, show form.quadrance ⟨0, 0⟩ = 0 by dsimp only [Gram.quadrance, Gram.pairing]; ring1] at actual
    exact lt_irrefl _ actual
  have angle := saved.cornerTurningForm_le metric index admitted native time lower upper
  have widthNonnegative : 0 ≤ width := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have squareNonnegative := Quadrature.squareScale_nonnegative domain domainPositive (Basic.le_refl _)
  have ceilingNonnegative : 0 ≤ ceiling :=
    Arithmetic.mul_nonneg_direct (by decide +kernel)
      (Arithmetic.add_pos_of_pos_of_nonneg_direct
        (by decide +kernel : (0 : Rational) < 1) (domainPositive.trans_le domain.valid).le).le
  have resized := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct angle
      (Arithmetic.mul_nonneg_direct widthNonnegative squareNonnegative)) ceilingNonnegative
  exact (saved.calibratedCornerSource_error_le metric grid index time domain domainPositive containsOne admitted
    covered nonzero).trans (resized.trans_eq (by dsimp only [cornerAngularBudget, width, square, ceiling]; ring1))

/-- The exact same ordered corner tags pay the normalized raw and calibrated readings.

The unit-clock length is one, so the pointwise comparison rate also
bounds the signed tagged sum. Both readings retain the original clock.
-/
public theorem calibratedCorner_tagged_error_le (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (admitted : metric.Admitted (saved.cornerPoint index))
    (covered : domain.Contains (metric.formAt (saved.cornerPoint index)).determinant)
    (native : Comparison (saved.nativeCornerEdge index) 1)
    {cells : List ClockInterval} (chain : ClockInterval.Chain 0 1 cells)
    (contained : ∀ cell ∈ cells, 0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1) :
    let framed := fun time => ((saved.calibratedCornerSource metric grid index).turningCoefficient 1 time).re
    let raw := saved.cornerCoefficient metric grid index
    Fraction.abs (ClockInterval.taggedReading cells framed - ClockInterval.taggedReading cells raw / grid.read 1) ≤
      (1 / 2 : Rational) ^ grid.depth * saved.cornerAngularBudget metric domain index native := by
  let framed := fun time => ((saved.calibratedCornerSource metric grid index).turningCoefficient 1 time).re
  let raw := saved.cornerCoefficient metric grid index
  have paid := chain.weightedReading_sub_le (fun cell member => (contained cell member).2.1)
    (fun cell => framed cell.start) (fun cell => raw cell.start / grid.read 1) (fun cell member =>
      let bounds := contained cell member
      saved.calibratedCornerSource_uniform_error_le metric grid index domain domainPositive containsOne admitted
        covered native cell.start bounds.1 (bounds.2.1.trans bounds.2.2))
  change Fraction.abs (ClockInterval.taggedReading cells framed -
    ClockInterval.taggedReading cells (fun time => raw time / grid.read 1)) ≤ _ at paid
  rw [ClockInterval.taggedReading_div, show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets
