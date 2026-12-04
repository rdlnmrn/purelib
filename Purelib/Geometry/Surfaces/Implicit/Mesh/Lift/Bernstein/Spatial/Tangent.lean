module

public import Purelib.Approximation.Rational.Bernstein.Triangle.Metric
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.Bernstein.Spatial
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.TangentComparisonBounds
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Tactic.Ring

/-!
# Normalized tangent comparison on a sampled original subtriangle

The six original fiber samples are compared with the affine prediction
at one original rational reference parameter. Bernstein differentiation
uses the six resulting control errors, and the original contraction
scale converts the polynomial tangent to the original parameter units.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum le_maximum maximum_le)
open Purelib.Approximation.Rational.Bernstein
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open FaceLift (ConvexWeights)
open FaceLift.CrossingSample (coordinate_add coordinate_sub coordinate_scale reweightTangentAllowance
  reweightTangentRate reweightTangentAllowance_le_halfPower)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared face weights} {anchor reference : ConvexWeights} {depth clockDepth queryDepth : Nat}

/-- The original sampled corrected tangent in one parent-face parameter direction. -/
public def originalTangent (query :
    (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (direction : Fin 2) : Vector3 Rational :=
  let origin := seed.withWeights (subtriangleWeights anchor depth reference)
  Transversal.tangent (PolynomialJet.gradient derivatives 2 query.point) origin.clockDirection
    (origin.chartTangent direction query.bracket.interval.lower)

/-- Read the sampled tangent from its unchanged polynomial gradient and affine clock inputs. -/
public theorem originalTangent_eq (query :
    (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (direction : Fin 2) :
    let original := seed.withWeights (subtriangleWeights anchor depth reference)
    originalTangent query derivatives direction =
      Transversal.tangent (PolynomialJet.gradient derivatives 2 query.point) original.clockDirection
        (original.chartTangent direction query.bracket.interval.lower) :=
  (rfl)

/-- Observe all six nodes with bracket widths at the square of the local spatial scale. -/
public def ofTangentLift (seed : FaceLift prepared face weights) (anchor : ConvexWeights) (depth : Nat) :
    Subtriangle seed anchor depth (depth + depth) :=
  Subtriangle.ofLift seed anchor depth (depth + depth)

/-- The maximum of the six actual corrected secant allowances in the same spatial coordinate. -/
public def nodalTangentAllowance (saved : Subtriangle seed anchor depth clockDepth)
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))) :
    Fin 3 → Rational :=
  let budget := 5 * (1 / 2 : Rational) ^ depth
  fun axis => max
    (maximum (fun slot => reweightTangentAllowance query (saved.vertices.get slot) derivatives budget axis))
    (maximum (fun slot => reweightTangentAllowance query (saved.midpoints.get slot) derivatives budget axis))

/-- The affine prediction from the original reference position and its true corrected tangent. -/
private def prediction (query :
    (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (axis : Fin 3) (point : Fin 2 → Rational) : Rational :=
  let scale := (1 / 2 : Rational) ^ depth
  let x := scale * spatialCoordinate (originalTangent query derivatives 0) axis
  let y := scale * spatialCoordinate (originalTangent query derivatives 1) axis
  let base := query.point axis - x * parameter reference 0 - y * parameter reference 1
  base + x * point 0 + y * point 1

/-- Read the actual source corrected secant as the affine prediction error of an observed node. -/
private theorem prediction_gap_le
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (point : ConvexWeights) {pointDepth : Nat}
    (observed : (seed.withWeights (subtriangleWeights anchor depth point)).CrossingSample pointDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (sufficient : (seed.withWeights (subtriangleWeights anchor depth reference)).interiorDepth ≤ queryDepth)
    (axis : Fin 3) :
    Fraction.abs (observed.point axis - prediction query derivatives axis (parameter point)) ≤
      reweightTangentAllowance query observed derivatives (5 * (1 / 2 : Rational) ^ depth) axis := by
  let scale := (1 / 2 : Rational) ^ depth
  let startWeights := subtriangleWeights anchor depth reference
  let endWeights := subtriangleWeights anchor depth point
  let origin := seed.withWeights startWeights
  let gradient := PolynomialJet.gradient derivatives 2 query.point
  let time := query.bracket.interval.lower
  let clock := origin.clockDirection
  have x : endWeights.val 1 - startWeights.val 1 = scale * (parameter point 0 - parameter reference 0) := by
    dsimp only [startWeights, endWeights, scale]
    rw [subtriangleWeights_apply, subtriangleWeights_apply, (parameter_coordinates point).1,
      (parameter_coordinates reference).1]
    ring1
  have y : endWeights.val 2 - startWeights.val 2 = scale * (parameter point 1 - parameter reference 1) := by
    dsimp only [startWeights, endWeights, scale]
    rw [subtriangleWeights_apply, subtriangleWeights_apply, (parameter_coordinates point).2,
      (parameter_coordinates reference).2]
    ring1
  have difference : spatialCoordinate (Transversal.tangent gradient clock
      (seed.reweightTangent startWeights endWeights time)) axis =
      prediction query derivatives axis (parameter point) - query.point axis := by
    have corrected := seed.reweightTangent_corrected_eq startWeights endWeights time gradient
    dsimp only at corrected
    rw [corrected, coordinate_add, coordinate_scale, coordinate_scale, x, y]
    dsimp only [prediction, originalTangent, origin, startWeights, scale]
    ring1
  have paid := FaceLift.CrossingSample.displacement_sub_reweight_tangent_abs_le
    (seed := seed) (first := startWeights) (last := endWeights) query observed derivatives sufficient
    (5 * (1 / 2 : Rational) ^ depth) (subtriangle_gap_le anchor reference point depth) axis
  dsimp only at paid
  change Fraction.abs (spatialCoordinate ((observed.position.sub query.position).sub
    (Transversal.tangent gradient clock (seed.reweightTangent startWeights endWeights time))) axis) ≤ _ at paid
  rw [coordinate_sub, coordinate_sub, observed.position_eq, query.position_eq, spatialCoordinate_assembled,
    spatialCoordinate_assembled, difference] at paid
  have rebuilt : observed.point axis - prediction query derivatives axis (parameter point) =
      observed.point axis - query.point axis -
        (prediction query derivatives axis (parameter point) - query.point axis) := by ring1
  exact (congrArg Fraction.abs rebuilt).le.trans paid

/-- The affine predictor evaluates the directed midpoint as the mean of its two endpoint predictions. -/
private theorem prediction_midpoint
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (axis : Fin 3) (slot : Fin 3) :
    prediction query derivatives axis (Triangle.edgePoint slot (1 / 2)) =
      (1 / 2) * (prediction query derivatives axis (Triangle.edgePoint slot 0) +
        prediction query derivatives axis (Triangle.edgePoint (Corner.nextPosition slot) 0)) := by
  let scale := (1 / 2 : Rational) ^ depth
  let x := scale * spatialCoordinate (originalTangent query derivatives 0) axis
  let y := scale * spatialCoordinate (originalTangent query derivatives 1) axis
  let base := query.point axis - x * parameter reference 0 - y * parameter reference 1
  let first := Triangle.edgePoint slot 0
  let last := Triangle.edgePoint (Corner.nextPosition slot) 0
  change base + x * Triangle.edgePoint slot (1 / 2) 0 + y * Triangle.edgePoint slot (1 / 2) 1 =
    (1 / 2) * ((base + x * first 0 + y * first 1) + (base + x * last 0 + y * last 1))
  rw [Triangle.edgePoint_midpoint, Triangle.edgePoint_midpoint]
  have mean : (1 / 2 : Rational) * (base + base) = base := by
    rw [show base + base = 2 * base by ring1, ← mul_assoc,
      show (1 / 2 : Rational) * 2 = 1 by decide +kernel, one_mul]
  calc
    _ = (1 / 2) * (base + base) + x * ((1 / 2) * (first 0 + last 0)) +
        y * ((1 / 2) * (first 1 + last 1)) := by rw [mean]
    _ = _ := by ring1

/-- The normalized polynomial derivative stays within its six original sampled tangent allowances.

The query is the actual original reweighted point used for the affine
prediction. The polynomial derivative may be evaluated at any local
parameter, including the query parameter. The denominator is the
original contraction scale rather than a new coordinate choice.
-/
public theorem tangent_gap_le (saved : Subtriangle seed anchor depth clockDepth)
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (sufficient : (seed.withWeights (subtriangleWeights anchor depth reference)).interiorDepth ≤ queryDepth)
    (point : ConvexWeights) (direction : Fin 2) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate
      (saved.controls.tangent direction ⟨parameter point 0, parameter point 1⟩) axis / (1 / 2 : Rational) ^ depth -
        spatialCoordinate (originalTangent query derivatives direction) axis) ≤
      12 * nodalTangentAllowance saved query derivatives axis / (1 / 2 : Rational) ^ depth := by
  let scale := (1 / 2 : Rational) ^ depth
  let radius := nodalTangentAllowance saved query derivatives axis
  let x := scale * spatialCoordinate (originalTangent query derivatives 0) axis
  let y := scale * spatialCoordinate (originalTangent query derivatives 1) axis
  let base := query.point axis - x * parameter reference 0 - y * parameter reference 1
  let values := fun slot => (saved.vertices.get slot).point axis
  let midpoints := fun slot => (saved.midpoints.get slot).point axis
  let predict := prediction query derivatives axis
  let chart : Point Rational := ⟨parameter point 0, parameter point 1⟩
  let read := fun value => spatialCoordinate value axis
  let actual := read (saved.controls.tangent direction chart)
  let expected := spatialCoordinate (originalTangent query derivatives direction) axis
  have vertices (slot : Fin 3) : Fraction.abs (values slot - predict (Triangle.edgePoint slot 0)) ≤ radius := by
    have bounded := prediction_gap_le query (subtriangleVertex slot) (saved.vertices.get slot)
      derivatives sufficient axis
    unfold prediction at bounded
    rw [subtriangleVertex_parameter, subtriangleVertex_parameter] at bounded
    exact bounded.trans ((le_maximum _ slot).trans (Basic.le_max_left _ _))
  have mid (slot : Fin 3) : Fraction.abs (midpoints slot - predict (Triangle.edgePoint slot (1 / 2))) ≤ radius := by
    have bounded := prediction_gap_le query (subtriangleMidpoint slot) (saved.midpoints.get slot)
      derivatives sufficient axis
    unfold prediction at bounded
    rw [subtriangleMidpoint_parameter, subtriangleMidpoint_parameter] at bounded
    exact bounded.trans ((le_maximum _ slot).trans (Basic.le_max_right _ _))
  have radiusNonnegative := (Arithmetic.abs_nonneg_direct _).trans (vertices 0)
  have vertex_read (slot : Fin 3) : read (saved.controls.vertices.get slot) = values slot := by
    dsimp only [read, values]
    rw [saved.vertex_eq, spatialCoordinate_assembled]
  have vertexBound (slot : Fin 3) : Fraction.abs (read (saved.controls.vertices.get slot) -
      (base + x * Triangle.edgePoint slot 0 0 + y * Triangle.edgePoint slot 0 1)) ≤ 3 * radius := by
    rw [vertex_read]
    exact (vertices slot).trans ((one_mul radius).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) radiusNonnegative))
  have sideBound (slot : Fin 3) : Fraction.abs (read (saved.controls.sides.get slot) -
      (base + x * Triangle.edgePoint slot (1 / 2) 0 + y * Triangle.edgePoint slot (1 / 2) 1)) ≤ 3 * radius := by
    change Fraction.abs (spatialCoordinate (saved.controls.sides.get slot) axis -
      predict (Triangle.edgePoint slot (1 / 2))) ≤ 3 * radius
    rw [saved.side_eq, midpointCoordinate, spatialCoordinate_assembled]
    change Fraction.abs (2 * midpoints slot + -(1 / 2) * (read (saved.controls.vertices.get slot) +
      read (saved.controls.vertices.get (Corner.nextPosition slot))) - predict (Triangle.edgePoint slot (1 / 2))) ≤ _
    rw [vertex_read, vertex_read]
    dsimp only [predict]
    rw [prediction_midpoint query derivatives axis slot]
    have middle := mid slot
    dsimp only [predict] at middle
    rw [prediction_midpoint query derivatives axis slot] at middle
    exact Triangle.midpointControl_affine_gap_le _ _ _ _ _ _ (vertices slot) middle
      (vertices (Corner.nextPosition slot))
  have partialRead : actual = (Sparse.derivative direction (saved.controls.coordinate read)).eval (environment chart) :=
    by
      have allAxes : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
      dsimp only [actual, read]
      rw [saved.controls.tangent_coordinates]
      rcases allAxes axis with h | h | h <;> subst axis <;> rfl
  have slope : (if direction = 0 then x else y) = scale * expected := by
    have all : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
    rcases all direction with h | h
    · subst direction
      rw [ite_eq_left rfl]
    · subst direction
      rw [ite_eq_right (by decide +kernel)]
  have inside := parameter_inside point
  have bounded := saved.controls.coordinate_partial_gap_le read (environment chart) inside.1 inside.2.1
    inside.2.2 direction base x y (3 * radius) vertexBound sideBound
  rw [← partialRead, slope, show (4 : Rational) * (3 * radius) = 12 * radius by ring1] at bounded
  have scalePositive : 0 < scale := Arithmetic.pow_pos_direct (by decide +kernel) _
  have normalization : actual / scale - expected = (actual - scale * expected) / scale := by
    apply Fraction.Field.mul_right_cancel_of_ne scalePositive.ne'
    rw [sub_mul, Fraction.Field.div_mul_cancel_of_ne _ _ scalePositive.ne',
      Fraction.Field.div_mul_cancel_of_ne _ _ scalePositive.ne']
    ring1
  change Fraction.abs (actual / scale - expected) ≤ 12 * radius / scale
  rw [normalization, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct scalePositive).le, ← Fraction.Field.div_eq_mul_inv_direct]
  exact Field.divide_mono bounded scalePositive

/-- The actual parent-normalized tangent error decreases with the dyadic spatial width.

The node and query clocks both reach the square of that width, and the
query sample meets its original interior cutoff. One computed original
face coefficient pays every axis at every rational query parameter.
-/
public theorem tangent_gap_le_halfPower (saved : Subtriangle seed anchor depth clockDepth)
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (sufficient : (seed.withWeights (subtriangleWeights anchor depth reference)).interiorDepth ≤ queryDepth)
    (nodesDeep : depth + depth ≤ clockDepth) (queryDeep : depth + depth ≤ queryDepth)
    (point : ConvexWeights) (direction : Fin 2) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate
      (saved.controls.tangent direction ⟨parameter point 0, parameter point 1⟩) axis / (1 / 2 : Rational) ^ depth -
        spatialCoordinate (originalTangent query derivatives direction) axis) ≤
      (12 * reweightTangentRate seed axis) * (1 / 2 : Rational) ^ depth := by
  let scale := (1 / 2 : Rational) ^ depth
  let budget := 5 * scale
  let rate := reweightTangentRate seed axis
  let source := subtriangleWeights anchor depth reference
  have scalePositive : 0 < scale := Arithmetic.pow_pos_direct (by decide +kernel) _
  have vert (slot : Fin 3) :
      reweightTangentAllowance query (saved.vertices.get slot) derivatives budget axis ≤ rate * scale ^ 2 :=
    reweightTangentAllowance_le_halfPower query (saved.vertices.get slot) derivatives depth queryDeep nodesDeep
      (subtriangle_gap_le anchor reference (subtriangleVertex slot) depth) axis
  have mid (slot : Fin 3) :
      reweightTangentAllowance query (saved.midpoints.get slot) derivatives budget axis ≤ rate * scale ^ 2 :=
    reweightTangentAllowance_le_halfPower query (saved.midpoints.get slot) derivatives depth queryDeep nodesDeep
      (subtriangle_gap_le anchor reference (subtriangleMidpoint slot) depth) axis
  have genuine := FaceLift.CrossingSample.displacement_sub_reweight_tangent_abs_le (seed := seed)
    (first := source) (last := subtriangleWeights anchor depth (subtriangleVertex 0))
    query (saved.vertices.get 0) derivatives sufficient budget
    (subtriangle_gap_le anchor reference (subtriangleVertex 0) depth) axis
  dsimp only at genuine
  have nonnegative : 0 ≤ rate * scale ^ 2 :=
    (Arithmetic.abs_nonneg_direct _).trans (genuine.trans (vert 0))
  have all : nodalTangentAllowance saved query derivatives axis ≤ rate * scale ^ 2 :=
    Basic.max_le (maximum_le _ nonnegative vert) (maximum_le _ nonnegative mid)
  have scaled := Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct all (show (0 : Rational) ≤ 12 by decide +kernel)) scalePositive
  refine (saved.tangent_gap_le query derivatives sufficient point direction axis).trans (scaled.trans_eq ?_)
  change 12 * (rate * scale ^ 2) / scale = (12 * rate) * scale
  apply Fraction.Field.mul_right_cancel_of_ne scalePositive.ne'
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ scalePositive.ne']
  ring1

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle
