module

public import Purelib.Approximation.Rational.Bernstein.Triangle.Metric
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Edge.Geodesic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.Ring

/-!
# Ambient projection of the induced quadratic chart connection

The induced metric's actual first-kind coefficients contract a fixed
affine direction against the ambient acceleration of that direction.
The resulting formula reads the signed geodesic numerator of the same
coordinate connection in rational ambient coordinates.
-/

namespace Purelib.Approximation.Rational.Bernstein.Triangle.Quadratic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct mul_inv_cancel)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Gram Field)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (covariantTurning covariantTurningExpression_eq)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Space
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- Contract both argument indices of a coefficient matrix with one affine direction. -/
private def contraction (matrix : Matrix2 Rational) (direction : Point Rational) : Rational :=
  direction.x * (matrix.a * direction.x + matrix.b * direction.y) +
    direction.y * (matrix.c * direction.x + matrix.d * direction.y)

/-- Divide a double rational coefficient by two. -/
private theorem half_eq (value expected : Rational) (doubled : value = 2 * expected) :
    value / 2 = expected := by
  rw [doubled, div_eq_mul_inv_direct]
  calc
    _ = ((2 : Rational) * (2 : Rational)⁻¹) * expected := by ring1
    _ = expected := by rw [show (2 : Rational) * (2 : Rational)⁻¹ = 1 by decide +kernel, one_mul]

/-- The two lowered metric coefficient matrices read the ambient second-partial tangent pairings. -/
public theorem firstKind_eq (controls : Quadratic) {point : Point Rational}
    {admitted : controls.metric.Admitted point} (data : Field.Differential controls.metric point admitted) :
    let first := controls.tangent 0 point
    let last := controls.tangent 1 point
    let xx := controls.secondPartial 0 0 point
    let xy := controls.secondPartial 0 1 point
    let yy := controls.secondPartial 1 1 point
    Connection.firstKind data 0 = ⟨first.dot xx, first.dot xy, first.dot xy, first.dot yy⟩ ∧
      Connection.firstKind data 1 = ⟨last.dot xx, last.dot xy, last.dot xy, last.dot yy⟩ := by
  let first := controls.tangent 0 point
  let last := controls.tangent 1 point
  let xx := controls.secondPartial 0 0 point
  let xy := controls.secondPartial 0 1 point
  let yy := controls.secondPartial 1 1 point
  have same := controls.secondPartial_commute point 1 0
  have low00 : (xx.dot first + first.dot xx) / 2 = first.dot xx := by
    apply half_eq
    dsimp only [Vector3.dot]
    ring1
  have low01 : (xy.dot first + first.dot xy) / 2 = first.dot xy := by
    apply half_eq
    dsimp only [Vector3.dot]
    ring1
  have low11 : (2 * (xy.dot last + first.dot yy) - (xy.dot last + last.dot xy)) / 2 = first.dot yy := by
    apply half_eq
    dsimp only [Vector3.dot]
    ring1
  have high00 : (2 * (xx.dot last + first.dot xy) - (xy.dot first + first.dot xy)) / 2 = last.dot xx := by
    apply half_eq
    dsimp only [Vector3.dot]
    ring1
  have high01 : (xy.dot last + last.dot xy) / 2 = last.dot xy := by
    apply half_eq
    dsimp only [Vector3.dot]
    ring1
  have high11 : (yy.dot last + last.dot yy) / 2 = last.dot yy := by
    apply half_eq
    dsimp only [Vector3.dot]
    ring1
  dsimp only [Connection.firstKind]
  rw [data.first_original 0, data.first_original 1, controls.metric_derivative, controls.metric_derivative]
  rw [same]
  constructor
  · rw [ite_eq_left (show (0 : Fin 2).val = 0 from rfl)]
    dsimp only
    rw [low00, low01, low11]
  · rw [ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide +kernel)]
    dsimp only
    rw [high00, high01, high11]


/-- The two lowered connection contractions pair the ambient acceleration with the original tangents. -/
private theorem lowered_eq (controls : Quadratic) {point : Point Rational}
    {admitted : controls.metric.Admitted point} (data : Field.Differential controls.metric point admitted)
    (direction : Point Rational) :
    let acceleration := controls.directionalSecond point direction
    contraction (Connection.firstKind data 0) direction = (controls.tangent 0 point).dot acceleration ∧
      contraction (Connection.firstKind data 1) direction = (controls.tangent 1 point).dot acceleration := by
  obtain ⟨first, last⟩ := controls.firstKind_eq data
  dsimp only
  rw [first, last]
  dsimp only [directionalSecond, contraction]
  rw [controls.secondPartial_commute point 1 0]
  constructor <;> dsimp only [Vector3.add, Vector3.scale, Vector3.dot] <;> ring1

/-- Alternate the actual lowered metric derivatives to recover the ambient Hessian pairing. -/
public theorem firstKindVariation_eq (controls : Quadratic) {point : Point Rational}
    {admitted : controls.metric.Admitted point} (data : Field.Differential controls.metric point admitted) :
    (Connection.firstKindDerivative data 0 0).d - (Connection.firstKindDerivative data 1 0).b =
      (controls.secondPartial 0 0 point).dot (controls.secondPartial 1 1 point) -
        (controls.secondPartial 0 1 point).quadrance := by
  let first := ((data.second.get 0).get 1).b
  let sec := ((data.second.get 0).get 0).d
  let last := ((data.second.get 1).get 1).a
  change (2 * first - sec) / 2 - last / 2 = _
  have firstOriginal : first = (controls.metric.secondDerivative point 0 1).b :=
    congrArg Matrix2.b (data.second_original 0 1)
  have secondOriginal : sec = (controls.metric.secondDerivative point 0 0).d :=
    congrArg Matrix2.d (data.second_original 0 0)
  have lastOriginal : last = (controls.metric.secondDerivative point 1 1).a :=
    congrArg Matrix2.a (data.second_original 1 1)
  have paid := controls.metric_alternating_second point
  rw [← firstOriginal, ← secondOriginal, ← lastOriginal] at paid
  have nonzero : (2 : Rational) ≠ 0 := by decide +kernel
  apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = (2 * first - sec) / 2 * 2 - last / 2 * 2 := by ring1
    _ = 2 * first - sec - last := by
      rw [Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero,
        Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
    _ = _ := paid.trans (by ring1)

/-- Ambient acceleration and the intrinsic acceleration have the same two tangent projections. -/
private theorem acceleration_projections (controls : Quadratic) {point : Point Rational}
    {admitted : controls.metric.Admitted point} {data : Field.Differential controls.metric point admitted}
    (connection : Connection data) (direction : Point Rational) :
    let ambient := controls.directionalSecond point direction
    let intrinsic := connection.covariantDerivative direction direction ⟨0, 0⟩
    (controls.tangent 0 point).dot ambient = data.form.matrix.a * intrinsic.x + data.form.matrix.b * intrinsic.y ∧
      (controls.tangent 1 point).dot ambient = data.form.matrix.c * intrinsic.x + data.form.matrix.d * intrinsic.y := by
  have lowerFirst := congrArg (fun matrix => contraction matrix direction) connection.lower_first
  have lowerLast := congrArg (fun matrix => contraction matrix direction) connection.lower_second
  obtain ⟨first, last⟩ := controls.lowered_eq data direction
  rw [connection.lowered_eq 0, first] at lowerFirst
  rw [connection.lowered_eq 1, last] at lowerLast
  dsimp only
  constructor
  · refine lowerFirst.symm.trans ?_
    dsimp only [Connection.covariantDerivative, Connection.along, contraction, Connection.formMatrix,
      Matrix2.add, Matrix2.scalarScale]
    repeat first
      | rw [ite_eq_left (show (0 : Fin 2).val = 0 from rfl)]
      | rw [ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide +kernel)]
    ring1
  · refine lowerLast.symm.trans ?_
    dsimp only [Connection.covariantDerivative, Connection.along, contraction, Connection.formMatrix,
      Matrix2.add, Matrix2.scalarScale]
    repeat first
      | rw [ite_eq_left (show (0 : Fin 2).val = 0 from rfl)]
      | rw [ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide +kernel)]
    ring1

/-- The original intrinsic signed numerator equals the ambient normal triple product after determinant clearing.

All quantities use the same original coordinate point and affine
velocity. The two tangent projections identify the covariant acceleration
in the first-kind metric, without choosing a unit normal.
-/
public theorem covariantNumerator_eq (controls : Quadratic) {point : Point Rational}
    {admitted : controls.metric.Admitted point} {data : Field.Differential controls.metric point admitted}
    (connection : Connection data) (direction : Point Rational) :
    let first := controls.tangent 0 point
    let last := controls.tangent 1 point
    let velocity := Face.Chart.coordinates first last direction
    let acceleration := controls.directionalSecond point direction
    data.form.determinant * positionDeterminant direction
      (connection.covariantDerivative direction direction ⟨0, 0⟩) =
        (first.cross last).dot (velocity.cross acceleration) := by
  dsimp only
  let first := controls.tangent 0 point
  let last := controls.tangent 1 point
  let ambient := controls.directionalSecond point direction
  let intrinsic := connection.covariantDerivative direction direction ⟨0, 0⟩
  change data.form.determinant * positionDeterminant direction intrinsic =
    (first.cross last).dot ((Face.Chart.coordinates first last direction).cross ambient)
  have form : data.form = Face.Chart.gram first last := data.form_eq.trans (controls.metric_formAt point)
  have triple :
      (first.cross last).dot ((Face.Chart.coordinates first last direction).cross ambient) =
        (data.form.matrix.a * direction.x + data.form.matrix.b * direction.y) * last.dot ambient -
          (data.form.matrix.c * direction.x + data.form.matrix.d * direction.y) * first.dot ambient := by
    rw [form]
    dsimp only [Face.Chart.gram, Gram.ofCoefficients, Gram.ofMatrix, Vector3.quadrance,
      Vector3.dot, Vector3.cross, Face.Chart.coordinates, Vector3.scale, Vector3.add]
    ring1
  obtain ⟨firstPair, lastPair⟩ := controls.acceleration_projections connection direction
  change first.dot ambient = _ at firstPair
  change last.dot ambient = _ at lastPair
  rw [triple, firstPair, lastPair, data.form.determinant_coordinate, data.form.symmetric]
  dsimp only [positionDeterminant]
  ring1

/-- The real boundary reader on an original affine side has the common ambient geodesic numerator.

The factor on the left clears the same positive Gram determinant used
by the original period weighting. The denominator on the right is the
same squared ambient edge speed, read from the same side controls.
-/
public theorem edgeCovariantTurning_eq (controls : Quadratic) (side : Fin 3) (clock : Rational)
    {admitted : controls.metric.Admitted (parameters.edge side clock)}
    {data : Field.Differential controls.metric (parameters.edge side clock) admitted}
    (connection : Connection data) :
    let point := parameters.edge side clock
    let direction := parameters.edgeDirection side
    data.form.determinant * covariantTurning connection direction direction ⟨0, 0⟩ =
      ((controls.tangent 0 point).cross (controls.tangent 1 point)).dot
        ((controls.velocityOnEdge side clock).cross (controls.accelerationOnEdge side)) /
        (controls.velocityOnEdge side clock).quadrance := by
  dsimp only [covariantTurning]
  have speed := controls.edge_quadrance side clock
  rw [← data.form_eq] at speed
  rw [speed, controls.velocityOnEdge_tangents, controls.accelerationOnEdge_partials]
  rw [← controls.covariantNumerator_eq connection (parameters.edgeDirection side)]
  repeat rw [div_eq_mul_inv_direct]
  ring1

/-- The oriented ambient normal from the actual original two polynomial chart derivatives. -/
public def edgeNormal (controls : Quadratic) (side : Fin 3) (clock : Rational) : Vector3 Rational :=
  let point := parameters.edge side clock
  (controls.tangent 0 point).cross (controls.tangent 1 point)

/-- The magnitude square of the actual side normal equals that side's original metric determinant. -/
public theorem edgeNormal_quadrance (controls : Quadratic) (side : Fin 3) (clock : Rational) :
    (edgeNormal controls side clock).quadrance =
      (controls.metric.formAt (parameters.edge side clock)).determinant :=
  (controls.metric_determinant (parameters.edge side clock)).symm

/-- The original period weighting scales the ambient normal by the density divided by its Gram determinant. -/
public def edgePeriodNormal (controls : Quadratic) (grid : Quadrature) (side : Fin 3) (clock : Rational) :
    Vector3 Rational :=
  let point := parameters.edge side clock
  let determinant := (controls.metric.formAt point).determinant
  (controls.edgeNormal side clock).scale (grid.density determinant / determinant)

/-- The weighted normal uses the original quarter reading at the squared magnitude of the same normal. -/
public theorem edgePeriodNormal_eq_read (controls : Quadratic) (grid : Quadrature)
    (side : Fin 3) (clock : Rational) (positive : 0 < (edgeNormal controls side clock).quadrance) :
    controls.edgePeriodNormal grid side clock =
      (edgeNormal controls side clock).scale (grid.read (edgeNormal controls side clock).quadrance) := by
  have determinant := edgeNormal_quadrance controls side clock
  let normal := edgeNormal controls side clock
  have cancel : normal.quadrance * normal.quadrance⁻¹ = 1 :=
    mul_inv_cancel _ positive.ne'
  have ratio : grid.density normal.quadrance / normal.quadrance = grid.read normal.quadrance := by
    unfold Quadrature.density
    rw [div_eq_mul_inv_direct]
    calc
      _ = grid.read normal.quadrance * (normal.quadrance * normal.quadrance⁻¹) := by ring1
      _ = _ := by rw [cancel, mul_one]
  unfold edgePeriodNormal
  dsimp only
  apply congrArg (fun value => normal.scale value)
  rw [← determinant]
  exact ratio

/-- The retained affine boundary coefficient reads this determinant-weighted normal against the actual ambient jet.

The coefficients of the original Levi–Civita expressions are evaluated
at the same admitted point, with the same density grid and directed
parameter velocity. Its denominator is the original squared edge speed.
-/
public theorem edgeGeodesicCoefficient_eq (controls : Quadratic)
    {partials : Field.Expressions controls.metric} (expressions : Connection.Expressions controls.metric partials)
    (grid : Quadrature) (side : Fin 3) (clock : Rational)
    (admitted : controls.metric.Admitted (parameters.edge side clock)) :
    parameters.edgeGeodesicCoefficient expressions grid side clock =
      (controls.edgePeriodNormal grid side clock).dot
        ((controls.velocityOnEdge side clock).cross (controls.accelerationOnEdge side)) /
        (controls.velocityOnEdge side clock).quadrance := by
  let point := parameters.edge side clock
  let direction := parameters.edgeDirection side
  let determinant := (controls.metric.formAt point).determinant
  let data := Field.Differential.ofPoint partials point admitted
  let connection := Connection.ofDifferential data
  let value := covariantTurning connection direction direction ⟨0, 0⟩
  have clear := controls.edgeCovariantTurning_eq side clock connection
  rw [data.form_eq] at clear
  have inv : determinant * determinant⁻¹ = 1 := ExplicitField.mul_inv_cancel _ admitted.2.2.ne'
  change grid.density determinant * _ = _
  dsimp only [Stellar.Triangle.edgeCovariantCoefficient]
  rw [covariantTurningExpression_eq expressions (data := data) rfl connection]
  change grid.density determinant * value = _
  calc
    _ = (grid.density determinant / determinant) * (determinant * value) := by
      rw [div_eq_mul_inv_direct]
      calc
        _ = grid.density determinant * 1 * value := by rw [mul_one]
        _ = _ := by rw [← inv]; ring1
    _ = _ := by
      rw [clear]
      unfold edgePeriodNormal edgeNormal
      rw [Vector3.dot_scale_left]
      repeat rw [div_eq_mul_inv_direct]
      ring1

end Purelib.Approximation.Rational.Bernstein.Triangle.Quadratic
