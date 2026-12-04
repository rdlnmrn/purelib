module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Connection
-- Range and Connection own the original turning and connection rate bodies used in the pointwise equality.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Range
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # First-axis angular density of the original implicit contact tangent -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}

/-- The oriented transverse component of a direction in the original entry clock. -/
@[expose] public def contactTangentComponent (piece : ContactPiece cell depth) (direction : Canonical) : Rational :=
  let entry := piece.port false
  orientedValue (match entry.axis with | .x => entry.rising | .y => !entry.rising)
    (entry.axis.other.read direction)

/-- From the original tangent, the transverse component reads the exact original clock speed. -/
public theorem contactTangentComponent_eq_clockSpeed (piece : ContactPiece cell depth) (tag : Canonical) :
    contactTangentComponent piece (clipTangent level tag) = contactClockSpeed piece tag := by
  unfold contactTangentComponent contactClockSpeed
  dsimp only
  cases axis : (piece.port false).axis
  · rfl
  · cases sign : (piece.port false).rising
    · rfl
    · change -(-clipDerivative level .y tag) = clipDerivative level .y tag
      exact neg_neg _

/-- The straight interpolation of two original tangent directions stays in their admitted half-plane.

The same derivative test bounds both endpoints. Every convex tag of the
line segment between the tangent directions retains that exact lower
bound, including tags on the original contact leaf boundary.
-/
public theorem contactTangentComponent_interpolate (piece : ContactPiece cell depth)
    (first last : Canonical) (firstInside : cell.sample.box.Contains first)
    (lastInside : cell.sample.box.Contains last) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let before := clipTangent level first
    let after := clipTangent level last
    let tag : Canonical := ⟨(1 - time) * before.re + time * after.re, (1 - time) * before.im + time * after.im⟩
    (piece.portDerivativeRange false).lower ≤ contactTangentComponent piece tag := by
  let before := clipTangent level first
  let after := clipTangent level last
  let floor := (piece.portDerivativeRange false).lower
  let tag : Canonical := ⟨(1 - time) * before.re + time * after.re, (1 - time) * before.im + time * after.im⟩
  let entry := piece.port false
  let transverse := entry.axis.other
  let increasing := match entry.axis with | .x => entry.rising | .y => !entry.rising
  have coordinateRead : transverse.read tag = (1 - time) * transverse.read before + time * transverse.read after := by
    cases transverse <;> rfl
  have linear : contactTangentComponent piece tag =
      (1 - time) * contactTangentComponent piece before + time * contactTangentComponent piece after := by
    change orientedValue increasing (transverse.read tag) =
      (1 - time) * orientedValue increasing (transverse.read before) +
        time * orientedValue increasing (transverse.read after)
    rw [coordinateRead]
    cases sign : increasing
    · change -((1 - time) * transverse.read before + time * transverse.read after) =
        (1 - time) * (-transverse.read before) + time * (-transverse.read after)
      ring1
    · rfl
  have firstBound : floor ≤ contactTangentComponent piece before :=
    (piece.port_derivative_inside false firstInside).1.trans_eq
      (contactTangentComponent_eq_clockSpeed piece first).symm
  have lastBound : floor ≤ contactTangentComponent piece after :=
    (piece.port_derivative_inside false lastInside).1.trans_eq
      (contactTangentComponent_eq_clockSpeed piece last).symm
  change floor ≤ contactTangentComponent piece tag
  rw [linear]
  calc
    _ = (1 - time) * floor + time * floor := by ring1
    _ ≤ _ := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound (Arithmetic.sub_nonneg_direct upper))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct lastBound lower)

/-- The retained level velocity is nonzero throughout the original admitted contact leaf. -/
public theorem contactVelocity_ne_zero (piece : ContactPiece cell depth) {tag : Canonical}
    (inside : cell.sample.box.Contains tag) : levelVelocity level ⟨tag.re, tag.im⟩ ≠ ⟨0, 0⟩ := by
  intro zero
  rw [levelVelocity_eq_clipTangent] at zero
  have x : clipDerivative level .x tag = 0 := congrArg Point.y zero
  have y := congrArg (fun value : Point Rational => -value.x) zero
  change -(-clipDerivative level .y tag) = -(0 : Rational) at y
  rw [neg_neg, show -(0 : Rational) = 0 by decide +kernel] at y
  have derivative : clipDerivative level (piece.port false).axis tag = 0 := by
    cases (piece.port false).axis
    · exact x
    · exact y
  have positive := (piece.port_regular false).trans_le (piece.port_derivative_inside false inside).1
  rw [derivative] at positive
  cases sign : (piece.port false).rising <;> rw [sign] at positive <;>
    exact (by decide +kernel : ¬ (0 : Rational) < 0) positive

/-- The residual after removing the original connection is the exact first-axis coframe turn.

The original polynomial first and second jets determine the direction
and its derivative. The varying determinant contributes through its own
directional derivative. The same rational density and transverse clock
normalize the result.
-/
public theorem contactClockAngular_eq_eta (piece : ContactPiece cell depth)
    (height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical)
    (inside : cell.sample.box.Contains tag) :
    let point : Point Rational := ⟨tag.re, tag.im⟩
    let velocity := levelVelocity level point
    let derivative := levelAcceleration level point
    let metric := polynomialMetric height
    let data := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) point
      (polynomialMetric_admitted height point)
    let row := data.form.matrix
    let first := data.firstVariation velocity
    let parameter := data.form.determinant
    let position : Pair Rational parameter := ⟨row.a * velocity.x + row.b * velocity.y, velocity.y⟩
    let tangent : Pair Rational parameter := ⟨first.a * velocity.x + first.b * velocity.y +
      (row.a * derivative.x + row.b * derivative.y), derivative.y⟩
    let parameterTangent := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
    contactClockTurning height piece grid tag - contactClockConnection piece height grid tag =
      (grid.density parameter * Turn.Differential.VariableParameter.eta position tangent parameterTangent /
        contactClockSpeed piece tag) / grid.fullTurnDenominator := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let velocity := levelVelocity level point
  let derivative := levelAcceleration level point
  let metric := polynomialMetric height
  let data := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) point
    (polynomialMetric_admitted height point)
  let actual := Connection.ofDifferential data
  have covariant := Connection.Geodesic.covariantTurningExpression_eq (polynomialConnection height)
    rfl actual velocity velocity derivative
  have along := (polynomialConnection height).along_eval point
    (polynomialMetric_admitted height point) data rfl actual velocity
  have turn := Connection.Geodesic.covariantTurning_eq_variableParameter actual velocity velocity derivative
    (contactVelocity_ne_zero piece inside)
  dsimp only
  unfold contactClockTurning levelClockTurning contactClockConnection
  change (grid.density data.form.determinant *
      Connection.Geodesic.covariantTurningExpression (polynomialConnection height) point
        velocity velocity derivative / contactClockSpeed piece tag) / grid.fullTurnDenominator -
    (grid.density data.form.determinant * (((polynomialConnection height).along point velocity).c /
      data.form.matrix.a) / contactClockSpeed piece tag) / grid.fullTurnDenominator = _
  rw [covariant, along, turn]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- At the same physical point, the two local clock speeds recover a single original angular density.

The point may be on either incident face. Positive signed clock speeds
are read from the original derivative bank on each admitted leaf.
-/
public theorem contactClockAngular_clock_agrees {lastCell : ClipCell level source}
    (first : ContactPiece cell depth) (last : ContactPiece lastCell depth)
    (height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical)
    (firstInside : cell.sample.box.Contains tag) (lastInside : lastCell.sample.box.Contains tag) :
    (contactClockTurning height first grid tag - contactClockConnection first height grid tag) *
        contactClockSpeed first tag =
      (contactClockTurning height last grid tag - contactClockConnection last height grid tag) *
        contactClockSpeed last tag := by
  have firstPositive : 0 < contactClockSpeed first tag :=
    (first.port_regular false).trans_le (first.port_derivative_inside false firstInside).1
  have lastPositive : 0 < contactClockSpeed last tag :=
    (last.port_regular false).trans_le (last.port_derivative_inside false lastInside).1
  have before := contactClockAngular_eq_eta first height grid tag firstInside
  have after := contactClockAngular_eq_eta last height grid tag lastInside
  dsimp only at before after
  have cancel (mass speed : Rational) (nonzero : speed ≠ 0) :
      ((mass / speed) / grid.fullTurnDenominator) * speed = mass / grid.fullTurnDenominator := by
    calc
      _ = ((mass / speed) * speed) / grid.fullTurnDenominator := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  rw [before, after, cancel _ _ firstPositive.ne', cancel _ _ lastPositive.ne']

end Purelib.Geometry.Surfaces.Implicit.Graph
