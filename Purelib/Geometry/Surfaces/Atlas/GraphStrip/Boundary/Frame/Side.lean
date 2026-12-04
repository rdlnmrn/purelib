module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Jet
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Geodesic
import Purelib.Geometry.Rational.Plane.Turn.Differential.VariableParameter
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Error of the actual scaled angular source on an original graph-strip side -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Bank

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {metric : Field} {density : RationalFunction 2} {geometry : Boundary.Bank strip}
variable {sides : ∀ side : Index, Prepared (geometry.get side).differential.tangentCurve 0 1}
variable {corners : ∀ side : Index, Prepared (cornerCurve geometry side) 0 1}
variable {partials : Field.Expressions metric}

/-- Two retained scale residuals control the actual framed source error on its original directed side.

The supplied scale value is exactly the weight used by the original
metric's covariant angular reading. A positive actual scale pays the
coordinate factors in the framed direction norm. The parameter velocity
and scale velocity come from the original metric and density expressions.
-/
public theorem side_angularRelativeError_le (saved : Bank metric density geometry sides corners)
    (connection : Connection.Expressions metric partials) (weight : Rational → Rational)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward) (side : Index)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (admitted : metric.Admitted ((Boundary.image strip side).eval ⟨time, 0⟩))
    (densityDefined : density.Defined (environment ((Boundary.image strip side).eval ⟨time, 0⟩)))
    (derivativeError squareError : Rational) :
    let native := geometry.get side
    let point := (Boundary.image strip side).eval ⟨time, 0⟩
    let velocity := (sides side).chartPoint time
    let data := Field.Differential.ofPoint partials point admitted
    let parameter := data.form.determinant
    let parameterTangent := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
    let scale := density.eval (environment point)
    let scaleTangent := velocity.x * (density.derivative 0).eval (environment point) +
      velocity.y * (density.derivative 1).eval (environment point)
    let original := native.angularCoefficient (sides side).differential connection (fun _ => 1) time
    weight parameter = scale → 0 < scale →
    Fraction.abs (scaleTangent - scale * (parameterTangent / (2 * parameter))) ≤ derivativeError →
    Fraction.abs (scale * scale - parameter) ≤ squareError →
    Fraction.abs (((saved.get (.inl side)).direction.turningCoefficient 1 time).re -
        native.angularCoefficient (sides side).differential connection weight time) ≤
      (derivativeError + Fraction.abs original * squareError) / scale := by
  let native := geometry.get side
  let point := (Boundary.image strip side).eval ⟨time, 0⟩
  let velocity := (sides side).chartPoint time
  let derivative := (sides side).chartTangent time
  let data := Field.Differential.ofPoint partials point admitted
  let row := data.form.matrix
  let variation := data.firstVariation velocity
  let parameter := data.form.determinant
  let position : Pair Rational parameter := ⟨row.a * velocity.x + row.b * velocity.y, velocity.y⟩
  let tangent : Pair Rational parameter := ⟨variation.a * velocity.x + variation.b * velocity.y +
    (row.a * derivative.x + row.b * derivative.y), derivative.y⟩
  let parameterTangent := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
  let scale := density.eval (environment point)
  let scaleTangent := velocity.x * (density.derivative 0).eval (environment point) +
    velocity.y * (density.derivative 1).eval (environment point)
  dsimp only
  intro weightOriginal scalePositive derivativePaid squarePaid
  have nativeNonzero := native.tangent_ne_zero regular proper expressions time lower upper
  have actualVelocity : velocity =
      ⟨(native.differential.tangent time).re, (native.differential.tangent time).im⟩ := by
    have read := native.differential.tangentCurve_point time
    exact congrArg (fun value : Purelib.Data.Gaussian.Basic.Canonical =>
      (⟨value.re, value.im⟩ : Point Rational)) read
  have velocityNonzero : velocity ≠ ⟨0, 0⟩ := by
    intro zero
    rw [actualVelocity] at zero
    exact nativeNonzero (Purelib.Data.Gaussian.Basic.ext (congrArg Point.x zero) (congrArg Point.y zero))
  have positionNonzero : position ≠ 0 := by
    intro zero
    have vertical : velocity.y = 0 := congrArg Pair.im zero
    have horizontal : row.a * velocity.x + row.b * velocity.y = 0 := congrArg Pair.re zero
    rw [vertical, Fraction.Field.mul_zero_direct, add_zero] at horizontal
    have firstPositive := data.positive.1
    have firstZero := Fraction.mul_left_cancel_of_nonzero firstPositive.ne'
      (horizontal.trans (Fraction.Field.mul_zero_direct _).symm)
    exact velocityNonzero (Point.ext firstZero vertical)
  have physicalPoint := sidePoint native regular time lower upper
  rw [show (0 : Rational) + (1 - 0) * time = time by ring1] at physicalPoint
  have actualEta (read : Rational → Rational) :
      native.angularCoefficient (sides side).differential connection read time =
        read parameter * Turn.Differential.VariableParameter.eta position tangent parameterTangent := by
    let angle (direction : Point Rational) : Rational :=
      let directionVariation := data.firstVariation direction
      let directionPosition : Pair Rational parameter :=
        ⟨row.a * direction.x + row.b * direction.y, direction.y⟩
      let directionTangent : Pair Rational parameter :=
        ⟨directionVariation.a * direction.x + directionVariation.b * direction.y +
          (row.a * derivative.x + row.b * derivative.y), derivative.y⟩
      let determinantTangent := direction.x * data.determinantDerivative 0 +
        direction.y * data.determinantDerivative 1
      read parameter * Turn.Differential.VariableParameter.eta directionPosition directionTangent
        determinantTangent
    have actual : native.angularCoefficient (sides side).differential connection read time =
        angle ⟨(native.differential.tangent time).re, (native.differential.tangent time).im⟩ :=
      native.angularCoefficient_eq_eta (sides side).differential connection read time
        point physicalPoint admitted nativeNonzero
    exact actual.trans (congrArg angle actualVelocity).symm
  have unweighted := actualEta (fun _ => 1)
  rw [Fraction.Field.one_mul] at unweighted
  have frameEta := saved.side_turningCoefficient_of_domains regular side time lower upper admitted data densityDefined
  dsimp only at frameEta
  have paid := Turn.Differential.VariableParameter.verticalScale_relativeError_le data.positive.2 position tangent
    positionNonzero parameterTangent scale scaleTangent scalePositive derivativeError squareError derivativePaid
    squarePaid
  rw [frameEta, actualEta weight, weightOriginal, unweighted]
  exact paid

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Bank
