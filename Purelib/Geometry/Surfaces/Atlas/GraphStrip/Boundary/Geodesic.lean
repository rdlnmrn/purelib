module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
public import Purelib.Integration.Partition.Interval.Reading
public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period
public import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Tactic.Ring

/-! # Intrinsic geodesic coefficients on the original graph-strip sides -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side

open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Fraction (Rational)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Geometry.Plane.Metric.Connection

variable {strip : GraphStrip} {index : Index}
variable {metric : Field} {partials : Field.Expressions metric}

/-- Read a directed side's original geodesic coefficient with a determinant density weight.

The acceleration belongs to this side's original tangent curve. The same
metric and connection expressions determine the covariant turn, and the
weight reads the same original metric determinant at the curve tag.
-/
@[expose] public def geodesicCoefficient (side : Side strip index)
    (acceleration : side.differential.tangentCurve.Differential)
    (connection : Connection.Expressions metric partials)
    (weight : Rational → Rational) (time : Rational) : Rational :=
  Geodesic.weightedTurningCoefficient side.differential acceleration connection weight time

/-- Contract the original first-axis connection along the side with the same determinant density weight. -/
@[expose] public def connectionCoefficient (side : Side strip index)
    (connection : Connection.Expressions metric partials)
    (weight : Rational → Rational) (time : Rational) : Rational :=
  Geodesic.weightedConnectionCoefficient side.differential connection weight time

/-- Read the side angular coefficient from the original covariant coefficient and connection contraction. -/
@[expose] public def angularCoefficient (side : Side strip index)
    (acceleration : side.differential.tangentCurve.Differential)
    (connection : Connection.Expressions metric partials)
    (weight : Rational → Rational) (time : Rational) : Rational :=
  side.geodesicCoefficient acceleration connection weight time - side.connectionCoefficient connection weight time

/-- The actual angular and connection samples at a common tag sum to the intrinsic sample. -/
public theorem geodesicCoefficient_eq (side : Side strip index)
    (acceleration : side.differential.tangentCurve.Differential)
    (connection : Connection.Expressions metric partials)
    (weight : Rational → Rational) (time : Rational) :
    side.geodesicCoefficient acceleration connection weight time =
      side.angularCoefficient acceleration connection weight time +
        side.connectionCoefficient connection weight time := by
  dsimp only [angularCoefficient]
  ring1

/-- The original side's three tagged readings share the same directed clock partition.

The intrinsic reading is the sum of the angular and connection readings
with the literal original tag weights.
-/
public theorem taggedGeodesic_eq (side : Side strip index)
    (acceleration : side.differential.tangentCurve.Differential)
    (connection : Connection.Expressions metric partials)
    (weight : Rational → Rational) (cells : List Cell) :
    Cell.taggedReading cells (side.geodesicCoefficient acceleration connection weight) =
      Cell.taggedReading cells (side.angularCoefficient acceleration connection weight) +
        Cell.taggedReading cells (side.connectionCoefficient connection weight) := by
  let angular := side.angularCoefficient acceleration connection weight
  let contracted := side.connectionCoefficient connection weight
  have tags : Cell.taggedReading cells (side.geodesicCoefficient acceleration connection weight) =
      Cell.taggedReading cells (fun time => 1 * angular time + contracted time) := by
    dsimp only [Cell.taggedReading]
    apply Purelib.Data.List.Rat.Linear.sum_congr
    intro cell _
    rw [one_mul]
    exact congrArg (fun value : Rational => cell.signedLength * value)
      (side.geodesicCoefficient_eq acceleration connection weight cell.start)
  exact tags.trans (by rw [Cell.taggedReading_linear, one_mul])

/-- The actual period-slice side coefficient is the restriction of its original weighted connection form. -/
public theorem periodConnectionCoefficient_eq (side : Side strip index)
    {connection : Connection.Expressions metric partials} (original : Curvature.Expressions connection)
    (auxiliary time : Rational)
    (admitted : metric.Admitted ⟨(side.curve.point time).re, (side.curve.point time).im⟩) :
    side.connectionCoefficient connection (fun determinant => QuarterPeriod.densityKernel determinant auxiliary) time =
      (RationalForm.coefficient (Curvature.Expressions.Density.periodConnection original auxiliary)
        side.curve side.differential time).re := by
  let atPoint : Point Rational := ⟨(side.curve.point time).re, (side.curve.point time).im⟩
  let velocity : Point Rational := ⟨(side.differential.tangent time).re, (side.differential.tangent time).im⟩
  exact (Curvature.Expressions.Density.periodConnection_value original auxiliary atPoint admitted velocity).symm

/-- The actual signed angular reading uses the variable-determinant differential on its original side.

The side supplies velocity, and its retained tangent differential supplies
acceleration. The first metric row and both determinant partials are
evaluated at that same admitted side point.
-/
public theorem angularCoefficient_eq_eta (side : Side strip index)
    (acceleration : side.differential.tangentCurve.Differential)
    (connection : Connection.Expressions metric partials) (weight : Rational → Rational) (time : Rational)
    (point : Point Rational)
    (original : (⟨(side.curve.point time).re, (side.curve.point time).im⟩ : Point Rational) = point)
    (admitted : metric.Admitted point) (nonzero : side.differential.tangent time ≠ 0) :
    let velocity : Point Rational := ⟨(side.differential.tangent time).re, (side.differential.tangent time).im⟩
    let derivative : Point Rational := ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩
    let metricData := Field.Differential.ofPoint partials point admitted
    let row := metricData.form.matrix
    let first := metricData.firstVariation velocity
    let parameter := metricData.form.determinant
    let position : Pair Rational parameter := ⟨row.a * velocity.x + row.b * velocity.y, velocity.y⟩
    let tangent : Pair Rational parameter := ⟨first.a * velocity.x + first.b * velocity.y +
      (row.a * derivative.x + row.b * derivative.y), derivative.y⟩
    let parameterTangent := velocity.x * metricData.determinantDerivative 0 +
      velocity.y * metricData.determinantDerivative 1
    side.angularCoefficient acceleration connection weight time =
      weight parameter * Turn.Differential.VariableParameter.eta position tangent parameterTangent :=
  Geodesic.weightedAngularCoefficient_eq_eta side.differential acceleration connection weight time point
    original admitted nonzero

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side
