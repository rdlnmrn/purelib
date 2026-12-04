module

public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
public import Purelib.Integration.Partition.Interval.Reading.Reversal
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.RationalFunctions.Curve.Differential.Reversal
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Reversal of original weighted geodesic coefficients -/

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Integration.Partition renaming Interval → ClockCell

variable {metric : Field} {firstPartials lastPartials : Field.Expressions metric}

/-- Two connection caches of the same rational metric have the same original contracted coefficients. -/
private theorem along_eq (first : Expressions metric firstPartials) (last : Expressions metric lastPartials)
    (point velocity : Point Rational) :
    first.along point velocity = last.along point velocity := by
  have lowered (index : Fin 2) : first.lowered.get index = last.lowered.get index := by
    rw [first.lowered_eq, last.lowered_eq]
    dsimp only [Expressions.firstKind]
    rw [firstPartials.first_eq 0, firstPartials.first_eq 1, lastPartials.first_eq 0, lastPartials.first_eq 1]
  have raised (index : Fin 2) : first.coefficients.get index = last.coefficients.get index := by
    rw [first.coefficients_eq, last.coefficients_eq, first.inverse_eq, last.inverse_eq,
      first.determinant_eq, last.determinant_eq]
    dsimp only [Expressions.raise]
    rw [lowered 0, lowered 1]
  dsimp only [Expressions.along]
  rw [raised 0, raised 1]

/-- Negating both velocity arguments leaves the covariant acceleration unchanged. -/
private theorem covariant_reverse (first : Expressions metric firstPartials) (last : Expressions metric lastPartials)
    (point velocity acceleration : Point Rational) :
    last.covariantDerivative point ⟨-velocity.x, -velocity.y⟩ ⟨-velocity.x, -velocity.y⟩ acceleration =
      first.covariantDerivative point velocity velocity acceleration := by
  dsimp only [Expressions.covariantDerivative]
  rw [← along_eq first last]
  apply Point.ext <;> dsimp only [Expressions.along, Matrix.add, Matrix.scalarScale] <;> ring1

/-- Actual intrinsic turning negates under the unit-clock reversal and the same rational metric. -/
private theorem turning_reverse (first : Expressions metric firstPartials) (last : Expressions metric lastPartials)
    (point velocity acceleration : Point Rational) :
    covariantTurningExpression last point ⟨-velocity.x, -velocity.y⟩
        ⟨-velocity.x, -velocity.y⟩ acceleration =
      -covariantTurningExpression first point velocity velocity acceleration := by
  dsimp only [covariantTurningExpression]
  rw [covariant_reverse first last]
  have quadrance : (metric.formAt point).quadrance ⟨-velocity.x, -velocity.y⟩ =
      (metric.formAt point).quadrance velocity := by
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  rw [quadrance]
  dsimp only [Point.Determinant.positionDeterminant]
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The weighted turning of the original reverse curve is the opposite at the reflected clock.

Actual quotient domains and reverse position readbacks imply both true
jet relations by finite differentiation. The two expression banks retain
their original caches of the one metric. The weight can vary with the
determinant, since both readings use the same physical point.
-/
public theorem weightedTurningCoefficient_reverse {first last : RationalCurve}
    (firstDifferential : first.Differential) (lastDifferential : last.Differential)
    (firstAcceleration : firstDifferential.tangentCurve.Differential)
    (lastAcceleration : lastDifferential.tangentCurve.Differential)
    (firstConnection : Expressions metric firstPartials) (lastConnection : Expressions metric lastPartials)
    (weight : Rational → Rational)
    (reversed : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      first.denominatorAt (1 - time) ≠ 0 ∧ last.denominatorAt time ≠ 0 ∧
        last.point time = first.point (1 - time))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    weightedTurningCoefficient lastDifferential lastAcceleration lastConnection weight time =
      -weightedTurningCoefficient firstDifferential firstAcceleration firstConnection weight (1 - time) := by
  have velocity := firstDifferential.tangent_of_interval_reversal lastDifferential reversed time lower upper
  have acceleration := firstDifferential.second_of_interval_reversal lastDifferential
    firstAcceleration lastAcceleration reversed time lower upper
  have position := (reversed time lower upper).2.2
  let point := first.point (1 - time)
  let direction := firstDifferential.tangent (1 - time)
  let derivative := firstAcceleration.tangent (1 - time)
  dsimp only [weightedTurningCoefficient]
  rw [position, velocity, acceleration, Purelib.Data.Gaussian.Basic.neg_re, Purelib.Data.Gaussian.Basic.neg_im]
  rw [turning_reverse firstConnection lastConnection ⟨point.re, point.im⟩ ⟨direction.re, direction.im⟩
    ⟨derivative.re, derivative.im⟩]
  ring1

/-- The first-axis connection on the actual reverse curve has the opposite sign at the reflected clock.

Both curves use the same rational metric and density at the same physical
point. The connection is linear in the true first jet, which negates under
the unit-interval reversal.
-/
public theorem weightedConnectionCoefficient_reverse {first last : RationalCurve}
    (firstDifferential : first.Differential) (lastDifferential : last.Differential)
    (firstConnection : Expressions metric firstPartials) (lastConnection : Expressions metric lastPartials)
    (weight : Rational → Rational)
    (reversed : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      first.denominatorAt (1 - time) ≠ 0 ∧ last.denominatorAt time ≠ 0 ∧
        last.point time = first.point (1 - time))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    weightedConnectionCoefficient lastDifferential lastConnection weight time =
      -weightedConnectionCoefficient firstDifferential firstConnection weight (1 - time) := by
  have velocity := firstDifferential.tangent_of_interval_reversal lastDifferential reversed time lower upper
  have position := (reversed time lower upper).2.2
  let point := first.point (1 - time)
  let direction := firstDifferential.tangent (1 - time)
  have contraction (atPoint tangent : Point Rational) :
      (lastConnection.along atPoint ⟨-tangent.x, -tangent.y⟩).c =
        -(firstConnection.along atPoint tangent).c := by
    rw [← along_eq firstConnection lastConnection]
    dsimp only [Expressions.along, Matrix.add, Matrix.scalarScale]
    ring1
  dsimp only [weightedConnectionCoefficient]
  rw [position, velocity, Purelib.Data.Gaussian.Basic.neg_re, Purelib.Data.Gaussian.Basic.neg_im,
    contraction ⟨point.re, point.im⟩ ⟨direction.re, direction.im⟩,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

section

variable {first last : RationalCurve}
variable (firstDifferential : first.Differential) (lastDifferential : last.Differential)
variable (firstAcceleration : firstDifferential.tangentCurve.Differential)
variable (lastAcceleration : lastDifferential.tangentCurve.Differential)
variable (firstConnection : Expressions metric firstPartials) (lastConnection : Expressions metric lastPartials)
variable (weight : Rational → Rational)
variable (reversed : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
  first.denominatorAt (1 - time) ≠ 0 ∧ last.denominatorAt time ≠ 0 ∧
    last.point time = first.point (1 - time))

include reversed

/-- Both true original signed coefficients follow the same decreasing unit clock. -/
private theorem clock_reverse (time : Rational) (inside : QuarterPeriod.span.Contains time) :
    weightedTurningCoefficient lastDifferential lastAcceleration lastConnection weight time =
      -weightedTurningCoefficient firstDifferential firstAcceleration firstConnection weight
        (QuarterPeriod.span.lower + QuarterPeriod.span.upper - time) := by
  rw [show QuarterPeriod.span.lower + QuarterPeriod.span.upper - time = 1 - time by
    change (0 : Rational) + 1 - time = _
    rw [Fraction.Field.zero_add]]
  exact weightedTurningCoefficient_reverse firstDifferential lastDifferential firstAcceleration lastAcceleration
    firstConnection lastConnection weight reversed time inside.1 inside.2

/-- The original low tags on the reverse curve cancel the paired finish tags of the forward curve exactly.

The statement preserves both original curve jets and the shared clock
occurrences. Their common determinant weight may vary arbitrarily along
the physical curve.
-/
public theorem taggedWeightedTurning_reverse_eq_neg_finish (clock : QuarterPeriod.Quadrature) :
    ClockCell.taggedReading clock.cells
      (weightedTurningCoefficient lastDifferential lastAcceleration lastConnection weight) =
      -(clock.cells.map fun cell => cell.signedLength *
        weightedTurningCoefficient firstDifferential firstAcceleration firstConnection weight cell.finish).sum := by
  rw [clock.cells_eq]
  exact ClockCell.taggedReading_reverse_eq_neg_finish QuarterPeriod.span clock.depth _ _
    (clock_reverse firstDifferential lastDifferential firstAcceleration lastAcceleration firstConnection
      lastConnection weight reversed)

/-- Uniform dyadic seam readings have exactly the forward coefficient's signed endpoint correction.

Reflection pairs the original low anchors with the opposite finish tags.
The uniform weights then telescope directly to the two original endpoints.
-/
public theorem taggedWeightedTurning_add_reverse_eq (clock : QuarterPeriod.Quadrature) :
    let source := weightedTurningCoefficient firstDifferential firstAcceleration firstConnection weight
    let target := weightedTurningCoefficient lastDifferential lastAcceleration lastConnection weight
    ClockCell.taggedReading clock.cells source + ClockCell.taggedReading clock.cells target =
      (1 / 2 : Rational) ^ clock.depth * (source 0 - source 1) := by
  dsimp only
  rw [clock.cells_eq]
  have paid := ClockCell.taggedReading_add_reverse_eq QuarterPeriod.span clock.depth _ _
    (clock_reverse firstDifferential lastDifferential firstAcceleration lastAcceleration firstConnection
      lastConnection weight reversed)
  rw [show QuarterPeriod.span.width = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

/-- Pay both original low-tag geodesic readings with a true forward-side coefficient variation bound.

The readings retain their common dyadic schedule. Its original width
multiplies the certified absolute slope of the same input coefficient.
-/
public theorem taggedWeightedTurning_add_reverse_le (clock : QuarterPeriod.Quadrature) (slope : Rational)
    (close : ∀ start finish, QuarterPeriod.span.Contains start → QuarterPeriod.span.Contains finish →
      Fraction.abs
        (weightedTurningCoefficient firstDifferential firstAcceleration firstConnection weight start -
          weightedTurningCoefficient firstDifferential firstAcceleration firstConnection weight finish) ≤
        slope * Fraction.abs (start - finish)) :
    Fraction.abs
      (ClockCell.taggedReading clock.cells
        (weightedTurningCoefficient firstDifferential firstAcceleration firstConnection weight) +
        ClockCell.taggedReading clock.cells
          (weightedTurningCoefficient lastDifferential lastAcceleration lastConnection weight)) ≤
      slope * (1 / 2 : Rational) ^ clock.depth := by
  rw [clock.cells_eq]
  have paid := ClockCell.taggedReading_add_reverse_le QuarterPeriod.span clock.depth _ _
    (clock_reverse firstDifferential lastDifferential firstAcceleration lastAcceleration firstConnection
      lastConnection weight reversed) slope close
  have width : QuarterPeriod.span.width = 1 := by decide +kernel
  rw [width] at paid
  exact paid.trans_eq (by ring1)

/-- The actual original paired endpoint differences bound the measured low-tag geodesic sum.

This keeps the individual sampled positions and weights of the common
clock. The bound needs no uniform numerical slope.
-/
public theorem taggedWeightedTurning_add_reverse_le_cells (clock : QuarterPeriod.Quadrature) :
    let source := weightedTurningCoefficient firstDifferential firstAcceleration firstConnection weight
    let target := weightedTurningCoefficient lastDifferential lastAcceleration lastConnection weight
    Fraction.abs (ClockCell.taggedReading clock.cells source + ClockCell.taggedReading clock.cells target) ≤
      (clock.cells.map fun cell => cell.signedLength * Fraction.abs (source cell.start - source cell.finish)).sum := by
  dsimp only
  rw [clock.cells_eq]
  exact ClockCell.taggedReading_add_reverse_le_cells QuarterPeriod.span clock.depth _ _
    (clock_reverse firstDifferential lastDifferential firstAcceleration lastAcceleration firstConnection
      lastConnection weight reversed)

end

end Purelib.Geometry.Plane.Metric.Connection.Geodesic
