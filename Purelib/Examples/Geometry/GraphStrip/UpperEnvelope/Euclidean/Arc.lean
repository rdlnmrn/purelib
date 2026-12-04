module

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean.Turning
public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean.Area
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Metric.Connection.Constant
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The original parabolic physical arc and its Euclidean geodesic differential -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment environment_zero)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (ordinate UpperCrossing)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Partition renaming Interval → Clock

/-- The original parabolic arc is parameterized by the decreasing affine horizontal clock. -/
@[expose] public def horizontalClock (marker : Rational) : RationalFunction 2 :=
  .sub (.constant 1) (.mul (.constant (1 - marker)) (.coordinate 0))

/-- The original rational parabola restricted to the directed clock from the right wall to the bracket. -/
@[expose] public def parabolaArc (marker : Rational) : RationalMap :=
  ⟨horizontalClock marker, (horizontalClock marker).pow 2⟩

/-- The candidate affine clock is defined at every original rational time. -/
private theorem horizontal_defined (marker time : Rational) :
    (horizontalClock marker).Defined (environment ⟨time, 0⟩) := by
  unfold horizontalClock
  exact RationalFunction.defined_sub _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_ofPolynomial _ _))

/-- The actual horizontal clock polynomial reads the advertised original affine coordinate. -/
private theorem horizontal_read (marker time : Rational) :
    (horizontalClock marker).eval (environment ⟨time, 0⟩) = parabolaClock marker time := by
  unfold horizontalClock
  rw [RationalFunction.eval_sub, RationalFunction.eval_mul, RationalFunction.eval_constant,
    RationalFunction.eval_constant, RationalFunction.eval_coordinate, environment_zero]
  all_goals first | rfl | exact RationalFunction.defined_constant _ _ |
    exact RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_ofPolynomial _ _)

/-- The actual first clock quotient partial retains the original decreasing constant speed. -/
private theorem horizontal_velocity (marker time : Rational) :
    ((horizontalClock marker).derivative 0).eval (environment ⟨time, 0⟩) = -(1 - marker) := by
  let env := environment (⟨time, 0⟩ : Point Rational)
  have coord : (RationalFunction.coordinate 0).Defined env := RationalFunction.defined_ofPolynomial _ _
  have constant := RationalFunction.defined_constant env (1 - marker)
  have product := RationalFunction.defined_mul env _ _ constant coord
  unfold horizontalClock
  change ((RationalFunction.sub (.constant 1)
    (.mul (.constant (1 - marker)) (.coordinate 0))).derivative 0).eval env = _
  rw [RationalFunction.derivative_eval_sub _ _ _ _ (RationalFunction.defined_constant _ _) product,
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_mul _ _ _ _ constant coord,
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_coordinate, ite_eq_left rfl,
    RationalFunction.eval_constant]
  ring1

/-- The actual second clock quotient partial vanishes because the original clock is affine. -/
private theorem horizontal_acceleration (marker time : Rational) :
    (((horizontalClock marker).derivative 0).derivative 0).eval (environment ⟨time, 0⟩) = 0 := by
  let env := environment (⟨time, 0⟩ : Point Rational)
  have coord : (RationalFunction.coordinate 0).Defined env := RationalFunction.defined_ofPolynomial _ _
  have constant := RationalFunction.defined_constant env (1 - marker)
  have product := RationalFunction.defined_mul env _ _ constant coord
  change (((horizontalClock marker).derivative 0).derivative 0).eval env = _
  unfold horizontalClock
  rw [RationalFunction.derivative_eval_second_sub _ _ _ _ _ (RationalFunction.defined_constant _ _) product,
    RationalFunction.derivative_eval_second_constant,
    RationalFunction.derivative_eval_second_mul _ _ _ _ _ constant coord,
    RationalFunction.derivative_eval_second_constant, RationalFunction.derivative_eval_second_coordinate,
    RationalFunction.derivative_eval_constant]
  ring1

/-- The physical curve reads the original parabolic graph at the original decreasing horizontal coordinate. -/
public theorem parabolaArc_original (marker time : Rational) :
    (parabolaArc marker).eval ⟨time, 0⟩ =
      ⟨parabolaClock marker time, ordinate parabola (parabolaClock marker time)⟩ := by
  apply Point.ext
  · exact horizontal_read marker time
  · change ((horizontalClock marker).pow 2).eval (environment ⟨time, 0⟩) = _
    rw [RationalFunction.eval_pow, horizontal_read, parabola_ordinate]

/-- Outside the original uncertainty box, the directed rational trace is on the actual exterior. -/
public theorem parabolaArc_exterior (depth : Nat) {time : Rational}
    (inside : extent.Contains (parabolaClock (cut depth) time))
    (after : (crossing.bracket depth).interval.upper < parabolaClock (cut depth) time) :
    let physical := (parabolaArc (cut depth)).eval ⟨time, 0⟩
    physical.y = UpperCrossing.upper horizontal parabola physical.x := by
  rw [parabolaArc_original]
  exact (Basic.max_eq_right (crossing.second_above depth inside after).le).symm

/-- Construct both actual quotient partial expressions once in the original time coordinate. -/
private def timeDerivative (curve : RationalMap) : RationalMap :=
  ⟨curve.x.derivative 0, curve.y.derivative 0⟩

/-- The actual first rational quotient partials of the original directed parabolic arc. -/
public def velocity (marker time : Rational) : Point Rational :=
  (timeDerivative (parabolaArc marker)).eval ⟨time, 0⟩

/-- The actual second rational quotient partials of the original directed parabolic arc. -/
public def acceleration (marker time : Rational) : Point Rational :=
  (timeDerivative (timeDerivative (parabolaArc marker))).eval ⟨time, 0⟩

/-- The original directed jet retains both actual first quotient partials. -/
private theorem velocity_read (marker time : Rational) :
    velocity marker time = ⟨-(1 - marker), -(1 - marker) * (2 * parabolaClock marker time)⟩ := by
  apply Point.ext
  · exact horizontal_velocity marker time
  · change (((horizontalClock marker).pow 2).derivative 0).eval (environment ⟨time, 0⟩) = _
    rw [RationalFunction.derivative_eval_pow 0 _ _ (horizontal_defined marker time), horizontal_velocity,
      horizontal_read, show ((2 : Nat) : Rational) = 2 by decide +kernel,
      show 2 - 1 = 1 by decide +kernel]
    ring1

/-- The original directed jet retains both actual second quotient partials. -/
private theorem acceleration_read (marker time : Rational) :
    acceleration marker time = ⟨0, 2 * (1 - marker) ^ 2⟩ := by
  apply Point.ext
  · exact horizontal_acceleration marker time
  · change ((((horizontalClock marker).pow 2).derivative 0).derivative 0).eval (environment ⟨time, 0⟩) = _
    rw [RationalFunction.derivative_eval_second_pow 0 0 _ _ (horizontal_defined marker time),
      horizontal_velocity, horizontal_acceleration, horizontal_read,
      show ((2 : Nat) : Rational) = 2 by decide +kernel, show 2 - 1 = 1 by decide +kernel,
      show 2 - 2 = 0 by decide +kernel, show ((1 : Nat) : Rational) = 1 by decide +kernel]
    ring1

/-- Use the actual original ambient connection to differentiate a supplied original curve jet. -/
private def flatConnection (point : Point Rational) :=
  Connection.ofDifferential (Field.Differential.ofPoint partials point (admitted point))

/-- Read the actual Euclidean angular derivative of the directed original parabolic tangent.

The position is the original physical arc, the tangent is its quotient
velocity, and the angular derivative reads the covariant acceleration of
that same tangent in the original retained ambient metric.
-/
public def geodesicCoefficient (marker : Rational) : Rational → Rational :=
  let curve := parabolaArc marker
  let first := timeDerivative curve
  let second := timeDerivative first
  fun time =>
    let original := (⟨time, 0⟩ : Point Rational)
    let point := curve.eval original
    let direction := first.eval original
    let change := (flatConnection point).covariantDerivative direction direction (second.eval original)
    Turn.Differential.eta (⟨direction.x, direction.y⟩ : Pair Rational 1) ⟨change.x, change.y⟩

/-- The constant original connection and a positive velocity normalization recover the signed parabolic coefficient. -/
public theorem geodesicCoefficient_read {marker : Rational} (upper : marker < 1) (time : Rational) :
    geodesicCoefficient marker time = smoothCoefficient marker time := by
  let point := (parabolaArc marker).eval ⟨time, 0⟩
  let dir := velocity marker time
  let jet := acceleration marker time
  have flat : (flatConnection point).covariantDerivative dir dir jet = jet :=
    Connection.Constant.covariantDerivative (flatConnection point) dir dir jet
  unfold geodesicCoefficient
  change Turn.Differential.eta (⟨dir.x, dir.y⟩ : Pair Rational 1)
    ⟨((flatConnection point).covariantDerivative dir dir jet).x,
      ((flatConnection point).covariantDerivative dir dir jet).y⟩ = _
  rw [flat]
  let factor := 1 - marker
  let first : Pair Rational 1 := ⟨-1, -(2 * parabolaClock marker time)⟩
  let last : Pair Rational 1 := ⟨0, 2 * (1 - marker)⟩
  have nonzero : first ≠ 0 := by
    intro zero
    exact (by decide +kernel : (-1 : Rational) ≠ 0) (congrArg Pair.re zero)
  have dirRead : (⟨dir.x, dir.y⟩ : Pair Rational 1) = Pair.scale factor first := by
    dsimp only [dir]
    rw [velocity_read]
    apply Pair.ext <;> dsimp only [factor, first, Pair.scale] <;> ring1
  have jetRead : (⟨jet.x, jet.y⟩ : Pair Rational 1) = Pair.scale factor last + Pair.scale 0 first := by
    dsimp only [jet]
    rw [acceleration_read]
    apply Pair.ext
    · rw [Pair.add_re]; dsimp only [factor, first, last, Pair.scale]; ring1
    · rw [Pair.add_im]; dsimp only [factor, first, last, Pair.scale]; ring1
  rw [dirRead, jetRead]
  exact (Turn.Differential.scale_radial (by decide +kernel) first last nonzero factor 0
    (Arithmetic.sub_pos_direct upper).ne').trans (smoothCoefficient_eta marker time).symm

/-- The directed original parabola's geodesic density per unit decreasing horizontal coordinate. -/
public def parabolaDensity (horizontal : Rational) : Rational :=
  geodesicCoefficient 0 (1 - horizontal)

/-- The directed original parabola has absolute Euclidean geodesic density at most two. -/
public theorem parabolaDensity_bounds (horizontal : Rational) :
    (-2 : Rational) ≤ parabolaDensity horizontal ∧ parabolaDensity horizontal ≤ 2 := by
  unfold parabolaDensity
  rw [geodesicCoefficient_read (by decide +kernel : (0 : Rational) < 1), smoothCoefficient_eq]
  have clock : parabolaClock 0 (1 - horizontal) = horizontal := by
    unfold parabolaClock
    ring1
  rw [clock]
  have lower : (1 : Rational) ≤ 1 + (2 * horizontal) ^ 2 :=
    (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))
  have positive := (by decide +kernel : (0 : Rational) < 1).trans_le lower
  have upper := Field.inv_le_inv_of_pos_direct (by decide +kernel : (0 : Rational) < 1) lower
  rw [show (1 : Rational)⁻¹ = 1 by decide +kernel] at upper
  have inversePositive := Field.inv_pos_direct positive
  change -2 ≤ -(2 * (1 - 0)) * (1 + (2 * horizontal) ^ 2)⁻¹ ∧
    -(2 * (1 - 0)) * (1 + (2 * horizontal) ^ 2)⁻¹ ≤ 2
  rw [show -(2 * (1 - 0)) = (-2 : Rational) by decide +kernel]
  constructor
  · have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide +kernel : (0 : Rational) ≤ 2)
    exact (by ring1 : (-2 : Rational) = -(2 * 1)).trans_le
      ((Arithmetic.neg_le_neg_direct bound).trans_eq (by ring1))
  · have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct inversePositive.le
      (by decide +kernel : (0 : Rational) ≤ 2)
    exact (by ring1 : (-2 : Rational) * (1 + (2 * horizontal) ^ 2)⁻¹ =
      -(2 * (1 + (2 * horizontal) ^ 2)⁻¹)).trans_le
        ((Arithmetic.neg_le_neg_direct bound).trans ((by ring1 : -(2 * 0 : Rational) = 0).trans_le
          (by decide +kernel)))

/-- Every actual unresolved portion of the original parabolic arc is paid by the retained horizontal bracket.

Both supplied endpoints belong to that same original bracket. The signed
tag fold uses the actual original covariant turning density between them.
-/
public theorem parabolaOmission_le (depth : Nat) {first last : Rational} {cells : List Clock}
    (firstInside : (crossing.bracket depth).interval.Contains first)
    (lastInside : (crossing.bracket depth).interval.Contains last)
    (chain : Clock.Chain first last cells) (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish) :
    Fraction.abs (Clock.taggedReading cells parabolaDensity) ≤
      2 * ((1 / 2 : Rational) ^ depth * (1 / 20)) := by
  let span := (crossing.bracket depth).interval
  have b := chain.taggedReading_bounds ordered parabolaDensity (fun cell _ => parabolaDensity_bounds cell.start)
  have middle : last - first ≤ span.width := by
    unfold Purelib.Data.Rat.Interval.Bounds.width
    exact Arithmetic.sub_le_sub_direct lastInside.2 firstInside.1
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct middle (by decide +kernel : (0 : Rational) ≤ 2)
  have lt : -(2 * (last - first)) ≤ Clock.taggedReading cells parabolaDensity :=
    (show -(2 * (last - first)) = (last - first) * (-2) by ring1).trans_le b.1
  have rt : Clock.taggedReading cells parabolaDensity ≤ 2 * (last - first) :=
    b.2.trans_eq (by ring1)
  have bounded : Fraction.abs (Clock.taggedReading cells parabolaDensity) ≤ 2 * (last - first) := by
    by_cases nonnegative : 0 ≤ Clock.taggedReading cells parabolaDensity
    · rwa [abs_of_nonnegative nonnegative]
    · have nonpositive : Clock.taggedReading cells parabolaDensity ≤ 0 :=
        Arithmetic.le_of_not_gt_direct (fun positive => nonnegative positive.le)
      rw [abs_of_nonpositive nonpositive]
      exact (Arithmetic.neg_le_neg_direct lt).trans_eq (by ring1)
  exact (bounded.trans paid).trans_eq (congrArg (fun size : Rational => 2 * size) (width depth))

/-- Observe one original straight exterior arc using its actual ordered endpoint segment.

An original straight segment's derivative is the endpoint difference and
has stationary tangent. The same original ambient connection supplies its
covariant acceleration at the actual segment point.
-/
public def straightCoefficient (first last : Canonical) (time : Rational) : Rational :=
  let original := (Line.segment first last).point time
  let point : Point Rational := ⟨original.re, original.im⟩
  let direction : Point Rational := ⟨last.re - first.re, last.im - first.im⟩
  let change := (flatConnection point).covariantDerivative direction direction ⟨0, 0⟩
  Turn.Differential.eta (⟨direction.x, direction.y⟩ : Pair Rational 1) ⟨change.x, change.y⟩

/-- The retained scalar connection evaluates every directed straight arc's actual zero turning. -/
public theorem straightCoefficient_zero (first last : Canonical) (time : Rational) :
    straightCoefficient first last time = 0 := by
  let original := (Line.segment first last).point time
  let point : Point Rational := ⟨original.re, original.im⟩
  let direction : Point Rational := ⟨last.re - first.re, last.im - first.im⟩
  have flat := Connection.Constant.covariantDerivative (flatConnection point) direction direction ⟨0, 0⟩
  unfold straightCoefficient
  change Turn.Differential.eta (⟨direction.x, direction.y⟩ : Pair Rational 1)
    ⟨((flatConnection point).covariantDerivative direction direction ⟨0, 0⟩).x,
      ((flatConnection point).covariantDerivative direction direction ⟨0, 0⟩).y⟩ = 0
  let ray : Pair Rational 1 := ⟨direction.x, direction.y⟩
  have stationary : (⟨0, 0⟩ : Pair Rational 1) = Pair.scale 0 ray := by
    apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1
  exact (congrArg (fun change : Point Rational => Turn.Differential.eta ray ⟨change.x, change.y⟩) flat).trans
    ((congrArg (Turn.Differential.eta ray) stationary).trans (Turn.Differential.radial 0 ray))

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean
