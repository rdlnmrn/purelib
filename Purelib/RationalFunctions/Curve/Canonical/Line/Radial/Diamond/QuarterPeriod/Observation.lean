module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Matrix.Operational.Named
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Comparison
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Geometric
/-! # Finite parameter laws for diamond-quarter observations -/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature

open Purelib.Approximation.Matrix.Operational

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Integration.Partition renaming Interval → Cell

/-- Integrate the original parameter derivative using the same retained tags and weights. -/
@[expose] public def parameterSlope (saved : Quadrature) (parameter : Rational) : Rational :=
  Cell.taggedReading saved.cells (parameterDerivative parameter)

/-- The combined period and derivative observations are the same tagged primitive derivative. -/
private theorem law_eq_primitive (saved : Quadrature) {parameter : Rational} (positive : 0 < parameter) :
    2 * parameter * saved.parameterSlope parameter + saved.read parameter =
      Cell.taggedReading saved.cells (primitiveDerivative parameter) := by
  rw [parameterSlope, read, ← Cell.taggedReading_linear]
  unfold Cell.taggedReading
  apply sum_congr
  intro cell _
  exact congrArg (fun reading => cell.signedLength * reading)
    (kernel_derivative_identity parameter cell.start (norm_pos positive cell.start).ne')

/-- The primitive derivative tags pay an endpoint difference of zero on the canonical quarter. -/
public theorem primitive_derivative_error (saved : Quadrature) {parameter lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (parameterFloor : lower ≤ parameter) :
    Fraction.abs (Cell.taggedReading saved.cells (primitiveDerivative parameter)) ≤
      (1 / 2 : Rational) ^ saved.depth * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * parameter)) := by
  let error := (1 / 2 : Rational) ^ saved.depth * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * parameter))
  have bounded (cell : Cell) (member : cell ∈ saved.cells) :
      Fraction.abs (primitive parameter cell.finish - primitive parameter cell.start -
        cell.signedLength * primitiveDerivative parameter cell.start) ≤ cell.signedLength * error := by
    have inside := saved.contained member
    have localPayment := abs_primitive_remainder_le positive unit parameterFloor inside.1 inside.2
    have width : cell.finish - cell.start = (1 / 2 : Rational) ^ saved.depth := saved.signedLength member
    refine localPayment.trans_eq ?_
    change (cell.finish - cell.start) ^ 2 * _ = (cell.finish - cell.start) * error
    rw [width]
    unfold error
    ring1
  have paid := saved.chain.taggedReading_sub_endpoint_le (primitive parameter) (primitiveDerivative parameter) bounded
  rw [primitive_start, primitive_finish, show (1 : Rational) - 0 = 1 by decide +kernel,
    Fraction.Field.one_mul, show (0 : Rational) - 0 = 0 by decide +kernel] at paid
  rw [show (0 : Rational) - Cell.taggedReading saved.cells (primitiveDerivative parameter) =
    -Cell.taggedReading saved.cells (primitiveDerivative parameter) by ring1, abs_neg_direct] at paid
  exact paid

/-- The observed quarter and its parameter slope satisfy the period law up to their dyadic payment. -/
public theorem parameter_law_error (saved : Quadrature) {parameter lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (parameterFloor : lower ≤ parameter) :
    Fraction.abs (2 * parameter * saved.parameterSlope parameter + saved.read parameter) ≤
      (1 / 2 : Rational) ^ saved.depth * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * parameter)) := by
  rw [law_eq_primitive saved (positive.trans_le parameterFloor)]
  exact saved.primitive_derivative_error positive unit parameterFloor

/-- A fixed positive denominator floor bounds the original quarter reading. -/
public theorem read_bounds (saved : Quadrature) {parameter lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (parameterFloor : lower ≤ parameter) :
    0 ≤ saved.read parameter ∧ saved.read parameter ≤ (lower / 2)⁻¹ := by
  have paid := saved.chain.taggedReading_bounds saved.ordered (kernel parameter)
    (fun cell _ => ⟨(kernel_pos (positive.trans_le parameterFloor) cell.start).le,
      kernel_le positive unit parameterFloor cell.start⟩)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at paid
  exact paid

/-- The original auxiliary slope of any quadrance at least one has magnitude at most four. -/
public theorem parameterSlope_abs_le (grid : Quadrature) {q : Rational} (floor : 1 ≤ q) :
    Fraction.abs (grid.parameterSlope q) ≤ 4 := by
  have localBound (cell : Cell) (member : cell ∈ grid.cells) :
      -4 ≤ parameterDerivative q cell.start ∧ parameterDerivative q cell.start ≤ 4 := by
    let t := cell.start
    have inside := (grid.contained member).1
    have qPos := (by decide +kernel : (0 : Rational) < 1).trans_le floor
    have cap := (kernel_le (lower := 1) (by decide +kernel) (by decide +kernel) floor t).trans_eq
      (show ((1 / 2 : Rational)⁻¹) = 2 by decide +kernel)
    have tsq := (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq (by decide +kernel : (1 : Rational)^2 = 1)
    have ksq := (Arithmetic.pow_le_pow_direct (kernel_pos qPos t).le cap 2).trans_eq
      (by decide +kernel : (2 : Rational) ^ 2 = 4)
    have ub := (Arithmetic.mul_le_mul_direct tsq ksq (Arithmetic.sq_nonneg_direct _) (by decide +kernel)).trans_eq
      (Fraction.Field.one_mul _)
    have lo := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct t) (Arithmetic.sq_nonneg_direct (kernel q t))
    have same : parameterDerivative q t = -(t ^ 2 * kernel q t ^ 2) := by unfold parameterDerivative; ring1
    rw [same]
    exact ⟨Arithmetic.neg_le_neg_direct ub,
      (Arithmetic.neg_le_neg_direct lo).trans (by decide +kernel)⟩
  have bound := grid.chain.taggedReading_bounds grid.ordered (parameterDerivative q) localBound
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at bound
  exact Basic.max_le bound.2 ((Arithmetic.neg_le_neg_direct bound.1).trans_eq (by ring1))

/-- The original parameter reading and derivative tags give a uniform second-order parameter defect. -/
public theorem read_parameter_remainder_le (saved : Quadrature) {first last lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (firstLower : lower ≤ first) (lastLower : lower ≤ last) :
    Fraction.abs (saved.read last - saved.read first - (last - first) * saved.parameterSlope first) ≤
      (last - first) ^ 2 * (lower / 2)⁻¹ ^ 3 := by
  let error := (last - first) ^ 2 * (lower / 2)⁻¹ ^ 3
  have source (cell : Cell) (member : cell ∈ saved.cells) :
      Fraction.abs (kernel last cell.start -
        ((last - first) * parameterDerivative first cell.start + kernel first cell.start)) ≤ error := by
    let time := cell.start
    have inside : 0 ≤ cell.start ∧ cell.start ≤ 1 := (saved.contained member).1
    have firstPos := kernel_pos (positive.trans_le firstLower) time
    have lastPos := kernel_pos (positive.trans_le lastLower) time
    have firstSq := Arithmetic.pow_le_pow_direct firstPos.le (kernel_le positive unit firstLower time) 2
    have lastLe := kernel_le positive unit lastLower time
    have tLe : time ^ 4 ≤ (1 : Rational) := by
      exact (Arithmetic.pow_le_pow_direct inside.1 inside.2 4).trans_eq (by decide +kernel)
    have combined := Arithmetic.mul_le_mul_direct firstSq lastLe lastPos.le
      (Arithmetic.sq_nonneg_direct ((lower / 2)⁻¹))
    have bounded := Arithmetic.mul_le_mul_direct tLe combined
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) lastPos.le)
      (by decide +kernel : (0 : Rational) ≤ 1)
    change Fraction.abs (kernel last time -
      ((last - first) * parameterDerivative first time + kernel first time)) ≤ _
    rw [show kernel last time - ((last - first) * parameterDerivative first time + kernel first time) =
      kernel last time - kernel first time - (last - first) * parameterDerivative first time by ring1,
      parameter_remainder first last time (norm_pos (positive.trans_le firstLower) time).ne'
        (norm_pos (positive.trans_le lastLower) time).ne']
    have powerNonnegative : 0 ≤ time ^ 4 :=
      (show (0 : Rational) = 0 ^ 4 by decide +kernel).trans_le
        (Arithmetic.pow_le_pow_direct (by decide +kernel) inside.1 4)
    rw [abs_of_nonnegative
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) powerNonnegative)
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) lastPos.le))]
    have budget := Arithmetic.mul_le_mul_of_nonneg_left_direct bounded (Arithmetic.sq_nonneg_direct (last - first))
    exact (show (last - first) ^ 2 * time ^ 4 * (kernel first time ^ 2 * kernel last time) =
      (last - first) ^ 2 * (time ^ 4 * (kernel first time ^ 2 * kernel last time)) by ring1).trans_le
      (budget.trans_eq (by unfold error; ring1))
  have comparison := saved.chain.weightedReading_sub_le saved.ordered
    (fun cell => kernel last cell.start)
    (fun cell => (last - first) * parameterDerivative first cell.start + kernel first cell.start)
    source
  change Fraction.abs (saved.read last -
    Cell.taggedReading saved.cells (fun time => (last - first) * parameterDerivative first time + kernel first time)) ≤
      (1 - 0) * error at comparison
  rw [Cell.taggedReading_linear, show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at comparison
  exact (show Fraction.abs (saved.read last - saved.read first - (last - first) * saved.parameterSlope first) =
    Fraction.abs (saved.read last -
      ((last - first) * Cell.taggedReading saved.cells (parameterDerivative first) +
        Cell.taggedReading saved.cells (kernel first))) by
      apply congrArg Fraction.abs
      change saved.read last - saved.read first - (last - first) * saved.parameterSlope first =
        saved.read last - ((last - first) * saved.parameterSlope first + saved.read first)
      ring1).trans_le comparison

/-- The tagged parameter-slope integral pays the difference of its original quarter readings.

The segment grid remains fixed at both endpoints and throughout the
parameter interval. The second dyadic grid bounds the accumulated local
Taylor remainders for exactly the same retained derivative estimator. -/
public theorem parameterSlope_endpoint_error (saved : Quadrature) (parameterSpan : Interval.Bounds)
    {lower : Rational} (positive : 0 < lower) (unit : lower ≤ 1)
    (parameterFloor : lower ≤ parameterSpan.lower) (depth : Nat) :
    Fraction.abs (saved.read parameterSpan.upper - saved.read parameterSpan.lower -
      Cell.taggedReading (Cell.dyadic parameterSpan depth) saved.parameterSlope) ≤
      parameterSpan.width * ((parameterSpan.width * (1 / 2 : Rational) ^ depth) *
        (lower / 2)⁻¹ ^ 3) := by
  apply (Cell.dyadic_chain parameterSpan depth).taggedReading_sub_endpoint_le
  intro cell member
  have inside := Cell.dyadic_contained parameterSpan depth member
  have width := Cell.dyadic_signedLength parameterSpan depth member
  have localBound := saved.read_parameter_remainder_le positive unit
    (parameterFloor.trans inside.1.1) (parameterFloor.trans inside.2.1)
  have rearrange :
      (cell.finish - cell.start) ^ 2 * (lower / 2)⁻¹ ^ 3 =
        cell.signedLength * (cell.signedLength * (lower / 2)⁻¹ ^ 3) := by
    change (cell.finish - cell.start) ^ 2 * _ = (cell.finish - cell.start) * ((cell.finish - cell.start) * _)
    ring1
  refine localBound.trans_eq (rearrange.trans ?_)
  exact congrArg (fun lapse => cell.signedLength * (lapse * (lower / 2)⁻¹ ^ 3)) width

/-- The original quarter readings obey the parameter resolvent bound on their common tags. -/
private theorem read_parameter_secant_le (saved : Quadrature) {first last lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (firstLower : lower ≤ first) (lastLower : lower ≤ last) :
    Fraction.abs (saved.read last - saved.read first) ≤
      Fraction.abs (last - first) * (lower / 2)⁻¹ ^ 2 := by
  let error := Fraction.abs (last - first) * (lower / 2)⁻¹ ^ 2
  have source (cell : Cell) (member : cell ∈ saved.cells) :
      Fraction.abs (kernel last cell.start - kernel first cell.start) ≤ error := by
    let time := cell.start
    have inside : 0 ≤ cell.start ∧ cell.start ≤ 1 := (saved.contained member).1
    have firstPos := kernel_pos (positive.trans_le firstLower) time
    have lastPos := kernel_pos (positive.trans_le lastLower) time
    have ceilingPos := Field.inv_pos_direct (Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 2))
    have firstNonzero := (norm_pos (positive.trans_le firstLower) time).ne'
    have lastNonzero := (norm_pos (positive.trans_le lastLower) time).ne'
    have rearrange : kernel last time - kernel first time =
        (first - last) * (time ^ 2 * (kernel first time * kernel last time)) :=
      (parameter_sub first last time firstNonzero lastNonzero).trans (by ring1)
    have timeLe : time ^ 2 ≤ (1 : Rational) := by
      exact (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq (by decide +kernel)
    have product := Arithmetic.mul_le_mul_direct (kernel_le positive unit firstLower time)
      (kernel_le positive unit lastLower time) lastPos.le ceilingPos.le
    have all := Arithmetic.mul_le_mul_direct timeLe product (Arithmetic.mul_nonneg_direct firstPos.le lastPos.le)
      (by decide +kernel : (0 : Rational) ≤ 1)
    change Fraction.abs (kernel last time - kernel first time) ≤ _
    rw [rearrange, abs_mul_direct,
      abs_of_nonnegative (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
        (Arithmetic.mul_nonneg_direct firstPos.le lastPos.le)), abs_sub_comm_direct first last]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct all (Arithmetic.abs_nonneg_direct _)).trans_eq
      (by unfold error; ring1)
  have comparison := saved.chain.weightedReading_sub_le saved.ordered
    (fun cell => kernel last cell.start) (fun cell => kernel first cell.start) source
  change Fraction.abs (saved.read last - saved.read first) ≤ (1 - 0) * error at comparison
  rwa [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at comparison

/-- Budget the quadratic parameter defect of the original weighted square. -/
private theorem square_parameter_remainder_le (saved : Quadrature) {first last lower upper : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (firstLower : lower ≤ first) (lastLower : lower ≤ last)
    (firstUpper : first ≤ upper) :
    Fraction.abs (last * saved.read last ^ 2 - first * saved.read first ^ 2 -
      (last - first) * (saved.read first * (2 * first * saved.parameterSlope first + saved.read first))) ≤
        (last - first) ^ 2 * (3 * upper * (lower / 2)⁻¹ ^ 4 + 2 * (lower / 2)⁻¹ ^ 3) := by
  let left := saved.read first
  let right := saved.read last
  let delta := last - first
  let ceiling := (lower / 2)⁻¹
  let firstError := right - left - delta * saved.parameterSlope first
  have firstNonnegative := positive.le.trans firstLower
  have upperNonnegative := firstNonnegative.trans firstUpper
  have ceilingNonnegative : 0 ≤ ceiling :=
    (Field.inv_pos_direct (Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 2))).le
  have leftBound : 0 ≤ left ∧ left ≤ ceiling := saved.read_bounds positive unit firstLower
  have rightBound : 0 ≤ right ∧ right ≤ ceiling := saved.read_bounds positive unit lastLower
  have secant : Fraction.abs (right - left) ≤ Fraction.abs delta * ceiling ^ 2 :=
    saved.read_parameter_secant_le positive unit firstLower lastLower
  have remainder : Fraction.abs firstError ≤ delta ^ 2 * ceiling ^ 3 :=
    saved.read_parameter_remainder_le positive unit firstLower lastLower
  have weightedFirst :
      Fraction.abs (2 * first * left * firstError) ≤ delta ^ 2 * (2 * upper * ceiling ^ 4) := by
    have firstFactor := Arithmetic.mul_le_mul_direct firstUpper leftBound.2 leftBound.1 upperNonnegative
    have twice := Arithmetic.mul_le_mul_of_nonneg_left_direct firstFactor (by decide +kernel : (0 : Rational) ≤ 2)
    have twiceCoefficients : 2 * first * left ≤ 2 * upper * ceiling := by
      calc
        2 * first * left = 2 * (first * left) := by ring1
        _ ≤ 2 * (upper * ceiling) := twice
        _ = 2 * upper * ceiling := by ring1
    rw [abs_mul_direct, abs_of_nonnegative (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) firstNonnegative) leftBound.1)]
    exact (Arithmetic.mul_le_mul_direct twiceCoefficients remainder (Arithmetic.abs_nonneg_direct _)
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) upperNonnegative)
        ceilingNonnegative)).trans_eq (by ring1)
  have weightedSecond :
      Fraction.abs (delta * (right - left) * (right + left)) ≤ delta ^ 2 * (2 * ceiling ^ 3) := by
    have sumNonnegative : 0 ≤ right + left := by
      have raw := Arithmetic.add_le_add_direct rightBound.1 leftBound.1
      change (0 : Rational) ≤ right + left at raw
      exact raw
    rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative sumNonnegative]
    have first := Arithmetic.mul_le_mul_of_nonneg_left_direct secant (Arithmetic.abs_nonneg_direct delta)
    have second := Arithmetic.add_le_add_direct rightBound.2 leftBound.2
    refine (Arithmetic.mul_le_mul_direct first second sumNonnegative
      (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct delta)
        (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct delta)
          (Arithmetic.sq_nonneg_direct _)))).trans_eq ?_
    rw [show Fraction.abs delta * (Fraction.abs delta * ceiling ^ 2) * (ceiling + ceiling) =
      (Fraction.abs delta) ^ 2 * (2 * ceiling ^ 3) by ring1, abs_sq_direct]
  have weightedThird :
      Fraction.abs (first * (right - left) ^ 2) ≤ delta ^ 2 * (upper * ceiling ^ 4) := by
    have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) secant 2
    rw [abs_sq_direct] at squared
    rw [abs_of_nonnegative (Arithmetic.mul_nonneg_direct firstNonnegative (Arithmetic.sq_nonneg_direct _))]
    refine (Arithmetic.mul_le_mul_direct firstUpper squared
      (Arithmetic.sq_nonneg_direct _) upperNonnegative).trans_eq ?_
    rw [show upper * (Fraction.abs delta * ceiling ^ 2) ^ 2 =
      (Fraction.abs delta) ^ 2 * (upper * ceiling ^ 4) by ring1, abs_sq_direct]
  have identity :
      last * saved.read last ^ 2 - first * saved.read first ^ 2 -
        (last - first) * (saved.read first * (2 * first * saved.parameterSlope first + saved.read first)) =
        (2 * first * left * firstError + delta * (right - left) * (right + left)) +
          first * (right - left) ^ 2 := by
    unfold firstError delta left right
    ring1
  rw [identity]
  exact (abs_add_le_direct _ _).trans
    ((Arithmetic.add_le_add_direct
      ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct weightedFirst weightedSecond))
      weightedThird).trans_eq (by unfold ceiling delta; ring1))

/-- The weighted square has a finite constancy certificate on an original positive parameter interval.

The period grid and the parameter grid have independent depths. The first
term pays the observed period law and the second pays the accumulated
parameter Taylor remainder along the actual dyadic chain. -/
public theorem parameter_square_error (saved : Quadrature) (parameterSpan : Interval.Bounds)
    {lower : Rational} (positive : 0 < lower) (unit : lower ≤ 1)
    (parameterFloor : lower ≤ parameterSpan.lower) (depth : Nat) :
    Fraction.abs (parameterSpan.upper * saved.read parameterSpan.upper ^ 2 -
      parameterSpan.lower * saved.read parameterSpan.lower ^ 2) ≤
      parameterSpan.width * ((1 / 2 : Rational) ^ saved.depth *
        ((lower / 2)⁻¹ ^ 3 * (5 + 3 * parameterSpan.upper)) +
        (parameterSpan.width * (1 / 2 : Rational) ^ depth) *
          (3 * parameterSpan.upper * (lower / 2)⁻¹ ^ 4 + 2 * (lower / 2)⁻¹ ^ 3)) := by
  let ceiling := (lower / 2)⁻¹
  let parameterLapse := parameterSpan.width * (1 / 2 : Rational) ^ depth
  let stageError := (1 / 2 : Rational) ^ saved.depth * (ceiling ^ 3 * (5 + 3 * parameterSpan.upper))
  let secondOrder := 3 * parameterSpan.upper * ceiling ^ 4 + 2 * ceiling ^ 3
  let value (parameter : Rational) := parameter * saved.read parameter ^ 2
  let slope (parameter : Rational) :=
    saved.read parameter * (2 * parameter * saved.parameterSlope parameter + saved.read parameter)
  let cells := Cell.dyadic parameterSpan depth
  have ceilNonnegative : 0 ≤ ceiling :=
    (Field.inv_pos_direct (Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 2))).le
  have meshNonnegative : 0 ≤ (1 / 2 : Rational) ^ saved.depth :=
    Arithmetic.pow_nonneg_direct (by decide +kernel) saved.depth
  have boundedSlope (parameter : Rational) (inside : parameterSpan.Contains parameter) :
      Fraction.abs (slope parameter) ≤ stageError := by
    have parameterLower := parameterFloor.trans inside.1
    have readBound := saved.read_bounds positive unit parameterLower
    have paid := saved.parameter_law_error positive unit parameterLower
    have wider : 5 + 3 * parameter ≤ 5 + 3 * parameterSpan.upper :=
      Arithmetic.add_le_add_direct (Basic.le_refl _)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2 (by decide +kernel))
    have enlarged := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct wider (Arithmetic.sq_nonneg_direct ceiling)) meshNonnegative
    unfold slope
    rw [abs_mul_direct, abs_of_nonnegative readBound.1]
    exact (Arithmetic.mul_le_mul_direct readBound.2 (paid.trans enlarged)
      (Arithmetic.abs_nonneg_direct _) ceilNonnegative).trans_eq (by unfold stageError ceiling; ring1)
  have bounded (cell : Cell) (member : cell ∈ cells) :
      Fraction.abs (value cell.finish - value cell.start - cell.signedLength * 0) ≤
        cell.signedLength * (stageError + parameterLapse * secondOrder) := by
    have inside := Cell.dyadic_contained parameterSpan depth member
    have width : cell.signedLength = parameterLapse := Cell.dyadic_signedLength parameterSpan depth member
    have nonnegative : 0 ≤ cell.signedLength :=
      Arithmetic.sub_nonneg_direct (Cell.dyadic_ordered parameterSpan depth cell member)
    have remainder := saved.square_parameter_remainder_le positive unit
      (parameterFloor.trans inside.1.1) (parameterFloor.trans inside.2.1) inside.1.2
    change Fraction.abs (value cell.finish - value cell.start -
      cell.signedLength * slope cell.start) ≤ cell.signedLength ^ 2 * secondOrder at remainder
    have drift : Fraction.abs (cell.signedLength * slope cell.start) ≤ cell.signedLength * stageError := by
      rw [abs_mul_direct, abs_of_nonnegative nonnegative]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (boundedSlope cell.start inside.1) nonnegative
    rw [show value cell.finish - value cell.start - cell.signedLength * 0 =
      (value cell.finish - value cell.start - cell.signedLength * slope cell.start) +
        cell.signedLength * slope cell.start by ring1]
    refine (abs_add_le_direct _ _).trans
      ((Arithmetic.add_le_add_direct remainder drift).trans_eq ?_)
    rw [← width]
    ring1
  have total := (Cell.dyadic_chain parameterSpan depth).taggedReading_sub_endpoint_le value (fun _ => 0) bounded
  have zeroReading : Cell.taggedReading cells (fun _ => 0) = 0 := by
    unfold Cell.taggedReading
    exact (sum_congr _ (fun _ => (0 : Rational)) cells (fun _ _ => Fraction.Field.mul_zero_direct _)).trans
      (sum_zero cells)
  rw [zeroReading] at total
  have removeZero : value parameterSpan.upper - value parameterSpan.lower - 0 =
      value parameterSpan.upper - value parameterSpan.lower := by ring1
  rw [removeZero] at total
  exact total

/-- The original weighted-square error scale at a common dyadic depth. -/
public def squareScale (parameterSpan : Interval.Bounds) (lower : Rational) : Rational :=
  let width := parameterSpan.width
  let ceiling := (lower / 2)⁻¹
  let upper := parameterSpan.upper
  let first := ceiling ^ 3 * (5 + 3 * upper)
  let second := 3 * upper * ceiling ^ 4 + 2 * ceiling ^ 3
  width * (first + width * second)

/-- The bounds of the original positive parameter interval give a nonnegative error scale. -/
public theorem squareScale_nonnegative (parameterSpan : Interval.Bounds) {lower : Rational}
    (positive : 0 < lower) (parameterFloor : lower ≤ parameterSpan.lower) :
    0 ≤ squareScale parameterSpan lower := by
  let width := parameterSpan.width
  let ceiling := (lower / 2)⁻¹
  let upper := parameterSpan.upper
  let first := ceiling ^ 3 * (5 + 3 * upper)
  let second := 3 * upper * ceiling ^ 4 + 2 * ceiling ^ 3
  have widthNonnegative : 0 ≤ width := Arithmetic.sub_nonneg_direct parameterSpan.valid
  have ceilingNonnegative : 0 ≤ ceiling :=
    (Field.inv_pos_direct (Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 2))).le
  have upperNonnegative : 0 ≤ upper := positive.le.trans (parameterFloor.trans parameterSpan.valid)
  have addition {left right : Rational} (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right) :
      0 ≤ left + right :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct leftNonnegative rightNonnegative)
  have firstNonnegative : 0 ≤ first :=
    Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct ceilingNonnegative 3)
      (addition (by decide +kernel) (Arithmetic.mul_nonneg_direct (by decide +kernel) upperNonnegative))
  have secondNonnegative : 0 ≤ second :=
    addition (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) upperNonnegative)
      (Arithmetic.pow_nonneg_direct ceilingNonnegative 4))
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.pow_nonneg_direct ceilingNonnegative 3))
  exact Arithmetic.mul_nonneg_direct widthNonnegative
    (addition firstNonnegative (Arithmetic.mul_nonneg_direct widthNonnegative secondNonnegative))

/-- The common-depth weighted-square estimate is the same original dyadic error scale. -/
private theorem parameter_square_error_same_depth (saved : Quadrature) (parameterSpan : Interval.Bounds)
    {lower : Rational} (positive : 0 < lower) (unit : lower ≤ 1)
    (parameterFloor : lower ≤ parameterSpan.lower) :
    Fraction.abs (parameterSpan.upper * saved.read parameterSpan.upper ^ 2 -
      parameterSpan.lower * saved.read parameterSpan.lower ^ 2) ≤
      (1 / 2 : Rational) ^ saved.depth * squareScale parameterSpan lower :=
  (saved.parameter_square_error _ positive unit parameterFloor saved.depth).trans_eq (by
    unfold squareScale
    ring1)

/-- The same positive calibration floor pays square-scale comparison under original interval inclusion. -/
private theorem squareScale_mono (small large : Interval.Bounds) {lower : Rational}
    (positive : 0 < lower) (smallFloor : lower ≤ small.lower)
    (lowLe : large.lower ≤ small.lower) (highLe : small.upper ≤ large.upper) :
    squareScale small lower ≤ squareScale large lower := by
  let ceiling := (lower / 2)⁻¹
  let first (upper : Rational) := ceiling ^ 3 * (5 + 3 * upper)
  let second (upper : Rational) := 3 * upper * ceiling ^ 4 + 2 * ceiling ^ 3
  have widthLe : small.width ≤ large.width := Arithmetic.sub_le_sub_direct highLe lowLe
  have widthNonnegative : 0 ≤ small.width := Arithmetic.sub_nonneg_direct small.valid
  have limitNonnegative := widthNonnegative.trans widthLe
  have topNonnegative := positive.le.trans (smallFloor.trans small.valid)
  have ceilingNonnegative : 0 ≤ ceiling :=
    (Field.inv_pos_direct (Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 2))).le
  have cubeNonnegative := Arithmetic.pow_nonneg_direct ceilingNonnegative 3
  have fourthNonnegative := Arithmetic.pow_nonneg_direct ceilingNonnegative 4
  have addNonnegative {left right : Rational} (firstNonnegative : 0 ≤ left) (lastNonnegative : 0 ≤ right) :
      0 ≤ left + right :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct firstNonnegative lastNonnegative)
  have firstNonnegative : 0 ≤ first small.upper :=
    Arithmetic.mul_nonneg_direct cubeNonnegative (addNonnegative (by decide +kernel)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) topNonnegative))
  have secondNonnegative : 0 ≤ second small.upper :=
    addNonnegative
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) topNonnegative)
        fourthNonnegative)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) cubeNonnegative)
  have threeLe : 3 * small.upper ≤ 3 * large.upper :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct highLe (by decide +kernel)
  have firstLe : first small.upper ≤ first large.upper :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl (5 : Rational)) threeLe) cubeNonnegative
  have secondLe : second small.upper ≤ second large.upper :=
    Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_right_direct threeLe fourthNonnegative)
      (Basic.le_refl _)
  exact Arithmetic.mul_le_mul_direct widthLe
    (Arithmetic.add_le_add_direct firstLe
      (Arithmetic.mul_le_mul_direct widthLe secondLe secondNonnegative limitNonnegative))
    (addNonnegative firstNonnegative (Arithmetic.mul_nonneg_direct widthNonnegative secondNonnegative))
    limitNonnegative

/-- One fixed shared dyadic grid pays the quarter-square comparison throughout its positive parameter interval.

Both the evaluated parameter and the Euclidean reference belong to the
same bounded interval. The same interval determines one uniform budget
for the displayed stage, independent of the evaluated parameter. -/
public theorem parameter_square_to_one_error (saved : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (containsOne : domain.Contains 1)
    {parameter : Rational} (inside : domain.Contains parameter) :
    Fraction.abs (parameter * saved.read parameter ^ 2 - saved.read 1 ^ 2) ≤
      (1 / 2 : Rational) ^ saved.depth * squareScale domain domain.lower := by
  let first := min 1 parameter
  let last := max 1 parameter
  have ordered : first ≤ last := (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)
  let comparison : Interval.Bounds := ⟨first, last, ordered⟩
  have firstFloor : domain.lower ≤ comparison.lower := Basic.le_min containsOne.1 inside.1
  have lastCeiling : comparison.upper ≤ domain.upper := Basic.max_le containsOne.2 inside.2
  have compared := saved.parameter_square_error_same_depth comparison positive containsOne.1 firstFloor
  have widened := compared.trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (squareScale_mono comparison domain positive firstFloor
      firstFloor lastCeiling) (Arithmetic.pow_nonneg_direct (by decide +kernel) saved.depth))
  change Fraction.abs (max 1 parameter * saved.read (max 1 parameter) ^ 2 -
    min 1 parameter * saved.read (min 1 parameter) ^ 2) ≤ _ at widened
  rcases Basic.le_total 1 parameter with greater | smaller
  · rw [Basic.max_eq_right greater, Basic.min_eq_left greater, Fraction.Field.one_mul] at widened
    exact widened
  · rw [Basic.max_eq_left smaller, Basic.min_eq_right smaller, Fraction.Field.one_mul,
      abs_sub_comm_direct] at widened
    exact widened

/-- Choose a finite dyadic period grid paying the requested weighted-square constancy error.

The same chosen depth pays the parameter subdivision in the proof. The
returned quadrature keeps the exact period grid and its signed readings. -/
public def squareAtAccuracy (parameterSpan : Interval.Bounds) {lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (parameterFloor : lower ≤ parameterSpan.lower)
    (tolerance : Rational) (requested : 0 < tolerance) :
    { saved : Quadrature // Fraction.abs (parameterSpan.upper * saved.read parameterSpan.upper ^ 2 -
        parameterSpan.lower * saved.read parameterSpan.lower ^ 2) ≤ tolerance } := by
  let scale := squareScale parameterSpan lower
  let depth := Depth.rateDepth (1 / 2 : Rational) scale tolerance
  let saved := build depth
  have finite : (1 / 2 : Rational) ^ depth * scale ≤ tolerance :=
    Depth.rateDepth_sufficient (by decide +kernel) (by decide +kernel)
      (squareScale_nonnegative parameterSpan positive parameterFloor) requested
  have bound := parameter_square_error_same_depth saved _ positive unit parameterFloor
  have depthReadback : saved.depth = depth := build_depth depth
  rw [depthReadback] at bound
  exact ⟨saved, bound.trans finite⟩

/-- Positive bounded parameters give a uniform lower bound on the original quarter reading.

The original tags all stay on the unit segment, so each original norm
is at most one plus the supplied parameter ceiling. -/
public theorem read_lower (saved : Quadrature) {parameter upper : Rational}
    (positive : 0 < parameter) (upperParameter : parameter ≤ upper) :
    (1 + upper)⁻¹ ≤ saved.read parameter := by
  have lowerPositive : 0 < min 1 parameter := Basic.lt_min (by decide +kernel) positive
  have source (cell : Cell) (member : cell ∈ saved.cells) :
      (1 + upper)⁻¹ ≤ kernel parameter cell.start ∧ kernel parameter cell.start ≤ (min 1 parameter / 2)⁻¹ := by
    have inside : 0 ≤ cell.start ∧ cell.start ≤ 1 := (saved.contained member).1
    have xNonnegative := Arithmetic.sub_nonneg_direct inside.2
    have xLe : 1 - cell.start ≤ 1 :=
      (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by ring1)
    have xSquared := (Arithmetic.pow_le_pow_direct xNonnegative xLe 2).trans_eq
      (by decide +kernel : (1 : Rational) ^ 2 = 1)
    have ySquared := (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq
      (by decide +kernel : (1 : Rational) ^ 2 = 1)
    have yWeighted : parameter * cell.start ^ 2 ≤ upper :=
      (Arithmetic.mul_le_mul_of_nonneg_left_direct ySquared positive.le).trans
        ((show parameter * 1 = parameter by ring1).trans_le upperParameter)
    have bound : norm parameter cell.start ≤ 1 + upper := Arithmetic.add_le_add_direct xSquared yWeighted
    exact ⟨Field.inv_le_inv_of_pos_direct (norm_pos positive cell.start) bound,
      kernel_le lowerPositive (Basic.min_le_left _ _) (Basic.min_le_right _ _) cell.start⟩
  have paid := (saved.chain.taggedReading_bounds saved.ordered (kernel parameter) source).1
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

/-- A positive lower parameter and its actual ceiling bound the weighted observation away from zero. -/
public theorem density_lower (saved : Quadrature) {parameter lower upper : Rational}
    (positive : 0 < lower) (lowerParameter : lower ≤ parameter) (upperParameter : parameter ≤ upper) :
    lower / (1 + upper) ≤ saved.density parameter := by
  have parameterPositive := positive.trans_le lowerParameter
  have upperPositive := parameterPositive.trans_le upperParameter
  have denominatorPositive : 0 < 1 + upper :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) upperPositive.le
  rw [Fraction.Field.div_eq_mul_inv_direct, density]
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct lowerParameter
    (Field.inv_pos_direct denominatorPositive).le).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (saved.read_lower parameterPositive upperParameter)
      parameterPositive.le)

/-- The actual Euclidean reference has a positive denominator and inverse at most one. -/
private theorem reference_inverse (saved : Quadrature) :
    0 < saved.read 1 ∧ 0 < (saved.read 1)⁻¹ ∧ (saved.read 1)⁻¹ ≤ 1 := by
  have positive := (by decide +kernel : (0 : Rational) < 1).trans_le saved.one_le_read_one
  exact ⟨positive, Field.inv_pos_direct positive, (Field.inv_le_inv_of_pos_direct
    (by decide +kernel : (0 : Rational) < 1) saved.one_le_read_one).trans_eq (by decide +kernel)⟩

/-- The weighted-square payment calibrates the product of the density and its original quarter period.

The product uses the same original tagged period and divides by the same
Euclidean reference. This is the period step for comparing local signed
corner readings in Euclidean full-turn units. -/
public theorem calibrated_density_period_error (saved : Quadrature) {parameter allowance : Rational}
    (paid : Fraction.abs (parameter * saved.read parameter ^ 2 - saved.read 1 ^ 2) ≤ allowance) :
    Fraction.abs ((saved.density parameter / saved.read 1) * saved.read parameter - saved.read 1) ≤
      allowance := by
  let reference := saved.read 1
  have ⟨referencePositive, inversePositive, inverseLe⟩ := saved.reference_inverse
  have inverseCancel : reference * reference⁻¹ = 1 := Fraction.Field.mul_inv_cancel _ referencePositive.ne'
  have correction : (saved.density parameter / saved.read 1) * saved.read parameter - saved.read 1 =
      (parameter * saved.read parameter ^ 2 - reference ^ 2) * reference⁻¹ := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    change saved.density parameter * reference⁻¹ * saved.read parameter - reference = _
    rw [show saved.density parameter = parameter * saved.read parameter from rfl]
    calc
      _ = parameter * saved.read parameter ^ 2 * reference⁻¹ -
          reference * (reference * reference⁻¹) := by rw [inverseCancel]; ring1
      _ = _ := by ring1
  rw [correction, abs_mul_direct, abs_of_nonnegative inversePositive.le]
  exact (Arithmetic.mul_le_mul_direct paid inverseLe inversePositive.le
    ((Arithmetic.abs_nonneg_direct _).trans paid)).trans_eq (by ring1)

/-- A shared Euclidean quarter denominator transfers the weighted-square payment to the period density.

The actual density quotient is squared at the original parameter and its
own sampled Euclidean period. The same squared-period discrepancy pays
its original determinant, with a single rational parameter factor. -/
public theorem calibrated_density_square_error (saved : Quadrature) {parameter allowance : Rational}
    (nonnegative : 0 ≤ parameter)
    (paid : Fraction.abs (parameter * saved.read parameter ^ 2 - saved.read 1 ^ 2) ≤ allowance) :
    Fraction.abs ((saved.density parameter / saved.read 1) ^ 2 - parameter) ≤ parameter * allowance := by
  let reference := saved.read 1
  have oneLe : 1 ≤ reference := saved.one_le_read_one
  have referencePositive := (by decide +kernel : (0 : Rational) < 1).trans_le oneLe
  have inversePositive := Field.inv_pos_direct referencePositive
  have inverseLe : reference⁻¹ ≤ 1 :=
    (Field.inv_le_inv_of_pos_direct (by decide +kernel : (0 : Rational) < 1) oneLe).trans_eq (by decide +kernel)
  have inverseSq : reference⁻¹ ^ 2 ≤ (1 : Rational) :=
    (Arithmetic.pow_le_pow_direct inversePositive.le inverseLe 2).trans_eq (by decide +kernel)
  have inverseCancel : reference * reference⁻¹ = 1 := Fraction.Field.mul_inv_cancel _ referencePositive.ne'
  have correction : (saved.density parameter / saved.read 1) ^ 2 - parameter =
      (parameter * (parameter * saved.read parameter ^ 2 - reference ^ 2)) * reference⁻¹ ^ 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    change (saved.density parameter * reference⁻¹) ^ 2 - parameter = _
    rw [show saved.density parameter = parameter * saved.read parameter from rfl]
    calc
      _ = (parameter * saved.read parameter * reference⁻¹) ^ 2 -
          parameter * (reference * reference⁻¹) ^ 2 := by rw [inverseCancel]; ring1
      _ = _ := by ring1
  rw [correction, abs_mul_direct, abs_mul_direct, abs_of_nonnegative nonnegative,
    abs_of_nonnegative (Arithmetic.sq_nonneg_direct _)]
  exact (Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct paid nonnegative) inverseSq
    (Arithmetic.sq_nonneg_direct _) (Arithmetic.mul_nonneg_direct nonnegative
      ((Arithmetic.abs_nonneg_direct _).trans paid))).trans_eq (by ring1)

/-- Compare the retained period density with a supplied exact positive rational determinant factor.

The payment comes from factoring the difference of the two squared readings.
The supplied factor is a positive lower bound for their sum. -/
public theorem calibrated_density_factor_error (saved : Quadrature) {parameter density allowance : Rational}
    (positive : 0 < density) (factored : density ^ 2 = parameter)
    (paid : Fraction.abs (parameter * saved.read parameter ^ 2 - saved.read 1 ^ 2) ≤ allowance) :
    Fraction.abs (saved.density parameter / saved.read 1 - density) ≤ parameter * allowance / density := by
  let reading := saved.density parameter / saved.read 1
  have parameterPos : 0 < parameter := (Arithmetic.pow_pos_direct positive 2).trans_eq factored
  let lower := min 1 parameter
  have lowerPos : 0 < lower := Basic.lt_min (by decide +kernel) parameterPos
  have densityNonnegative := (saved.density_bounds lowerPos (Basic.min_le_left _ _)
    (Basic.min_le_right _ _) (Basic.le_refl parameter)).1
  have denominatorPos := (by decide +kernel : (0 : Rational) < 1).trans_le saved.one_le_read_one
  have readingNonnegative : 0 ≤ reading := Field.div_nonneg_direct densityNonnegative denominatorPos.le
  have square := saved.calibrated_density_square_error parameterPos.le paid
  change Fraction.abs (reading ^ 2 - parameter) ≤ parameter * allowance at square
  have difference : reading ^ 2 - density ^ 2 = (reading - density) * (reading + density) := by ring1
  have sumNonnegative : 0 ≤ reading + density :=
    (by ring1 : (0 : Rational) = 0 + 0).trans_le
      (Arithmetic.add_le_add_direct readingNonnegative positive.le)
  rw [← show reading ^ 2 - density ^ 2 = reading ^ 2 - parameter from
    congrArg (fun value => reading ^ 2 - value) factored, difference, abs_mul_direct,
    abs_of_nonnegative sumNonnegative] at square
  have floor : density ≤ reading + density :=
    (by ring1 : density = 0 + density).trans_le
      (Arithmetic.add_le_add_direct readingNonnegative (Basic.le_refl density))
  change Fraction.abs (reading - density) ≤ _
  exact (Field.le_div_iff_pos positive).mpr
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct floor (Arithmetic.abs_nonneg_direct _)).trans square)
/-- A reciprocal parameter removes the original weight from the same retained sum. -/
private theorem read_eq_inv_weighted (saved : Quadrature) {parameter : Rational}
    (nonzero : parameter ≠ 0) : parameter⁻¹ * saved.density parameter = saved.read parameter := by
  unfold density
  rw [show parameter⁻¹ * (parameter * saved.read parameter) =
    (parameter⁻¹ * parameter) * saved.read parameter by ring1,
    Fraction.Field.inv_mul_cancel _ nonzero, Fraction.Field.one_mul]

/-- The time slope for the unweighted kernel at a positive parameter is nonnegative. -/
private theorem readSlope_nonnegative {parameter lower : Rational} (positive : 0 < parameter) :
    0 ≤ parameter⁻¹ * densityTimeSlope lower parameter :=
  Arithmetic.mul_nonneg_direct (Field.inv_pos_direct positive).le
    (densityTimeSlope_nonnegative positive.le)

/-- Two independently retained quarter grids compare the same unweighted kernel. -/
public theorem read_depth_error (first last : Quadrature) {parameter lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (parameterFloor : lower ≤ parameter) :
    Fraction.abs (first.read parameter - last.read parameter) ≤
      (parameter⁻¹ * densityTimeSlope lower parameter) *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth) := by
  have parameterPositive := positive.trans_le parameterFloor
  have inversePositive := Field.inv_pos_direct parameterPositive
  have weighted := first.weighted_depth_error last positive unit parameterFloor (Basic.le_refl parameter)
    (show Fraction.abs parameter⁻¹ ≤ parameter⁻¹ from
      (abs_of_nonnegative inversePositive.le).trans_le (Basic.le_refl _))
  rw [first.read_eq_inv_weighted parameterPositive.ne', last.read_eq_inv_weighted parameterPositive.ne'] at weighted
  exact weighted.trans_eq (by ring1)

/-- The exact original two raw quarter samples have a finite geometric squared movement bound. -/
private theorem read_later_close {parameter lower : Rational} (positive : 0 < lower) (unit : lower ≤ 1)
    (parameterFloor : lower ≤ parameter) {earlier later : Nat} (ordered : earlier ≤ later) :
    Canonical.normSq ((⟨(build later).read parameter, 0⟩ : Canonical) - ⟨(build earlier).read parameter, 0⟩) ≤
      quarterRadius ((2 * (parameter⁻¹ * densityTimeSlope lower parameter)) ^ 2) earlier := by
  let slope := parameter⁻¹ * densityTimeSlope lower parameter
  let previous := (build earlier).read parameter
  let following := (build later).read parameter
  have slopeNonnegative : 0 ≤ slope := readSlope_nonnegative (positive.trans_le parameterFloor)
  have depthBound := (build later).read_depth_error (build earlier) positive unit parameterFloor
  rw [build_depth, build_depth] at depthBound
  have halfNonnegative : 0 ≤ (1 / 2 : Rational) := by decide +kernel
  have laterPow := Depth.power_antitone halfNonnegative (by decide +kernel) ordered
  have sumLe := Arithmetic.add_le_add_direct laterPow (Basic.le_refl ((1 / 2 : Rational) ^ earlier))
  have rawBound : Fraction.abs (following - previous) ≤ (2 * slope) * (1 / 2 : Rational) ^ earlier :=
    (depthBound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct sumLe slopeNonnegative)).trans_eq (by
      change slope * ((1 / 2 : Rational) ^ earlier + (1 / 2 : Rational) ^ earlier) = _
      ring1)
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) rawBound 2
  rw [abs_sq_direct] at squared
  have powerSquare : ((1 / 2 : Rational) ^ earlier) ^ 2 = (1 / 4 : Rational) ^ earlier := by
    calc
      _ = (1 / 2 : Rational) ^ earlier * (1 / 2 : Rational) ^ earlier := by ring1
      _ = ((1 / 2 : Rational) * (1 / 2 : Rational)) ^ earlier :=
        (Fraction.Field.mul_pow_direct _ _ earlier).symm
      _ = _ := congrArg (fun value : Rational => value ^ earlier) (by decide +kernel)
  calc
    _ = (following - previous) ^ 2 := by
      change (following - previous) * (following - previous) + ((0 : Rational) - 0) * (0 - 0) = _
      ring1
    _ ≤ (2 * slope * (1 / 2 : Rational) ^ earlier) ^ 2 := squared
    _ = _ := by
      rw [Fraction.Field.mul_pow_direct, powerSquare, quarterRadius_eq_mul_pow]

/-- Every original quarter sample has the same uniform squared-norm ceiling. -/
private theorem read_center_bound {parameter lower : Rational} (positive : 0 < lower) (unit : lower ≤ 1)
    (parameterFloor : lower ≤ parameter) (index : Nat) :
    Canonical.normSq (⟨(build index).read parameter, 0⟩ : Canonical) ≤ (lower / 2)⁻¹ ^ 2 := by
  let value := (build index).read parameter
  have bounds := (build index).read_bounds positive unit parameterFloor
  calc
    _ = value ^ 2 := by
      change value * value + (0 : Rational) * 0 = _
      ring1
    _ ≤ _ := Arithmetic.pow_le_pow_direct bounds.1 bounds.2 2

/-- Read the actual dyadic quarter sums as a productive finite observation of a positive parameter.

Each displayed sample uses the original kernel at the original dyadic
tags. The retained error scale follows from their two-grid comparison and
the uniform reciprocal bound supplies the sample ceiling. -/
public def observation (parameter : Rational) (positive : 0 < parameter) : GeometricApproximation :=
  let lower := min 1 parameter
  let lowerPositive : 0 < lower := Basic.lt_min (by decide +kernel) positive
  let unit : lower ≤ 1 := Basic.min_le_left _ _
  let lowerParameter : lower ≤ parameter := Basic.min_le_right _ _
  {
    sample := fun index => ⟨(build index).read parameter, 0⟩
    errorScale := (2 * (parameter⁻¹ * densityTimeSlope lower parameter)) ^ 2
    errorScale_nonneg := Arithmetic.sq_nonneg_direct _
    later_close := by
      intro earlier later ordered
      rw [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical]
      exact @read_later_close parameter lower lowerPositive unit lowerParameter earlier later ordered
    centerBound := (lower / 2)⁻¹ ^ 2
    centerBound_nonneg := Arithmetic.sq_nonneg_direct _
    sample_bounded := by
      intro index
      rw [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical]
      exact @read_center_bound parameter lower lowerPositive unit lowerParameter index
  }

/-- The productive quarter source retains the actual grid rather than resampling another name. -/
public theorem observation_sample (parameter : Rational) (positive : 0 < parameter) (index : Nat) :
    (observation parameter positive).sample index = ⟨(build index).read parameter, 0⟩ := (rfl)

/-- The equal-stage arithmetic gives the weighted square of one original quarter sample. -/
private theorem weightedSquare_readback (parameter : Rational) (actual : GeometricApproximation) (index : Nat) :
    ((GeometricApproximation.exact ⟨parameter, 0⟩).mul (actual.mul actual)).sample index =
      (⟨parameter, 0⟩ : Canonical) * (actual.sample index * actual.sample index) := by
  rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
    GeometricApproximation.mul_sample]

/-- The productive quarter squared and weighted by its original positive parameter.

The quarter sample is fetched once. The equal-stage arithmetic supplies
its original scale and center budgets through the retained readback law. -/
public def weightedSquareObservation (parameter : Rational) (positive : 0 < parameter) :
    GeometricApproximation := by
  let actual := observation parameter positive
  let derived := (GeometricApproximation.exact ⟨parameter, 0⟩).mul (actual.mul actual)
  refine {
    derived with
    sample := fun index => let value := actual.sample index; ⟨parameter, 0⟩ * (value * value)
    later_close := ?_
    sample_bounded := ?_ }
  · intro earlier later ordered
    change Gaussian.Norm.Basic.normSq
      ((⟨parameter, 0⟩ : Canonical) * (actual.sample later * actual.sample later) -
        (⟨parameter, 0⟩ : Canonical) * (actual.sample earlier * actual.sample earlier)) ≤ _
    rw [← weightedSquare_readback parameter actual later, ← weightedSquare_readback parameter actual earlier]
    exact derived.later_close ordered
  · intro index
    change Gaussian.Norm.Basic.normSq
      ((⟨parameter, 0⟩ : Canonical) * (actual.sample index * actual.sample index)) ≤ _
    rw [← weightedSquare_readback parameter actual index]
    exact derived.sample_bounded index

/-- The weighted-square output uses only the actual retained dyadic quarter sample. -/
public theorem weightedSquareObservation_sample (parameter : Rational) (positive : 0 < parameter)
    (stage : Nat) :
    (weightedSquareObservation parameter positive).sample stage =
      ⟨parameter * (build stage).read parameter ^ 2, 0⟩ := by
  change (⟨parameter, 0⟩ : Canonical) *
    ((observation parameter positive).sample stage * (observation parameter positive).sample stage) = _
  rw [observation_sample]
  apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The same original weighted-square samples compare with their derived geometric scale. -/
private theorem weightedSquareObservation_samples_close (parameterSpan : Interval.Bounds) {lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1)
    (parameterFloor : lower ≤ parameterSpan.lower) (stage : Nat) :
    Gaussian.Norm.Basic.normSq
        ((weightedSquareObservation parameterSpan.upper ((positive.trans_le parameterFloor).trans_le
          parameterSpan.valid)).sample stage -
        (weightedSquareObservation parameterSpan.lower (positive.trans_le parameterFloor)).sample stage) ≤
      quarterRadius (squareScale parameterSpan lower ^ 2) stage := by
  let top := parameterSpan.upper * (build stage).read parameterSpan.upper ^ 2
  let bottom := parameterSpan.lower * (build stage).read parameterSpan.lower ^ 2
  let scale := squareScale parameterSpan lower
  have raw := (build stage).parameter_square_error_same_depth parameterSpan positive unit parameterFloor
  rw [build_depth] at raw
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) raw 2
  rw [abs_sq_direct] at squared
  rw [weightedSquareObservation_sample, weightedSquareObservation_sample,
    Gaussian.Norm.Basic.normSq_eq_canonical]
  have powerSquare : ((1 / 2 : Rational) ^ stage) ^ 2 = (1 / 4 : Rational) ^ stage := by
    calc
      _ = (1 / 2 : Rational) ^ stage * (1 / 2 : Rational) ^ stage := by ring1
      _ = ((1 / 2 : Rational) * (1 / 2 : Rational)) ^ stage :=
        (Fraction.Field.mul_pow_direct _ _ stage).symm
      _ = _ := congrArg (fun value : Rational => value ^ stage) (by decide +kernel)
  calc
    _ = (top - bottom) ^ 2 := by
      change (top - bottom) * (top - bottom) + ((0 : Rational) - 0) * (0 - 0) = _
      ring1
    _ ≤ ((1 / 2 : Rational) ^ stage * scale) ^ 2 := squared
    _ = _ := by
      rw [Fraction.Field.mul_pow_direct, powerSquare, quarterRadius_eq_mul_pow]
      change (1 / 4 : Rational) ^ stage * scale ^ 2 = scale ^ 2 * (1 / 4 : Rational) ^ stage
      ring1

/-- The productive weighted squares at both ends of a positive rational parameter interval agree.

The equivalence uses the same original dyadic quarter samples. The
verified period and parameter Taylor budgets provide a geometric allowance
for their weighted-square differences at every stage. -/
public def weightedSquare_equivalent (parameterSpan : Interval.Bounds) {lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (parameterFloor : lower ≤ parameterSpan.lower) :
    NamedEquivalent
      (Named.geometricNamed
        (weightedSquareObservation parameterSpan.upper ((positive.trans_le parameterFloor).trans_le
          parameterSpan.valid))).name
      (Named.geometricNamed
        (weightedSquareObservation parameterSpan.lower (positive.trans_le parameterFloor))).name :=
  Program.Comparison.geometricNamed_equivalent_of_samples_close _ _
    (squareScale parameterSpan lower ^ 2) (Arithmetic.sq_nonneg_direct _)
    (weightedSquareObservation_samples_close parameterSpan positive unit parameterFloor)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- Reassemble the actual quotient position from its two original rational coordinates. -/
private theorem position_eq_of_point {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (parameter time : Rational) {point : Point Rational}
    (equal : (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) = point) :
    prepared.position parameter time = ⟨point.x, point.y⟩ :=
  congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational parameter)) equal

/-- Reassemble the actual original derivative from its two retained rational coordinates. -/
private theorem tangent_eq_of_point {curve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (parameter time : Rational) {point : Point Rational}
    (equal : (⟨(prepared.differential.tangent time).re,
      (prepared.differential.tangent time).im⟩ : Point Rational) = point) :
    prepared.tangent parameter time = ⟨point.x, point.y⟩ :=
  congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational parameter)) equal

/-- The actual original positive diamond quarter has precisely the displayed rational kernel. -/
public theorem turningCoefficient_eq (prepared : Prepared (diamondSide 0) 0 1) (parameter time : Rational) :
    prepared.turningCoefficient parameter time = (⟨kernel parameter time, 0⟩ : Canonical) := by
  have originalPoint := diamondSide_local 0 time
  have originalTangent := diamondSide_tangent_local 0 prepared.differential time
  rw [Quadrant.unrotate_zero] at originalPoint originalTangent
  have position : prepared.position parameter time = (⟨1 - time, time⟩ : Pair Rational parameter) :=
    position_eq_of_point prepared parameter time originalPoint
  have tangent : prepared.tangent parameter time = (⟨-1, 1⟩ : Pair Rational parameter) :=
    tangent_eq_of_point prepared parameter time originalTangent
  unfold Prepared.turningCoefficient
  rw [show (0 : Rational) + (1 - 0) * time = time by ring1]
  dsimp only
  rw [position, tangent]
  apply Purelib.Data.Gaussian.Basic.ext
  · change (1 - 0) * (((1 - time) * 1 - time * -1) /
      ((1 - time) * (1 - time) + parameter * time * time)) = kernel parameter time
    rw [show (1 : Rational) - 0 = 1 by decide +kernel,
      show (1 - time) * 1 - time * -1 = 1 by ring1,
      show (1 - time) * (1 - time) + parameter * time * time = norm parameter time by unfold norm; ring1,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul, Fraction.Field.one_mul]
    rfl
  · rfl

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
