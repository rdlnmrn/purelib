module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
public import Purelib.Integration.Partition.Interval.Dyadic
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Dyadic quadrature of the rational diamond quarter -/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Integration.Partition renaming Interval → Cell

/-- The original segment parameter interval from one axis to the next. -/
@[expose] def span : Interval.Bounds := ⟨0, 1, by decide +kernel⟩

set_option genInjectivity false in
/-- A retained dyadic segment grid shared by evaluations at different parameters.

The ordered cells retain their actual left tags and weights. The depth
specifies the original bisection of the canonical segment.
-/
structure Quadrature where
  /-- The number of midpoint subdivisions in the segment coordinate. -/
  depth : Nat
  /-- The original ordered cells supplying the tags and weights. -/
  cells : List Cell
  /-- The retained cells are exactly the bisections at the displayed depth. -/
  cells_eq : cells = Cell.dyadic span depth

namespace Quadrature

/-- Subdivide the original segment once at the supplied depth. -/
def build (depth : Nat) : Quadrature := ⟨depth, Cell.dyadic span depth, rfl⟩

/-- The constructed grid retains the requested subdivision depth. -/
theorem build_depth (depth : Nat) : (build depth).depth = depth := (rfl)

/-- The retained cells traverse the original segment. -/
theorem chain (saved : Quadrature) : Cell.Chain 0 1 saved.cells := by
  rw [saved.cells_eq]
  exact Cell.dyadic_chain span saved.depth

/-- Each original cell is ordered in the forward segment coordinate. -/
theorem ordered (saved : Quadrature) (cell : Cell) (belongs : cell ∈ saved.cells) :
    cell.start ≤ cell.finish :=
  Cell.dyadic_ordered span saved.depth cell (saved.cells_eq ▸ belongs)

/-- Each original cell lies within the canonical segment interval. -/
theorem contained (saved : Quadrature) {cell : Cell} (belongs : cell ∈ saved.cells) :
    span.Contains cell.start ∧ span.Contains cell.finish :=
  Cell.dyadic_contained span saved.depth (saved.cells_eq ▸ belongs)

/-- Each retained weight is the dyadic width at the original depth. -/
theorem signedLength (saved : Quadrature) {cell : Cell} (belongs : cell ∈ saved.cells) :
    cell.signedLength = (1 / 2 : Rational) ^ saved.depth := by
  rw [Cell.dyadic_signedLength span saved.depth (saved.cells_eq ▸ belongs)]
  change 1 * (1 / 2 : Rational) ^ saved.depth = _
  rw [Fraction.Field.one_mul]

/-- Read the quarter period using the same retained tags at a supplied parameter. -/
@[expose] def read (saved : Quadrature) (parameter : Rational) : Rational :=
  Cell.taggedReading saved.cells (kernel parameter)

/-- Pair adjacent rational entries into balanced binary sums. -/
private def pairAdd : List Rational → List Rational
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y) :: pairAdd rest

/-- One pairwise reduction round preserves the exact rational list sum. -/
private theorem pairAdd_sum : ∀ xs : List Rational, (pairAdd xs).sum = xs.sum
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      change (x + y) + (pairAdd rest).sum = x + (y + rest.sum)
      rw [pairAdd_sum rest]
      ring1

/-- Structurally fuel-bounded pairwise rational summation (logarithmic arithmetic depth). -/
private def sumPairwiseFuel : Nat → List Rational → Rational
  | 0, xs => xs.sum
  | _ + 1, [] => 0
  | _ + 1, [x] => x
  | fuel + 1, a :: b :: rest => sumPairwiseFuel fuel (pairAdd (a :: b :: rest))

/-- Pairwise summation agrees identically with `List.sum`. -/
private theorem sumPairwiseFuel_eq : ∀ (fuel : Nat) (xs : List Rational),
    sumPairwiseFuel fuel xs = xs.sum
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [x] => by change x = x + 0; ring1
  | fuel + 1, a :: b :: rest =>
      (sumPairwiseFuel_eq fuel (pairAdd (a :: b :: rest))).trans (pairAdd_sum (a :: b :: rest))

/-- Read the quarter period using factored dyadic width and balanced pairwise summation. -/
def readFast (saved : Quadrature) (parameter : Rational) : Rational :=
  let terms := saved.cells.map fun cell => kernel parameter cell.start
  (1 / 2 : Rational) ^ saved.depth * sumPairwiseFuel (saved.depth + 1) terms

/-- Factored pairwise reading agrees identically with `read`. -/
theorem readFast_eq (saved : Quadrature) (parameter : Rational) :
    saved.readFast parameter = saved.read parameter := by
  unfold readFast read Cell.taggedReading
  dsimp only
  rw [sumPairwiseFuel_eq, Fraction.Field.mul_comm, ← sum_mul_right]
  apply sum_congr
  intro cell member
  rw [saved.signedLength member, Fraction.Field.mul_comm]

/-- Read the density numerator by multiplying the saved quarter sum by its parameter. -/
@[expose] def density (saved : Quadrature) (parameter : Rational) : Rational := parameter * saved.read parameter

/-- Read the density numerator using factored dyadic width and balanced pairwise summation. -/
def densityFast (saved : Quadrature) (parameter : Rational) : Rational :=
  let terms := saved.cells.map fun cell => kernel parameter cell.start
  (parameter * (1 / 2 : Rational) ^ saved.depth) * sumPairwiseFuel (saved.depth + 1) terms

/-- Fast density evaluation agrees identically with `density`. -/
theorem densityFast_eq (saved : Quadrature) (parameter : Rational) :
    saved.densityFast parameter = saved.density parameter := by
  unfold densityFast density
  rw [← saved.readFast_eq parameter]
  unfold readFast
  dsimp only
  ring1

/-- The same density observation reads the weighted kernel on the original tags. -/
theorem density_eq_tagged (saved : Quadrature) (parameter : Rational) :
    saved.density parameter = Cell.taggedReading saved.cells (densityKernel parameter) := by
  unfold density read Cell.taggedReading
  rw [show parameter * (saved.cells.map fun cell => cell.signedLength * kernel parameter cell.start).sum =
      (saved.cells.map fun cell => cell.signedLength * kernel parameter cell.start).sum * parameter by ring1,
    ← sum_mul_right]
  apply sum_congr
  intro cell _
  unfold densityKernel
  ring1

/-- Every original Euclidean quarter observation has the same positive lower bound.

Each segment tag has Euclidean norm at most one, and the actual weights
sum to one independently of depth.
-/
private theorem read_one_bounds (saved : Quadrature) : 1 ≤ saved.read 1 ∧ saved.read 1 ≤ 2 := by
  have bounds (cell : Cell) (belongs : cell ∈ saved.cells) : 1 ≤ kernel 1 cell.start ∧ kernel 1 cell.start ≤ 2 := by
    have inside := (saved.contained belongs).1
    have product := Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) inside.1)
      (Arithmetic.sub_nonneg_direct inside.2)
    have normUpper : norm 1 cell.start ≤ 1 := by
      apply Arithmetic.le_of_sub_nonneg_direct
      have difference : 1 - norm 1 cell.start = 2 * cell.start * (1 - cell.start) := by
        unfold norm
        ring1
      rw [difference]
      exact product
    have lower := Field.inv_le_inv_of_pos_direct (norm_pos (by decide +kernel) cell.start) normUpper
    rw [show (1 : Rational)⁻¹ = 1 by decide +kernel] at lower
    exact ⟨lower, (kernel_le (lower := 1) (by decide +kernel) (Basic.le_refl _) (Basic.le_refl _) _).trans_eq
      (by decide +kernel)⟩
  have paid := saved.chain.taggedReading_bounds saved.ordered (kernel 1) bounds
  have lower := (show ((1 : Rational) - 0) * 1 = 1 by decide +kernel).symm.trans_le paid.1
  have upper := paid.2.trans_eq (show ((1 : Rational) - 0) * 2 = 2 by decide +kernel)
  exact ⟨lower, upper⟩

/-- Every tagged Euclidean quarter reading is at least one. -/
theorem one_le_read_one (saved : Quadrature) : 1 ≤ saved.read 1 :=
  saved.read_one_bounds.1

/-- Every tagged Euclidean quarter reading is at most two. -/
theorem read_one_le_two (saved : Quadrature) : saved.read 1 ≤ 2 :=
  saved.read_one_bounds.2

/-- The denominator converting a period-density numerator to full-turn units.

One retained Euclidean quarter normalizes the density and four quarters
form a complete turn. Both uses share the same original grid reading.
-/
@[expose] def fullTurnDenominator (saved : Quadrature) : Rational := 4 * saved.read 1 ^ 2

/-- The actual denominator for normalized full-turn observations is at least four. -/
theorem four_le_fullTurnDenominator (saved : Quadrature) : 4 ≤ saved.fullTurnDenominator := by
  have square := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1)
    saved.one_le_read_one 2
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct square (by decide +kernel : (0 : Rational) ≤ 4)
  rw [show 4 * (1 : Rational) ^ 2 = 4 by decide +kernel] at paid
  exact paid

/-- The same axis floor bounds the actual dyadic density sum uniformly over admissible parameters. -/
theorem density_bounds (saved : Quadrature) {parameter lower upper : Rational}
    (positive : 0 < lower) (lowerUnit : lower ≤ 1) (lowerParameter : lower ≤ parameter)
    (upperParameter : parameter ≤ upper) :
    0 ≤ saved.density parameter ∧ saved.density parameter ≤ upper * (lower / 2)⁻¹ := by
  have parameterNonnegative := positive.le.trans lowerParameter
  have upperNonnegative := parameterNonnegative.trans upperParameter
  have posHalf : 0 < lower / 2 := Field.div_pos_direct positive (by decide +kernel)
  have source : ∀ cell ∈ saved.cells,
      0 ≤ densityKernel parameter cell.start ∧
        densityKernel parameter cell.start ≤ upper * (lower / 2)⁻¹ := by
    intro cell _
    have kernelPositive := Field.inv_pos_direct
      (posHalf.trans_le (floor_le_norm positive.le lowerUnit lowerParameter cell.start))
    exact ⟨Arithmetic.mul_nonneg_direct parameterNonnegative kernelPositive.le,
      Arithmetic.mul_le_mul_direct upperParameter
        (kernel_le positive lowerUnit lowerParameter cell.start) kernelPositive.le upperNonnegative⟩
  have paid := saved.chain.taggedReading_bounds saved.ordered (densityKernel parameter) source
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at paid
  rwa [density_eq_tagged]

/-- The density kernel's two-parameter secant factors through its original axis weight. -/
private theorem densityKernel_sub {first last time : Rational}
    (firstNZ : norm first time ≠ 0) (lastNZ : norm last time ≠ 0) :
    densityKernel first time - densityKernel last time =
      ((first - last) * (1 - time) ^ 2) * (kernel first time * kernel last time) := by
  change first / norm first time - last / norm last time = _
  rw [Fraction.Field.div_sub_div_direct _ _ _ _ firstNZ lastNZ]
  unfold kernel
  rw [← Fraction.Field.inv_mul_direct]
  have numerator : first * norm last time - last * norm first time =
      (first - last) * (1 - time) ^ 2 := by
    unfold norm
    ring1
  rw [numerator]
  rfl

/-- The weighted kernel has a uniform parameter slope on the original segment. -/
private theorem densityKernel_secant {first last lower time : Rational}
    (positive : 0 < lower) (lowerUnit : lower ≤ 1) (firstLower : lower ≤ first)
    (lastLower : lower ≤ last) (timeInside : span.Contains time) :
    Fraction.abs (densityKernel first time - densityKernel last time) ≤
      ((lower / 2)⁻¹) ^ 2 * Fraction.abs (first - last) := by
  have posHalf : 0 < lower / 2 := Field.div_pos_direct positive (by decide +kernel)
  have firstPos := posHalf.trans_le (floor_le_norm positive.le lowerUnit firstLower time)
  have lastPos := posHalf.trans_le (floor_le_norm positive.le lowerUnit lastLower time)
  have timeNonnegative : 0 ≤ time := timeInside.1
  have timeUnit : time ≤ 1 := timeInside.2
  have factorLe : (1 - time) ^ 2 ≤ (1 : Rational) := by
    have unit : 1 - time ≤ (1 : Rational) :=
      (Arithmetic.sub_le_sub_left_direct timeNonnegative 1).trans_eq (by ring1)
    exact (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct timeUnit) unit 2).trans_eq (by ring1)
  have firstInverse : 0 < kernel first time := Field.inv_pos_direct firstPos
  have lastInverse : 0 < kernel last time := Field.inv_pos_direct lastPos
  have commonInverse := Field.inv_pos_direct posHalf
  rw [densityKernel_sub firstPos.ne' lastPos.ne', Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (Arithmetic.sq_nonneg_direct _),
    Bounds.Abs.abs_of_nonnegative (Arithmetic.mul_nonneg_direct firstInverse.le lastInverse.le)]
  have product :=
    Arithmetic.mul_le_mul_direct (kernel_le positive lowerUnit firstLower time)
      (kernel_le positive lowerUnit lastLower time) lastInverse.le commonInverse.le
  calc
    _ ≤ (Fraction.abs (first - last) * 1) * (((lower / 2)⁻¹) * ((lower / 2)⁻¹)) :=
      Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct factorLe
        (Arithmetic.abs_nonneg_direct _)) product
        (Arithmetic.mul_nonneg_direct firstInverse.le lastInverse.le)
        (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) (by decide +kernel))
    _ = _ := by ring1

/-- The same dyadic density grid compares two different positive parameters.

The local secant is integrated at the same original positions. Its slope
uses only the positive common axis floor, independently of grid depth.
-/
theorem density_secant (saved : Quadrature) {first last lower : Rational}
    (positive : 0 < lower) (lowerUnit : lower ≤ 1)
    (firstLower : lower ≤ first) (lastLower : lower ≤ last) :
    Fraction.abs (saved.density first - saved.density last) ≤
      ((lower / 2)⁻¹) ^ 2 * Fraction.abs (first - last) := by
  rw [density_eq_tagged, density_eq_tagged]
  have paid := saved.chain.weightedReading_sub_le saved.ordered
    (fun cell => densityKernel first cell.start) (fun cell => densityKernel last cell.start)
    (fun cell belongs => densityKernel_secant positive lowerUnit firstLower lastLower
      (saved.contained belongs).1)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

/-- A uniform time slope for the actual density integrand on the canonical segment.

The two original reciprocal norms contribute the squared inverse floor.
The polynomial numerator uses the upper bound for the original parameter.
-/
@[expose] def densityTimeSlope (lower upper : Rational) : Rational :=
  upper * (2 + 2 * (1 + upper)) * ((lower / 2)⁻¹) ^ 2

/-- Adding two nonnegative rational quantities preserves their sign. -/
private theorem add_nonnegative {first last : Rational} (firstNonnegative : 0 ≤ first)
    (lastNonnegative : 0 ≤ last) : 0 ≤ first + last :=
  (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct firstNonnegative lastNonnegative)

/-- The computed density slope is nonnegative when the parameter ceiling is nonnegative. -/
theorem densityTimeSlope_nonnegative {lower upper : Rational} (upperNonnegative : 0 ≤ upper) :
    0 ≤ densityTimeSlope lower upper := by
  have onePlus : 0 ≤ 1 + upper := add_nonnegative (by decide +kernel) upperNonnegative
  have axis : 0 ≤ 2 + 2 * (1 + upper) :=
    add_nonnegative (by decide +kernel) (Arithmetic.mul_nonneg_direct (by decide +kernel) onePlus)
  exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct upperNonnegative axis)
    (Arithmetic.sq_nonneg_direct _)

/-- The same reciprocal evaluations control movement in the original segment coordinate. -/
theorem densityKernel_time_secant {parameter lower upper first last : Rational}
    (positive : 0 < lower) (lowerUnit : lower ≤ 1) (lowerParameter : lower ≤ parameter)
    (upperParameter : parameter ≤ upper) (firstInside : span.Contains first)
    (lastInside : span.Contains last) :
    Fraction.abs (densityKernel parameter first - densityKernel parameter last) ≤
      densityTimeSlope lower upper * Fraction.abs (first - last) := by
  let reciprocal := (lower / 2)⁻¹
  let firstKernel := kernel parameter first
  let lastKernel := kernel parameter last
  have parameterPositive := positive.trans_le lowerParameter
  have upperNonnegative := parameterPositive.le.trans upperParameter
  have reciprocalPositive : 0 < reciprocal :=
    Field.inv_pos_direct (Field.div_pos_direct positive (by decide +kernel))
  have firstPositive : 0 < firstKernel := kernel_pos parameterPositive first
  have lastPositive : 0 < lastKernel := kernel_pos parameterPositive last
  have firstInv : norm parameter first * firstKernel = 1 :=
    Fraction.Field.mul_inv_cancel _ (norm_pos parameterPositive first).ne'
  have lastInv : norm parameter last * lastKernel = 1 :=
    Fraction.Field.mul_inv_cancel _ (norm_pos parameterPositive last).ne'
  have reciprocalDifference : firstKernel - lastKernel =
      (norm parameter last - norm parameter first) * (firstKernel * lastKernel) := by
    calc
      _ = (norm parameter last * lastKernel) * firstKernel -
          (norm parameter first * firstKernel) * lastKernel := by
        rw [firstInv, lastInv]
        ring1
      _ = _ := by ring1
  let axis := (1 + parameter) * (last + first)
  have normDifference : norm parameter last - norm parameter first = (last - first) * (axis - 2) := by
    unfold norm axis
    ring1
  have exactDifference : densityKernel parameter first - densityKernel parameter last =
      parameter * ((last - first) * (axis - 2)) * (firstKernel * lastKernel) := by
    change parameter * firstKernel - parameter * lastKernel = _
    rewrite [show parameter * firstKernel - parameter * lastKernel =
        parameter * (firstKernel - lastKernel) by ring1, reciprocalDifference, normDifference]
    ring1
  have timeSumNonnegative : 0 ≤ last + first :=
    add_nonnegative lastInside.1 firstInside.1
  have axisNonnegative : 0 ≤ axis :=
    Arithmetic.mul_nonneg_direct (add_nonnegative (by decide +kernel) parameterPositive.le) timeSumNonnegative
  have axisUpper : axis ≤ 2 * (1 + upper) := by
    have timeSumUpper : last + first ≤ 2 :=
      (Arithmetic.add_le_add_direct lastInside.2 firstInside.2).trans_eq (by decide +kernel)
    change (1 + parameter) * (last + first) ≤ _
    calc
      _ ≤ (1 + upper) * 2 :=
        Arithmetic.mul_le_mul_direct (Arithmetic.add_le_add_direct (Basic.le_refl _) upperParameter)
          timeSumUpper timeSumNonnegative (add_nonnegative (by decide +kernel) upperNonnegative)
      _ = _ := by ring1
  have axisError : Fraction.abs (axis - 2) ≤ 2 + 2 * (1 + upper) := by
    rw [Fraction.Arithmetic.sub_eq_add_neg_direct]
    refine (Bounds.Abs.abs_add_le_direct _ _).trans ?_
    rw [Bounds.Abs.abs_of_nonnegative axisNonnegative,
      show Fraction.abs (-(2 : Rational)) = 2 by decide +kernel]
    exact (Arithmetic.add_le_add_direct axisUpper (Basic.le_refl _)).trans_eq (by ring1)
  have product := Arithmetic.mul_le_mul_direct (kernel_le positive lowerUnit lowerParameter first)
    (kernel_le positive lowerUnit lowerParameter last) lastPositive.le reciprocalPositive.le
  rw [exactDifference, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative parameterPositive.le,
    Bounds.Abs.abs_of_nonnegative (Arithmetic.mul_nonneg_direct firstPositive.le lastPositive.le)]
  have axisErrorNonnegative := (Arithmetic.abs_nonneg_direct _).trans axisError
  calc
    _ ≤ upper * (Fraction.abs (last - first) * (2 + 2 * (1 + upper))) * (reciprocal * reciprocal) :=
      Arithmetic.mul_le_mul_direct
        (Arithmetic.mul_le_mul_direct upperParameter
          (Arithmetic.mul_le_mul_of_nonneg_left_direct axisError (Arithmetic.abs_nonneg_direct _))
          (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) (Arithmetic.abs_nonneg_direct _))
          upperNonnegative)
        product (Arithmetic.mul_nonneg_direct firstPositive.le lastPositive.le)
        (Arithmetic.mul_nonneg_direct upperNonnegative
          (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) axisErrorNonnegative))
    _ = _ := by unfold densityTimeSlope reciprocal; rw [Bounds.Abs.abs_sub_comm_direct last first]; ring1

/-- Compare the two original density grids at one parameter using their actual overlapping tags.

The error is a uniform time slope times the sum of the two original
cell widths. This pays evaluation at independent depths.
-/
theorem density_depth_error (first last : Quadrature) {parameter lower upper : Rational}
    (positive : 0 < lower) (lowerUnit : lower ≤ 1) (lowerParameter : lower ≤ parameter)
    (upperParameter : parameter ≤ upper) :
    Fraction.abs (first.density parameter - last.density parameter) ≤
      densityTimeSlope lower upper * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth) := by
  let unit : Cell := ⟨0, 1⟩
  have inside (saved : Quadrature) (cell : Cell) (belongs : cell ∈ saved.cells) :
      unit.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ unit.finish :=
    ⟨(saved.contained belongs).1.1, saved.ordered cell belongs, (saved.contained belongs).2.2⟩
  have nonnegative : 0 ≤ densityTimeSlope lower upper :=
    densityTimeSlope_nonnegative ((positive.le.trans lowerParameter).trans upperParameter)
  have compared := first.chain.taggedReading_sub_le (region := unit) last.chain (by decide +kernel)
    (inside first) (inside last) (densityKernel parameter) (fun left leftMem right rightMem overlap => by
      have bound := densityKernel_time_secant positive lowerUnit lowerParameter upperParameter
        (first.contained leftMem).1 (last.contained rightMem).1
      have distance := Cell.abs_sub_start_le (first.ordered left leftMem) (last.ordered right rightMem) overlap
      rw [first.signedLength leftMem, last.signedLength rightMem] at distance
      exact bound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct distance nonnegative))
  rw [show unit.signedLength = 1 by decide +kernel, Fraction.Field.one_mul] at compared
  rw [first.density_eq_tagged, last.density_eq_tagged]
  exact compared

/-- The difference of the actual full-turn normalizers shrinks with both auxiliary widths.

The unit-parameter quarter observation lies between one and two. Its
same exact density error bounds the difference of the two squares.
-/
theorem fullTurnDenominator_sub_le (first last : Quadrature) :
    Fraction.abs (first.fullTurnDenominator - last.fullTurnDenominator) ≤
      16 * (densityTimeSlope 1 1 *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)) := by
  let left := first.read 1
  let right := last.read 1
  have useDensity (grid : Quadrature) : grid.density 1 = grid.read 1 := by
    unfold Quadrature.density
    rw [Fraction.Field.one_mul]
  have gap := first.density_depth_error last (parameter := 1) (lower := 1) (upper := 1)
    (by decide +kernel) le_rfl le_rfl le_rfl
  rw [useDensity, useDensity] at gap
  have oneNonnegative : (0 : Rational) ≤ 1 := by decide +kernel
  have sumNonnegative : 0 ≤ left + right := calc
    0 = 0 + 0 := by decide +kernel
    _ ≤ left + right := Arithmetic.add_le_add_direct (oneNonnegative.trans first.one_le_read_one)
      (oneNonnegative.trans last.one_le_read_one)
  have weightNonnegative : 0 ≤ 4 * (left + right) :=
    Arithmetic.mul_nonneg_direct (by decide +kernel) sumNonnegative
  have weightBound : 4 * (left + right) ≤ 16 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct first.read_one_le_two last.read_one_le_two)
      (by decide +kernel : (0 : Rational) ≤ 4)).trans_eq (by decide +kernel)
  change Fraction.abs (4 * left ^ 2 - 4 * right ^ 2) ≤ _
  rw [show (4 * left ^ 2 - 4 * right ^ 2) = (4 * (left + right)) * (left - right) by ring1,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative weightNonnegative]
  exact Arithmetic.mul_le_mul_direct weightBound gap (Arithmetic.abs_nonneg_direct _)
    (by decide +kernel)

/-- Changing the auxiliary depth pays the same weighted kernel at a fixed original tag.

The error is scaled by the supplied magnitude ceiling on the unchanged
coefficient.
-/
theorem weighted_depth_error (first last : Quadrature) {parameter lower upper coefficient ceiling : Rational}
    (positive : 0 < lower) (lowerUnit : lower ≤ 1) (lowerParameter : lower ≤ parameter)
    (upperParameter : parameter ≤ upper) (coefficientBound : Fraction.abs coefficient ≤ ceiling) :
    Fraction.abs (coefficient * first.density parameter - coefficient * last.density parameter) ≤
      ceiling * (densityTimeSlope lower upper * ((1 / 2 : Rational) ^ first.depth +
        (1 / 2 : Rational) ^ last.depth)) := by
  have split : coefficient * first.density parameter - coefficient * last.density parameter =
      coefficient * (first.density parameter - last.density parameter) := by ring1
  rw [split, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.mul_le_mul_direct coefficientBound
    (first.density_depth_error last positive lowerUnit lowerParameter upperParameter)
    (Arithmetic.abs_nonneg_direct _) ((Arithmetic.abs_nonneg_direct coefficient).trans coefficientBound)

/-- Compare two auxiliary period grids on the same original directed side.

The original side tags, coefficients, and signed readings are retained.
The nonnegative side parameter lengths scale the weighted pointwise
difference by their exact total mass.
-/
theorem weighted_side_reading_sub_le (first last : Quadrature)
    {start finish lower upper ceiling : Rational} {cells : List Cell}
    (chain : Cell.Chain start finish cells) (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish)
    (parameter coefficient : Rational → Rational) (positive : 0 < lower) (lowerUnit : lower ≤ 1)
    (bounds : ∀ cell ∈ cells,
      lower ≤ parameter cell.start ∧ parameter cell.start ≤ upper ∧ Fraction.abs (coefficient cell.start) ≤ ceiling) :
    Fraction.abs
      (Cell.taggedReading cells (fun tag => coefficient tag * first.density (parameter tag)) -
        Cell.taggedReading cells (fun tag => coefficient tag * last.density (parameter tag))) ≤
      (finish - start) * (ceiling * (densityTimeSlope lower upper *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth))) := by
  exact chain.weightedReading_sub_le ordered
    (fun cell => coefficient cell.start * first.density (parameter cell.start))
    (fun cell => coefficient cell.start * last.density (parameter cell.start))
    (fun cell belongs => let paid := bounds cell belongs
      first.weighted_depth_error last positive lowerUnit paid.1 paid.2.1 paid.2.2)

/-- Interchange the original side and period tag folds exactly.

The same rational coefficient at each side tag is multiplied by the same
period kernel and by the original two interval weights.
-/
theorem weighted_side_reading_eq_period_fold (saved : Quadrature) (cells : List Cell)
    (parameter coefficient : Rational → Rational) :
    Cell.taggedReading cells (fun tag => coefficient tag * saved.density (parameter tag)) =
      Cell.taggedReading saved.cells (fun time => Cell.taggedReading cells
        (fun tag => coefficient tag * densityKernel (parameter tag) time)) := by
  let term (side period : Cell) := side.signedLength * period.signedLength *
    (coefficient side.start * densityKernel (parameter side.start) period.start)
  calc
    _ = (cells.map fun side => (saved.cells.map (term side)).sum).sum := by
      unfold Cell.taggedReading
      apply sum_congr
      intro side _
      change side.signedLength * (coefficient side.start * saved.density (parameter side.start)) = _
      rw [saved.density_eq_tagged]
      unfold Cell.taggedReading
      let value := fun period : Cell => period.signedLength * densityKernel (parameter side.start) period.start
      change side.signedLength * (coefficient side.start * (saved.cells.map value).sum) = _
      rw [show side.signedLength * (coefficient side.start * (saved.cells.map value).sum) =
        (saved.cells.map value).sum * (side.signedLength * coefficient side.start) by ring1, ← sum_mul_right]
      apply sum_congr
      intro period _
      unfold value term
      ring1
    _ = (saved.cells.map fun period => (cells.map (fun side => term side period)).sum).sum :=
      (sum_swap term cells saved.cells).symm
    _ = _ := by
      unfold Cell.taggedReading
      apply sum_congr
      intro period _
      let value := fun side : Cell => side.signedLength *
        (coefficient side.start * densityKernel (parameter side.start) period.start)
      change _ = period.signedLength * (cells.map value).sum
      rw [show period.signedLength * (cells.map value).sum =
        (cells.map value).sum * period.signedLength by ring1, ← sum_mul_right]
      apply sum_congr
      intro side _
      unfold value term
      ring1

end Quadrature

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

end
