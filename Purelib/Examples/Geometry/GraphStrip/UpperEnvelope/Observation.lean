module

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Corner
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Geometric
/-! # A productive signed observation of the isolated original corner -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Integration.Partition renaming Interval → Clock

/-- The original quadrature's forward clocks are inside the same unit span as the original corner. -/
private theorem clock_inside (grid : Quadrature) (cell : Clock) (member : cell ∈ grid.cells) :
    0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1 :=
  ⟨(grid.contained member).1.1, grid.ordered cell member, (grid.contained member).2.2⟩

/-- For any possible original crossing parameter, two independent original clock depths pay their signed difference. -/
public theorem corner_clock_error (first last : Quadrature) {x : Rational} (inside : extent.Contains x) :
    Fraction.abs (Clock.taggedReading first.cells (cornerCoefficient x) -
      Clock.taggedReading last.cells (cornerCoefficient x)) ≤
      16 * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth) := by
  let unit : Clock := ⟨0, 1⟩
  have compared := first.chain.taggedReading_sub_le (region := unit) last.chain (by decide +kernel)
    (clock_inside first) (clock_inside last) (cornerCoefficient x)
    (fun left leftMem right rightMem overlap => by
      have close := cornerCoefficient_clock_variation inside (first.contained leftMem).1
        (last.contained rightMem).1
      have distance := Clock.abs_sub_start_le (first.ordered left leftMem) (last.ordered right rightMem) overlap
      rw [first.signedLength leftMem, last.signedLength rightMem] at distance
      rw [abs_sub_comm_direct right.start left.start] at close
      exact close.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct distance (by decide +kernel)))
  rw [show unit.signedLength = 1 by decide +kernel, Fraction.Field.one_mul] at compared
  exact compared

/-- Observe the original signed corner on supplied retained tags at the supplied rational marker. -/
@[expose] public def readCornerOn (grid : Quadrature) (marker : Rational) : Rational :=
  Clock.taggedReading grid.cells (cornerCoefficient marker)

/-- The actual signed corner sample refines its original root bracket and original corner clock together. -/
@[expose] public def readCorner (depth : Nat) : Rational :=
  readCornerOn (Quadrature.build depth) (cut depth)

/-- The productive observation keeps the real negative corner throughout the approximation. -/
public theorem readCorner_bounds (depth : Nat) : (-2 : Rational) ≤ readCorner depth ∧
    readCorner depth ≤ -(1 / 4 : Rational) := by
  let grid := Quadrature.build depth
  have paid := grid.chain.taggedReading_bounds (grid.ordered) (cornerCoefficient (cut depth))
    (fun cell member =>
      cornerCoefficient_negative depth (cut_inside depth) (grid.contained member).1)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at paid
  exact paid

/-- The same original candidate path and earlier tag bank mediate both root and clock refinements. -/
public theorem readCorner_error {earlier later : Nat} (ordered : earlier ≤ later) :
    Fraction.abs (readCorner later - readCorner earlier) ≤ 33 * (1 / 2 : Rational) ^ earlier := by
  let firstGrid := Quadrature.build earlier
  let lastGrid := Quadrature.build later
  let middle := Clock.taggedReading firstGrid.cells (cornerCoefficient (cut later))
  have bracket := crossing.bracket_inside later
  have cutWithin := cut_inside later
  have selected : extent.Contains (cut later) := ⟨bracket.1.trans cutWithin.1, cutWithin.2.trans bracket.2⟩
  have clock := corner_clock_error lastGrid firstGrid selected
  rw [Quadrature.build_depth, Quadrature.build_depth] at clock
  have root := two_brackets_corner ordered firstGrid.chain (clock_inside firstGrid)
  change Fraction.abs (readCorner later - middle) ≤ _ at clock
  change Fraction.abs (middle - readCorner earlier) ≤ _ at root
  have pNonnegative : 0 ≤ (1 / 2 : Rational) ^ earlier := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have pSmaller := Depth.power_antitone (by decide +kernel : (0 : Rational) ≤ 1 / 2)
    (by decide +kernel) ordered
  have widths := Arithmetic.add_le_add_direct pSmaller (Basic.le_refl ((1 / 2 : Rational) ^ earlier))
  have clockPaid := clock.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct widths (by decide +kernel))
  rw [show readCorner later - readCorner earlier = (readCorner later - middle) + (middle - readCorner earlier) by
    ring1]
  have total := (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct clockPaid root)
  let decay := (1 / 2 : Rational) ^ earlier
  have factor : 16 * (decay + decay) + 10 * (decay * (1 / 20)) = (65 / 2 : Rational) * decay := by
    calc
      _ = (16 * (1 + 1) + 10 * (1 / 20 : Rational)) * decay := by ring1
      _ = _ := congrArg (fun scale : Rational => scale * decay) (by decide +kernel)
  exact total.trans (factor.trans_le
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel) pNonnegative))

/-- The earlier depth's quarter-power error pays the two independently refined original signed samples. -/
private theorem readCorner_error_sq {earlier later : Nat} (ordered : earlier ≤ later) :
    (readCorner later - readCorner earlier) ^ 2 ≤ quarterRadius (33 ^ 2) earlier := by
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) (readCorner_error ordered) 2
  rw [abs_sq_direct, Fraction.Field.mul_pow_direct] at squared
  rw [quarterRadius_eq_mul_pow]
  have decay : ((1 / 2 : Rational) ^ earlier) ^ 2 = (1 / 4 : Rational) ^ earlier := by
    calc
      _ = (1 / 2 : Rational) ^ earlier * (1 / 2 : Rational) ^ earlier := by ring1
      _ = ((1 / 2 : Rational) * (1 / 2 : Rational)) ^ earlier :=
        (Fraction.Field.mul_pow_direct _ _ earlier).symm
      _ = _ := congrArg (fun value : Rational => value ^ earlier) (by decide +kernel)
  rwa [decay] at squared

/-- A certified finite observation of the original signed reentrant corner.

Each sample pays both the original geometric bracket and independently
refinable clock. Its geometric error uses only previously proved widths
and derivative bounds of the retained original rays.
-/
public def cornerObservation : GeometricApproximation where
  sample := fun depth => ⟨readCorner depth, 0⟩
  errorScale := 33 ^ 2
  errorScale_nonneg := Arithmetic.sq_nonneg_direct _
  later_close := by
    intro earlier later ordered
    rw [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical]
    change (readCorner later - readCorner earlier) * (readCorner later - readCorner earlier) +
      ((0 : Rational) - 0) * (0 - 0) ≤ _
    exact (show _ = (readCorner later - readCorner earlier) ^ 2 by ring1).trans_le
      (readCorner_error_sq ordered)
  centerBound := 4
  centerBound_nonneg := by decide +kernel
  sample_bounded := by
    intro depth
    have bounds := readCorner_bounds depth
    have nonpositive := bounds.2.trans (by decide +kernel : -(1 / 4 : Rational) ≤ 0)
    have upper : Fraction.abs (readCorner depth) ≤ 2 := by
      rw [abs_of_nonpositive nonpositive]
      exact (Arithmetic.neg_le_neg_direct bounds.1).trans_eq (by decide +kernel)
    have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) upper 2
    rw [abs_sq_direct] at squared
    rw [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical]
    change readCorner depth * readCorner depth + (0 : Rational) * 0 ≤ _
    exact (show _ = readCorner depth ^ 2 by ring1).trans_le (squared.trans_eq (by decide +kernel))

/-- The finite approximation uses the exact signed tag fold of each selected root and clock depth. -/
public theorem cornerObservation_sample (depth : Nat) :
    cornerObservation.sample depth = ⟨readCorner depth, 0⟩ := (rfl)

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope
