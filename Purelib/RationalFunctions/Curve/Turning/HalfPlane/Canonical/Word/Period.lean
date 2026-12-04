module

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Closed
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Clock
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.EuclideanClock
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Sum
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Dyadic
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Period cutoffs for retained unit curve rows of a closed directed word -/

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Integration.Partition (Interval)

variable {Row : Type} (rows : List Row) (read : Row → Quadrature → Rational)

/-- Read every original coefficient in the retained ordered word. -/
@[expose] public def taggedRows (clock : Quadrature) : Rational :=
  (rows.map fun row => read row clock).sum

/-- Fold the original moduli in order, with every retained row contributing its own clock rate. -/
public def clockSlopeSum
    (rowSlope : ∀ row, {slope : Rational // 0 ≤ slope ∧ ∀ first last : Quadrature,
      Fraction.abs (read row first - read row last) ≤
        slope * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)}) :
    {slope : Rational // 0 ≤ slope ∧ ∀ first last : Quadrature,
      Fraction.abs (taggedRows rows read first - taggedRows rows read last) ≤
        slope * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)} := by
  let modulus := fun row => (rowSlope row).val
  let slope := (rows.map modulus).sum
  have nonnegative : 0 ≤ slope := Rat.Linear.sum_nonnegative modulus rows
    (fun row _ => (rowSlope row).property.1)
  refine ⟨slope, nonnegative, ?_⟩
  intro first last
  let width := (1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth
  have paid := Rat.sum_sub_le (fun row => read row first)
    (fun row => read row last) (fun row => modulus row * width) rows
    (fun row _ => (rowSlope row).property.2 first last)
  exact paid.trans_eq (Rat.Linear.sum_mul_right modulus width rows)

/-- The word modulus is the sum of the exact retained row coefficients. -/
public theorem clockSlopeSum_val
    (rowSlope : ∀ row, {slope : Rational // 0 ≤ slope ∧ ∀ first last : Quadrature,
      Fraction.abs (read row first - read row last) ≤
        slope * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)}) :
    (clockSlopeSum rows read rowSlope).val = (rows.map fun row => (rowSlope row).val).sum :=
  (rfl)

/-- The original nonempty word starts at its first retained scan. -/
private theorem anchor_eq {Label Vertex : Type} {edgeStart edgeFinish : Label → Vertex}
    {word : List Label} {first last : Vertex} (path : PathEndpoints edgeStart edgeFinish word first last)
    (nonempty : 0 < word.length) : edgeStart (word.get ⟨0, nonempty⟩) = first := by
  cases path with
  | nil => exact False.elim (Nat.not_lt_zero 0 nonempty)
  | cons => rfl


variable {curves : Row → RationalCurve} (prepared : ∀ row, Prepared (curves row) 0 1)
  (scan : ∀ row, Comparison (prepared row).edge 1)
  (defined : ∀ row time, (curves row).denominatorAt time ≠ 0)
  (read_eq : ∀ row clock, read row clock = Interval.taggedReading clock.cells
    (fun time => ((prepared row).turningCoefficient 1 time).re))
  (wordSlope : {slope : Rational // 0 ≤ slope ∧ ∀ first last : Quadrature,
    Fraction.abs (taggedRows rows read first - taggedRows rows read last) ≤
      slope * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)})

/-- The common affine word uses the positive unit turning parameter. -/
public theorem unitPositive : (0 : Rational) < 1 := by decide +kernel

variable (winding : Int)
variable (closed : ∃ anchor,
  PathEndpoints (fun row => (scan row).traversal.initial.direction)
    (fun row => (scan row).traversal.terminal.direction) rows anchor anchor)
variable (turn_eq : Lifted.sum unitPositive (fun row => (scan row).traversal.turn) rows =
  Lifted.integerTurns unitPositive winding)

/-- A bounded original unit word has a productive clock paying its actual signed winding in canonical period units.

The direct Euclidean quarter modulus determines the reference grid
cutoff. The actual closed row comparisons determine the independent
unit-tag cutoff. Every later reference and chord grid preserves the same
original scan geometry and satisfies the requested scalar tolerance.
-/
@[noinline] private def nonemptyPeriodClockCutoff (nonempty : 0 < rows.length)
    (radius : Rational) (positive : 0 < radius) :
    {depth : Nat × Nat // ∀ (reference clock : Quadrature), depth.1 ≤ reference.depth → depth.2 ≤ clock.depth →
      Fraction.abs (taggedRows rows read clock - (winding : Rational) * (4 * reference.read 1))
        ≤ radius} := by
  let canonical := Source.build 1 (by decide +kernel)
  let half := radius / 2
  let quarter := half / 2
  let allowance := quarter / 2
  let slope := wordSlope
  have halfPositive : 0 < half := Field.div_pos_direct positive (by decide +kernel)
  have quarterPositive : 0 < quarter := Field.div_pos_direct halfPositive (by decide +kernel)
  have allowancePositive : 0 < allowance := Field.div_pos_direct quarterPositive (by decide +kernel)
  let turn : Rational := winding
  let periodSlope := 32 * Fraction.abs turn
  let widthDepth (scale : Rational) := firstQuarterBelow (scale ^ 2) 0 (allowance ^ 2)
  let clockDepth := widthDepth slope.val
  let periodDepth := widthDepth periodSlope
  refine ⟨⟨periodDepth, clockDepth⟩, ?_⟩
  intro reference clock readyPeriod readyClock
  -- The generic conservative clock and model stage are used in the proof only.
  let heads := vectorOfFn (fun index => (canonical.programs index).output)
  let period := (RefinementProgram.outputSum canonical.word, RefinementProgram.geometricSum canonical.word)
  let roots := fun index : Fin rows.length => prepared (rows.get index)
  let scans := fun index : Fin rows.length => scan (rows.get index)
  let actual := WordInputs.ofUnitScansEnclosed roots scans (fun index time _ =>
    defined (rows.get index) time) canonical heads
    (vectorOfFn_apply (fun index => (canonical.programs index).output)) period rfl rfl
  let initial := (scans ⟨0, nonempty⟩).traversal.initial.direction
  have path : PathEndpoints (fun row => (scan row).traversal.initial.direction)
      (fun row => (scan row).traversal.terminal.direction) rows initial initial := by
    obtain ⟨_, retained⟩ := closed
    have start := anchor_eq retained nonempty
    exact (retained.castStart start.symm).castFinish start.symm
  let meaning : NamedEquivalent actual.whole.1.name
      (Additive.Multiple.intMultiple winding period.1).name :=
    WordInputs.period_multiple_of_list rows nonempty prepared scan path
      actual.input winding (turn_eq)
  let bridge := actual.clockCutoffs quarter quarterPositive
  let calibrated := actual.periodSampleCutoff winding meaning quarter quarterPositive
  let legacyDepth := WordInputs.Preparation.periodGridDepth canonical winding quarter
  let legacyGrid := Quadrature.build (max legacyDepth periodDepth)
  have legacyEnough : legacyDepth ≤ legacyGrid.depth :=
    (Data.Nat.Order.le_max_left _ _).trans_eq (Quadrature.build_depth _).symm
  have directEnough : periodDepth ≤ legacyGrid.depth :=
    (Data.Nat.Order.le_max_right _ _).trans_eq (Quadrature.build_depth _).symm
  let stage := max bridge.val.1 calibrated.val
  let fine := Quadrature.build (max bridge.val.2 clockDepth)
  have fineDepth : fine.depth = max bridge.val.2 clockDepth := Quadrature.build_depth _
  have enoughFine : clockDepth ≤ fine.depth := (Data.Nat.Order.le_max_right _ _).trans_eq fineDepth.symm
  have bridgeFine : bridge.val.2 ≤ fine.depth := (Data.Nat.Order.le_max_left _ _).trans_eq fineDepth.symm
  have widthPaid (scale : Rational) (sample : Quadrature) (later : widthDepth scale ≤ sample.depth) :
      scale * (1 / 2 : Rational) ^ sample.depth ≤ allowance := by
    have scaleNonnegative := Arithmetic.sq_nonneg_direct scale
    have paid := (quarterRadius_antitone scaleNonnegative later).trans
      (firstQuarterBelow_accurate (scale ^ 2) scaleNonnegative 0 _
        (Arithmetic.exact_rational_sq_pos allowancePositive.ne')).le
    apply Arithmetic.le_of_sq_le_sq_direct allowancePositive.le
    rw [Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq, ← quarterRadius_eq_mul_pow]
    exact paid
  have halve (amount : Rational) : amount / 2 + amount / 2 = amount := by
    calc
      _ = (amount / 2) * 2 := by ring1
      _ = amount := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  have joined (scale : Rational) (first last : Quadrature) (firstReady : widthDepth scale ≤ first.depth)
      (lastReady : widthDepth scale ≤ last.depth) :
      scale * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth) ≤ quarter := by
    rw [mul_add]
    exact (Arithmetic.add_le_add_direct (widthPaid scale first firstReady)
      (widthPaid scale last lastReady)).trans_eq (halve quarter)
  have clockGap : Fraction.abs (taggedRows rows read clock - taggedRows rows read fine) ≤ quarter :=
    (slope.property.2 clock fine).trans (joined slope.val clock fine readyClock enoughFine)
  have exactRead : taggedRows rows read fine = actual.taggedReading fine := by
    unfold taggedRows Preparation.taggedReading
    apply congrArg List.sum
    let each := fun row : Row => read row fine
    change rows.map each = _
    have filled := (OfFn.Basic.map_ofFn (function := fun index : Fin rows.length => rows.get index)
      (transform := each)).symm.trans
        (congrArg (List.map each) (OfFn.Basic.ofFn_getElem rows))
    exact filled.symm.trans (OfFn.Basic.ofFn_congr
      (fun index => read_eq (rows.get index) fine))
  have modelGap : Fraction.abs (taggedRows rows read fine - actual.wholeSample stage) ≤ quarter := by
    rw [exactRead, Bounds.Abs.abs_sub_comm_direct]
    exact bridge.property stage fine (Data.Nat.Order.le_max_left _ _) bridgeFine
  let legacyExpected := turn * (4 * legacyGrid.read 1)
  let expected := turn * (4 * reference.read 1)
  have periodGap := calibrated.property stage legacyGrid (Data.Nat.Order.le_max_right _ _) legacyEnough
  have unitGap : Fraction.abs (legacyExpected - expected) ≤ quarter := by
    have direct := legacyGrid.unitRead_clockGap_le reference
    have scalePositive : 0 ≤ Fraction.abs turn * 4 :=
      Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) (by decide +kernel)
    have retained := Arithmetic.mul_le_mul_of_nonneg_left_direct direct scalePositive
    rw [show legacyExpected - expected = (turn * 4) * (legacyGrid.read 1 - reference.read 1) by
      unfold legacyExpected expected
      ring1, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct,
      Bounds.Abs.abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 4)]
    apply retained.trans
    exact (show _ = periodSlope * ((1 / 2 : Rational) ^ legacyGrid.depth + (1 / 2 : Rational) ^ reference.depth) by
      unfold periodSlope
      ring1).trans_le (joined periodSlope legacyGrid reference directEnough readyPeriod)
  let observed := taggedRows rows read clock
  let later := taggedRows rows read fine
  let modeled := actual.wholeSample stage
  change Fraction.abs (observed - expected) ≤ radius
  rw [show observed - expected =
    ((observed - later) + (later - modeled)) + ((modeled - legacyExpected) + (legacyExpected - expected)) by ring1]
  apply (Bounds.Abs.abs_add_le_direct _ _).trans
  exact (Arithmetic.add_le_add_direct ((Bounds.Abs.abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct clockGap modelGap))
    ((Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct periodGap unitGap))).trans_eq
    ((congrArg₂ (· + ·) (halve half) (halve half)).trans (halve radius))

/-- The exact tagged word reading has a constructive period and chord tag cutoff.

Every nonempty original word uses its actual first directed occurrence
as the constructive anchor. A zero-length word has no tags and zero
integer lifted winding by the same bounded signed-word theorem.
-/
public def periodClockCutoff (radius : Rational) (positive : 0 < radius) :
    {depth : Nat × Nat // ∀ (reference clock : Quadrature), depth.1 ≤ reference.depth → depth.2 ≤ clock.depth →
      Fraction.abs (taggedRows rows read clock - (winding : Rational) * (4 * reference.read 1))
        ≤ radius} := by
  match empty : rows with
  | head :: tail =>
    exact nonemptyPeriodClockCutoff (head :: tail) read prepared scan defined read_eq wordSlope
      winding closed turn_eq (Nat.zero_lt_succ _) radius positive
  | [] =>
    refine ⟨⟨0, 0⟩, ?_⟩
    intro reference clock _ _
    have zero : winding = 0 := (congrArg Lifted.winding turn_eq).symm
    rw [zero]
    change Fraction.abs (0 - (0 : Rational) * (4 * reference.read 1)) ≤ radius

    have rawZero : (0 : Rational) - 0 * (4 * reference.read 1) = 0 := by ring1
    rw [rawZero, Bounds.Abs.abs_of_nonnegative (show (0 : Rational) ≤ 0 from le_rfl)]
    exact positive.le

/-- Normalize the original signed word with its actual finite full-turn denominator. -/
@[expose] public def normalizedReading (grid clock : Quadrature) : Rational :=
  (grid.read 1 / grid.fullTurnDenominator) * taggedRows rows read clock

/-- The fixed original frame grid turns its actual canonical scalar period into one turn. -/
private theorem normalizedPeriod (grid : Quadrature) :
    (grid.read 1 / grid.fullTurnDenominator) * (4 * grid.read 1) = 1 := by
  have positive : 0 < grid.fullTurnDenominator := ((by decide +kernel : (0 : Rational) < 4)).trans_le
    grid.four_le_fullTurnDenominator
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  calc
    _ = ((grid.read 1 / grid.fullTurnDenominator) * grid.fullTurnDenominator) * (4 * grid.read 1) := by ring1
    _ = grid.read 1 * (4 * grid.read 1) := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
    _ = _ := by unfold Quadrature.fullTurnDenominator; ring1

/-- A signed unnormalized period allowance pays the corresponding finite full-turn comparison. -/
public theorem normalizedGap_le (grid : Quadrature) (measured turn : Rational) {radius : Rational}
    (nonnegative : 0 ≤ radius)
    (amount : Fraction.abs (measured - turn * (4 * grid.read 1)) ≤ radius) :
    Fraction.abs ((grid.read 1 / grid.fullTurnDenominator) * measured - turn) ≤ radius := by
  let scale := grid.read 1 / grid.fullTurnDenominator
  let reference := 4 * grid.read 1
  have referencePos : 0 < grid.fullTurnDenominator := ((by decide +kernel : (0 : Rational) < 4)).trans_le
    grid.four_le_fullTurnDenominator
  have scaleNonnegative : 0 ≤ scale :=
    Field.div_nonneg_direct ((by decide +kernel : (0 : Rational) ≤ 1).trans grid.one_le_read_one) referencePos.le
  have scaleUpper : scale ≤ 1 := by
    apply (Field.div_le_iff_pos referencePos).mpr
    rw [one_mul]
    exact grid.read_one_le_two.trans ((by decide +kernel : (2 : Rational) ≤ 4).trans grid.four_le_fullTurnDenominator)
  have weighted : turn = scale * (turn * reference) := by
    calc
      turn = turn * 1 := (mul_one _).symm
      _ = turn * (scale * reference) := congrArg (turn * ·) (normalizedPeriod grid).symm
      _ = _ := by ring1
  change Fraction.abs (scale * measured - turn) ≤ radius
  rw [weighted, ← mul_sub, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative scaleNonnegative]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct amount scaleNonnegative).trans
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct scaleUpper nonnegative).trans_eq (one_mul _))

/-- A paid common period and chord clock bounds the closed original reading in full-turn units. -/
public def normalizedCutoff (grid : Quadrature) (radius : Rational) (positive : 0 < radius) :
    {depth : Nat × Nat // ∀ (clock : Quadrature), depth.1 ≤ grid.depth → depth.2 ≤ clock.depth →
      Fraction.abs (normalizedReading rows read grid clock - (winding : Rational)) ≤ radius} :=
  let cutoff := periodClockCutoff rows read prepared scan defined read_eq wordSlope
    winding closed turn_eq radius positive
  ⟨cutoff.val, fun clock enoughPeriod enoughClock =>
    normalizedGap_le grid (taggedRows rows read clock) winding positive.le
      (cutoff.property grid clock enoughPeriod enoughClock)⟩

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs
