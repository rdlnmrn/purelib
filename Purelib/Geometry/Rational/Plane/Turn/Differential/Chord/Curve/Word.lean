module

public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Curve.Clock
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Closed
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Period
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.List.Fold
import Purelib.Data.List.Reverse
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed period cutoffs for the directed affine ray word and its physical left tags -/

namespace Purelib.Geometry.Rational.Plane.Turn.Differential

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords (WordInputs)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {Row : Type} (rows : List Row) (ends : Row → Pair Rational 1 × Pair Rational 1)
  (ascending : Row → Bool)

/-- Read the original left tags of one directed chord, with its retained phase.

Ascending rows read the actual directed affine chord. A descending row
has negated the two original rays and reversed their order, while the
stored signed reading still uses the original ascending left tags.
-/
public def phasedChordReading (first last : Pair Rational 1) (ascending : Bool) (clock : Quadrature) : Rational :=
  if ascending then chordReading first last clock else -chordReading (-last) (-first) clock

/-- Ascending phase uses exactly the retained directed affine left tags. -/
public theorem phasedChordReading_true (first last : Pair Rational 1) (clock : Quadrature) :
    phasedChordReading first last true clock = chordReading first last clock := (rfl)

/-- Descending phase negates the two opposite endpoint rays in the original physical order. -/
public theorem phasedChordReading_false (first last : Pair Rational 1) (clock : Quadrature) :
    phasedChordReading first last false clock = -chordReading (-last) (-first) clock := (rfl)

/-- Fold the original signed left-tag readings in the retained directed word. -/
public def phasedWordReading (clock : Quadrature) : Rational :=
  WordInputs.taggedRows rows (fun row => phasedChordReading (ends row).1 (ends row).2 (ascending row)) clock

/-- An empty affine phase word has no original tagged contribution. -/
public theorem phasedWordReading_nil (clock : Quadrature) :
    phasedWordReading [] ends ascending clock = 0 := (rfl)

/-- The original first affine phase precedes the exact retained suffix reading. -/
public theorem phasedWordReading_cons (clock : Quadrature) (head : Row) :
    phasedWordReading (head :: rows) ends ascending clock =
      phasedChordReading (ends head).1 (ends head).2 (ascending head) clock +
        phasedWordReading rows ends ascending clock := (rfl)

/-- Reversing the order of the same retained signed scalar terms preserves their reading. -/
public theorem phasedWordReading_reverse (clock : Quadrature) :
    phasedWordReading rows.reverse ends ascending clock = phasedWordReading rows ends ascending clock := by
  unfold phasedWordReading WordInputs.taggedRows
  rw [Reverse.map_reverse]
  generalize (rows.map fun row => phasedChordReading (ends row).1 (ends row).2 (ascending row) clock) = values
  induction values with
  | nil => rfl
  | cons head tail ih =>
    rw [Reverse.reverse_cons, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, ih]
    change tail.sum + (head + 0) = head + tail.sum
    ring1

variable (scan : ∀ row, Comparison (Comparison.raySegment (ends row).1 (ends row).2) 1)
  (winding : Int)
  (closed : ∃ anchor, PathEndpoints (fun row => (scan row).traversal.initial.direction)
    (fun row => (scan row).traversal.terminal.direction) rows anchor anchor)
  (charge : Lifted.sum WordInputs.unitPositive (fun row => (scan row).traversal.turn) rows =
    Lifted.integerTurns WordInputs.unitPositive winding)

/-- Independent depths pay the original signed phase word in rational full turns.

The directed affine scans supply their exact closed turn and positive
coordinate floors. The retained row slopes pay both independent chord
clocks and the finite left-tag phase corrections. The auxiliary period
uses the caller's exact separately chosen quarter grid.
-/
public def phasedWordCutoff (radius : Rational) (positive : 0 < radius) :
    {depth : Nat × Nat // ∀ (period clock : Quadrature), depth.1 ≤ period.depth → depth.2 ≤ clock.depth →
      Fraction.abs ((period.read 1 / period.fullTurnDenominator) * phasedWordReading rows ends ascending clock -
        (winding : Rational)) ≤ radius} := by
  let half := radius / 2
  have halfPositive : 0 < half := Field.div_pos_direct positive (by decide +kernel)
  let modulus := fun row => affineClockModulus (ends row).1 (ends row).2 (scan row)
  let read := fun row => chordReading (ends row).1 (ends row).2
  let each (row : Row) : {slope : Rational // 0 ≤ slope ∧ ∀ a b : Quadrature,
      Fraction.abs (read row a - read row b) ≤
        slope * ((1 / 2 : Rational) ^ a.depth + (1 / 2 : Rational) ^ b.depth)} :=
    let saved := modulus row
    ⟨saved.val, saved.property.1, saved.property.2.1⟩
  let slope := WordInputs.clockSlopeSum rows read each
  let prepare := fun row => Prepared.ofCurve (chordCurve (ends row).1 (ends row).2) 0 1
  let analytic := fun row => chordCurveFromScan (prepare row) (scan row)
  have directions (row : Row) := chordCurveFromScan_readback (prepare row) (scan row)
  have analyticClosed : ∃ anchor, PathEndpoints (fun row => (analytic row).traversal.initial.direction)
        (fun row => (analytic row).traversal.terminal.direction) rows anchor anchor := by
    obtain ⟨anchor, path⟩ := closed
    have move {labels : List Row} {start last} :
        PathEndpoints (fun row => (scan row).traversal.initial.direction)
          (fun row => (scan row).traversal.terminal.direction) labels start last →
        PathEndpoints (fun row => (analytic row).traversal.initial.direction)
          (fun row => (analytic row).traversal.terminal.direction) labels start last := by
      intro retained
      induction retained with
      | nil => exact .nil _
      | @cons head tail middle flow ih =>
        exact ((ih.castStart (directions head).2.1.symm).cons).castStart (directions head).1
    exact ⟨anchor, move path⟩
  have analyticTurns : Lifted.sum WordInputs.unitPositive (fun row => (analytic row).traversal.turn) rows =
      Lifted.integerTurns WordInputs.unitPositive winding :=
    (Lifted.sum_congr (by decide +kernel) rows _ _ (fun row _ => (directions row).2.2)).trans charge
  let cutoff := WordInputs.periodClockCutoff rows read prepare analytic
    (fun row => chordCurve_defined (ends row).1 (ends row).2)
    (fun row => chordReading_eq_curve (ends row).1 (ends row).2 (prepare row)) slope
    winding analyticClosed analyticTurns half halfPositive
  let phaseDepth := firstQuarterBelow (slope.val ^ 2) 0 (half ^ 2)
  refine ⟨⟨cutoff.val.1, max cutoff.val.2 phaseDepth⟩, ?_⟩
  intro period clock periodReady clockReady
  let factor := (1 / 2 : Rational) ^ clock.depth
  have factorNonneg : 0 ≤ factor := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have enoughPhase : phaseDepth ≤ clock.depth := (Data.Nat.Order.le_max_right _ _).trans clockReady
  have paidPhase : slope.val * factor ≤ half := by
    have slopeSquared := Arithmetic.sq_nonneg_direct slope.val
    have paid := (quarterRadius_antitone slopeSquared enoughPhase).trans
      (firstQuarterBelow_accurate (slope.val ^ 2) slopeSquared 0 _
        (Arithmetic.exact_rational_sq_pos halfPositive.ne')).le
    apply Arithmetic.le_of_sq_le_sq_direct halfPositive.le
    rw [Fraction.Field.mul_pow_direct, show factor ^ 2 = _ from Dyadic.half_pow_sq _, ← quarterRadius_eq_mul_pow]
    exact paid
  have eachPhase (row : Row) : Fraction.abs
      (phasedChordReading (ends row).1 (ends row).2 (ascending row) clock - read row clock) ≤
        (each row).val * factor := by
    unfold phasedChordReading
    split
    · rw [show read row clock - read row clock = 0 by ring1,
        Bounds.Abs.abs_of_nonnegative (show (0 : Rational) ≤ 0 from le_rfl)]
      exact Arithmetic.mul_nonneg_direct (each row).property.1 factorNonneg
    · exact (modulus row).property.2.2 clock
  have phaseGap : Fraction.abs (phasedWordReading rows ends ascending clock -
      WordInputs.taggedRows rows read clock) ≤ half := by
    unfold phasedWordReading WordInputs.taggedRows
    have comparison := Rat.sum_sub_le (fun row => phasedChordReading (ends row).1 (ends row).2
      (ascending row) clock) (fun row => read row clock) (fun row => (each row).val * factor) rows
      (fun row _ => eachPhase row)
    refine comparison.trans ((Rat.Linear.sum_mul_right (fun row => (each row).val) factor rows).le.trans ?_)
    rw [← WordInputs.clockSlopeSum_val rows read each]
    exact paidPhase
  let expected := (winding : Rational) * (4 * period.read 1)
  let phased := phasedWordReading rows ends ascending clock
  let directed := WordInputs.taggedRows rows read clock
  have directGap : Fraction.abs (directed - expected) ≤ half :=
    cutoff.property period clock periodReady ((Data.Nat.Order.le_max_left _ _).trans clockReady)
  have gap : Fraction.abs (phased - expected) ≤ radius := by
    rw [show phased - expected = (phased - directed) + (directed - expected) by ring1]
    have halve : half + half = radius := calc
      _ = half * 2 := by ring1
      _ = _ := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
    exact (Bounds.Abs.abs_add_le_direct _ _).trans
      ((Arithmetic.add_le_add_direct phaseGap directGap).trans_eq halve)
  exact WordInputs.normalizedGap_le period phased winding positive.le gap

end Purelib.Geometry.Rational.Plane.Turn.Differential
