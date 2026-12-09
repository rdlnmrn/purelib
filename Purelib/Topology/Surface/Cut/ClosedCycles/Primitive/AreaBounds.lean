module

public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.IncrementRows
public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.Rows
public import Purelib.Riemann.Readings.WeightedRowBudgets
public import Purelib.Topology.Surface.Boundary.HandleAreaBudgets
public import Purelib.Topology.Surface.Cut.WordErrors
import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.Handles
import Purelib.Topology.Surface.Cut.ChordErrors
import Purelib.Topology.Surface.Word.ProjectedEdgePairs
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

/-! # Finite error payment for the actual closed-cut handle area -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

open Purelib.Riemann.Readings.WeightedRowBudgets
open Purelib.Approximation.Rational.Budget
open Purelib.Data
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Riemann.Readings
open Purelib.Riemann.Readings.PrimitiveAreaBounds (AreaCoordinate)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Boundary.HandleAreaBudgets (HandleAreaBudget)
open Purelib.Topology.Surface.Cut.WordErrors
open Purelib.Topology.Surface.Cut.WordErrors.CutBoundaryWord.AreaSample (values_apply)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}
  {retained : ClosedCutWord labels edges} {normal : retained.Normalization} {anchor : Fin source}
  {primitive : Fin source → PrimitivePoint} {cycles : normal.Cycles anchor}

/-- A common word-entry tolerance that pays the full word length and the retained normal-form coefficient masses. -/
def wordErrorTarget (cycles : normal.Cycles anchor) (profile : CoefficientRows cycles.2.val)
    (rowTarget : AreaCoordinate) : AreaCoordinate :=
  let count : AreaCoordinate := edges.length
  Weighted.allowance (profile.perComponent rowTarget) (count * count)

/-- The squared length of the original boundary word is a nonnegative scalar. -/
private theorem count_nonnegative :
    (0 : AreaCoordinate) ≤ (edges.length : AreaCoordinate) * (edges.length : AreaCoordinate) :=
  Arithmetic.mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))

/-- A positive row target yields a positive tolerance for each original word entry. -/
theorem wordErrorTarget_positive (profile : CoefficientRows cycles.2.val) {rowTarget : AreaCoordinate}
    (positive : 0 < rowTarget) : 0 < cycles.wordErrorTarget profile rowTarget :=
  Weighted.allowance_positive (profile.perComponent_positive positive) count_nonnegative

/-- The genuine weighted row error uses its own coefficient mass and the original chord interval bounds.

The local bound measures a signed entry's actual primitive increment
against the generator of the same saved word. Every chord uses only
these entries and has length at most the whole boundary count.
-/
theorem rowError_bounded (sample : cycles.PrimitiveSample primitive) (profile : CoefficientRows cycles.2.val)
    {localError : AreaCoordinate} (nonnegative : 0 ≤ localError)
    (bounded : CutWordArea.ErrorsBounded primitive sample.wordArea.values retained.word.alphabet.entries localError)
    (row : Fin retained.word.alphabet.count) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded (cycles.rowError sample row)
      ((profile.coefficients.get row).mass *
        ((edges.length : AreaCoordinate) * ((edges.length : AreaCoordinate) * localError))) := by
  rw [cycles.rowError_eq]
  exact Coefficients.point_bounded (profile.coefficients.get row) sample.chords.errors
    (ChordErrors.ChordCycleBank.Sample.errors_bounded sample.chords nonnegative bounded)

/-- The allocated word-entry tolerance pays both components of each original weighted row error. -/
theorem rowError_paid (sample : cycles.PrimitiveSample primitive) (profile : CoefficientRows cycles.2.val)
    {rowTarget : AreaCoordinate} (positive : 0 < rowTarget)
    (bounded : CutWordArea.ErrorsBounded primitive sample.wordArea.values retained.word.alphabet.entries
      (cycles.wordErrorTarget profile rowTarget)) (row : Fin retained.word.alphabet.count) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded (cycles.rowError sample row) rowTarget := by
  let mass := (profile.coefficients.get row).mass
  let count : AreaCoordinate := edges.length
  let tolerance := cycles.wordErrorTarget profile rowTarget
  have componentPositive := profile.perComponent_positive positive
  have wordPaid : count * (count * tolerance) ≤ profile.perComponent rowTarget := by
    rw [← mul_assoc]
    exact Weighted.mul_allowance_le componentPositive.le count_nonnegative
  have rowPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct wordPaid
    (profile.coefficients.get row).mass_nonnegative
  have totalPaid : mass * profile.perComponent rowTarget ≤ rowTarget :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (profile.mass_le_total row) componentPositive.le).trans
      (profile.total_mul_perComponent_lt positive).le
  exact WordErrors.PrimitivePoint.Bounded.mono
    (cycles.rowError_bounded sample profile (wordErrorTarget_positive profile positive).le bounded row)
    (rowPaid.trans totalPaid)

namespace IncrementRows

variable {sample : cycles.PrimitiveSample primitive}

/-- The two signed differences from the original normal-form points are exactly the transported row errors. -/
theorem handle_differences_eq (rows : cycles.IncrementRows sample) (index : Fin normal.2.pivots.length) :
    let pivot := normal.2.pivots[index.val]'index.isLt
    (rows.first pivot).sub (sample.normalArea.points pivot.1) =
        PrimitivePoint.zero.sub (cycles.rowError sample pivot.2) ∧
      (rows.last pivot).sub (sample.normalArea.points pivot.2) = cycles.rowError sample pivot.1 := by
  let pivot := normal.2.pivots[index.val]'index.isLt
  change (rows.first pivot).sub (sample.normalArea.points pivot.1) =
      PrimitivePoint.zero.sub (cycles.rowError sample pivot.2) ∧
    (rows.last pivot).sub (sample.normalArea.points pivot.2) = cycles.rowError sample pivot.1
  obtain ⟨first, last⟩ := rows.handle_eq index
  obtain ⟨signedFirst, signedLast⟩ := cycles.handle_increment_eq sample index
  rw [← first, ← last, signedFirst, signedLast]
  constructor <;> simp only [PrimitivePoint.sub, PrimitivePoint.add, PrimitivePoint.zero] <;> congr 1 <;> ring1

/-- Paid errors on the original word bound the Gaussian area of the cached signed chain increments.

The handle budget uses the fixed magnitude of the retained normal-form
points and the actual pivot count. The closed cut's area correction
is a separate term in its Stokes equation.
-/
theorem area_accurate (rows : cycles.IncrementRows sample) (profile : CoefficientRows cycles.2.val)
    {magnitude areaTarget : AreaCoordinate} (budget : HandleAreaBudget magnitude normal.2.pivots.length areaTarget)
    (magnitudeBound : ∀ index, PrimitiveAreaBounds.PrimitivePoint.Bounded (sample.normalArea.points index) magnitude)
    (bounded : CutWordArea.ErrorsBounded primitive sample.wordArea.values retained.word.alphabet.entries
      (cycles.wordErrorTarget profile budget.rowTarget)) :
    normSq (rows.area normal - sample.normalArea.area) < budget.handleTarget := by
  have paid := cycles.rowError_paid sample profile budget.row_positive bounded
  rw [rows.area_eq, sample.normalArea.area_eq_handles]
  apply HandleAreaBounds.sampledHandleArea_accurate _ _ _ _ budget.handle_positive budget.magnitude_nonnegative
    budget.row_positive.le budget.row_le_one budget.row_paid (fun pivot _ => ⟨magnitudeBound _, magnitudeBound _⟩)
  intro pivot member
  obtain ⟨index, bound, same⟩ := List.Membership.getElem_of_mem member
  have read := rows.handle_differences_eq ⟨index, bound⟩
  dsimp only at read
  rw [same] at read
  rw [read.1, read.2]
  refine ⟨?_, paid pivot.1⟩
  have second := paid pivot.2
  constructor
  · simpa only [PrimitivePoint.sub, PrimitivePoint.zero, Gaussian.Basic.zero_sub, Gaussian.Basic.Canonical.normSq_neg]
      using second.1
  · simpa only [PrimitivePoint.sub, PrimitivePoint.zero, Gaussian.Basic.zero_sub, Gaussian.Basic.Canonical.normSq_neg]
      using second.2

/-- Original projected pair increment mismatches suffice for the signed closed-cut handle area bound.

Both original endpoints of each paired occurrence use the same sampled
primitive. Forward letters already agree with their exact generator;
reversed letters are paid by the actual paired increment discrepancy.
-/
theorem area_accurate_of_pairs (rows : cycles.IncrementRows sample) (profile : CoefficientRows cycles.2.val)
    {magnitude areaTarget : AreaCoordinate} (budget : HandleAreaBudget magnitude normal.2.pivots.length areaTarget)
    (magnitudeBound : ∀ index, PrimitiveAreaBounds.PrimitivePoint.Bounded (sample.normalArea.points index) magnitude)
    (paid : ∀ pair ∈ retained.pairing.pairs, PrimitiveAreaBounds.PrimitivePoint.Bounded
      (((primitive pair.first.finish).sub (primitive pair.first.start)).add
        ((primitive pair.second.finish).sub (primitive pair.second.start)))
      (cycles.wordErrorTarget profile budget.rowTarget)) :
    normSq (rows.area normal - sample.normalArea.area) < budget.handleTarget := by
  apply rows.area_accurate profile budget magnitudeBound
  apply CutWordArea.errors_of_pairing (wordErrorTarget_positive profile budget.row_positive).le
  · have provenance := ProjectedEdgePairing.boundaryWord_provenance retained.pairing
    rw [← retained.word_eq] at provenance
    exact provenance
  · exact values_apply sample.wordArea
  · exact paid

end IncrementRows
end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

end
