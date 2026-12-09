module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.TraceComparison
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Approximation.Gaussian.Equivalence

/-! # The matching of an actual retained trace over a constant parameter -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.RootContinuation.RootOwnerFrames.OccurrenceFrame (Comparison)

variable {floor ceiling : Rational} {degree : Nat.Positive.RootDegree}
  {budget : Preparation.Budget floor ceiling degree} {point : Canonical}
  {paid : ∀ time : Rational, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq point}

/-- Along a constant parameter, each saved positive-degree move preserves the original named root.

The original endpoint frame can vary across occurrences. The stationary
move law and the retained target classification identify each successive
root in the same fibre before composing with the remaining original trace.
-/
private theorem constant_equivalent (atLeastTwo : 2 ≤ degree.value)
    {start : Subdivision.Endpoint} {first : Fibre budget (fun _ => point) paid start}
    (trace : Trace budget (fun _ => point) paid start first) (label : Fin degree.value) :
    Nonempty (NamedEquivalent ((first.frame.owners label).value first.original.1).name
      ((trace.lastFibre.frame.owners (trace.matching.forward label)).value trace.lastFibre.original.1).name) := by
  induction trace generalizing label with
  | nil endpoint fibre =>
    rw [matching_nil]
    exact ⟨NamedEquivalent.refl _⟩
  | @cons endpoint fibre next nextFibre ordered small move tail ih =>
    let comparison := Comparison.ofFrames fibre.frame nextFibre.frame
    have target := move.stationary_targetIndex_comparison atLeastTwo comparison label
    have names := (comparison.equivalent label).transport rfl (congrArg
      (fun selected => ((nextFibre.frame.owners selected).value nextFibre.original.1).name) target.symm)
    rw [matching_cons]
    obtain ⟨following⟩ := ih (move.targetIndex label)
    exact ⟨names.trans following⟩

/-- A constant actual trace with the same original endpoint realization fixes every original label.

The retained intermediate roots and moves remain the actual trace's
values. Their named programs identify the transported root, and the
same-original endpoint comparison recovers its original index.
-/
public theorem constant_matching_of_original_eq {start : Subdivision.Endpoint}
    {first : Fibre budget (fun _ => point) paid start} (trace : Trace budget (fun _ => point) paid start first)
    (same : first.original = trace.lastFibre.original) (label : Fin degree.value) :
    trace.matching.forward label = label := by
  by_cases atLeastTwo : 2 ≤ degree.value
  · let comparison := Comparison.ofFrames first.frame trace.lastFibre.frame
    have original := FibreAt.comparison_target_of_original_eq first trace.lastFibre same comparison label
    obtain ⟨names⟩ := constant_equivalent atLeastTwo trace label
    have target := trace.lastFibre.frame.distinguish _ _ (names.symm.trans (comparison.equivalent label))
    exact target.trans original
  · have small : degree.value ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge atLeastTwo)
    have firstZero := Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ ((trace.matching.forward label).isLt.trans_le small))
    have lastZero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (label.isLt.trans_le small))
    exact Fin.ext (firstZero.trans lastZero.symm)

end Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
