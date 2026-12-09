module

public import Purelib.RootIsolation.Power.Frame.TraceComparison
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.RootIsolation.Power.Frame.Move.Linear
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Tactic.Ring

/-!
# Exact interior cuts of a retained power-root span

A paid quadratic variation coefficient supplies both ordered subspan
bounds at a genuine new clock. The cut reuses the two original endpoint
fibres and one supplied interior fibre. Its endpoint action agrees
with the original move by the same independent trace comparison.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.RootIsolation.Power.Frame
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {lowerBound upperCeiling : Rational} {degree : Nat.Positive.RootDegree}
  {budget : Preparation.Budget lowerBound upperCeiling degree}
  {parameterAt : Rational → Canonical}
  {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time)}

namespace ImageSmall

/-- An ordered subspan's reciprocal displacement is bounded by the whole edge's quadratic allowance.

The two subspan clocks lie in the original interval. The bound uses the
same variation coefficient without imposing a particular payment ceiling.
-/
theorem subspan_displacement_le {coefficient : Rational} (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last : Rational, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
    {left right first last : Subdivision.Endpoint}
    (leftInside : left.parameter ≤ first.parameter) (ordered : first.parameter ≤ last.parameter)
    (rightInside : last.parameter ≤ right.parameter) :
    normSq (parameterAt first.parameter - parameterAt last.parameter) ≤
      coefficient * (left.parameter - right.parameter) ^ 2 := by
  have difference : last.parameter - first.parameter ≤ right.parameter - left.parameter :=
    Arithmetic.sub_le_sub_direct rightInside leftInside
  have square := Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct ordered) difference 2
  have signed : (first.parameter - last.parameter) ^ 2 ≤ (left.parameter - right.parameter) ^ 2 :=
    (show (first.parameter - last.parameter) ^ 2 = (last.parameter - first.parameter) ^ 2 by ring1).trans_le
      (square.trans_eq (by ring1))
  exact (variation first.parameter last.parameter first.inside last.inside).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct signed nonnegative)

/-- The same paid quadratic variation bound controls an ordered subspan of its original interval.

The new endpoints use their actual clocks and unit bounds. Their distance
within the original interval pays the move allowance with the retained
coefficient, including when the subspan has a new left endpoint.
-/
theorem subspan_of_quadratic {coefficient : Rational} (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last : Rational, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
    {left right first last : Subdivision.Endpoint}
    (paid : coefficient * (left.parameter - right.parameter) ^ 2 < budget.bound)
    (leftInside : left.parameter ≤ first.parameter) (rightInside : last.parameter ≤ right.parameter) :
    ImageSmall budget parameterAt first last := by
  intro time afterFirst beforeLast
  have timeInside : 0 ≤ time ∧ time ≤ 1 :=
    ⟨first.inside.1.trans afterFirst, beforeLast.trans last.inside.2⟩
  exact (subspan_displacement_le nonnegative variation (left := left) (right := right) (first := first)
    (last := ⟨time, timeInside⟩) leftInside afterFirst (beforeLast.trans rightInside)).trans_lt paid

end ImageSmall

namespace Trace

/-- Prepare the actual move between the two retained endpoint fibres of a paid subspan.

The supplied whole-image payment reaches the second fibre at its exact
clock. The first fibre's retained clearance supplies each original root
row's strict comparison bound.
-/
@[expose] def moveTo {first last : Subdivision.Endpoint}
    (source : Fibre budget parameterAt parameterLower first)
    (target : Fibre budget parameterAt parameterLower last)
    (ordered : first.parameter ≤ last.parameter)
    (small : ImageSmall budget parameterAt first last) : Move source.frame target.frame :=
  Move.ofPositiveFrames source.frame target.frame source.separated (fun index =>
    (small last.parameter ordered (Basic.le_refl _)).trans_eq (source.bound index).symm)

/-- Prepare the two real moves through one actual interior fibre of the supplied original span.

Both original endpoint fibres and the same interior fibre are values.
The two paid subspan bounds supply the original move certificates;
nothing in the cut prepares or reclassifies another fibre.
-/
@[expose] def throughInterior {left middle right : Subdivision.Endpoint}
    (first : Fibre budget parameterAt parameterLower left)
    (inside : Fibre budget parameterAt parameterLower middle)
    (last : Fibre budget parameterAt parameterLower right)
    (before : left.parameter < middle.parameter) (after : middle.parameter < right.parameter)
    (incoming : ImageSmall budget parameterAt left middle)
    (outgoing : ImageSmall budget parameterAt middle right) :
    Trace budget parameterAt parameterLower left first :=
  let enter := moveTo first inside before.le incoming
  let leave := moveTo inside last after.le outgoing
  .cons middle inside before.le incoming enter (.cons right last after.le outgoing leave (.nil right last))

/-- The cut transport keeps its actual interior and original right endpoints in their strict order. -/
theorem throughInterior_targets {left middle right : Subdivision.Endpoint}
    (first : Fibre budget parameterAt parameterLower left)
    (inside : Fibre budget parameterAt parameterLower middle)
    (last : Fibre budget parameterAt parameterLower right)
    (before : left.parameter < middle.parameter) (after : middle.parameter < right.parameter)
    (incoming : ImageSmall budget parameterAt left middle)
    (outgoing : ImageSmall budget parameterAt middle right) :
    (throughInterior first inside last before after incoming outgoing).targets = [middle, right] :=
  rfl

/-- The exact interior cut preserves the original saved move at each of its original root labels.

The comparison concerns the same parameter path and paid whole span.
Source and target frame ownership are reflexive because the cut used
the original saved endpoint fibres as inputs.
-/
theorem throughInterior_matching {left middle right : Subdivision.Endpoint}
    (first : Fibre budget parameterAt parameterLower left)
    (inside : Fibre budget parameterAt parameterLower middle)
    (last : Fibre budget parameterAt parameterLower right)
    (before : left.parameter < middle.parameter) (after : middle.parameter < right.parameter)
    (incoming : ImageSmall budget parameterAt left middle)
    (outgoing : ImageSmall budget parameterAt middle right)
    (whole : ImageSmall budget parameterAt left right)
    (original : Move first.frame last.frame)
    (upper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper)
    (index : Fin degree.value) :
    (throughInterior first inside last before after incoming outgoing).matching.forward index =
      original.targetIndex index :=
  matching_imageSmall_of_original upper upper (throughInterior first inside last before after incoming outgoing)
    first last whole original rfl rfl index

end Trace

end Purelib.RootIsolation.Power.Frame.Preparation.Budget
