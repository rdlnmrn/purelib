module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Select the original paid trace edge containing an actual rational clock -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint parameterEdgesFrom)

variable {lower upper : Rational} {degree : Purelib.Data.Nat.Positive.RootDegree} {budget : Budget lower upper degree}
  {parameterAt : Rational → Canonical}
  {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lower ≤ normSq (parameterAt time)}

/-- Select the same original paid edge containing the displayed clock in the full trace interval.

The first right endpoint reaching the clock determines the bounded
position. Structural recursion visits only the retained trace, whose
same local image payment certifies the whole returned interval.
-/
public def selectCoveringEdge :
    {first : Endpoint} → {fibre : Fibre budget parameterAt parameterLower first} →
    (trace : Trace budget parameterAt parameterLower first fibre) → (time : Rational) →
    first.parameter ≤ time → time ≤ trace.endpoint.parameter →
    first.parameter < trace.endpoint.parameter →
    {index : Fin (parameterEdgesFrom first trace.targets).length //
      let edge := (parameterEdgesFrom first trace.targets).get index
      edge.left.parameter ≤ time ∧ time ≤ edge.right.parameter ∧
        ImageSmall budget parameterAt edge.left edge.right}
  | _, _, .nil _ _, _, _, _, positive => False.elim ((lt_irrefl _) positive)
  | _, _, .cons next _ _ small _ remaining, time, first, last, _ =>
    if paid : time ≤ next.parameter then
      ⟨⟨0, Nat.zero_lt_succ _⟩, first, paid, small⟩
    else
      let after : next.parameter < time := Arithmetic.lt_of_not_ge_direct paid
      let tail := selectCoveringEdge remaining time after.le last (after.trans_le last)
      ⟨tail.val.succ, tail.property⟩

end Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
