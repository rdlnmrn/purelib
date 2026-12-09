module

public import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Power.Order
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Tactic.Ring

/-! # Spatial refinement of a retained branch cap -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap

open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Rational

variable {sheets : Nat}
  {DegreeShape : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape}
  {original : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}

/-- The polynomial and power residual allowance of this cap's retained square. -/
@[expose] public def powerAllowance (cap : Cap original index) : Fraction.Rational :=
  (cap.radius ^ 2) ^ sheets / 4

/-- The actual cap allows strictly positive residual tolerances. -/
public theorem powerAllowance_positive (cap : Cap original index) : 0 < cap.powerAllowance :=
  Field.div_pos_direct
    (Arithmetic.pow_pos_direct
      (Arithmetic.pow_pos_direct cap.radius_positive 2) sheets) (by decide)

/-- The default branch cap recovers its original neighborhood allowance. -/
public theorem ofNeighborhoods_powerAllowance (family : Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) :
    (ofNeighborhoods family index).powerAllowance = family.capPowerAllowance index := rfl

/-- The retained cap allowance also pays the same original chart's full allowance. -/
public theorem powerAllowance_le (cap : Cap original index) :
    cap.powerAllowance ≤ cap.neighborhoods.powerAllowance index := by
  have square := Arithmetic.pow_le_pow_direct cap.radius_positive.le cap.radius_lt.le 2
  have power := Arithmetic.pow_le_pow_direct
    (Arithmetic.sq_nonneg_direct cap.radius) square sheets
  apply (Field.div_le_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr
  exact power.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide)).symm

/-- The two paid residual bounds place the same selected branch parameter in the retained cap.

Both residuals use the allowance of the actual cap, so the conclusion
applies to its parameter square at any certified refined radius.
-/
public theorem contains_of_residual_le (cap : Cap original index)
    {parameter target : Gaussian.Basic.Canonical}
    (targetBound : Gaussian.Norm.Basic.normSq target ≤ cap.powerAllowance)
    (residual : Gaussian.Norm.Basic.normSq (parameter ^ sheets - target) ≤ cap.powerAllowance) :
    cap.box.Contains parameter := by
  have contained := Box.Square.Centered.centeredBox_contains_of_power_residual_le
    cap.neighborhoods.sheetsPositive cap.radius_positive.le targetBound residual
  change 0 - cap.radius ≤ parameter.re ∧ parameter.re ≤ 0 + cap.radius ∧
    0 - cap.radius ≤ parameter.im ∧ parameter.im ≤ 0 + cap.radius at contained
  have lower : 0 - cap.radius = -cap.radius := by ring1
  rw [lower, Fraction.Field.zero_add] at contained
  exact contained

/-- Refine a retained cap to pay a positive spatial power budget.

The chosen radius is half the minimum of the original radius, one and
the requested budget. The existing cap refinement retains the original
neighborhood, center cache and coefficient and prepares its new corners.
The new square pays both the quadrance and the positive-sheet power bounds.
-/
public def refineForSpatialBound (cap : Cap original index)
    (budget : Fraction.Rational) (positive : 0 < budget) :
    (radius : Fraction.Rational) ×
      {refined : cap.Refinement radius //
        refined.val.box.normSqBound ≤ budget ∧ refined.val.box.normSqBound ^ sheets ≤ budget} := by
  let cutoff := min cap.radius (min 1 budget)
  let radius := cutoff / 2
  have cutoffPositive : 0 < cutoff :=
    Basic.lt_min cap.radius_positive
      (Basic.lt_min (by decide) positive)
  have radiusPositive : 0 < radius :=
    Field.div_pos_direct cutoffPositive (by decide)
  have radiusSmall : radius < cutoff := by
    apply (Field.div_lt_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
    exact (Fraction.Field.mul_one_direct cutoff).symm.trans_lt
      (Arithmetic.mul_lt_mul_of_pos_left_direct cutoffPositive (by decide))
  have doubled : 2 * radius = cutoff := by
    rw [show 2 * radius = radius * 2 by ring1]
    exact Fraction.Field.div_mul_cancel_of_ne cutoff 2 (by decide)
  have cutoffAtMostOne : cutoff ≤ 1 :=
    (Basic.min_le_right cap.radius _).trans (Basic.min_le_left _ budget)
  have cutoffBudget : cutoff ≤ budget :=
    (Basic.min_le_right cap.radius _).trans (Basic.min_le_right 1 budget)
  have doubledAtMostOne : 2 * radius ≤ 1 := doubled.trans_le cutoffAtMostOne
  have squareBound : 2 * radius ^ 2 ≤ radius := by
    calc
      2 * radius ^ 2 = (2 * radius) * radius := by ring1
      _ ≤ 1 * radius := Arithmetic.mul_le_mul_of_nonneg_right_direct doubledAtMostOne radiusPositive.le
      _ = radius := by ring1
  let refined := cap.refine radius radiusPositive
    (radiusSmall.trans_le (Basic.min_le_left cap.radius _))
  have normRead : refined.val.box.normSqBound = 2 * radius ^ 2 :=
    refined.val.normSqBound_eq.trans (congrArg (fun r : Fraction.Rational => 2 * r ^ 2) refined.property.1)
  have normAtMostRadius : refined.val.box.normSqBound ≤ radius := normRead.trans_le squareBound
  have normAtMostOne : refined.val.box.normSqBound ≤ 1 :=
    normAtMostRadius.trans (radiusSmall.le.trans cutoffAtMostOne)
  have normBudget : refined.val.box.normSqBound ≤ budget :=
    normAtMostRadius.trans (radiusSmall.le.trans cutoffBudget)
  have powerBound := Fraction.Power.Order.pow_le_self_of_nonnegative_le_one
    refined.val.box.normSqBound_nonneg normAtMostOne cap.neighborhoods.sheetsPositive
  exact ⟨radius, refined, normBudget, powerBound.trans normBudget⟩

/-- The paid spatial refinement retains a physical radius at most half its source radius. -/
public theorem refineForSpatialBound_twice_radius_le (cap : Cap original index)
    (budget : Fraction.Rational) (positive : 0 < budget) :
    (cap.refineForSpatialBound budget positive).2.val.val.radius * 2 ≤ cap.radius := by
  let selected := cap.refineForSpatialBound budget positive
  let cutoff := min cap.radius (min 1 budget)
  have retained : selected.2.val.val.radius = selected.1 := selected.2.val.property.1
  have exactRadius : selected.1 = cutoff / 2 := rfl
  have doubled : selected.2.val.val.radius * 2 = cutoff :=
    (congrArg (fun radius : Fraction.Rational => radius * 2) (retained.trans exactRadius)).trans
      (Fraction.Field.div_mul_cancel_of_ne cutoff 2 (by decide))
  exact doubled.trans_le (Basic.min_le_left cap.radius _)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap
