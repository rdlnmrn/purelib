module

public import Purelib.Curves.Superelliptic.Ramification
public import Purelib.Topology.BranchedCover
import Purelib.Data.Nat.GCD.Parity
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Nat.Subtraction
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Replicate
import Purelib.Tactic.QuotientFreeOmega

/-!
# Finite ramification-profile arithmetic of power curves

The displayed profile retains one cycle for each finite branch index and
the computed common divisor at infinity. Its existing finite genus
certificate gives the gcd correction. Identification of these displayed
cycle entries with actual chart or surface components is a separate claim.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Data.Nat
open Purelib.Data.List
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.BranchedCover

/-- The displayed finite branch-cycle counts, including the original computed divisor at infinity.

Each finite polynomial-degree index contributes one cycle. The final
entry is the retained gcd of that same sheet count and polynomial degree.
-/
@[expose] def Curve.branchProfile {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : BranchProfile where
  sheets := sheets
  sheetsAtLeastTwo := curve.sheetsAtLeastTwo
  cycles := List.replicate curve.polynomial.natDegree 1 ++ [curve.ramificationDivisor]
  cyclesPositive := by
    intro cyclesAtVertex member
    cases Membership.mem_append.mp member with
    | inl finiteMember =>
        rewrite [Membership.eq_of_mem_replicate finiteMember]
        exact Nat.zero_lt_succ 0
    | inr infinityMember =>
        rewrite [Membership.mem_singleton.mp infinityMember]
        exact curve.ramificationDivisor_pos
  cyclesAtMostSheets := by
    intro cyclesAtVertex member
    cases Membership.mem_append.mp member with
    | inl finiteMember =>
        rewrite [Membership.eq_of_mem_replicate finiteMember]
        exact Nat.le_trans (by decide) curve.sheetsAtLeastTwo
    | inr infinityMember =>
        rewrite [Membership.mem_singleton.mp infinityMember]
        exact curve.ramificationDivisor_le_sheets

/-- The displayed total defect keeps the finite branch contribution and the original infinity correction. -/
theorem Curve.branchProfile_totalDefect {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.branchProfile.totalDefect =
      curve.polynomial.natDegree * (sheets - 1) + (sheets - curve.ramificationDivisor) := by
  change total ((List.replicate curve.polynomial.natDegree 1 ++ [curve.ramificationDivisor]).map
    (fun cycles => sheets - cycles)) = _
  rewrite [Map.map_append, Replicate.map_replicate, List.map_cons, List.map_nil,
    total_append, total_replicate]
  change curve.polynomial.natDegree * (sheets - 1) +
      ((sheets - curve.ramificationDivisor) + 0) = _
  exact congrArg (curve.polynomial.natDegree * (sheets - 1) + ·) (Nat.add_zero _)

/-- The displayed defect balance equals the even corrected predecessor product.

All differences are exact natural differences: the original gcd is
positive and its predecessor is bounded by the predecessor product.
-/
theorem Curve.branchProfile_defect_balance {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.branchProfile.totalDefect + 2 = 2 * sheets +
      ((sheets - 1) * (curve.polynomial.natDegree - 1) - (curve.ramificationDivisor - 1)) := by
  have sheetsPositive : 0 < sheets := by have bound := curve.sheetsAtLeastTwo; omega0
  have degreePositive := curve.degreePositive
  have divisorPositive := curve.ramificationDivisor_pos
  have divisorBound := curve.ramificationDivisor_le_sheets
  have correctionBound := GCD.Extended.gcd_pred_le_pred_product sheetsPositive degreePositive
  change curve.ramificationDivisor - 1 ≤ (sheets - 1) * (curve.polynomial.natDegree - 1) at correctionBound
  have productBalance := Multiplication.pred_product_add sheetsPositive degreePositive
  have sheetsRestore : sheets - 1 + 1 = sheets := Nat.sub_add_cancel (by omega0)
  have degreeProduct : curve.polynomial.natDegree * (sheets - 1) + curve.polynomial.natDegree =
      sheets * curve.polynomial.natDegree :=
    (Nat.mul_succ curve.polynomial.natDegree (sheets - 1)).symm.trans
      ((congrArg (curve.polynomial.natDegree * ·) sheetsRestore).trans (Nat.mul_comm _ _))
  rewrite [curve.branchProfile_totalDefect]
  omega0

/-- Construct the existing finite genus certificate for the curve's displayed gcd profile.

The retained Euclidean result proves both nonnegativity and parity.
No geometric surface, chart-component count or differential basis is asserted.
-/
def Curve.genusCertificate {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : GenusCertificate curve.branchProfile where
  enoughDefect := by
    change 2 * sheets ≤ curve.branchProfile.totalDefect + 2
    have balance := curve.branchProfile_defect_balance
    omega0
  evenNumerator := by
    have balance := curve.branchProfile_defect_balance
    have numerator : curve.branchProfile.totalDefect + 2 - 2 * sheets =
        (sheets - 1) * (curve.polynomial.natDegree - 1) - (curve.ramificationDivisor - 1) := by omega0
    change (curve.branchProfile.totalDefect + 2 - 2 * sheets) % 2 = 0
    rewrite [numerator]
    exact GCD.Extended.pred_product_sub_gcd_pred_mod_two
      (by have bound := curve.sheetsAtLeastTwo; omega0) curve.degreePositive

/-- The existing certificate's numerator is the predecessor product with its original gcd correction. -/
theorem Curve.genusCertificate_numerator {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.genusCertificate.numerator =
      (sheets - 1) * (curve.polynomial.natDegree - 1) - (curve.ramificationDivisor - 1) := by
  have balance := curve.branchProfile_defect_balance
  change curve.branchProfile.totalDefect + 2 - 2 * sheets = _
  omega0

/-- Twice the displayed profile genus plus the gcd predecessor equals the original predecessor product. -/
theorem Curve.twice_genus_add_ramification {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    2 * curve.genusCertificate.genus + (curve.ramificationDivisor - 1) =
      (sheets - 1) * (curve.polynomial.natDegree - 1) := by
  have twice := curve.genusCertificate.twice_genus_eq_numerator.trans curve.genusCertificate_numerator
  have bounded := GCD.Extended.gcd_pred_le_pred_product
    (show 0 < sheets by have bound := curve.sheetsAtLeastTwo; omega0) curve.degreePositive
  change curve.ramificationDivisor - 1 ≤ (sheets - 1) * (curve.polynomial.natDegree - 1) at bounded
  exact (congrArg (· + (curve.ramificationDivisor - 1)) twice).trans
    (Subtraction.sub_add_cancel bounded)

/-- The displayed profile genus is half the corrected predecessor product. -/
theorem Curve.genusCertificate_genus {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.genusCertificate.genus =
      ((sheets - 1) * (curve.polynomial.natDegree - 1) - (curve.ramificationDivisor - 1)) / 2 :=
  congrArg (· / 2) curve.genusCertificate_numerator

/-- The displayed finite ramification-profile genus is zero for a degree-one polynomial.

The scalar predecessor-product formula has a zero degree factor. This
identifies the existing profile certificate; geometric coverage and
closed-walk filling remain separate constructions.
-/
theorem Curve.genusCertificate_genus_of_degree_one {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (degree : curve.polynomial.natDegree = 1) : curve.genusCertificate.genus = 0 :=
  curve.genusCertificate_genus.trans
    ((congrArg (fun value : Nat =>
      ((sheets - 1) * (value - 1) - (curve.ramificationDivisor - 1)) / 2) degree).trans (by
        rewrite [Nat.sub_self, Nat.mul_zero, Nat.zero_sub]
        rfl))

/-- Coprimality removes the infinity correction in the existing finite genus certificate. -/
theorem CoprimeCurve.twice_genus {sheets : Nat} (curve : CoprimeCurve sheets) :
    2 * curve.toCurve.genusCertificate.genus = (sheets - 1) * (curve.polynomial.natDegree - 1) := by
  have corrected := curve.toCurve.twice_genus_add_ramification
  rewrite [curve.ramificationDivisor_eq_one] at corrected
  exact (Nat.add_zero _).symm.trans corrected

end Purelib.Curves.Superelliptic

end
