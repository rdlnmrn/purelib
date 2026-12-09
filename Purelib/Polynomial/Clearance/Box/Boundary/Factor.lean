module

public import Purelib.Polynomial.Clearance.Box.Boundary.Basic
public import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Polynomial.Clearance.Box.Region.Factor
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic

/-! Quantitative boundary clearance of a factor from the source clearance and the cofactor's Horner bound. -/

public section

namespace Purelib.Polynomial.Clearance.Box.Boundary.Basic.BoundaryClearance

open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
open Purelib.Polynomial.Clearance.Box.Region.RegionClearance
open Purelib.Data.Gaussian.Norm.Basic
open Purelib.Data.Rat.Fraction.Order

/-- Divide the boundary bound by a positive upper bound for the cofactor on the entire box. -/
def ofFactor {source factor cofactor : CoefficientPolynomial} {box : Box}
    (clear : BoundaryClearance source box) (identity : ProductIdentity source factor cofactor) :
    BoundaryClearance factor box where
  bound := clear.bound / cofactorMargin cofactor box
  positive := Field.div_pos_direct clear.positive (cofactorMargin_positive cofactor box)
  lower point boundary := by
    apply (Field.div_le_iff_pos (cofactorMargin_positive cofactor box)).mpr
    have lower := clear.lower point boundary
    rw [eval_factorization identity, Purelib.Data.Gaussian.Basic.Canonical.normSq_mul] at lower
    rw [← normSq_eq_canonical (cofactor.eval point)] at lower
    exact lower.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct (cofactor_le_margin cofactor box boundary.1)
      (Purelib.Data.Gaussian.Basic.Canonical.normSq_nonneg (factor.eval point)))

end Purelib.Polynomial.Clearance.Box.Boundary.Basic.BoundaryClearance

end
