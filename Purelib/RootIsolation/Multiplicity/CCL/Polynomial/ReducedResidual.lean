module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Reduction
public import Purelib.Polynomial.Approximation.Gaussian.Residual.Localization
public import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side
import Purelib.Polynomial.Dense.Gaussian.Degree
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Reduction.ConstantDenominator

/-!
# Retained residuals through polynomial reduction

The actual constant-denominator reduction rescales the same original residual
samples by its retained nonzero common coefficient. Localization can then
consume the original positive side's exact retained decomposition.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)

namespace NonzeroResult

/-- The actual reduced numerator of a positive-degree original has the same degree. -/
theorem reduced_degree {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    (positive : 0 < polynomial.natDegree) :
    result.rfap.input.reduction.numeratorReduced.natDegree = polynomial.natDegree := by
  have nonzero := Dense.Gaussian.Degree.Global.isZero_false_of_natDegree_pos positive
  have balance := result.rfap.input.reduction.numerator_degree_balance nonzero
  have commonZero := result.rfap.input.reduction.common_degree_zero unit_denominator_degree_zero
  rewrite [commonZero, Nat.zero_add] at balance
  exact balance

/-- Transport an original quantitative residual to the actual reduced numerator.

The original coherent channel, geometric sample program and sample indices
are unchanged. The scale is multiplied by the squared norm of the actual
inverse common coefficient, whose nonzeroness comes from the retained reduction.
-/
def reducedResidual {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (residual : Residual polynomial channel) :
    Residual result.rfap.input.reduction.numeratorReduced channel := by
  let reduced := result.rfap.input.reduction
  let coefficient := reduced.common.leadingCoeff
  let multiplier := normSq coefficient⁻¹
  have multiplierNonnegative : 0 ≤ multiplier := Norm.Basic.normSq_nonneg _
  have degreePositive : 0 < reduced.numeratorReduced.natDegree := by
    rewrite [reduced_degree result residual.degreePositive]
    exact residual.degreePositive
  refine ⟨degreePositive, residual.source, residual.equivalent, multiplier * residual.scale,
    Fraction.Order.Arithmetic.mul_nonneg_direct multiplierNonnegative residual.scale_nonnegative, ?_⟩
  intro index
  let point := residual.source.sample index
  have original := reduced.numerator_eval_constant unit_denominator_degree_zero point
  have cancelled := congrArg (fun value : Canonical => coefficient⁻¹ * value) original
  rewrite [← Basic.mul_assoc, Canonical.inv_mul_cancel coefficient reduced.common_leading_nonzero,
    Basic.one_mul] at cancelled
  have scaledBound := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (residual.bound index) multiplierNonnegative
  calc
    normSq (reduced.numeratorReduced.eval point) =
        multiplier * normSq (polynomial.eval point) := by
      rewrite [← cancelled, Norm.Basic.normSq_mul]
      rfl
    _ ≤ multiplier * quarterRadius residual.scale index := scaledBound
    _ = quarterRadius (multiplier * residual.scale) index := by
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      exact (Fraction.Field.mul_assoc _ _ _).symm

/-- Residual transport retains the exact original geometric sample program. -/
theorem reducedResidual_source {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    {channel : CoherentNamed} (residual : Residual polynomial channel) :
    (reducedResidual result residual).source = residual.source := (rfl)

end NonzeroResult

/-- Prepare localization using the exact original positive side's retained factor decomposition.

The supplied residual has the same source polynomial and original numerical
channel. No alternative factor decomposition is computed or substituted.
-/
def prepareSideResidual {source opposite : CoefficientPolynomial} {channel : CoherentNamed}
    (input : PositiveSideInput source opposite) (residual : Residual source channel) :
    Polynomial.Approximation.Gaussian.Localization.Preparation source residual.source :=
  Polynomial.Approximation.Gaussian.Localization.Preparation.ofDecomposition source
    input.preprocessing.decomposition residual.source residual.scale residual.scale_nonnegative residual.bound

/-- Side residual preparation retains the exact original preprocessing decomposition. -/
theorem prepareSideResidual_decomposition {source opposite : CoefficientPolynomial} {channel : CoherentNamed}
    (input : PositiveSideInput source opposite) (residual : Residual source channel) :
    (prepareSideResidual input residual).decomposition = input.preprocessing.decomposition := (rfl)

end Purelib.RootIsolation.Multiplicity.CCL.Polynomial

end
