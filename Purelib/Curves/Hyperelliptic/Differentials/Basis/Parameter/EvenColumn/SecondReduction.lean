module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.EvenColumn
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Laurent.OddPower
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients.Residue.Variation
import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.CapResidue
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Bivariate.Derivative
import Purelib.Polynomial.Dense.Gaussian.Reciprocal.Padded
import Purelib.Polynomial.Dense.Power
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Affine reduction of the second parameter derivative of an even basis column -/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients
open Purelib.Curves.Hyperelliptic.Differentials.OddPower
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Gaussian

variable {genus : Nat} (family : GaussianBivariate) (parameter : Canonical)
variable (fibre : Parameter.Fibre (genus := genus) family parameter)
variable (jet : Jet fibre.val) (index : Fin (2 * genus))

/-- The second derivative of the original even column has zero finite logarithmic coefficient. -/
private theorem evenColumnSecondDerivative_residue_zero (even : fibre.val.polynomial.natDegree = 2 * genus + 2)
    (leading : (family.coeffs.headD 0).eval parameter ≠ 0) (scale : Canonical) :
    let input := evenColumnSecondDerivative family parameter fibre jet index scale
    Primitives.OddPower.logarithmicCoefficient input genus jet.val = 0 := by
  let input := evenColumnSecondDerivative family parameter fibre jet index scale
  let clearance := 6 * genus + 4
  have count : input.denominatorExponent = 5 := by
    rewrite [OddPower.Basic.OddPowerDifferential.denominatorExponent, evenColumnSecondDerivative_pairs]
    rfl
  have degree : Primitives.OddPower.clearingDegree input genus = clearance := by
    rewrite [Primitives.OddPower.clearingDegree, count]
    unfold clearance
    omega0
  have bound := evenColumnSecondDerivative_bound family parameter fibre jet index even leading scale
  have fit : input.numerator.natDegree ≤ Primitives.OddPower.clearingDegree input genus := by
    rewrite [degree]
    exact bound
  let reversed := fromDense (Reciprocal.padded input.numerator clearance)
  have zero := secondMovingColumn_coefficient_zero fibre.val jet family parameter index reversed (by
    intro point nonzero
    let variation := Specialization.atInner parameter (Bivariate.Derivative.inner family)
    let radicandSecond := Specialization.atInner parameter
      (Bivariate.Derivative.inner (Bivariate.Derivative.inner family))
    have firstRead := Reciprocal.raw_reversal_eval variation (2 * genus + 2)
      (variation_slots family parameter fibre even leading) point nonzero
    have secondRead := Reciprocal.raw_reversal_eval radicandSecond (2 * genus + 2)
      (second_variation_slots family parameter fibre even leading) point nonzero
    have entryRead (entries : Data.Vector Canonical (2 * genus + 1)) :
        Evaluation.eval (fromDense (Reciprocal.padded (toDense (fromVector entries)) (2 * genus))) point =
          point ^ (2 * genus) * (toDense (fromVector entries)).eval point⁻¹ := by
      have count := fromVector_degreeCount_le entries
      have small : (toDense (fromVector entries)).natDegree ≤ 2 * genus := by
        change (toDense (fromVector entries)).degreeCount - 1 ≤ _
        omega0
      rewrite [fromDense_eval, Reciprocal.padded_identity _ _ small point nonzero]
      rfl
    have productPower : point ^ clearance =
        point ^ (2 * genus) * point ^ (2 * genus + 2) * point ^ (2 * genus + 2) := by
      rewrite [← pow_add, ← pow_add]
      exact congrArg (fun degree : Nat => point ^ degree) (by unfold clearance; omega0)
    change Evaluation.eval (fromDense (Reciprocal.padded input.numerator clearance)) point = _
    rewrite [fromDense_eval, Reciprocal.padded_identity _ _ bound point nonzero,
      evenColumnSecondDerivative_numerator, productPower]
    rewrite [entryRead, entryRead, entryRead, radicand_eval fibre.val even point nonzero]
    change _ = 4 * (_ * _ * _) -
      4 * (_ * _ * Ascending.Gaussian.Evaluation.eval ⟨variation.coeffs⟩ point) -
      2 * (_ * _ * Ascending.Gaussian.Evaluation.eval ⟨radicandSecond.coeffs⟩ point) +
      3 * (_ * Ascending.Gaussian.Evaluation.eval ⟨variation.coeffs⟩ point *
        Ascending.Gaussian.Evaluation.eval ⟨variation.coeffs⟩ point)
    rewrite [firstRead, secondRead]
    ring1)
  change Primitives.OddPower.logarithmicCoefficient input genus jet.val = _
  rewrite [Primitives.OddPower.logarithmicCoefficient_even_unscaled input even genus jet.val fit,
    degree, count]
  change -(input.scale * Coefficient.coefficient (Arithmetic.mul reversed
    (fromDense (Dense.Power.power (toDense jet.val) 5))) genus) = _
  rewrite [zero, mul_zero]
  ring1

/-- The retained affine numerator and scale fit the original second row's genus-order cap expansion. -/
private theorem evenColumnSecondDerivative_capBound (even : fibre.val.polynomial.natDegree = 2 * genus + 2)
    (leading : (family.coeffs.headD 0).eval parameter ≠ 0) (scale : Canonical) :
    let input := evenColumnSecondDerivative family parameter fibre jet index scale
    (input.numerator.scale input.scale).natDegree ≤ Primitives.OddPower.clearingDegree input genus := by
  let input := evenColumnSecondDerivative family parameter fibre jet index scale
  have count : input.denominatorExponent = 5 := by
    rewrite [OddPower.Basic.OddPowerDifferential.denominatorExponent, evenColumnSecondDerivative_pairs]
    rfl
  have bound := evenColumnSecondDerivative_bound family parameter fibre jet index even leading scale
  have scaled := (degreeCount_le_coeffs_length (input.numerator.scale input.scale)).trans
    (coeffs_length_scale_le input.scale input.numerator)
  change (input.numerator.scale input.scale).natDegree ≤ Primitives.OddPower.clearingDegree input genus
  rewrite [Primitives.OddPower.clearingDegree, count]
  change (input.numerator.scale input.scale).degreeCount - 1 ≤ _
  change input.numerator.degreeCount - 1 ≤ 6 * genus + 4 at bound
  omega0

/-- The original second even column has zero logarithmic coefficient on any admitted cap table.

Both finite tables use the same original reciprocal radicand. The
normalization uniqueness and the original numerator clearance compare
their actual prefixes even when the cap selected a smaller order.
-/
theorem evenColumnSecondDerivative_capResidue_zero (even : fibre.val.polynomial.natDegree = 2 * genus + 2)
    (leading : (family.coeffs.headD 0).eval parameter ≠ 0) (scale : Canonical) (order : Nat) :
    let input := evenColumnSecondDerivative family parameter fibre jet index scale
    (table : JetAtOrder fibre.val (Primitives.OddPower.jetOrder input order)) →
    (input.numerator.scale input.scale).natDegree ≤ Primitives.OddPower.clearingDegree input order →
    Primitives.OddPower.logarithmicCoefficient input order table.val = 0 := by
  dsimp only
  intro table clears
  let input := evenColumnSecondDerivative family parameter fibre jet index scale
  have order_eq : Primitives.OddPower.jetOrder input order = order := by
    cases shape : fibre.val.degreeShape with
    | odd degree =>
        have impossible := degree.symm.trans even
        omega0
    | even _ =>
        rewrite [Primitives.OddPower.jetOrder, HyperellipticReciprocal.originOrder, shape]
        change order + 0 * input.denominatorPairs = order
        omega0
  let original := radicand fibre.val
  let nonzero := radicand_zero_nonzero fibre.val
  let extended := InverseSquareRoot.build original order nonzero
  let base := InverseSquareRoot.build original genus nonzero
  have paid : InverseSquareRoot.Specification original order table.val :=
    (congrArg (fun depth => InverseSquareRoot.Specification original depth table.val) order_eq).mp table.property
  have reduced := evenColumnSecondDerivative_residue_zero family parameter fibre jet index even leading scale
  by_cases enough : genus ≤ order
  · have agreement : Coefficient.EqualBelow (genus + 1) table.val jet.val := by
      intro degree small
      have within := Nat.le_of_lt_succ small
      have same := paid.coefficient_eq extended.property nonzero degree (within.trans enough)
      exact same.trans (built_prefix fibre.val jet order enough degree small)
    exact (Primitives.OddPower.logarithmicCoefficient_even_prefix input even enough agreement
      (evenColumnSecondDerivative_capBound family parameter fibre jet index even leading scale)).trans reduced
  · have smaller : order ≤ genus := Nat.le_of_lt (Nat.lt_of_not_ge enough)
    have agreement : Coefficient.EqualBelow (order + 1) jet.val table.val := by
      intro degree small
      have within := Nat.le_of_lt_succ small
      have same := jet.property.coefficient_eq base.property nonzero degree (within.trans smaller)
      have prefixAgreement := InverseSquareRoot.coefficient_prefix original smaller within
      have end_eq := extended.property.coefficient_eq paid nonzero degree within
      exact same.trans (prefixAgreement.trans end_eq)
    exact (Primitives.OddPower.logarithmicCoefficient_even_prefix input even smaller agreement clears).symm.trans
      reduced

/-- Reduce the second parameter derivative on the original regular even fibre.

The same squarefree preparation lowers both denominator pairs. The degree
reduction and coordinate decomposition consume that exact chain, and the
source logarithmic coefficient eliminates the retained obstruction.
-/
def ofEvenColumnSecond (even : fibre.val.polynomial.natDegree = 2 * genus + 2)
    (leading : (family.coeffs.headD 0).eval parameter ≠ 0)
    (preparation : Preparation fibre.val.polynomial fibre.val.squarefree) (scale : Canonical) :
    CoordinateReduction fibre.val jet preparation (evenColumnSecondDerivative family parameter fibre jet index scale) :=
  let input := evenColumnSecondDerivative family parameter fibre jet index scale
  let retained : Reduced fibre.val jet preparation input := reduce fibre.val jet preparation input
  have fit : (input.numerator.scale input.scale).natDegree ≤ Primitives.OddPower.clearingDegree input genus :=
    evenColumnSecondDerivative_capBound family parameter fibre jet index even leading scale
  have zero : Primitives.OddPower.logarithmicCoefficient input genus jet.val = 0 :=
    evenColumnSecondDerivative_residue_zero family parameter fibre jet index even leading scale
  CoordinateReduction.ofEvenSourceResidueZero
    (curve := fibre.val) (jet := jet) (preparation := preparation) (input := input) retained even fit zero

end Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

end
