module

public import Purelib.Riemann.Periods.PeriodMatrix.SynchronizedQuotient.Numerator
import Purelib.Algebra.Field.ExplicitField
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Quotient
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.Riemann.Periods.PeriodMatrix

/-! # Operational comparison of the original normalized names and synchronized quotients -/

namespace Purelib.Riemann.Periods.PeriodMatrix.TailSynchronizedPreparation

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric.Quotient (quotientApproximation_sample)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.Riemann.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open ScaledInverseCertificate
  (coherentMul_equivalent_geometricMul geometricNamedMatrix geometricNamedMatrix_apply
    geometricNamed_equivalent_of_samples)

variable {size : Nat} {a b : NamedMatrix size} {floor : ScalarTailLowerCertificate a}

/-- Prepare the original normalized names and compare them with the retained late quotients.

Every name uses the same retained numerator matrix and reciprocal. The
comparison retains those operands, the original synchronized numerator
and the certified late denominator.
-/
public def prepareNamedComparison (saved : TailSynchronizedPreparation a b floor)
    (inverse : ScaledInverseCertificate a) :
    (named : {value : NamedMatrix size // value = normalize a b inverse}) ×
      MatrixEquivalent named.val (geometricNamedMatrix saved.values) := by
  let numerator := saved.prepareNamedNumerator inverse
  let denominatorRead := saved.denominator_eq.trans
    (congrArg (fun owner => owner.scalar.drop floor.threshold) saved.inverse_eq)
  let reciprocal := prepareTailScalarReciprocal inverse floor saved.inverse.scalar saved.denominator
    (congrArg (fun owner => owner.scalar) saved.inverse_eq) denominatorRead
  let fromFactors (entries : NamedMatrix size) (scalar : CoherentNamed) : NamedMatrix size :=
    matrixOfFn fun row column => CoherentNamed.mul (entries row column) scalar
  let named := fromFactors numerator.1.val reciprocal.1.val
  have namedRead : named = normalize a b inverse :=
    (congrArg (fun entries => fromFactors entries reciprocal.1.val) numerator.1.property).trans
      (congrArg (fromFactors (matrixMul inverse.adjugate b)) reciprocal.1.property)
  refine ⟨⟨named, namedRead⟩, ?_⟩
  intro row column
  let source := saved.numerator row column
  let shifted := source.drop floor.threshold
  let product := GeometricApproximation.mul shifted reciprocal.2.1.val
  have namedToSource : NamedEquivalent (numerator.1.val row column).name (geometricNamed source).name := by
    have bound := numerator.2 row column
    rw [geometricNamedMatrix_apply] at bound
    exact bound
  let numeratorComparison := NamedEquivalent.trans namedToSource (geometricNamed_drop_equivalent source floor.threshold)
  let comparison := coherentMul_equivalent_geometricMul (numerator.1.val row column) reciprocal.1.val
    shifted reciprocal.2.1.val numeratorComparison reciprocal.2.2
  have samples (index : Nat) : product.sample index = (saved.values row column).sample index := by
    change (GeometricApproximation.mul shifted reciprocal.2.1.val).sample index = _
    rw [GeometricApproximation.mul_sample, reciprocal.2.1.property, quotientApproximation_sample, saved.values_apply,
      quotientApproximation_sample]
    change shifted.sample index * (1 / saved.denominator.sample index) =
      shifted.sample index / saved.denominator.sample index
    rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv, _root_.one_mul]
  rw [geometricNamedMatrix_apply]
  change NamedEquivalent ((fromFactors numerator.1.val reciprocal.1.val) row column).name
    (geometricNamed (saved.values row column)).name
  dsimp only [fromFactors]
  rw [matrixOfFn_apply]
  exact NamedEquivalent.trans comparison
    (geometricNamed_equivalent_of_samples product (saved.values row column) samples)

end Purelib.Riemann.Periods.PeriodMatrix.TailSynchronizedPreparation
