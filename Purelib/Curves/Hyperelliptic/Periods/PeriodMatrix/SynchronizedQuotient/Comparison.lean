module

public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.SynchronizedQuotient.Numerator
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.ScalarReciprocal
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.LinearAlgebra.Matrix.Basic

/-! # Operational comparison of the original normalized names and synchronized quotients -/

namespace Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.TailSynchronizedPreparation

open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.Curves.Hyperelliptic.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open ScaledInverseCertificate
  (geometricNamedMatrix geometricNamedMatrix_apply)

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
  have namedToSource : NamedEquivalent (numerator.1.val row column).name (geometricNamed source).name := by
    have bound := numerator.2 row column
    rw [geometricNamedMatrix_apply] at bound
    exact bound
  rw [geometricNamedMatrix_apply, saved.values_apply]
  dsimp only [named, fromFactors]
  rw [matrixOfFn_apply]
  exact compareTailScalarQuotient _ _ source floor.threshold saved.denominator reciprocal.2.1.val _
    namedToSource reciprocal.2.2 (by intro index; rw [reciprocal.2.1.property]; rfl)

end Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.TailSynchronizedPreparation
