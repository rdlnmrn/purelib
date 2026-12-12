module

public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.SynchronizedQuotient
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.LinearAlgebra.Matrix.Basic

/-! # Compare the retained named and synchronized original period numerators -/

namespace Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.TailSynchronizedPreparation

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent.refl)
open Purelib.LinearAlgebra.Matrix (matrix_ext)
open Purelib.Curves.Hyperelliptic.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open ScaledInverseCertificate
  (geometricNamedMatrix geometricNamedMatrix_apply geometricProductMatrix_apply
    matrixMul_equivalent_geometricProduct named_equivalent_geometricOfNamed)

variable {size : Nat} {a b : NamedMatrix size} {floor : ScalarTailLowerCertificate a}

/-- Prepare one original named numerator and compare it with the retained geometric numerator.

The named adjugate comes from the stored canonical inverse. The exact
same named numerator is returned with its operational comparison to
the synchronized numerator underlying the displayed quotient.
-/
public def prepareNamedNumerator (saved : TailSynchronizedPreparation a b floor)
    (inverse : ScaledInverseCertificate a) :
    (named : {value : NamedMatrix size // value = matrixMul inverse.adjugate b}) ×
      MatrixEquivalent named.val (geometricNamedMatrix saved.numerator) := by
  let adjugate := geometricNamedMatrix saved.inverse.inverse
  let named := matrixMul adjugate b
  have adjugateRead : adjugate = inverse.adjugate := by
    apply matrix_ext
    intro row column
    change geometricNamedMatrix saved.inverse.inverse row column = _
    rw [geometricNamedMatrix_apply, ScaledInverseCertificate.adjugate, canonicalAdjugate_apply, saved.inverse_eq]
  refine ⟨⟨named, congrArg (fun matrix => matrixMul matrix b) adjugateRead⟩, ?_⟩
  have leftEquivalent (row column : Fin size) : NamedEquivalent (adjugate row column).name
      (geometricNamed (saved.inverse.inverse row column)).name := by
    change NamedEquivalent (geometricNamedMatrix saved.inverse.inverse row column).name _
    rw [geometricNamedMatrix_apply]
    exact NamedEquivalent.refl _
  have rightEquivalent (row column : Fin size) : NamedEquivalent (b row column).name
      (geometricNamed (saved.right row column)).name := by
    rw [saved.right_eq, geometricMatrixOfNamed_apply]
    exact named_equivalent_geometricOfNamed (b row column)
  intro row column
  rw [geometricNamedMatrix_apply, saved.numerator_eq, geometricProductMatrix_apply]
  exact matrixMul_equivalent_geometricProduct adjugate b saved.inverse.inverse saved.right
    leftEquivalent rightEquivalent row column

end Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.TailSynchronizedPreparation
