module

import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign
import Purelib.Polynomial.Dense.Rational.Ascending
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Data.Gaussian.Basic

/-! Fixed signs and retained algebraic Horner traces at exact real inputs. -/

namespace TestPurelib.Approximation.Gaussian.AlgebraicHornerSign

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)

/-- The rational polynomial `x` in its original dense coefficient representation. -/
private def polynomial : Dense.Rational.Basic.CoordinatePolynomial :=
  Dense.Rational.Ascending.ofAscending ⟨[0, 1]⟩

/-- The original exact real channel at one displayed rational coordinate. -/
private abbrev channel (value : Fraction.Rational) := Coherence.exact (⟨value, 0⟩ : Canonical)

/-- The original exact endpoint is operationally real. -/
private def real (value : Fraction.Rational) : NamedEquivalent (channel value).name (channel value).conj.name := by
  have same : Canonical.conj (⟨value, 0⟩ : Canonical) = ⟨value, 0⟩ := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Fraction.Rational) = 0
      exact neg_zero
  have comparison := CoherentNamed.conj_exact (⟨value, 0⟩ : Canonical)
  rewrite [same] at comparison
  exact comparison.symm

/-- Read each actual retained exact coefficient sidecar in Horner traversal order. -/
private def coefficients {input : CoherentNamed} {source : Sidecar input}
    {accumulator : CoherentNamed} {current : Sidecar accumulator} {table : List Canonical}
    (trace : Trace source current table) : List Canonical :=
  match trace with
  | .done _ => []
  | .step scalar _ _ _ _ _ tail =>
      match scalar.scalar? with
      | some reading => reading.value :: coefficients tail
      | none => []

/-- Give the retained weak sign a finite test tag. -/
private def signCode {output : CoherentNamed} : Sign.WeakSign output → Nat
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

/-- Exercise the original Horner trace and the same retained sign classification. -/
private def checkCase (value : Fraction.Rational) (expected : Nat) : IO Unit := do
  let input := Sidecar.ofRational (RationalSidecar.exact (⟨value, 0⟩ : Canonical))
  let retained := RealSign.build input (real value) polynomial
  let evaluation := retained.checked.evaluation
  unless coefficients evaluation.trace = [1, 0] ∧
      evaluation.output.residual.source.sample 2 = (⟨value, 0⟩ : Canonical) ∧
      signCode retained.sign = expected do
    throw (IO.userError "algebraic Horner output lost its original coefficient trace, value or sign")
  match retained.checked.classification with
  | .nonreal _ _ _ => throw (IO.userError "real rational Horner output was classified nonreal")
  | .real _ _ _ _ signed _ =>
      unless signCode signed = expected do
        throw (IO.userError "weak sign did not retain the actual zero-comparison classification")

/-- Check negative, zero and positive outputs of the same rational polynomial. -/
public def check : IO Unit := do
  checkCase (-1) 0
  checkCase 0 1
  checkCase 1 2

end TestPurelib.Approximation.Gaussian.AlgebraicHornerSign
