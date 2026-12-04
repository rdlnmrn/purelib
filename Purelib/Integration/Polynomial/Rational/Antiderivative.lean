module

import Purelib.Integration.Polynomial.Rational.Cell.Basic
public import Purelib.Integration.Polynomial.Rational.Path.Basic
import Purelib.Polynomial.Ascending.Rational.Antiderivative
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Coefficientwise
import Purelib.Polynomial.Ascending.Rational.Derivative
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Integration.Polynomial.Rational.Cell.Basic (CellModel)

section
@[expose] public section

/-!
# General certified integration by finite path refinements

An integrand is supplied operationally: at each natural refinement it returns
one finite path of rational polynomial cell models and finite rational sample
certificates.  A cell antiderivative retains only a rational polynomial whose
derivative equals the cell polynomial; the endpoint integral identity is proved
directly from the polynomial fundamental theorem, and continuous multi-cell
chains telescope to their outer boundary values.
-/

namespace Purelib.Integration.Polynomial.Rational.Antiderivative

/-! ## Supplied finite antiderivatives -/

open Purelib.Integration.Polynomial in
open Purelib.Polynomial.Ascending in
set_option genInjectivity false in
/-- A primitive certificate for the exact retained polynomial integration cell.

Retains a rational-coefficient primitive polynomial whose formal derivative
equals the original cell polynomial. -/
structure CellAntiderivative (cell :
  CellModel) where
  /-- The retained rational coefficient primitive polynomial. -/ primitive : Rational.Basic.CoefficientPolynomial
  /-- The primitive derivative equals the exact original cell polynomial. -/ derivative_eq :
    Rational.Derivative.derivative primitive = cell.polynomial

constructive_injectivity CellAntiderivative

namespace CellAntiderivative

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial in
open Purelib.Polynomial.Ascending in
/-- The displacement-scaled primitive value at the cell start (`t = 0`). -/
def scaledStart {cell : CellModel} (certificate : CellAntiderivative cell) :
    Basic.Canonical :=
  cell.displacement * Rational.GaussianEvaluation.eval certificate.primitive 0

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial in
open Purelib.Polynomial.Ascending in
/-- The displacement-scaled primitive value at the cell finish (`t = 1`). -/
def scaledFinish {cell : CellModel} (certificate : CellAntiderivative cell) :
    Basic.Canonical :=
  cell.displacement * Rational.GaussianEvaluation.eval certificate.primitive 1

open Purelib.Integration.Polynomial in
open Purelib.Polynomial.Ascending in
/-- The original displacement times primitive endpoint difference equals that cell's integral sample, proved from the
formal derivative equality via the ascending polynomial fundamental theorem. -/
theorem endpoint_eq {cell : CellModel} (certificate : CellAntiderivative cell) :
    cell.displacement *
        (Rational.GaussianEvaluation.eval certificate.primitive 1 -
          Rational.GaussianEvaluation.eval certificate.primitive 0) =
      cell.integralSample := by
  unfold CellModel.integralSample
  have coeffEq : Rational.Coefficientwise.CoefficientwiseEqual
      (Rational.Derivative.derivative certificate.primitive) cell.polynomial :=
    fun degree => congrArg (fun poly => Rational.Basic.coefficient poly degree) certificate.derivative_eq
  rw [Rational.Integral.definiteIntegral_of_primitive cell.polynomial certificate.primitive coeffEq 0 1]

open Purelib.Integration.Polynomial in
open Purelib.Polynomial.Ascending in
/-- Construct the original cell's primitive with zero integration constant. -/
def canonical (cell :
  CellModel) : Rational.Antiderivative.CellAntiderivative cell :=
  { primitive := Rational.Antiderivative.antiderivative 0
      cell.polynomial
    derivative_eq :=
      Rational.Antiderivative.derivative_antiderivative 0
        cell.polynomial }

end CellAntiderivative

open Purelib.Integration.Polynomial in
set_option genInjectivity false in
/-- An ordered list of cells paired dependently with their own retained primitive certificates. -/
structure PathAntiderivative where
  /-- The ordered cells paired with primitive certificates indexed by those exact cells. -/ entries : List (Sigma fun
    cell : CellModel => CellAntiderivative cell)

constructive_injectivity PathAntiderivative

namespace PathAntiderivative

open Purelib.Integration.Polynomial in
/-- Read the original cell occurrences from the dependent primitive-certificate list. -/
def path (certificate :
  Rational.Antiderivative.PathAntiderivative) : Rational.Path.Basic.PathModel :=
  ⟨certificate.entries.map Sigma.fst⟩

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial in
open Purelib.Polynomial.Ascending in
/-- Sum each original cell displacement times its own primitive endpoint difference. -/
def differenceSample (certificate :
  Rational.Antiderivative.PathAntiderivative) : Basic.Canonical :=
  certificate.entries.foldr
    (fun entry total =>
      entry.1.displacement *
          (Rational.GaussianEvaluation.eval entry.2.primitive 1 -
            Rational.GaussianEvaluation.eval entry.2.primitive 0) +
        total)
    0

open Purelib.Integration.Polynomial in
/-- The retained primitive-difference sum equals the exact readback path's integral sample. -/
theorem
  differenceSample_eq_integralSample
    (certificate : Rational.Antiderivative.PathAntiderivative) :
    certificate.differenceSample = certificate.path.integralSample := by
  unfold Rational.Antiderivative.PathAntiderivative.differenceSample Rational.Antiderivative.PathAntiderivative.path
    Rational.Path.Basic.PathModel.integralSample
  induction certificate.entries with
  | nil => rfl
  | cons entry remaining induction =>
      simp only [List.foldr_cons, List.map_cons]
      rw [entry.2.endpoint_eq, induction]

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial in
/-- Continuity predicate certifying that consecutive cell primitives match at shared cell boundaries from
`startValue` to `finishValue`. -/
def ContinuousChain :
    List (Sigma fun cell : CellModel => CellAntiderivative cell) →
      Basic.Canonical → Basic.Canonical → Prop
  | [], startValue, finishValue => startValue = finishValue
  | entry :: remaining, startValue, finishValue =>
      entry.2.scaledStart = startValue ∧
        ContinuousChain remaining entry.2.scaledFinish finishValue

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial in
open Purelib.Polynomial.Ascending.Rational in
/-- A boundary-continuous chain of cell antiderivatives telescopes its difference sum to the outer boundary values. -/
theorem differenceSample_telescopes :
    ∀ (entries : List (Sigma fun cell : CellModel => CellAntiderivative cell))
      {startValue finishValue : Basic.Canonical},
      ContinuousChain entries startValue finishValue →
      (PathAntiderivative.mk entries).differenceSample = finishValue - startValue
  | [], startValue, finishValue, same => by
      subst same
      change (0 : Basic.Canonical) = startValue - startValue
      apply Basic.ext <;>
        simp only [Basic.zero_re, Basic.zero_im, Basic.sub_re, Basic.sub_im] <;> ring1
  | entry :: remaining, startValue, finishValue, ⟨hStart, hRest⟩ => by
      have ih := differenceSample_telescopes remaining hRest
      change entry.1.displacement *
          (GaussianEvaluation.eval entry.2.primitive 1 -
            GaussianEvaluation.eval entry.2.primitive 0) +
          (PathAntiderivative.mk remaining).differenceSample =
        finishValue - startValue
      rw [ih, ← hStart]
      change entry.1.displacement *
          (GaussianEvaluation.eval entry.2.primitive 1 -
            GaussianEvaluation.eval entry.2.primitive 0) +
          (finishValue - entry.1.displacement *
            GaussianEvaluation.eval entry.2.primitive 1) =
        finishValue - entry.1.displacement *
          GaussianEvaluation.eval entry.2.primitive 0
      apply Basic.ext <;>
        simp only [Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
          Basic.mul_re, Basic.mul_im] <;> ring1

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial in
/-- A boundary-continuous chain of cell antiderivatives telescopes the path's exact integral sample to the outer
boundary values. -/
theorem integralSample_telescopes
    (certificate : Rational.Antiderivative.PathAntiderivative)
    {startValue finishValue : Basic.Canonical}
    (continuous : ContinuousChain certificate.entries startValue finishValue) :
    certificate.path.integralSample = finishValue - startValue := by
  rw [← certificate.differenceSample_eq_integralSample]
  exact differenceSample_telescopes certificate.entries continuous

end PathAntiderivative

end Purelib.Integration.Polynomial.Rational.Antiderivative

end
