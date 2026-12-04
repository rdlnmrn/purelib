module

public import Purelib.Approximation.Gaussian.Provenance.Algebraic
public import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Polynomial.Approximation.CoherentEvaluation.Division
import Purelib.Polynomial.Dense.Evaluation
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Rational fibre readback on an original named parameter

When the original parameter annihilator reduces every coefficient to a
constant, the original spatial polynomial has an exact Gaussian-rational
coefficient table on that parameter. The finite test keeps each division.
-/

public section

namespace Purelib.Polynomial.Approximation.CoherentEvaluation

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Name.Coherent (CoherentNamed)
open Name.Coherent.CoherentNamed
open Name.Coherent.Arithmetic
open Provenance.Algebraic (Sidecar)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Bivariate
open Basic (GaussianBivariate)

set_option genInjectivity false in
/-- The actual coefficient divisions, indexed by the original table and annihilator. -/
inductive FibreReduction (annihilator : CoefficientPolynomial) : List CoefficientPolynomial → Type where
  /-- The empty table has no division. -/
  | nil : FibreReduction annihilator []
  /-- Keep the actual first division and every remaining original coefficient. -/
  | cons {head : CoefficientPolynomial} {tail : List CoefficientPolynomial}
      (division : {result : DensePolynomial.DivResult head annihilator // result = head.divMod annihilator})
      (remaining : FibreReduction annihilator tail) : FibreReduction annihilator (head :: tail)

constructive_injectivity FibreReduction

namespace FibreReduction

/-- Divide each original outer coefficient by the same retained parameter annihilator. -/
def build (annihilator : CoefficientPolynomial) :
    (coefficients : List CoefficientPolynomial) → FibreReduction annihilator coefficients
  | [] => .nil
  | head :: tail => .cons ⟨head.divMod annihilator, rfl⟩ (build annihilator tail)

set_option genInjectivity false in
/-- The coefficientwise scalar test on the retained division table.

An inconclusive slot has positive remainder degree. Earlier scalar slots
stay in the prefix, and all subsequent division results remain in its tail.
-/
inductive Outcome (annihilator : CoefficientPolynomial) :
    {coefficients : List CoefficientPolynomial} → FibreReduction annihilator coefficients → Type
  /-- Every slot of the empty table is scalar. -/
  | nil : Outcome annihilator (.nil : FibreReduction annihilator [])
  /-- Continue with the same actual tail after a constant remainder. -/
  | scalar {head : CoefficientPolynomial} {tail : List CoefficientPolynomial}
      {division : {result : DensePolynomial.DivResult head annihilator // result = head.divMod annihilator}}
      {remaining : FibreReduction annihilator tail}
      (degree : division.val.remainder.natDegree = 0) (next : Outcome annihilator remaining) :
      Outcome annihilator (.cons division remaining)
  /-- The first unresolved original slot retains a positive-degree remainder. -/
  | unresolved {head : CoefficientPolynomial} {tail : List CoefficientPolynomial}
      {division : {result : DensePolynomial.DivResult head annihilator // result = head.divMod annihilator}}
      {remaining : FibreReduction annihilator tail}
      (degree : 0 < division.val.remainder.natDegree) : Outcome annihilator (.cons division remaining)

constructive_injectivity Outcome

/-- Test scalar remainders in the original coefficient order. -/
def inspect {annihilator : CoefficientPolynomial} {coefficients : List CoefficientPolynomial} :
    (reduction : FibreReduction annihilator coefficients) → Outcome annihilator reduction
  | .nil => .nil
  | .cons division tail =>
    if degree : division.val.remainder.natDegree = 0 then .scalar degree (inspect tail)
    else .unresolved (Nat.zero_lt_of_ne_zero degree)

/-- The original coefficient compares to the exact retained scalar remainder. -/
private def scalar_agrees {parameter : CoherentNamed} (source : Sidecar parameter)
    {coefficient : CoefficientPolynomial} (division : DensePolynomial.DivResult coefficient source.polynomial)
    (computed : division = coefficient.divMod source.polynomial)
    (degree : division.remainder.natDegree = 0) :
    NamedEquivalent (Horner.polynomialEval coefficient parameter).name
      (Coherence.exact (division.remainder.eval 0)).name := by
  let remainder := division.remainder
  have constant (sample : Canonical) : remainder.eval sample = remainder.eval 0 := by
    match zero : remainder.isZero with
    | true =>
      exact (DensePolynomial.eval_eq_zero_of_isZero zero sample).trans
        (DensePolynomial.eval_eq_zero_of_isZero zero 0).symm
    | false =>
      have form := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero zero degree
      have exactValue (point : Canonical) : remainder.eval point = remainder.leadingCoeff := by
        rewrite [← DensePolynomial.eval_normalize remainder point, form, DensePolynomial.eval_constant]
        rfl
      exact (exactValue sample).trans (exactValue 0).symm
  let residual := source.residual
  exact (remainder_agrees division computed parameter residual.source residual.equivalent source.equation).trans
    ((evaluate_of_eval_eq remainder (DensePolynomial.constant (remainder.eval 0)) parameter
      residual.source residual.equivalent (fun sample =>
        (constant sample).trans (DensePolynomial.eval_constant _ _).symm)).trans
      (evaluate_constant_agrees (remainder.eval 0) parameter residual.source residual.equivalent))

/-- A scalar table compares its original section to its exact Gaussian evaluation. -/
private def step_agrees {parameter : CoherentNamed} (source : Sidecar parameter)
    (outer scalar coefficientScalar : Canonical) (accumulator coefficient : CoefficientPolynomial)
    (agrees : NamedEquivalent (Horner.polynomialEval accumulator parameter).name (Coherence.exact scalar).name)
    (coefficientAgrees : NamedEquivalent (Horner.polynomialEval coefficient parameter).name
      (Coherence.exact coefficientScalar).name) :
    NamedEquivalent (Horner.polynomialEval (DensePolynomial.scale outer accumulator + coefficient) parameter).name
      (Coherence.exact (scalar * outer + coefficientScalar)).name := by
  let sample := source.residual.source
  let sourceEq := source.residual.equivalent
  let previous := Horner.polynomialEval accumulator parameter
  let head := Horner.polynomialEval coefficient parameter
  let scaled := Horner.polynomialEval (DensePolynomial.scale outer accumulator) parameter
  let adjusted := Coherence.exact (scalar * outer)
  have scaledAgrees : NamedEquivalent scaled.name adjusted.name := by
    have product := (evaluate_scale_agrees outer accumulator parameter sample sourceEq).trans
      ((Product.Congruence.coherentMul_respects (Coherence.exact outer) (Coherence.exact outer)
        previous (Coherence.exact scalar) (NamedEquivalent.refl _) agrees).trans
        (Name.Coherent.Exact.Arithmetic.exact_mul outer scalar))
    rewrite [Purelib.Data.Gaussian.Basic.mul_comm outer scalar] at product
    exact product
  exact (evaluate_add_agrees (DensePolynomial.scale outer accumulator) coefficient parameter sample sourceEq).trans
    ((Sum.Congruence.coherentAdd_respects scaled adjusted head (Coherence.exact coefficientScalar)
      scaledAgrees coefficientAgrees).trans
      (Name.Coherent.Exact.Arithmetic.exact_add (scalar * outer) coefficientScalar))

set_option genInjectivity false in
/-- An exact scalar reading for every original coefficient in the retained division table. -/
inductive Scalar (annihilator : CoefficientPolynomial) :
    {coefficients : List CoefficientPolynomial} → FibreReduction annihilator coefficients → Type
  /-- The empty table has an empty scalar specialization. -/
  | nil : Scalar annihilator (.nil : FibreReduction annihilator [])
  /-- The same actual coefficient division has a constant remainder. -/
  | cons {head : CoefficientPolynomial} {tail : List CoefficientPolynomial}
      {division : {result : DensePolynomial.DivResult head annihilator // result = head.divMod annihilator}}
      {remaining : FibreReduction annihilator tail}
      (degree : division.val.remainder.natDegree = 0) (next : Scalar annihilator remaining) :
      Scalar annihilator (.cons division remaining)

constructive_injectivity Scalar

/-- Read the complete exact coefficient table when every division was scalar. -/
def Outcome.scalarTable? {annihilator : CoefficientPolynomial} {coefficients : List CoefficientPolynomial}
    {reduction : FibreReduction annihilator coefficients} :
    Outcome annihilator reduction → Option (Scalar annihilator reduction)
  | .nil => some .nil
  | .scalar degree next => next.scalarTable?.map (Scalar.cons degree)
  | .unresolved _ => none

/-- Preserve every original coefficient slot using its own exact constant remainder. -/
def Scalar.coeffs {annihilator : CoefficientPolynomial} {coefficients : List CoefficientPolynomial}
    {reduction : FibreReduction annihilator coefficients} :
    Scalar annihilator reduction → List Canonical
  | .nil => []
  | @Scalar.cons _ _ _ division _ _ next => division.val.remainder.eval 0 :: next.coeffs

/-- Evaluate the exact scalar table in the original section's Horner order. -/
private def Scalar.fold_agrees {parameter : CoherentNamed} (source : Sidecar parameter) (outer : Canonical) :
    {coefficients : List CoefficientPolynomial} → {reduction : FibreReduction source.polynomial coefficients} →
      (table : Scalar source.polynomial reduction) →
      (accumulator : CoefficientPolynomial) → (scalar : Canonical) →
      NamedEquivalent (Horner.polynomialEval accumulator parameter).name (Coherence.exact scalar).name →
      NamedEquivalent
        (Horner.polynomialEval (coefficients.foldl
          (fun value coefficient => DensePolynomial.scale outer value + coefficient) accumulator) parameter).name
        (Coherence.exact (table.coeffs.foldl (fun value coefficient => value * outer + coefficient) scalar)).name
  | _, _, .nil, _, _, agrees => agrees
  | _, _, @Scalar.cons _ head _ division _ degree next, accumulator, scalar, agrees =>
    let headAgrees := scalar_agrees source division.val division.property degree
    next.fold_agrees source outer _ _ (step_agrees source outer scalar _ accumulator head agrees headAgrees)

/-- Each original spatial section evaluates to the retained scalar fibre on the same named parameter. -/
def Scalar.agrees {parameter : CoherentNamed} (source : Sidecar parameter) (family : GaussianBivariate)
    {reduction : FibreReduction source.polynomial family.coeffs}
    (table : Scalar source.polynomial reduction) (outer : Canonical) :
    NamedEquivalent (Horner.polynomialEval (Specialization.atOuter outer family) parameter).name
      (Coherence.exact ((⟨table.coeffs⟩ : CoefficientPolynomial).eval outer)).name := by
  have initial := (evaluate_of_eval_eq (0 : CoefficientPolynomial) (DensePolynomial.constant 0)
    parameter source.residual.source source.residual.equivalent
    (fun sample => (DensePolynomial.eval_zero sample).trans (DensePolynomial.eval_constant _ _).symm)).trans
    (evaluate_constant_agrees 0 parameter source.residual.source source.residual.equivalent)
  exact table.fold_agrees source outer 0 0 initial

set_option genInjectivity false in
/-- A retained scalar fibre sourced entirely from the original coefficient reductions. -/
structure Specialization (annihilator : CoefficientPolynomial) (family : GaussianBivariate) where
  /-- All original coefficient divisions on the parameter annihilator. -/
  reduction : FibreReduction annihilator family.coeffs
  /-- Every retained remainder is constant. -/
  table : Scalar annihilator reduction
  /-- The actual exact specialization in the original coefficient order. -/
  polynomial : {value : CoefficientPolynomial // value = ⟨table.coeffs⟩}

constructive_injectivity Specialization

/-- Any exact spatial section reads the corresponding value of this same scalar fibre. -/
def Specialization.agrees {parameter : CoherentNamed} (source : Sidecar parameter) {family : GaussianBivariate}
    (specialized : Specialization source.polynomial family) (outer : Canonical) :
    NamedEquivalent
      (Horner.polynomialEval (Dense.Bivariate.Specialization.atOuter outer family) parameter).name
      (Coherence.exact (specialized.polynomial.val.eval outer)).name := by
  rewrite [specialized.polynomial.property]
  exact specialized.table.agrees source family outer

end FibreReduction

end Purelib.Polynomial.Approximation.CoherentEvaluation

end
