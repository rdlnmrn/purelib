module

public import Purelib.Curves.Superelliptic.Differentials.Combination
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Variation
public import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Tactic.Ring

/-!
# Canonical mixed quotients and the same synchronized reciprocal readings

The original mixed name clears by its original sheet power. Cancelling
that power compares it with original repeated division of the SAME saved
cleared polynomial. Retained reciprocal, power, polynomial and product
streams then supply its actual equal-index rational readings. Independent
canonical quotient protocols remain inside the original comparisons.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- Exact complementary-power cancellation retains one original row's positive denominator exponent. -/
private theorem complementary_inverse (point : Canonical) (nonzero : point ≠ 0)
    (total power : Nat) (bound : power ≤ total) :
    (point⁻¹) ^ total * point ^ (total - power) = (point⁻¹) ^ power := by
  have split : total = (total - power) + power := (Nat.sub_add_cancel bound).symm
  have cancel : (point⁻¹) ^ (total - power) * point ^ (total - power) = 1 :=
    (Algebra.Semiring.Normalization.product_pow _ _ _).symm.trans
      ((congrArg (fun value : Canonical => value ^ (total - power))
        (Gaussian.Basic.Canonical.inv_mul_cancel point nonzero)).trans (one_pow _))
  have expanded : (point⁻¹) ^ total = (point⁻¹) ^ (total - power) * (point⁻¹) ^ power :=
    (congrArg (fun exponent : Nat => (point⁻¹) ^ exponent) split).trans (pow_add _ _ _)
  calc
    _ = ((point⁻¹) ^ (total - power) * point ^ (total - power)) * (point⁻¹) ^ power := by
      rw [expanded]
      ring1
    _ = _ := by rw [cancel]; ring1

set_option genInjectivity false in
/-- The actual retained synchronized streams for the same saved cleared polynomial and original Y input. -/
structure ReciprocalPrograms (polynomial : CoefficientPolynomial) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Type where
  /-- The retained reciprocal stream of the input Y program. -/
  reciprocalStream : {stream : GeometricApproximation // stream = input.reciprocal apart}
  /-- The retained reciprocal power stream at degree minus one. -/
  powerStream : {stream : GeometricApproximation // stream = reciprocalStream.val.power (sheets - 1)}
  /-- The retained cleared-polynomial evaluation stream on the input Y samples. -/
  numeratorStream : {stream : GeometricApproximation //
    ∀ index, stream.sample index = polynomial.eval (input.sample index)}
  /-- The retained same-index product of the reciprocal power and numerator streams. -/
  outputStream : {stream : GeometricApproximation // stream = powerStream.val.mul numeratorStream.val}

namespace ReciprocalPrograms

variable {polynomial : CoefficientPolynomial} {input : GeometricApproximation}
  {apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}

/-- Read the same retained reciprocal stream. -/
@[expose] def reciprocal (programs : ReciprocalPrograms (sheets := sheets) polynomial input apart) :=
  programs.reciprocalStream.val

/-- Read the same retained reciprocal-power stream. -/
@[expose] def power (programs : ReciprocalPrograms (sheets := sheets) polynomial input apart) :=
  programs.powerStream.val

/-- Read the same retained cleared-polynomial evaluation stream. -/
@[expose] def numerator (programs : ReciprocalPrograms (sheets := sheets) polynomial input apart) :=
  programs.numeratorStream.val

/-- Read the actual retained same-index product stream. -/
@[expose] def output (programs : ReciprocalPrograms (sheets := sheets) polynomial input apart) :=
  programs.outputStream.val

/-- The saved reciprocal cache inverts the same actual input reading. -/
theorem reciprocal_sample (programs : ReciprocalPrograms (sheets := sheets) polynomial input apart) (index : Nat) :
    programs.reciprocal.sample index = 1 / input.sample index :=
  (congrArg (fun stream : GeometricApproximation => stream.sample index) programs.reciprocalStream.property).trans
    (input.reciprocal_sample apart index)

/-- The same saved power cache reads a power of that actual saved reciprocal reading. -/
theorem power_sample (programs : ReciprocalPrograms (sheets := sheets) polynomial input apart) (index : Nat) :
    programs.power.sample index = programs.reciprocal.sample index ^ (sheets - 1) :=
  (congrArg (fun stream : GeometricApproximation => stream.sample index) programs.powerStream.property).trans
    (programs.reciprocal.power_sample (sheets - 1) index)

/-- The saved numerator cache evaluates the same actual supplied polynomial at the original Y reading. -/
theorem numerator_sample (programs : ReciprocalPrograms (sheets := sheets) polynomial input apart) (index : Nat) :
    programs.numerator.sample index = polynomial.eval (input.sample index) :=
  programs.numeratorStream.property index

/-- The actual saved output multiplies both same-index retained readings. -/
theorem output_sample (programs : ReciprocalPrograms (sheets := sheets) polynomial input apart) (index : Nat) :
    programs.output.sample index = programs.power.sample index * programs.numerator.sample index :=
  (congrArg (fun stream : GeometricApproximation => stream.sample index) programs.outputStream.property).trans
    (GeometricApproximation.mul_sample programs.power programs.numerator index)

end ReciprocalPrograms

/-- Retain the supplied original polynomial-output cache and construct its same-index reciprocal product once. -/
def prepareReciprocalPrograms (polynomial : CoefficientPolynomial) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (numerator : GeometricApproximation)
    (samples : ∀ index, numerator.sample index = polynomial.eval (input.sample index)) :
    ReciprocalPrograms (sheets := sheets) polynomial input apart :=
  let reciprocal := input.reciprocal apart
  let power := reciprocal.power (sheets - 1)
  let output := power.mul numerator
  ⟨⟨reciprocal, rfl⟩, ⟨power, rfl⟩, ⟨numerator, samples⟩, ⟨output, rfl⟩⟩

/-- The stored synchronized output is the original full rational mixed sum at the SAME actual Y reading. -/
theorem reciprocalPrograms_sample (rows : curve.RowPolynomials coefficients) (point : Canonical)
    (polynomial : CoefficientPolynomial) (polynomial_eq : polynomial = curve.clearedPolynomial coefficients rows point)
    (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (programs : ReciprocalPrograms (sheets := sheets) polynomial input apart) (index : Nat) :
    programs.output.sample index =
      sumFin (fun denominator : Fin (sheets - 1) =>
        (rows.val denominator).eval point * ((input.sample index)⁻¹) ^ (denominator.val + 1)) := by
  have reciprocal : programs.reciprocal.sample index = (input.sample index)⁻¹ :=
    (programs.reciprocal_sample index).trans (Gaussian.Basic.one_mul _)
  have reading : polynomial.eval (input.sample index) =
      sumFin (fun denominator : Fin (sheets - 1) => (rows.val denominator).eval point *
        input.sample index ^ (sheets - 1 - (denominator.val + 1))) :=
    (congrArg (fun original : CoefficientPolynomial => original.eval (input.sample index)) polynomial_eq).trans
      (rows.cleared_eval_saved point (input.sample index))
  rw [programs.output_sample, programs.power_sample, reciprocal, programs.numerator_sample, reading,
    ← sumFin_mul_left]
  apply sumFin_congr
  intro denominator
  have bounded : denominator.val + 1 ≤ sheets - 1 := Nat.succ_le_iff.mpr denominator.isLt
  have scalar := complementary_inverse (input.sample index) (input.sample_nonzero apart index)
    (sheets - 1) (denominator.val + 1) bounded
  calc
    _ = (rows.val denominator).eval point *
        (((input.sample index)⁻¹) ^ (sheets - 1) * input.sample index ^ (sheets - 1 - (denominator.val + 1))) := by
      ring1
    _ = _ := congrArg (fun value : Canonical => (rows.val denominator).eval point * value) scalar

/-- Original independent canonical quotients agree operationally with the SAME retained synchronized reciprocal program.

The original mixed clearing comparison and repeated-division cancellation
retain the actual sheet name and its supplied apartness. The comparison
then consumes the supplied reciprocal, power, numerator and product caches
through scalar sample laws. No independent canonical samples are equated.
-/
def reciprocalPrograms_equivalent (rows : curve.RowPolynomials coefficients) (point : Canonical)
    (polynomial : CoefficientPolynomial) (polynomial_eq : polynomial = curve.clearedPolynomial coefficients rows point)
    (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (sheet : CoherentNamed) (sheet_eq : sheet = input.prepared apart) (sheetApart : Named.Apart sheet.name)
    (coefficient : CoherentNamed) (coefficient_eq : coefficient = curve.coefficientCombination
      (fun index => CoherentNamed.Coherence.exact (coefficients index)) (CoherentNamed.Coherence.exact point)
      sheet sheetApart)
    (programs : ReciprocalPrograms (sheets := sheets) polynomial input apart) :
    NamedEquivalent coefficient.name programs.output.toApproximation.toNamed := by
  let numerator := Horner.polynomialEval polynomial sheet
  let quotient := CoherentNamed.divPower numerator sheet sheetApart (sheets - 1)
  have clearing := curve.coefficientCombination_mul_power_equivalent_polynomial coefficients rows point sheet sheetApart
    polynomial polynomial_eq
  have actualClearing := clearing.transport (congrArg (fun name : CoherentNamed =>
    (CoherentNamed.mul name (Power.namedPower sheet (sheets - 1))).name) coefficient_eq).symm rfl
  have quotients := CoherentNamed.divPower.mul_cancel numerator sheet sheetApart (sheets - 1)
  have canonical := Division.Cancellation.coherentMul_cancel_namedPower_right sheet coefficient quotient sheetApart
    (sheets - 1) (actualClearing.trans quotients.symm)
  have sheetToPrepared : NamedEquivalent sheet.name (input.prepared apart).name :=
    (NamedEquivalent.refl sheet.name).transport rfl (congrArg CoherentNamed.name sheet_eq)
  have sheetToInput := sheetToPrepared.trans (input.preparedEquivalent apart).symm
  have actualPolynomial := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (Geometric.polynomialEval polynomial input).toApproximation programs.numerator.toApproximation (by
        intro index
        exact (Geometric.polynomialEval_sample polynomial input index).trans (programs.numerator_sample index).symm))
  have polynomialProgram := (Geometric.polynomialEval_equivalent polynomial sheet input sheetToInput).trans
    actualPolynomial
  let numeratorName := CoherentNamed.ofApproximation programs.numerator.toApproximation
  let prepared := input.prepared apart
  let preparedApart := input.preparedApart apart
  have divide := CoherentNamed.divPower.respects numerator numeratorName sheet prepared sheetApart preparedApart
    polynomialProgram sheetToPrepared (sheets - 1)
  let reciprocalName := CoherentNamed.ofApproximation programs.reciprocal.toApproximation
  let inverse := CoherentNamed.div (CoherentNamed.Coherence.exact 1) prepared preparedApart
  let powerName := CoherentNamed.ofApproximation programs.power.toApproximation
  have reciprocalComparison := input.reciprocal_equivalent_of_samples apart programs.reciprocal
    programs.reciprocal_sample
  have powers := (Power.namedPower_respects inverse reciprocalName reciprocalComparison.symm (sheets - 1)).trans
    (programs.reciprocal.power_equivalent_namedPower_of_samples (sheets - 1) programs.power
      programs.power_sample).symm
  have inversePowers := CoherentNamed.divPower.by_reciprocal_power numeratorName prepared preparedApart (sheets - 1)
  have product := Congruence.coherentMul_respects (Power.namedPower inverse (sheets - 1)) powerName
    numeratorName numeratorName powers (NamedEquivalent.refl _)
  have synchronized := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    programs.power.toApproximation programs.numerator.toApproximation programs.output.toApproximation
    programs.output_sample
  exact canonical.trans (divide.trans (inversePowers.trans (product.trans synchronized)))

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
