module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face.Neighborhood.Mixed
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Comparison
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Geometric.Equivalence

/-!
# Saved canonical mixed coefficients and their same-output reciprocal program

The original mixed preparation retains its H polynomial, Y/H programs,
Y tail, sheet name, apartness and coefficient name. The same H/Y programs
are tailed at that retained floor; only their synchronized reciprocal and
product caches are new. Original operational comparisons preserve all
independent quotient occurrences and selected indices.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.SpatialNeighborhood.MixedAt

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Algebra.FiniteSum.Fin

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {polynomial : CoefficientPolynomial}
  {current : Nat} {sampled : Sampling prepared polynomial current}
  {value : Value prepared polynomial sampled} {start : Nat} {cap : Data.Rat.Fraction.Rational}
  {outer inner : Data.Rat.Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
  {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {retained : SpatialNeighborhood prepared polynomial sampled value start cap}
  {query : Coordinates.QueryAt budget mesh coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit}
  {payment : MixedPayment retained}

/-- The same H/Y tail caches and an operational comparison to the original canonical coefficient. -/
@[expose] def ReciprocalProgram (mixed : MixedAt (rows := rows) query payment) : Type :=
  let source := mixed.inputs.output.tail mixed.denominator.1.val.1
  (programs : ReciprocalPrograms (sheets := degree.value) mixed.inputs.cleared source mixed.denominator.1.val.2) ×
    NamedEquivalent mixed.coefficient.name programs.output.toApproximation.toNamed

/-- Reuse the saved H/Y programs and original sheet name in one synchronized reciprocal comparison.

The original H program is tailed as a value; its original scalar sample
law supplies the cache receipt. Its polynomial and name are not rebuilt.
The retained denominator floor supplies the exact original candidate
apartness. Comparison-side Horner arithmetic remains an original finite
auxiliary and does not prepare inverse samples or another sheet owner.
-/
def prepareReciprocalProgram (mixed : MixedAt (rows := rows) query payment) : ReciprocalProgram mixed := by
  let floor := mixed.denominator.1.val.1
  let source := mixed.inputs.output.tail floor
  let numerator := mixed.numerator.1.val.tail floor
  have samples : ∀ index, numerator.sample index = mixed.inputs.cleared.eval (source.sample index) := by
    intro index
    exact (GeometricApproximation.tail_sample mixed.numerator.1.val floor index).trans
      ((congrArg (fun stream : GeometricApproximation => stream.sample (max floor index))
        mixed.numerator.1.property).trans
          (Evaluation.Geometric.polynomialEval_sample
            mixed.inputs.cleared mixed.inputs.output (max floor index)))
  let programs := prepareReciprocalPrograms (sheets := degree.value)
    mixed.inputs.cleared source mixed.denominator.1.val.2
    numerator samples
  have sheetSame : mixed.denominator.2.1.val = source.prepared mixed.denominator.1.val.2 :=
    mixed.denominator.2.1.property
  have coefficientSame : mixed.coefficient = curve.coefficientCombination
      (fun index => CoherentNamed.Coherence.exact (coefficients index))
      (CoherentNamed.Coherence.exact mixed.inputs.point) mixed.denominator.2.1.val mixed.denominator.2.2.val :=
    mixed.preparation.names.1.property
  let comparison := rows.reciprocalPrograms_equivalent mixed.inputs.point mixed.inputs.cleared
    mixed.inputs.2.1.property source mixed.denominator.1.val.2 mixed.denominator.2.1.val sheetSame
    mixed.denominator.2.2.val mixed.coefficient coefficientSame programs
  exact ⟨programs, comparison⟩

namespace ReciprocalProgram

variable {mixed : MixedAt (rows := rows) query payment}

/-- Read the exact actual synchronized caches without rerunning a constructor. -/
@[expose] def programs (program : ReciprocalProgram mixed) :
    ReciprocalPrograms (sheets := degree.value) mixed.inputs.cleared
      (mixed.inputs.output.tail mixed.denominator.1.val.1) mixed.denominator.1.val.2 := program.1

/-- Read the original operational comparison on the same cached coefficient and output. -/
@[expose] def equivalent (program : ReciprocalProgram mixed) :
    NamedEquivalent mixed.coefficient.name program.programs.output.toApproximation.toNamed := program.2

/-- Each sample retains the actual maximum-index Y reading and complete mixed sum. -/
theorem sample (program : ReciprocalProgram mixed) (index : Nat) :
    program.programs.output.sample index =
      sumFin (fun denominator : Fin (degree.value - 1) =>
        (rows.val denominator).eval (query.input.sample 0) *
          ((query.geometric.sample (max mixed.denominator.1.val.1 index))⁻¹) ^ (denominator.val + 1)) := by
  have original := rows.reciprocalPrograms_sample mixed.inputs.point mixed.inputs.cleared
    mixed.inputs.2.1.property _ mixed.denominator.1.val.2 program.programs index
  have sheetRead := (GeometricApproximation.tail_sample mixed.inputs.output mixed.denominator.1.val.1 index).trans
    (congrArg (fun output : GeometricApproximation => output.sample (max mixed.denominator.1.val.1 index))
      mixed.inputs.2.2.property)
  exact original.trans (sumFin_congr fun denominator => congrArg₂
    (fun point sheet : Canonical => (rows.val denominator).eval point * (sheet⁻¹) ^ (denominator.val + 1))
    mixed.inputs.1.property sheetRead)

/-- Compare the same retained synchronized output to the actual saved canonical coefficient sampler.

Canonical resampling transports only the original emitted name. The
result keeps both actual geometric stream owners, so subsequent requests
return independent indices for their actual stored sample programs.
-/
@[expose] def samplesEquivalent (program : ReciprocalProgram mixed) :
    Equivalent program.programs.output.toApproximation mixed.preparation.streams.first.val.toApproximation := by
  have canonical := (GeometricApproximation.ofNamed_equivalent mixed.coefficient.name).transport
    (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed)
      mixed.preparation.streams.first.property).symm rfl
  exact GeometricApproximation.equivalent_of_named _ _ (program.equivalent.symm.trans canonical.symm)

/-- Pay one original operational request above the supplied program floor and original canonical tail floor. -/
@[expose] def compare (program : ReciprocalProgram mixed) (programFloor canonicalStart : Nat)
    (target : Data.Rat.Fraction.Rational) (positive : 0 < target) :
    Comparison program.programs.output.toApproximation mixed.preparation.streams.first.val.toApproximation
      programFloor (max mixed.tail.1 canonicalStart) target :=
  program.samplesEquivalent.compare programFloor (max mixed.tail.1 canonicalStart) target positive

/-- The actual selected canonical reading retains the original mixed sampler's paid positive quadrance. -/
theorem compare_lower (program : ReciprocalProgram mixed) (programFloor canonicalStart : Nat)
    (target : Data.Rat.Fraction.Rational) (positive : 0 < target) :
    payment.lower ≤ Data.Gaussian.Norm.Basic.normSq (mixed.preparation.streams.first.val.sample
      (program.compare programFloor canonicalStart target positive).rightIndex) := by
  let comparison := program.compare programFloor canonicalStart target positive
  have later := (Data.Nat.Order.le_max_left mixed.tail.1 canonicalStart).trans comparison.right_ge
  have maximum : max mixed.tail.1 comparison.rightIndex = comparison.rightIndex :=
    (Data.Nat.Order.max_eq_natMax _ _).trans (Nat.max_eq_right later)
  exact (mixed.sampled_lower comparison.rightIndex).trans_eq
    ((congrArg (fun stage => Data.Gaussian.Norm.Basic.normSq
      ((Name.Sampling.approximation mixed.coefficient.name).sample stage)) maximum).trans
        (congrArg Data.Gaussian.Norm.Basic.normSq
          (mixed.preparation.streams.first_sample comparison.rightIndex).symm))

end ReciprocalProgram

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.SpatialNeighborhood.MixedAt
