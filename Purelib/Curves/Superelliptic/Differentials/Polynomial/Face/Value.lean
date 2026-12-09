module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face.Sampling
public import Purelib.Curves.Superelliptic.Differentials.Combination
public import Purelib.RootIsolation.Power.MeshCoords.Value
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Division and numerator values at one actual selected ordinary-face sheet

The physical sheet is the original interpolation selector's retained
occurrence. Its same saved Y output receives a finite power-residual
payment against the same saved nonzero defining value. Whole-ball names
are prepared once from that Y tail and the already retained H tail.
Original common-denominator clearing then compares the actual mixed
coefficient product with that same prepared nonvanishing H name.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {polynomial : CoefficientPolynomial}
  {current : Nat}

set_option genInjectivity false in
/-- The same selected Y program, its paid original tail and its once-prepared division name.

The saved name is an original CoherentNamed and its apartness is the
original Named.Apart for that exact stored name. The underlying physical
sheet, face query and inverse family remain the original saved values.
-/
structure Denominator (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current) : Type 1 where
  /-- The selected physical-sheet Y geometric output with its exact readback. -/
  output : {value : GeometricApproximation //
    value = (Coordinates.Evaluations.get prepared.queries sampled.physicalSheet).geometric}
  /-- The retained finite power-residual payment and apartness tail for the selected Y output. -/
  valuePreparation : Coordinates.QueryAt.ValuePreparation output.val prepared.curveValue sampled.stage
  /-- The once-prepared coherent division name built from the retained Y apartness tail. -/
  nameData : {value : CoherentNamed // value = valuePreparation.apartTail.value}
  /-- Whole-ball apartness for the stored coherent division name. -/
  apartData : Named.Apart nameData.val.name

namespace Denominator

variable {sampled : Sampling prepared polynomial current}

/-- Read the identical selected original query output, without constructing another sheet program. -/
@[expose] def program (denominator : Denominator prepared polynomial sampled) : GeometricApproximation :=
  denominator.output.val

/-- The stored Y program is exactly the original saved output at the original selected physical sheet. -/
theorem program_eq (denominator : Denominator prepared polynomial sampled) :
    denominator.program = (Coordinates.Evaluations.get prepared.queries sampled.physicalSheet).geometric :=
  denominator.output.property

/-- Read the original retained finite power-residual payment and same-Y tail. -/
@[expose] def preparation (denominator : Denominator prepared polynomial sampled) :
    Coordinates.QueryAt.ValuePreparation denominator.program prepared.curveValue sampled.stage :=
  denominator.valuePreparation

/-- Read the same once-prepared original Y name. -/
@[expose] def value (denominator : Denominator prepared polynomial sampled) : CoherentNamed := denominator.nameData.val

/-- Read whole-ball apartness for the exact stored original Y name. -/
@[expose] def apart (denominator : Denominator prepared polynomial sampled) : Named.Apart denominator.value.name :=
  denominator.apartData

/-- The actual original selected Y program agrees operationally with its exact stored division name. -/
def equivalent (denominator : Denominator prepared polynomial sampled) :
    NamedEquivalent denominator.program.toApproximation.toNamed denominator.value.name :=
  (GeometricApproximation.ApartTail.equivalent (input := denominator.program)
    denominator.preparation.apartTail).transport rfl
      (congrArg CoherentNamed.name denominator.nameData.property).symm

end Denominator

/-- The same retained H tail's once-prepared original name and its exact whole-ball apartness. -/
@[expose] def Numerator (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current) : Type 1 :=
  (name : {value : CoherentNamed // value = sampled.apartTail.value}) × Named.Apart name.val.name

namespace Numerator

variable {sampled : Sampling prepared polynomial current}

/-- Read the exact H name prepared once from the original saved H tail. -/
@[expose] def value (numerator : Numerator prepared polynomial sampled) : CoherentNamed := numerator.1.val

/-- Read whole-ball apartness for the same saved H name. -/
@[expose] def apart (numerator : Numerator prepared polynomial sampled) : Named.Apart numerator.value.name :=
  numerator.2

/-- The actual saved H program agrees operationally with the same stored nonvanishing H name. -/
def equivalent (numerator : Numerator prepared polynomial sampled) :
    NamedEquivalent sampled.selectedProgram.toApproximation.toNamed numerator.value.name :=
  (GeometricApproximation.ApartTail.equivalent (input := sampled.selectedProgram) sampled.apartTail).transport rfl
    (congrArg CoherentNamed.name numerator.1.property).symm

end Numerator

/-- The original mixed coefficient product compared with the same saved prepared H name.

All weights retain their original coefficient indices. The original exact
face point and original selected Y name are unchanged; the common factor
is that same Y name's original power of degree minus one.
-/
@[expose] def ClearingComparison (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current)
    (denominator : Denominator prepared polynomial sampled)
    (numerator : Numerator prepared polynomial sampled) : Type :=
  NamedEquivalent
    (CoherentNamed.mul
      (curve.coefficientCombination (fun index => CoherentNamed.Coherence.exact (coefficients index))
        (CoherentNamed.Coherence.exact prepared.point) denominator.value denominator.apart)
      (Power.namedPower denominator.value (degree.value - 1))).name numerator.value.name

/-- Retain actual selected Y/H division names and their original common-denominator operational comparison. -/
@[expose] def Value (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current) : Type 1 :=
  (denominator : Denominator prepared polynomial sampled) ×
  (numerator : Numerator prepared polynomial sampled) ×
    ClearingComparison prepared polynomial sampled denominator numerator

/-- Prepare the same original selected Y output using only its saved nonzero defining value and residual. -/
private def prepareDenominator (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current) :
    Denominator prepared polynomial sampled := by
  let query := Coordinates.Evaluations.get prepared.queries sampled.physicalSheet
  let output := query.geometric
  have radicandEq : prepared.curveValue = curve.polynomial.eval (query.input.sample 0) :=
    prepared.curveValue_eq.trans
      (congrArg curve.polynomial.eval (prepared.input_sample sampled.physicalSheet 0)).symm
  let preparation := Coordinates.QueryAt.prepareValue query output rfl prepared.curveValue radicandEq
    prepared.curveValue_nonzero sampled.stage
  let tail : GeometricApproximation.ApartTail output := preparation.apartTail
  let name := GeometricApproximation.ApartTail.value (input := output) tail
  let apart := GeometricApproximation.ApartTail.apart (input := output) tail
  exact ⟨⟨output, rfl⟩, preparation, ⟨name, rfl⟩, apart⟩

/-- Bind the already saved H tail's original whole-ball name and apartness from the same program. -/
private def prepareNumerator (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current) :
    Numerator prepared polynomial sampled :=
  let program := sampled.selectedProgram
  let tail : GeometricApproximation.ApartTail program := sampled.apartTail
  let name := GeometricApproximation.ApartTail.value (input := program) tail
  let apart := GeometricApproximation.ApartTail.apart (input := program) tail
  ⟨⟨name, rfl⟩, apart⟩

/-- Compose original denominator clearing and polynomial comparisons on the actual saved Y/H programs and names. -/
private def clearingComparison (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (polynomial_eq : polynomial = prepared.polynomial)
    (sampled : Sampling prepared polynomial current) (denominator : Denominator prepared polynomial sampled)
    (numerator : Numerator prepared polynomial sampled) :
    ClearingComparison prepared polynomial sampled denominator numerator := by
  let output := denominator.program
  have originalPolynomial : polynomial = curve.clearedPolynomial coefficients rows prepared.point :=
    polynomial_eq.trans prepared.polynomial_eq
  have originalProgram : sampled.selectedProgram = Evaluation.Geometric.polynomialEval polynomial output :=
    (sampled.programs.property sampled.physicalSheet).trans
      (congrArg (Evaluation.Geometric.polynomialEval polynomial) denominator.program_eq.symm)
  let cleared := curve.coefficientCombination_mul_power_equivalent_polynomial coefficients rows prepared.point
    denominator.value denominator.apart polynomial originalPolynomial
  let horner := Evaluation.Geometric.polynomialEval_equivalent polynomial denominator.value output
    denominator.equivalent.symm
  let saved := horner.transport rfl
    (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed) originalProgram.symm)
  exact cleared.trans (saved.trans numerator.equivalent)

/-- Prepare division on the same selected Y and transfer the original mixed product to the same nonvanishing H.

The original sampling result supplies the physical sheet and H tail. One
new finite residual payment certifies only that same Y output. The original
prepared names are bound before composing comparisons on these same
programs, coefficient indices and saved face point.
-/
def prepareValue (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (polynomial_eq : polynomial = prepared.polynomial)
    (sampled : Sampling prepared polynomial current) : Value prepared polynomial sampled :=
  let denominator := prepareDenominator prepared polynomial sampled
  let numerator := prepareNumerator prepared polynomial sampled
  let comparison := clearingComparison prepared polynomial polynomial_eq sampled denominator numerator
  ⟨denominator, numerator, comparison⟩

namespace Value

variable {sampled : Sampling prepared polynomial current}

/-- Read the same selected Y output, paid tail and original division name. -/
@[expose] def denominator (value : Value prepared polynomial sampled) :
    Denominator prepared polynomial sampled := value.1

/-- Read the same saved H tail's original prepared nonvanishing name. -/
@[expose] def numerator (value : Value prepared polynomial sampled) : Numerator prepared polynomial sampled := value.2.1

/-- Read the exact operational comparison of the original mixed product with the same stored H name. -/
@[expose] def comparison (value : Value prepared polynomial sampled) :
    ClearingComparison prepared polynomial sampled value.denominator value.numerator := value.2.2

end Value

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation
