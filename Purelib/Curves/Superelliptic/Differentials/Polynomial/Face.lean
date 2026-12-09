module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.RootIsolation.Power.MeshCoords.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Multiplication
import Purelib.Polynomial.Dense.Multiplication.Basic
import Purelib.Data.Gaussian.Basic

/-!
# Saved differential rows evaluated on an actual ordinary face

One selected original nonzero row supplies the same row-times-defining
polynomial. Its retained affine probe belongs to an actual saved proper
face. The same point determines one defining value, one raw H polynomial
and every original sheet query in the supplied retained inverse bank.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}

set_option genInjectivity false in
/-- The original selected row, product, affine evaluation, defining value, raw H and all actual sheet queries.

The curve has exactly the supplied root degree's sheet count. The original
mesh, budget and inverse bank remain parents of every saved query. The
retained probe is an original SegmentEvaluation, not a UnitEvaluation or
an unrelated point or root-family owner.
-/
structure FaceEvaluation (rows : curve.RowPolynomials coefficients)
    (nonzero : NonzeroGaussianVector coefficients) (budget : Region.Budget cell clearance degree)
    (mesh : Mesh budget) (coordinates : Coordinates mesh) : Type 2 where
  /-- The selected denominator index from the retained nonzero differential row. -/
  selected : {denominator : Fin (degree.value - 1) //
    denominator = (Differential.ofIndex curve nonzero.index).denominator ∧
      (rows.val denominator).isZero = false}
  /-- The nonzero product of the selected row polynomial and defining polynomial. -/
  productData : {polynomial : CoefficientPolynomial //
    polynomial = rows.val selected.val * curve.polynomial ∧ polynomial.isZero = false}
  /-- The affine probe evaluation clearing the product on the selected proper face. -/
  segmentEvaluation : NonzeroEvaluation.SegmentEvaluation productData.val
    (Coordinates.probeOrigin mesh coordinates)
    (Coordinates.probeDirection mesh coordinates)
  /-- The nonzero defining-polynomial value at the saved face point. -/
  curveValueData : {value : Canonical //
    value = curve.polynomial.eval segmentEvaluation.evaluation.point ∧ value ≠ 0}
  /-- The nonzero cleared numerator polynomial at the saved face point. -/
  polynomialData : {polynomial : CoefficientPolynomial //
    polynomial = curve.clearedPolynomial coefficients rows segmentEvaluation.evaluation.point ∧
      polynomial.isZero = false ∧ (rows.val selected.val).eval segmentEvaluation.evaluation.point ≠ 0}
  /-- The materialized vector of original sheet queries at the saved face point. -/
  sheetQueries : Coordinates.Evaluations budget mesh coordinates productData.val segmentEvaluation

/-- Clear the same saved nonzero row and defining polynomial at one retained face point, then query all saved sheets.

The selected original row and its product are bound once. One affine probe
scan retains its original bounded parameter. The defining value and raw H
are each computed once at that same point; the original mesh and inverse
bank supply all sheet queries without another root preparation.
-/
def findFaceEvaluation (curve : Curve degree.value DegreeShape)
    (coefficients : GaussianVector curve.differentialDimension) (rows : curve.RowPolynomials coefficients)
    (nonzero : NonzeroGaussianVector coefficients) {baseAmbient : Box}
    {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
    (budget : Region.Budget cell clearance degree) (mesh : Mesh budget) (coordinates : Coordinates mesh) :
    FaceEvaluation rows nonzero budget mesh coordinates := by
  let selected := rows.nonzeroRow nonzero
  let product := rows.val selected.val * curve.polynomial
  have productNonzero : product.isZero = false :=
    Multiplication.product_isZero_false selected.property.2 curve.nonzero
  let evaluation := Coordinates.findEvaluation mesh coordinates product productNonzero
  let point := evaluation.evaluation.point
  let curveValue := curve.polynomial.eval point
  have productValue : (rows.val selected.val).eval point * curveValue ≠ 0 := by
    intro zero
    exact evaluation.evaluation.valueNonzero
      ((Dense.Basic.DensePolynomial.eval_mul (rows.val selected.val) curve.polynomial point).trans zero)
  have rowClear : (rows.val selected.val).eval point ≠ 0 := by
    intro zero
    exact productValue ((congrArg (fun value => value * curveValue) zero).trans (Gaussian.Basic.zero_mul curveValue))
  have curveClear : curveValue ≠ 0 := by
    intro zero
    exact productValue ((congrArg (fun value => (rows.val selected.val).eval point * value) zero).trans
      (Gaussian.Basic.mul_zero ((rows.val selected.val).eval point)))
  have originalRowClear : (rows.val (Differential.ofIndex curve nonzero.index).denominator).eval point ≠ 0 := by
    intro zero
    exact rowClear ((congrArg (fun denominator => (rows.val denominator).eval point)
      selected.property.1).trans zero)
  let polynomial := curve.clearedPolynomial coefficients rows point
  have polynomialNonzero : polynomial.isZero = false :=
    curve.clearedPolynomial_nonzero coefficients rows nonzero point originalRowClear
  let queries := Coordinates.prepareEvaluations budget mesh coordinates product evaluation
  exact ⟨selected, ⟨product, rfl, productNonzero⟩, evaluation,
    ⟨curveValue, rfl, curveClear⟩, ⟨polynomial, rfl, polynomialNonzero, rowClear⟩, queries⟩

namespace FaceEvaluation

variable {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget}
  {coordinates : Coordinates mesh}

/-- Read the same original denominator selected from the retained nonzero coefficient index. -/
def denominator (prepared : FaceEvaluation rows nonzero budget mesh coordinates) : Fin (degree.value - 1) :=
  prepared.selected.val

/-- The selected denominator belongs to the original retained nonzero differential index. -/
theorem denominator_eq (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    prepared.denominator = (Differential.ofIndex curve nonzero.index).denominator := prepared.selected.property.1

/-- Read the same saved original row-times-defining polynomial without multiplication replay. -/
def product (prepared : FaceEvaluation rows nonzero budget mesh coordinates) : CoefficientPolynomial :=
  prepared.productData.val

/-- The stored product uses the same original selected saved row and defining polynomial. -/
theorem product_eq (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    prepared.product = rows.val prepared.denominator * curve.polynomial := prepared.productData.property.1

/-- Read the original saved affine-probe occurrence and nonzero evaluation. -/
def evaluation (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    NonzeroEvaluation.SegmentEvaluation prepared.product
      (Coordinates.probeOrigin mesh coordinates)
      (Coordinates.probeDirection mesh coordinates) := prepared.segmentEvaluation

/-- Read the same point stored by the original retained NonzeroEvaluation. -/
def point (prepared : FaceEvaluation rows nonzero budget mesh coordinates) : Canonical :=
  prepared.evaluation.evaluation.point

/-- Read the same cached defining-polynomial value. -/
def curveValue (prepared : FaceEvaluation rows nonzero budget mesh coordinates) : Canonical :=
  prepared.curveValueData.val

/-- The cached defining value uses exactly the same saved face point. -/
theorem curveValue_eq (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    prepared.curveValue = curve.polynomial.eval prepared.point := prepared.curveValueData.property.1

/-- The same cached defining value is nonzero. -/
theorem curveValue_nonzero (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    prepared.curveValue ≠ 0 := prepared.curveValueData.property.2

/-- The original defining polynomial is nonzero at the identical saved face point. -/
theorem curve_eval_nonzero (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    curve.polynomial.eval prepared.point ≠ 0 := by
  intro zero
  exact prepared.curveValue_nonzero (prepared.curveValue_eq.trans zero)

/-- The same selected original row has nonzero value at the identical saved face point. -/
theorem numerator_nonzero (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    (rows.val prepared.denominator).eval prepared.point ≠ 0 := prepared.polynomialData.property.2.2

/-- Read the same once-built raw H polynomial. -/
def polynomial (prepared : FaceEvaluation rows nonzero budget mesh coordinates) : CoefficientPolynomial :=
  prepared.polynomialData.val

/-- The stored raw H is the original saved-row constructor at the identical retained face point. -/
theorem polynomial_eq (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    prepared.polynomial = curve.clearedPolynomial coefficients rows prepared.point :=
  prepared.polynomialData.property.1

/-- The same stored raw H is nonzero. -/
theorem polynomial_nonzero (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    prepared.polynomial.isZero = false := prepared.polynomialData.property.2.1

/-- The stored raw H coefficients are the same original saved row values at the same retained face point. -/
theorem polynomial_coeffs (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    prepared.polynomial.coeffs =
      List.ofFn fun denominator : Fin (degree.value - 1) => (rows.val denominator).eval prepared.point :=
  (congrArg (fun original : CoefficientPolynomial => original.coeffs) prepared.polynomial_eq).trans
    (curve.clearedPolynomial_saved_coeffs coefficients rows prepared.point)

/-- Read the same materialized vector of original same-point sheet queries. -/
def queries (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    Coordinates.Evaluations budget mesh coordinates prepared.product prepared.evaluation :=
  prepared.sheetQueries

/-- Every original retained sheet query has the identical saved face point as its base input at every stage. -/
theorem input_sample (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (sheet : Fin degree.value) (stage : Nat) :
    (Coordinates.Evaluations.get prepared.queries sheet).input.sample stage = prepared.point :=
  Coordinates.Evaluations.input_sample prepared.queries sheet stage

/-- The same saved point lies inside the original selected retained proper leaf. -/
theorem point_inside (prepared : FaceEvaluation rows nonzero budget mesh coordinates) :
    (Coordinates.leaf mesh coordinates
      (Coordinates.firstRow mesh coordinates)).1.val.Contains prepared.point :=
  Coordinates.evaluation_inside mesh coordinates prepared.evaluation

end FaceEvaluation

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
