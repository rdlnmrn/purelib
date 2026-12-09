module
public import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval
import Purelib.Polynomial.Dense.Gaussian.Multiplication
import Purelib.Polynomial.Dense.Multiplication.Basic
import Purelib.Data.Gaussian.Norm.Basic

public import Purelib.Curves.Superelliptic.Differentials.Basic
public import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Geometry.EvaluationLower
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Data.Fin.Family
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Reverse
import Purelib.Data.Vector.Basic
import Purelib.Algebra.FiniteSum.Fin
import Init.Data.Fin.Lemmas
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Polynomial.Dense

/-!
# Original differential rows and the cleared sheet polynomial

Gaussian coefficient vectors retain the original consecutive differential
indices. Each denominator row uses its same original family constructor.
The sheet polynomial retains one raw descending coefficient for every
proper denominator power, including empty or zero rows.
-/

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Algebra.FiniteSum.Fin

/-- Materialize one original denominator row of the same complete Gaussian coefficient vector.

Every local entry reads the original consecutive index of Differential.ofFamily.
The returned row is the existing structural GaussianVector, with its exact
original denominator-family size.
-/
public def Curve.coefficientRow {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (denominator : Fin (sheets - 1)) : GaussianVector (curve.differentialCount (denominator.val + 1)) :=
  vectorOfFn fun index => coefficients (Differential.ofFamily curve denominator index).index

/-- Reading an original row entry recovers that same coefficient at its original family index. -/
public theorem Curve.coefficientRow_apply {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (denominator : Fin (sheets - 1)) (index : Fin (curve.differentialCount (denominator.val + 1))) :
    curve.coefficientRow coefficients denominator index =
      coefficients (Differential.ofFamily curve denominator index).index :=
  vectorOfFn_apply _ index

/-- Decoding one original consecutive index and reading its row retains that same source coefficient. -/
public theorem Curve.coefficientRow_atIndex {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (index : Fin curve.differentialDimension) :
    curve.coefficientRow coefficients (Differential.ofIndex curve index).denominator
      (Differential.ofIndex curve index).localIndex = coefficients index := by
  let differential := Differential.ofIndex curve index
  have same : (Differential.ofFamily curve differential.denominator differential.localIndex).index = index :=
    Family.encode_decode (sheets - 1) (fun family => curve.differentialCount (family + 1)) index
  exact (curve.coefficientRow_apply coefficients differential.denominator differential.localIndex).trans
    (congrArg (fun source => coefficients source) same)

/-- The retained nonzero full-vector index supplies a nonzero witness in its same original denominator row. -/
public def Curve.nonzeroCoefficientRow {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (nonzero : NonzeroGaussianVector coefficients) :
    NonzeroGaussianVector
      (curve.coefficientRow coefficients (Differential.ofIndex curve nonzero.index).denominator) := by
  refine ⟨(Differential.ofIndex curve nonzero.index).localIndex, ?_⟩
  intro zero
  exact nonzero.coefficient_nonzero ((curve.coefficientRow_atIndex coefficients nonzero.index).symm.trans zero)

/-- Construct the original dense coefficient polynomial of one same denominator row. -/
public def Curve.rowPolynomial {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (denominator : Fin (sheets - 1)) : CoefficientPolynomial :=
  EvaluationLower.coefficientPolynomial (curve.coefficientRow coefficients denominator)

/-- The raw descending row polynomial is the original local-index coefficient table in reverse order. -/
public theorem Curve.rowPolynomial_coeffs {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (denominator : Fin (sheets - 1)) :
    (curve.rowPolynomial coefficients denominator).coeffs =
      (List.ofFn fun index => coefficients (Differential.ofFamily curve denominator index).index).reverse := by
  have entries := OfFn.Basic.ofFn_congr (fun index => curve.coefficientRow_apply coefficients denominator index)
  exact (EvaluationLower.coefficientPolynomial_coeffs _).trans (congrArg List.reverse entries)

/-- The row polynomial evaluates as the same original coefficient and local-power sum. -/
public theorem Curve.rowPolynomial_eval {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (denominator : Fin (sheets - 1)) (point : Canonical) :
    (curve.rowPolynomial coefficients denominator).eval point =
      sumFin (fun index => coefficients (Differential.ofFamily curve denominator index).index * point ^ index.val) := by
  let entries := fun index => coefficients (Differential.ofFamily curve denominator index).index
  have expanded := Basic.DensePolynomial.evalCoeffs_reverse_sum point (List.ofFn entries)
  have summed := sumFin_congr_size (OfFn.Basic.length_ofFn (function := entries))
    (fun index : Fin (List.ofFn entries).length => getD (List.ofFn entries) index.val 0 * point ^ index.val)
    (fun index => entries index * point ^ index.val) (by
      intro first last same
      rewrite [same, OfFn.Basic.getD_ofFn]
      rfl)
  exact (congrArg (Basic.DensePolynomial.evalCoeffs point)
    (curve.rowPolynomial_coeffs coefficients denominator)).trans (expanded.trans summed)

/-- The original retained nonzero coefficient gives a nonzero polynomial in its same denominator row. -/
public theorem Curve.rowPolynomial_nonzero {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (nonzero : NonzeroGaussianVector coefficients) :
    (curve.rowPolynomial coefficients (Differential.ofIndex curve nonzero.index).denominator).isZero = false :=
  EvaluationLower.coefficientPolynomial_nonzero (curve.nonzeroCoefficientRow coefficients nonzero)

/-- The same original row polynomials retained once in their denominator order.

The structural vector stores each original polynomial as an actual value.
Its erased pointwise readback keeps the complete coefficient vector and the
original denominator-family owner without a second polynomial construction.
-/
@[expose] public def Curve.RowPolynomials {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension) : Type :=
  {rows : Data.Vector CoefficientPolynomial (sheets - 1) //
    ∀ denominator, rows denominator = curve.rowPolynomial coefficients denominator}

/-- Materialize every original denominator-row polynomial once in a structural vector. -/
public def Curve.prepareRowPolynomials {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension) :
    curve.RowPolynomials coefficients :=
  ⟨vectorOfFn (fun denominator => curve.rowPolynomial coefficients denominator),
    fun denominator => vectorOfFn_apply _ denominator⟩

namespace Curve.RowPolynomials

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- A retained row is exactly the same original denominator polynomial of the complete coefficient vector. -/
public theorem row_eq (rows : curve.RowPolynomials coefficients) (denominator : Fin (sheets - 1)) :
    rows.val denominator = curve.rowPolynomial coefficients denominator :=
  rows.property denominator

/-- The retained full-vector witness selects its same original nonzero cached row.

The returned bounded index is the denominator decoded from the original
nonzero coefficient occurrence. Its polynomial is read from the supplied
row vector; the nonzero proof transports the original row law through its
saved readback without constructing another row at runtime.
-/
public def nonzeroRow (rows : curve.RowPolynomials coefficients)
    (nonzero : NonzeroGaussianVector coefficients) :
    {denominator : Fin (sheets - 1) //
      denominator = (Differential.ofIndex curve nonzero.index).denominator ∧
        (rows.val denominator).isZero = false} := by
  let denominator := (Differential.ofIndex curve nonzero.index).denominator
  exact ⟨denominator, rfl,
    (congrArg Basic.DensePolynomial.isZero (rows.row_eq denominator)).trans
      (curve.rowPolynomial_nonzero coefficients nonzero)⟩

end Curve.RowPolynomials

/-- Construct one raw descending sheet polynomial from the same original row evaluations.

Row one supplies its highest coefficient and row sheets-minus-one the constant
coefficient. The callback only reads the supplied row vector and evaluates
that saved polynomial at the supplied point. Every proper denominator row
contributes once, including zero or empty rows; no normalization is performed.
-/
public def Curve.clearedPolynomial {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) : CoefficientPolynomial :=
  let count := sheets - 1
  ⟨List.ofFn fun denominator : Fin count => (rows.val denominator).eval point⟩

/-- The cleared polynomial retains precisely the supplied denominator-ordered cached row values. -/
public theorem Curve.clearedPolynomial_saved_coeffs {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) :
    (curve.clearedPolynomial coefficients rows point).coeffs =
      List.ofFn fun denominator : Fin (sheets - 1) => (rows.val denominator).eval point := by
  rfl

/-- The cleared polynomial retains precisely the original denominator-ordered row values. -/
public theorem Curve.clearedPolynomial_coeffs {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) :
    (curve.clearedPolynomial coefficients rows point).coeffs =
      List.ofFn fun denominator : Fin (sheets - 1) => (curve.rowPolynomial coefficients denominator).eval point :=
  (curve.clearedPolynomial_saved_coeffs coefficients rows point).trans
    (OfFn.Basic.ofFn_congr fun denominator =>
      congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point) (rows.row_eq denominator))

/-- The raw cleared coefficient table has exactly one slot per original proper denominator power. -/
public theorem Curve.clearedPolynomial_length {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) :
    (curve.clearedPolynomial coefficients rows point).coeffs.length = sheets - 1 :=
  (congrArg List.length (curve.clearedPolynomial_coeffs coefficients rows point)).trans OfFn.Basic.length_ofFn

/-- Scalar Horner evaluation of the same cleared polynomial is its original complementary-power sum. -/
public theorem Curve.clearedPolynomial_eval {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (rows : curve.RowPolynomials coefficients) (point value : Canonical) :
    (curve.clearedPolynomial coefficients rows point).eval value =
      sumFin (fun denominator : Fin (sheets - 1) =>
        (curve.rowPolynomial coefficients denominator).eval point * value ^ (sheets - 1 - (denominator.val + 1))) := by
  have expanded := Basic.DensePolynomial.evalCoeffs_ofFn_sum value
    (fun denominator : Fin (sheets - 1) => (rows.val denominator).eval point)
  apply (congrArg (Basic.DensePolynomial.evalCoeffs value)
    (curve.clearedPolynomial_saved_coeffs coefficients rows point)).trans
  apply expanded.trans
  apply sumFin_congr
  intro denominator
  have sameExponent : sheets - 1 - 1 - denominator.val = sheets - 1 - (denominator.val + 1) := by
    omega0
  have sameRow := congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point)
    (rows.row_eq denominator)
  exact congrArg₂ (· * ·) sameRow (congrArg (value ^ ·) sameExponent)

/-- A clear value in the retained nonzero original row makes the same raw cleared polynomial nonzero.

Only the supplied row evaluation is used; the original nonzero-vector index
fixes its denominator. Reversal is confined to an erased proof reusing the
original EvaluationLower.coefficientPolynomial nonzero law, not another executable H table.
-/
public theorem Curve.clearedPolynomial_nonzero {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (rows : curve.RowPolynomials coefficients) (nonzero : NonzeroGaussianVector coefficients) (point : Canonical)
    (clear : (rows.val (Differential.ofIndex curve nonzero.index).denominator).eval point ≠ 0) :
    (curve.clearedPolynomial coefficients rows point).isZero = false := by
  let denominator := (Differential.ofIndex curve nonzero.index).denominator
  let values := fun index : Fin (sheets - 1) => (rows.val index).eval point
  let reversed : GaussianVector (sheets - 1) := vectorOfFn fun index => values index.rev
  have reversedNonzero : NonzeroGaussianVector reversed := by
    refine ⟨denominator.rev, ?_⟩
    have reading : reversed denominator.rev = values denominator :=
      (vectorOfFn_apply (fun index => values index.rev) denominator.rev).trans
        (congrArg values (Fin.rev_rev denominator))
    intro zero
    exact clear (reading.symm.trans zero)
  have reversedEntries := OfFn.Basic.ofFn_congr
    (fun index => vectorOfFn_apply (fun next => values next.rev) index)
  have coefficients_eq : (EvaluationLower.coefficientPolynomial reversed).coeffs = List.ofFn values :=
    (EvaluationLower.coefficientPolynomial_coeffs reversed).trans
      ((congrArg List.reverse reversedEntries).trans
        ((OfFn.reverse_ofFn (fun index => values index.rev)).trans
          (OfFn.Basic.ofFn_congr (fun index => congrArg values (Fin.rev_rev index)))))
  have same : curve.clearedPolynomial coefficients rows point = EvaluationLower.coefficientPolynomial reversed :=
    Basic.DensePolynomial.ext
      ((curve.clearedPolynomial_saved_coeffs coefficients rows point).trans coefficients_eq.symm)
  exact (congrArg Basic.DensePolynomial.isZero same).trans
    (EvaluationLower.coefficientPolynomial_nonzero reversedNonzero)

open Purelib.Data.Gaussian.Norm.Basic (normSq)

open Purelib.Polynomial.Dense.Gaussian

public section

namespace Curve.RowPolynomials

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

set_option genInjectivity false in
/-- The original unit-probe evaluation and its same cached product, defining value and cleared polynomial.

The selected denominator is the one retained by the original nonzero full-vector
index. The original product and UnitEvaluation are stored once; their point
indexes the same cached defining value and raw H polynomial. Extra equalities
and nonzero laws are erased readbacks, not replacement polynomial owners.
-/
structure ClearEvaluation (rows : curve.RowPolynomials coefficients)
    (nonzero : NonzeroGaussianVector coefficients) : Type where
  /-- The selected denominator index decoded from the nonzero coefficient index. -/
  selected : {denominator : Fin (sheets - 1) //
    denominator = (Differential.ofIndex curve nonzero.index).denominator ∧
      (rows.val denominator).isZero = false}
  /-- The nonzero product of the selected saved row and the defining polynomial. -/
  productData : {polynomial : CoefficientPolynomial //
    polynomial = rows.val selected.val * curve.polynomial ∧ polynomial.isZero = false}
  /-- The retained first-success unit evaluation of the cached product polynomial. -/
  unitEvaluation : NonzeroEvaluation.UnitEvaluation productData.val
  /-- The nonzero defining-polynomial value at the retained unit-probe point. -/
  curveValueData : {value : Canonical //
    value = curve.polynomial.eval unitEvaluation.val.point ∧ value ≠ 0}
  /-- The nonzero cleared numerator polynomial at the retained unit-probe point. -/
  polynomialData : {polynomial : CoefficientPolynomial //
    polynomial = curve.clearedPolynomial coefficients rows unitEvaluation.val.point ∧
      polynomial.isZero = false ∧ (rows.val selected.val).eval unitEvaluation.val.point ≠ 0}

/-- Find the first unit probe clearing the same saved nonzero row and defining polynomial, then retain its raw H.

The original product is computed once from the saved selected row. Its original
first-success scan supplies the only stored point. The defining value is
computed once at that point, and H reads every original saved row at that same
point without another row-polynomial construction or another candidate scan.
-/
def findClearEvaluation (curve : Curve sheets DegreeShape)
    (coefficients : GaussianVector curve.differentialDimension) (rows : curve.RowPolynomials coefficients)
    (nonzero : NonzeroGaussianVector coefficients) : ClearEvaluation rows nonzero := by
  let selected := rows.nonzeroRow nonzero
  let product := rows.val selected.val * curve.polynomial
  have productNonzero : product.isZero = false :=
    Multiplication.product_isZero_false selected.property.2 curve.nonzero
  let evaluation := NonzeroEvaluation.findUnitEvaluation product productNonzero
  let point := evaluation.val.point
  let curveValue := curve.polynomial.eval point
  have productValue : (rows.val selected.val).eval point * curveValue ≠ 0 := by
    intro zero
    exact evaluation.val.valueNonzero
      ((Basic.DensePolynomial.eval_mul (rows.val selected.val) curve.polynomial point).trans zero)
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
  exact ⟨selected, ⟨product, rfl, productNonzero⟩, evaluation,
    ⟨curveValue, rfl, curveClear⟩, ⟨polynomial, rfl, polynomialNonzero, rowClear⟩⟩

namespace ClearEvaluation

variable {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}

/-- Read the same selected original denominator, without another finite selection. -/
def denominator (prepared : ClearEvaluation rows nonzero) : Fin (sheets - 1) := prepared.selected.val

/-- The selected denominator is the one decoded from the original retained nonzero coefficient index. -/
theorem denominator_eq (prepared : ClearEvaluation rows nonzero) :
    prepared.denominator = (Differential.ofIndex curve nonzero.index).denominator :=
  prepared.selected.property.1

/-- Read the same stored original product polynomial. -/
def product (prepared : ClearEvaluation rows nonzero) : CoefficientPolynomial := prepared.productData.val

/-- The stored product is the same saved selected row times the original defining polynomial. -/
theorem product_eq (prepared : ClearEvaluation rows nonzero) :
    prepared.product = rows.val prepared.denominator * curve.polynomial :=
  prepared.productData.property.1

/-- The same cached product is a nonzero polynomial. -/
theorem product_nonzero (prepared : ClearEvaluation rows nonzero) : prepared.product.isZero = false :=
  prepared.productData.property.2

/-- Read the original retained first-success unit evaluation of that same cached product. -/
def evaluation (prepared : ClearEvaluation rows nonzero) :
    NonzeroEvaluation.UnitEvaluation prepared.product :=
  prepared.unitEvaluation

/-- Read the original evaluation's stored point without copying or searching for it. -/
def point (prepared : ClearEvaluation rows nonzero) : Canonical := prepared.evaluation.val.point

/-- The same point is the original first successful unit probe for the actual stored product. -/
theorem first_success (prepared : ClearEvaluation rows nonzero) :
    NonzeroEvaluation.firstNonzero prepared.product
      (NonzeroEvaluation.unitCandidates prepared.product) = some prepared.point :=
  NonzeroEvaluation.UnitEvaluation.selected prepared.evaluation

/-- The original saved point lies on the rational real interval from zero inclusive to one exclusive. -/
theorem point_bounds (prepared : ClearEvaluation rows nonzero) :
    0 ≤ prepared.point.re ∧ prepared.point.re < 1 ∧ prepared.point.im = 0 :=
  NonzeroEvaluation.UnitEvaluation.bounds prepared.evaluation

/-- The same stored point lies strictly inside the rational unit disk. -/
theorem point_normSq_lt_one (prepared : ClearEvaluation rows nonzero) : normSq prepared.point < 1 :=
  NonzeroEvaluation.UnitEvaluation.normSq_lt_one prepared.evaluation

/-- Read the same cached defining-polynomial value at the original saved point. -/
def curveValue (prepared : ClearEvaluation rows nonzero) : Canonical := prepared.curveValueData.val

/-- The cached defining value is the original defining polynomial evaluated at the same saved point. -/
theorem curveValue_eq (prepared : ClearEvaluation rows nonzero) :
    prepared.curveValue = curve.polynomial.eval prepared.point :=
  prepared.curveValueData.property.1

/-- The same cached defining value is nonzero. -/
theorem curveValue_nonzero (prepared : ClearEvaluation rows nonzero) : prepared.curveValue ≠ 0 :=
  prepared.curveValueData.property.2

/-- The original defining polynomial is nonzero at the original saved point. -/
theorem curve_eval_nonzero (prepared : ClearEvaluation rows nonzero) :
    curve.polynomial.eval prepared.point ≠ 0 := by
  intro zero
  exact prepared.curveValue_nonzero (prepared.curveValue_eq.trans zero)

/-- The same saved selected row is nonzero at the original saved point. -/
theorem numerator_nonzero (prepared : ClearEvaluation rows nonzero) :
    (rows.val prepared.denominator).eval prepared.point ≠ 0 :=
  prepared.polynomialData.property.2.2

/-- Read the same cached raw H polynomial without another row traversal. -/
def polynomial (prepared : ClearEvaluation rows nonzero) : CoefficientPolynomial := prepared.polynomialData.val

/-- The cached H is the original cleared-polynomial constructor at the same saved rows and point. -/
theorem polynomial_eq (prepared : ClearEvaluation rows nonzero) :
    prepared.polynomial = curve.clearedPolynomial coefficients rows prepared.point :=
  prepared.polynomialData.property.1

/-- The same stored raw H polynomial is nonzero. -/
theorem polynomial_nonzero (prepared : ClearEvaluation rows nonzero) : prepared.polynomial.isZero = false :=
  prepared.polynomialData.property.2.1

/-- The stored raw H coefficient table consists of the same original saved row values at the saved point. -/
theorem polynomial_coeffs (prepared : ClearEvaluation rows nonzero) :
    prepared.polynomial.coeffs =
      List.ofFn fun denominator : Fin (sheets - 1) => (rows.val denominator).eval prepared.point :=
  (congrArg (fun original : CoefficientPolynomial => original.coeffs) prepared.polynomial_eq).trans
    (curve.clearedPolynomial_saved_coeffs coefficients rows prepared.point)

/-- The same stored raw H coefficient table retains every proper denominator slot. -/
theorem polynomial_length (prepared : ClearEvaluation rows nonzero) :
    prepared.polynomial.coeffs.length = sheets - 1 :=
  (congrArg List.length prepared.polynomial_coeffs).trans OfFn.Basic.length_ofFn

end ClearEvaluation

end Curve.RowPolynomials

end

end Purelib.Curves.Superelliptic
