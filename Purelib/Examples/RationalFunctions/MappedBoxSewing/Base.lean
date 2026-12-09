module

public import Purelib.Data.Nat.Order
public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Rational.Box.Polynomial.Rational
public import Purelib.Geometry.Rational.Box.CoordinateMap
public import Purelib.Geometry.Rational.Box.Refinement
public import Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap
public import Purelib.Geometry.Plane.Point.RationalMap.OneForm
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Permutation
import Purelib.Topology.Mesh.EdgeCancellation
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Polynomial.Dense.Gaussian.Components
public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning.Loop
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Source
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Data.List.OfFn.Basic
import Purelib.Examples.RationalFunctions.CircleQuarterTurning
import Purelib.Tactic.Ring
public import Purelib.Geometry.Rational.Plane.Turn.Lifted
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Topology.Mesh.IndexedQuadrilaterals

open Purelib.Approximation.Rational

/-!
# Two varying mapped boxes with a genuine nonzero common source

The maps (x/(1+x),y) and (1/2+x/(1+x),y) cover the two
halves of the original unit box. Both pull back the same original form
dY/(1+X). The shared original sides carry the independent nonzero
sources 2/3 and -2/3 with actual complementary parameters.
-/

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.RationalFunctions.CircleQuarterTurning
  (prepared0 prepared1 prepared2 prepared3 reduction0 reduction1 reduction2 reduction3 original_crossings)
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval scalarEvalCoefficients)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Retain the same original nondegenerate source box for both actual maps. -/
@[expose] public def box : Box := .unit

/-- The original source box has strictly positive total side length. -/
public theorem box_span_positive : 0 < box.widthX + box.widthY := by
  change (0 : Rational) < 1 + 1
  decide

/-- Each of the two original cell indices selects its actual rational horizontal shift. -/
@[expose] public def shift (cell : Fin 2) : Rational := if cell.val = 0 then 0 else 1 / 2

/-- Every bounded original cell index is one of the two actual retained occurrences. -/
public theorem cell_cases (cell : Fin 2) : cell = 0 ∨ cell = 1 := by
  have all : ∀ cell : Fin 2, cell = 0 ∨ cell = 1 := by decide
  exact all cell

/-- The same genuine linear denominator belongs to both original map coordinates. -/
@[expose] public def denominator : Sparse Rational 2 := Sparse.add (Sparse.constant 1) (Sparse.atom 0)

/-- Retain both actual varying maps once, including each original shifted numerator. -/
@[expose] public def maps : VectorData RationalMap 2 := vectorOfFn fun cell =>
  ⟨⟨Sparse.add (Sparse.constant (shift cell))
    (Sparse.mul (Sparse.constant (1 + shift cell)) (Sparse.atom 0)), denominator⟩,
    RationalFunction.coordinate 1⟩

/-- Materialize both genuine original first/second/Jacobian banks once. -/
@[expose] public def expressions : DependentVector (fun cell => Expressions (maps.get cell)) :=
  .ofFn fun cell => Expressions.ofMap (maps.get cell)

/-- The same original target one-form retains its nonsingular linear denominator. -/
@[expose] public def targetForms : VectorData (RationalFunction 2) 2 :=
  .cons (RationalFunction.constant 0) (.cons ⟨Sparse.constant 1, denominator⟩ .nil)

/-- Retain the four original target partials once from the same two coefficients. -/
@[expose] public def targetPartials : FirstDerivatives :=
  .cons (.cons ((targetForms.get 0).derivative 0) (.cons ((targetForms.get 1).derivative 0) .nil))
    (.cons (.cons ((targetForms.get 0).derivative 1) (.cons ((targetForms.get 1).derivative 1) .nil)) .nil)

/-- The original target curl consumes the actual two cross partials of that retained form. -/
@[expose] public def targetCurl := RationalFunction.sub ((targetPartials.get 0).get 1) ((targetPartials.get 1).get 0)

/-- Compose each original coefficient bank once before its actual Jacobian contraction. -/
@[expose] public def composed : VectorData (VectorData (RationalFunction 2) 2) 2 :=
  vectorOfFn fun cell => composeForm (maps.get cell) targetForms

/-- Each source coefficient bank is the actual contraction of its original map and composed coefficients. -/
@[expose] public def forms : VectorData (VectorData (RationalFunction 2) 2) 2 :=
  vectorOfFn fun cell => pullbackForm (expressions.get cell) (composed.get cell)

/-- Keep both actual source cross-partial banks in the original cell order. -/
@[expose] public def partials : VectorData (VectorData (RationalFunction 2) 2) 2 := vectorOfFn fun cell =>
  .cons (((forms.get cell).get 0).derivative 1) (.cons (((forms.get cell).get 1).derivative 0) .nil)

/-- Both original density expressions retain their genuine original source partials. -/
@[expose] public def densities : VectorData (RationalFunction 2) 2 := vectorOfFn fun cell =>
  RationalFunction.sub ((partials.get cell).get 1) ((partials.get cell).get 0)

/-- Read the original real-coordinate environment from the same supplied Gaussian point. -/
@[expose] public def environment (point : Canonical) (component : Fin 2) : Rational :=
  if component.val = 0 then point.re else point.im

/-- Retain the genuine composed linear denominator before multiplication by the original map denominator. -/
private def imageDenominator (cell : Fin 2) : Sparse Rational 2 :=
  Sparse.add (Sparse.constant (1 + shift cell))
    (Sparse.mul (Sparse.constant (2 + shift cell)) (Sparse.atom 0))

/-- Exact canonical terms identify the original horizontal numerator without replacing its owner. -/
private theorem horizontal_numerator (cell : Fin 2) (point : Canonical) :
    ((forms.get cell).get 0).numerator.eval (environment point) = 0 := by
  have same : ((forms.get cell).get 0).numerator.terms = (Sparse.constant 0 : Sparse Rational 2).terms := by
    rcases cell_cases cell with rfl | rfl <;> decide
  exact (Sparse.eval_eq_of_terms_eq (environment point) same).trans (Sparse.eval_constant _ _)

/-- The actual vertical numerator retains the true third power arising from the original contraction. -/
private theorem vertical_numerator (cell : Fin 2) (point : Canonical) :
    ((forms.get cell).get 1).numerator.eval (environment point) = (1 + point.re) ^ 3 := by
  have same : ((forms.get cell).get 1).numerator.terms = (Sparse.pow denominator 3).terms := by
    rcases cell_cases cell with rfl | rfl <;> decide
  rewrite [Sparse.eval_eq_of_terms_eq (environment point) same, Sparse.eval_pow]
  dsimp only [denominator]
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
  rfl

/-- Both actual source denominators keep their original common contraction factors. -/
private theorem source_denominator (cell direction : Fin 2) (point : Canonical) :
    ((forms.get cell).get direction).denominator.eval (environment point) =
      (1 + point.re) ^ 2 * ((1 + shift cell) + (2 + shift cell) * point.re) := by
  have same : ((forms.get cell).get direction).denominator.terms =
      (Sparse.mul (Sparse.pow denominator 2) (imageDenominator cell)).terms := by
    rcases cell_cases cell with rfl | rfl <;> rcases cell_cases direction with rfl | rfl <;> decide
  rewrite [Sparse.eval_eq_of_terms_eq (environment point) same, Sparse.eval_mul, Sparse.eval_pow]
  dsimp only [denominator, imageDenominator]
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom,
    Sparse.eval_add, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom]
  rfl

/-- The selected horizontal numerator derivative vanishes in the original polynomial bank. -/
private theorem horizontal_partial (cell : Fin 2) (point : Canonical) :
    (((forms.get cell).get 0).numerator.derivative 1).eval (environment point) = 0 := by
  have same : (((forms.get cell).get 0).numerator.derivative 1).terms =
      (Sparse.constant 0 : Sparse Rational 2).terms := by
    rcases cell_cases cell with rfl | rfl <;> decide
  exact (Sparse.eval_eq_of_terms_eq (environment point) same).trans (Sparse.eval_constant _ _)

/-- The true selected vertical numerator derivative reads the derivative of the same retained third power. -/
private theorem vertical_partial (cell : Fin 2) (point : Canonical) :
    (((forms.get cell).get 1).numerator.derivative 0).eval (environment point) = 3 * (1 + point.re) ^ 2 := by
  have same : (((forms.get cell).get 1).numerator.derivative 0).terms =
      (Sparse.mul (Sparse.constant 3) (Sparse.pow denominator 2)).terms := by
    rcases cell_cases cell with rfl | rfl <;> decide
  rewrite [Sparse.eval_eq_of_terms_eq (environment point) same, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_pow]
  dsimp only [denominator]
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
  rfl

/-- The horizontal selected denominator derivative retains the original zero ordinate partial. -/
private theorem horizontal_denominator_partial (cell : Fin 2) (point : Canonical) :
    (((forms.get cell).get 0).denominator.derivative 1).eval (environment point) = 0 := by
  have same : (((forms.get cell).get 0).denominator.derivative 1).terms =
      (Sparse.constant 0 : Sparse Rational 2).terms := by
    rcases cell_cases cell with rfl | rfl <;> decide
  exact (Sparse.eval_eq_of_terms_eq (environment point) same).trans (Sparse.eval_constant _ _)

/-- The selected denominator partial is the actual product-rule polynomial of its original factors. -/
private theorem vertical_denominator_partial (cell : Fin 2) (point : Canonical) :
    (((forms.get cell).get 1).denominator.derivative 0).eval (environment point) =
      2 * (1 + point.re) * ((1 + shift cell) + (2 + shift cell) * point.re) +
        (1 + point.re) ^ 2 * (2 + shift cell) := by
  have same : (((forms.get cell).get 1).denominator.derivative 0).terms =
      (Sparse.add (Sparse.mul (Sparse.mul (Sparse.constant 2) denominator) (imageDenominator cell))
        (Sparse.mul (Sparse.pow denominator 2) (Sparse.constant (2 + shift cell)))).terms := by
    rcases cell_cases cell with rfl | rfl <;> decide
  rewrite [Sparse.eval_eq_of_terms_eq (environment point) same, Sparse.eval_add, Sparse.eval_mul,
    Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_pow, Sparse.eval_constant]
  dsimp only [denominator, imageDenominator]
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom,
    Sparse.eval_add, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom]
  rfl

/-- The original source box bounds the common map denominator away from zero. -/
private theorem linear_bounds (point : Canonical) (inside : box.Contains point) :
    1 ≤ 1 + point.re ∧ 1 + point.re ≤ 2 :=
  ⟨(show (1 : Rational) = 1 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl _) inside.1),
    (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) inside.2.1).trans_eq (by decide)⟩

/-- Both retained shifts have their true uniform nonnegative half-unit bound. -/
public theorem shift_bounds (cell : Fin 2) : 0 ≤ shift cell ∧ shift cell ≤ 1 / 2 := by
  rcases cell_cases cell with rfl | rfl <;> decide

/-- The composed linear denominator has a genuine common positive whole-box interval. -/
private theorem image_denominator_bounds (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    1 ≤ (1 + shift cell) + (2 + shift cell) * point.re ∧
      (1 + shift cell) + (2 + shift cell) * point.re ≤ 4 := by
  have shifted := shift_bounds cell
  have slope : 0 ≤ 2 + shift cell :=
    Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 2) shifted.1
  have first : 1 ≤ 1 + shift cell :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le (Arithmetic.add_le_add_direct (Basic.le_refl _) shifted.1)
  have second : 1 + shift cell ≤ (3 / 2 : Rational) :=
    (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) shifted.2).trans_eq (by decide)
  have third : (2 + shift cell) * point.re ≤ (5 / 2 : Rational) :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2.1 slope).trans
      ((show (2 + shift cell) * 1 = 2 + shift cell by ring1).trans_le
        ((Arithmetic.add_le_add_direct (Basic.le_refl (2 : Rational)) shifted.2).trans_eq (by decide)))
  refine ⟨?_, (Arithmetic.add_le_add_direct second third).trans_eq (by decide)⟩
  exact (show (1 : Rational) = 1 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct first (Arithmetic.mul_nonneg_direct slope inside.1))

/-- Retain the exact canonical squared denominator ceiling without recursive numeral evaluation. -/
public def denominatorSquareBound : Rational := Fraction.Cast.fromInt 256

/-- Retain the actual canonical numerator-square ceiling for the same cubic coefficient. -/
private def numeratorSquareBound : Rational := Fraction.Cast.fromInt 64

/-- Retain the exact canonical square ceiling for the true numerator partial. -/
private def numeratorPartialSquareBound : Rational := Fraction.Cast.fromInt 144

/-- Retain the exact canonical square ceiling for the true denominator partial. -/
private def denominatorPartialSquareBound : Rational := Fraction.Cast.fromInt 676

/-- Genuine raw coefficient and selected-partial bounds hold on the entire original source box. -/
private theorem raw_bounds (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    1 ≤ ((1 + point.re) ^ 2 * ((1 + shift cell) + (2 + shift cell) * point.re)) ^ 2 ∧
    ((1 + point.re) ^ 2 * ((1 + shift cell) + (2 + shift cell) * point.re)) ^ 2 ≤ denominatorSquareBound ∧
    ((1 + point.re) ^ 3) ^ 2 ≤ numeratorSquareBound ∧ (3 * (1 + point.re) ^ 2) ^ 2 ≤ numeratorPartialSquareBound ∧
    (2 * (1 + point.re) * ((1 + shift cell) + (2 + shift cell) * point.re) +
      (1 + point.re) ^ 2 * (2 + shift cell)) ^ 2 ≤ denominatorPartialSquareBound := by
  have linear := linear_bounds point inside
  have image := image_denominator_bounds cell point inside
  have nonnegative := (by decide : (0 : Rational) ≤ 1).trans linear.1
  have imageNonnegative := (by decide : (0 : Rational) ≤ 1).trans image.1
  have squareLower : 1 ≤ (1 + point.re) ^ 2 :=
    (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) linear.1 2)
  have squareUpper : (1 + point.re) ^ 2 ≤ 4 :=
    (Arithmetic.pow_le_pow_direct nonnegative linear.2 2).trans_eq (by decide)
  have denominatorLower : 1 ≤ (1 + point.re) ^ 2 * ((1 + shift cell) + (2 + shift cell) * point.re) :=
    (show (1 : Rational) = 1 * 1 by decide).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct squareLower (by decide : (0 : Rational) ≤ 1)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct image.1 (Arithmetic.sq_nonneg_direct _)))
  have denominatorUpper : (1 + point.re) ^ 2 * ((1 + shift cell) + (2 + shift cell) * point.re) ≤ 16 :=
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct squareUpper imageNonnegative).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct image.2 (by decide : (0 : Rational) ≤ 4))).trans_eq (by decide)
  have numeratorUpper : (1 + point.re) ^ 3 ≤ 8 :=
    (Arithmetic.pow_le_pow_direct nonnegative linear.2 3).trans_eq (by decide)
  have numeratorPartialNonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3)
    (Arithmetic.sq_nonneg_direct (1 + point.re))
  have numeratorPartialUpper : 3 * (1 + point.re) ^ 2 ≤ 12 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct squareUpper (by decide : (0 : Rational) ≤ 3)).trans_eq (by decide)
  have slopeNonnegative : 0 ≤ 2 + shift cell :=
    Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 2) (shift_bounds cell).1
  have slopeUpper : 2 + shift cell ≤ (5 / 2 : Rational) :=
    (Arithmetic.add_le_add_direct (Basic.le_refl (2 : Rational)) (shift_bounds cell).2).trans_eq (by decide)
  have productNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) nonnegative) imageNonnegative
  have productUpper : 2 * (1 + point.re) * ((1 + shift cell) + (2 + shift cell) * point.re) ≤ 16 :=
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct linear.2 (by decide : (0 : Rational) ≤ 2)) imageNonnegative).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct image.2 (by decide : (0 : Rational) ≤ 2 * 2))).trans_eq
          (by decide)
  have lastNonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (1 + point.re)) slopeNonnegative
  have lastUpper : (1 + point.re) ^ 2 * (2 + shift cell) ≤ 10 :=
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct squareUpper slopeNonnegative).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct slopeUpper (by decide : (0 : Rational) ≤ 4))).trans_eq (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) denominatorLower 2)
  · exact (Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1).trans denominatorLower)
      denominatorUpper 2).trans_eq (by decide)
  · exact (Arithmetic.pow_le_pow_direct (Arithmetic.pow_nonneg_direct nonnegative 3) numeratorUpper 2).trans_eq
      (by decide)
  · exact (Arithmetic.pow_le_pow_direct numeratorPartialNonnegative numeratorPartialUpper 2).trans_eq (by decide)
  · have partialLower : 0 ≤ 2 * (1 + point.re) *
          ((1 + shift cell) + (2 + shift cell) * point.re) + (1 + point.re) ^ 2 * (2 + shift cell) :=
        Arithmetic.add_le_add_direct productNonnegative lastNonnegative
    have partialUpper : 2 * (1 + point.re) *
          ((1 + shift cell) + (2 + shift cell) * point.re) + (1 + point.re) ^ 2 * (2 + shift cell) ≤ 16 + 10 :=
        Arithmetic.add_le_add_direct productUpper lastUpper
    have scalar : ((16 : Rational) + 10) ^ 2 = denominatorPartialSquareBound := by decide
    exact (Arithmetic.pow_le_pow_direct partialLower partialUpper 2).trans_eq scalar

/-- The same actual horizontal raw data retain the original zero ordinate partials. -/
public def firstData : VectorData Rational 5 :=
  .cons 1 (.cons denominatorSquareBound (.cons 0 (.cons 0 (.cons 0 .nil))))

/-- The true original vertical data pay the nonconstant numerator and denominator partials. -/
public def secondData : VectorData Rational 5 :=
  .cons 1 (.cons denominatorSquareBound (.cons numeratorSquareBound
    (.cons numeratorPartialSquareBound (.cons denominatorPartialSquareBound .nil))))

/-- Retain both genuine scalar bound banks in the original coefficient order. -/
public def data : VectorData (VectorData Rational 5) 2 := .cons firstData (.cons secondData .nil)

/-- Both actual contracted forms have genuine whole-box raw coefficient bounds and strict uniform clearance. -/
public theorem bounds (cell : Fin 2) : Family.ReciprocalBounds box (forms.get cell) data := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro point inside
    have actual := raw_bounds cell point inside
    change 1 ≤ ((forms.get cell).get 0).denominator.eval (environment point) ^ 2 ∧
      ((forms.get cell).get 0).denominator.eval (environment point) ^ 2 ≤ denominatorSquareBound ∧
      ((forms.get cell).get 0).numerator.eval (environment point) ^ 2 ≤ 0 ∧
      (((forms.get cell).get 0).numerator.derivative 1).eval (environment point) ^ 2 ≤ 0 ∧
      (((forms.get cell).get 0).denominator.derivative 1).eval (environment point) ^ 2 ≤ 0
    rewrite [source_denominator, horizontal_numerator, horizontal_partial, horizontal_denominator_partial]
    exact ⟨actual.1, actual.2.1, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro point inside
    have actual := raw_bounds cell point inside
    change 1 ≤ ((forms.get cell).get 1).denominator.eval (environment point) ^ 2 ∧
      ((forms.get cell).get 1).denominator.eval (environment point) ^ 2 ≤ denominatorSquareBound ∧
      ((forms.get cell).get 1).numerator.eval (environment point) ^ 2 ≤ numeratorSquareBound ∧
      (((forms.get cell).get 1).numerator.derivative 0).eval (environment point) ^ 2 ≤ numeratorPartialSquareBound ∧
      (((forms.get cell).get 1).denominator.derivative 0).eval (environment point) ^ 2 ≤ denominatorPartialSquareBound
    rewrite [source_denominator, vertical_numerator, vertical_partial, vertical_denominator_partial]
    exact actual

/-- Retain each original cell's common reciprocal parameter once outside all stage producers. -/
public def parameters : VectorData (VectorData (Sparse Rational 2) 2) 2 := vectorOfFn fun cell =>
  let parameter := Reciprocal.parameter ((forms.get cell).get 0) denominatorSquareBound
  .cons parameter (.cons parameter .nil)

/-- Materialize every original numerator factor once at its retained cell and coefficient position. -/
public def numerators : VectorData (VectorData (Sparse Rational 2) 2) 2 := vectorOfFn fun cell =>
  .cons (Reciprocal.scaledNumerator ((forms.get cell).get 0) denominatorSquareBound)
    (.cons (Reciprocal.scaledNumerator ((forms.get cell).get 1) denominatorSquareBound) .nil)

/-- Each parameter occurrence keeps the actual original denominator and raw upper bound. -/
public theorem parameter_eq (cell direction : Fin 2) : ((parameters.get cell).get direction) =
    Reciprocal.parameter ((forms.get cell).get direction) ((data.get direction).get 1) := by
  rcases cell_cases cell with rfl | rfl <;> rcases cell_cases direction with rfl | rfl <;> rfl

/-- Each numerator cache consumes the same actual original coefficient and upper-bound occurrence. -/
public theorem numerator_eq (cell direction : Fin 2) : ((numerators.get cell).get direction) =
    Reciprocal.scaledNumerator ((forms.get cell).get direction) ((data.get direction).get 1) := by
  rewrite [show numerators.get cell = _ from vectorOfFn_apply _ cell]
  rcases cell_cases direction with rfl | rfl <;> rfl

/-- Compute the genuine shared finite contraction block once from the uniform squared bounds. -/
public def block := Geometric.Contraction.block (firstData.get 0) (firstData.get 1)

/-- Each original cell stage shares one retained reciprocal prefix across both original coefficient factors. -/
public def tables (cell : Fin 2) (stage : Nat) : VectorData (Sparse Rational 2) 2 :=
  let summation := Sparse.Geometric.sum ((parameters.get cell).get 0) (block * (2 * stage + 2))
  .cons (Sparse.mul ((numerators.get cell).get 0) summation)
    (.cons (Sparse.mul ((numerators.get cell).get 1) summation) .nil)

/-- Read the horizontal table from its same original cell stage. -/
public def horizontal (cell : Fin 2) (stage : Nat) := (tables cell stage).get 0

/-- Read the vertical table from its same original cell stage. -/
public def vertical (cell : Fin 2) (stage : Nat) := (tables cell stage).get 1

/-- The original retained table supplies the actual horizontal coefficient at its same stage. -/
public theorem horizontal_table (cell : Fin 2) (stage : Nat) :
    (tables cell stage).get 0 = horizontal cell stage := (rfl)

/-- The original retained table supplies the actual vertical coefficient at its same stage. -/
public theorem vertical_table (cell : Fin 2) (stage : Nat) :
    (tables cell stage).get 1 = vertical cell stage := (rfl)

/-- Both actual coefficient families keep the exact original finite prefix and factor readbacks. -/
public theorem models (cell : Fin 2) : Family.ReciprocalModels (forms.get cell) data
    (parameters.get cell) (numerators.get cell) (parameter_eq cell) (numerator_eq cell)
    (horizontal cell) (vertical cell) := by
  constructor
  · intro stage
    rfl
  · intro stage
    have same : (parameters.get cell).get 1 = (parameters.get cell).get 0 := by
      rewrite [show parameters.get cell = _ from vectorOfFn_apply _ cell]
      rfl
    dsimp only [vertical, tables, Reciprocal.model, VectorData.get]
    rewrite [same]
    rfl

/-- Each genuine original boundary computes its table pair once before its four original side restrictions. -/
public def boundaries (cell : Fin 2) (stage : Nat) :
    PolynomialBoundary box (horizontal cell stage) (vertical cell stage) :=
  let original := tables cell stage
  PolynomialBoundary.ofPolynomials box (original.get 0) (original.get 1)

/-- The source cross partials retain the actual original coefficient derivative bank. -/
public theorem partials_eq (cell : Fin 2) : Family.CurlPartials (forms.get cell) (partials.get cell) := by
  rewrite [show partials.get cell = _ from vectorOfFn_apply _ cell]
  exact ⟨rfl, rfl⟩

/-- The original density expression retains the exact difference of its original two partials. -/
public theorem density_eq (cell : Fin 2) : densities.get cell =
    RationalFunction.sub ((partials.get cell).get 1) ((partials.get cell).get 0) := vectorOfFn_apply _ cell

/-- Genuine raw residuals derive each original boundary family's actual finite coherence. -/
public theorem coherent (cell : Fin 2) : Family.Coherent (boundaries cell) (Family.reciprocalProgramScale box data) :=
  Family.reciprocal_coherent (boundaries cell) (bounds cell) (models cell) (partials_eq cell)
    (densities.get cell) (density_eq cell)

/-- Construct both original area programs once from the same actual boundary families and derived payments. -/
@[expose] public def areaPrograms : VectorData CachedProgram 2 := vectorOfFn fun cell =>
  Family.program (boundaries cell) (Family.reciprocalProgramScale box data)
    (Family.reciprocalProgramScale_nonnegative (bounds cell)) (coherent cell)

/-- The selected original table and prepared program cache retain the same cell and stage.

The table is the actual original two-component coefficient bank. The
prepared cache has the original area program and supplied request as its
indices; its selected stage is exactly the saved table index.
-/
@[expose] public def SelectedSource (cell : Fin 2) (request : CertifiedProgram.Request) : Type :=
  (index : Nat) ×
    {table : VectorData (Sparse Rational 2) 2 // table = tables cell index} ×
    {prepared : CertifiedProgram.Program.Prepared (areaPrograms.get cell) request // prepared.index = index}

/-- Build the original selected table once and use it to construct the same prepared area-program stage.

The actual positive request starts after the original program's already
cached zero stage and selects an original later program index. One table feeds
all four original boundary restrictions and remains available for the selected
curl. The prepared cache is adopted with its original stage equality and
request payment; no second table or stage producer is executed.
-/
public def selectedSource (cell : Fin 2) (request : CertifiedProgram.Request)
    (_later : 0 < request.current) : SelectedSource cell request := by
  let program := areaPrograms.get cell
  let index := program.selectedIndex request
  let table := tables cell index
  let boundary : PolynomialBoundary box (horizontal cell index) (vertical cell index) :=
    PolynomialBoundary.ofPolynomials box (table.get 0) (table.get 1)
  let cache := boundary.cachedModel
  have same : cache = program.stage index := by
    change (boundaries cell index).cachedModel = (areaPrograms.get cell).stage index
    rewrite [show areaPrograms.get cell =
      Family.program (boundaries cell) (Family.reciprocalProgramScale box data)
        (Family.reciprocalProgramScale_nonnegative (bounds cell)) (coherent cell) from vectorOfFn_apply _ cell,
      Family.program_stage]
    exact (Family.stages_eq (boundaries cell) (boundaries cell 0).cachedModel rfl index).symm
  have fine : quarterRadius program.errorScale index < request.target :=
    Geometric.Search.firstQuarterBelow_accurate program.errorScale program.errorScale_nonneg
      request.current request.target request.positive
  let adopted := CertifiedProgram.Program.Prepared.ofCache program index cache same request.target request.positive fine
  let prepared : CertifiedProgram.Program.Prepared program request :=
    { index := index
      cache := adopted.cache
      radiusSq := adopted.radiusSq
      laws :=
        { index_eq := rfl
          index_ge := Geometric.Search.firstQuarterBelow_ge program.errorScale request.current request.target
          cache_eq := adopted.cache_eq
          radiusSq_eq := adopted.radiusSq_eq
          radiusSq_nonnegative := adopted.radiusSq_nonnegative
          radiusSq_accurate := adopted.radiusSq_accurate
          allowance_accurate := adopted.allowance_accurate
          center_bounded := adopted.center_bounded } }
  exact ⟨index, ⟨table, rfl⟩, ⟨prepared, rfl⟩⟩

/-- Each retained original program integrates its actual original rational curl with its derived residual. -/
private theorem integrates (cell : Fin 2) : Family.Integrates (boundaries cell)
    (fun point => (densities.get cell).eval (environment point)) (Family.reciprocalCurlScale data)
    (areaPrograms.get cell) :=
  Family.Integrates.ofProgram (boundaries cell) _ _ (Family.reciprocalCurlScale_nonnegative (bounds cell))
    (Family.reciprocalProgramScale box data) (Family.reciprocalProgramScale_nonnegative (bounds cell)) (coherent cell)
    (Family.reciprocalCurlScale_le_programScale (bounds cell)) (areaPrograms.get cell) (vectorOfFn_apply _ cell)
    (Family.reciprocal_curl_error_le (bounds cell) (models cell) (partials_eq cell)
      (densities.get cell) (density_eq cell))

/-- The actual original maps retain their own quotient numerators and unchanged ordinate. -/
public theorem map_value (cell : Fin 2) (point : Point Rational) :
    (maps.get cell).eval point =
      ⟨(shift cell + (1 + shift cell) * point.x) / (1 + point.x), point.y⟩ := by
  rewrite [show maps.get cell = _ from vectorOfFn_apply _ cell]
  apply Point.ext
  · change (Sparse.add (Sparse.constant (shift cell))
        (Sparse.mul (Sparse.constant (1 + shift cell)) (Sparse.atom 0))).eval (Point.environment point) /
      denominator.eval (Point.environment point) = _
    dsimp only [denominator]
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_constant,
      Sparse.eval_atom, Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
    rfl
  · exact RationalFunction.eval_coordinate _ _

/-- The original shifted quotient reads its genuine additive shift on the same nonzero denominator. -/
private theorem shifted_ratio (cell : Fin 2) (value : Rational) (nonzero : 1 + value ≠ 0) :
    (shift cell + (1 + shift cell) * value) / (1 + value) = shift cell + value / (1 + value) := by
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  calc
    _ = shift cell * (1 + value) + value := by ring1
    _ = shift cell * (1 + value) + (value / (1 + value)) * (1 + value) :=
      congrArg (fun last => shift cell * (1 + value) + last)
        (Fraction.Field.div_mul_cancel_of_ne value (1 + value) nonzero).symm
    _ = _ := by ring1

/-- Every original source point has actual nonzero map denominators on the entire retained box. -/
public theorem map_defined (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    (maps.get cell).Defined ⟨point.re, point.im⟩ := by
  rewrite [show maps.get cell = _ from vectorOfFn_apply _ cell]
  constructor
  · have positive := (by decide : (0 : Rational) < 1).trans_le (linear_bounds point inside).1
    change denominator.eval (environment point) ≠ 0
    dsimp only [denominator]
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
    exact positive.ne'
  · exact RationalFunction.defined_ofPolynomial _ _

/-- The actual retained abscissa Jacobian column has the original nonconstant quotient derivative. -/
private theorem jacobian_first (cell : Fin 2) (point : Canonical) :
    (((expressions.get cell).first.get 0).get 0).eval (environment point) = 1 / (1 + point.re) ^ 2 ∧
    (((expressions.get cell).first.get 0).get 1).eval (environment point) = 0 := by
  constructor
  · have top : (((expressions.get cell).first.get 0).get 0).numerator.terms =
        (Sparse.constant 1 : Sparse Rational 2).terms := by
      rcases cell_cases cell with rfl | rfl <;> decide
    have bottom : (((expressions.get cell).first.get 0).get 0).denominator.terms =
        (Sparse.pow denominator 2).terms := by
      rcases cell_cases cell with rfl | rfl <;> decide
    change _ / _ = (1 : Rational) / (1 + point.re) ^ 2
    rewrite [Sparse.eval_eq_of_terms_eq (environment point) top, Sparse.eval_constant,
      Sparse.eval_eq_of_terms_eq (environment point) bottom, Sparse.eval_pow]
    dsimp only [denominator]
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
    rfl
  · have zero : (((expressions.get cell).first.get 0).get 1).numerator.terms =
        (Sparse.constant 0 : Sparse Rational 2).terms := by
      rcases cell_cases cell with rfl | rfl <;> decide
    change _ / _ = (0 : Rational)
    rewrite [Sparse.eval_eq_of_terms_eq (environment point) zero, Sparse.eval_constant]
    exact Fraction.Field.zero_mul_direct _

/-- The actual second Jacobian column retains its zero abscissa and positive unit ordinate partials. -/
private theorem jacobian_second (cell : Fin 2) (point : Canonical) :
    (((expressions.get cell).first.get 1).get 0).eval (environment point) = 0 ∧
    (((expressions.get cell).first.get 1).get 1).eval (environment point) = 1 := by
  constructor
  · have zero : (((expressions.get cell).first.get 1).get 0).numerator.terms =
        (Sparse.constant 0 : Sparse Rational 2).terms := by
      rcases cell_cases cell with rfl | rfl <;> decide
    change _ / _ = (0 : Rational)
    rewrite [Sparse.eval_eq_of_terms_eq (environment point) zero, Sparse.eval_constant]
    exact Fraction.Field.zero_mul_direct _
  · have top : (((expressions.get cell).first.get 1).get 1).numerator.terms =
        (Sparse.constant 1 : Sparse Rational 2).terms := by
      rcases cell_cases cell with rfl | rfl <;> decide
    have bottom : (((expressions.get cell).first.get 1).get 1).denominator.terms =
        (Sparse.constant 1 : Sparse Rational 2).terms := by
      rcases cell_cases cell with rfl | rfl <;> decide
    change _ / _ = (1 : Rational)
    rewrite [Sparse.eval_eq_of_terms_eq (environment point) top, Sparse.eval_constant,
      Sparse.eval_eq_of_terms_eq (environment point) bottom, Sparse.eval_constant]
    decide

/-- The retained original determinant reads its actual positive varying rational unit. -/
public theorem determinant_value (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    (expressions.get cell).determinant.eval (environment point) = 1 / (1 + point.re) ^ 2 := by
  change (expressions.get cell).determinant.eval (Point.environment ⟨point.re, point.im⟩) = _
  rewrite [(expressions.get cell).determinant_eval ⟨point.re, point.im⟩ (map_defined cell point inside),
    (expressions.get cell).jacobian_eq]
  change (((expressions.get cell).first.get 0).get 0).eval (environment point) *
      (((expressions.get cell).first.get 1).get 1).eval (environment point) -
    (((expressions.get cell).first.get 1).get 0).eval (environment point) *
      (((expressions.get cell).first.get 0).get 1).eval (environment point) = _
  rewrite [(jacobian_first cell point).1, (jacobian_first cell point).2,
    (jacobian_second cell point).1, (jacobian_second cell point).2]
  ring1

/-- Both original maps have true positive Jacobian units throughout their whole retained source boxes. -/
public theorem determinant_positive (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    0 < (expressions.get cell).determinant.eval (Point.environment ⟨point.re, point.im⟩) := by
  change 0 < (expressions.get cell).determinant.eval (environment point)
  rewrite [determinant_value cell point inside]
  exact Field.div_pos_direct (by decide) (Arithmetic.pow_pos_direct
    ((by decide : (0 : Rational) < 1).trans_le (linear_bounds point inside).1) 2)

/-- The same original map denominator lies between one and two throughout its source box. -/
public theorem map_denominator_bounds (point : Point Rational) (inside : box.Contains ⟨point.x, point.y⟩) :
    1 ≤ 1 + point.x ∧ 1 + point.x ≤ 2 :=
  linear_bounds ⟨point.x, point.y⟩ inside

/-- The original abscissa denominator reads the same source affine factor. -/
public theorem map_denominator_value (cell : Fin 2) (point : Point Rational) :
    (maps.get cell).x.denominator.eval (Point.environment point) = 1 + point.x := by
  rewrite [show maps.get cell = _ from vectorOfFn_apply _ cell]
  change denominator.eval (environment ⟨point.x, point.y⟩) = _
  dsimp only [denominator]
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
  rfl

/-- The original map Jacobian reads its actual positive reciprocal-square factor on the source box. -/
public theorem map_determinant (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) :
    (expressions.get cell).determinant.eval (Point.environment point) = 1 / (1 + point.x) ^ 2 :=
  determinant_value cell ⟨point.x, point.y⟩ inside

/-- The original map and its positive Jacobian are admitted at every source-box point. -/
public theorem map_admitted (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) : (expressions.get cell).Admitted point :=
  ⟨map_defined cell ⟨point.x, point.y⟩ inside,
    (determinant_positive cell ⟨point.x, point.y⟩ inside).ne'⟩

/-- The genuine quotient of each original source abscissa remains in its actual half-unit image. -/
private theorem ratio_bounds (point : Canonical) (inside : box.Contains point) :
    0 ≤ point.re / (1 + point.re) ∧ point.re / (1 + point.re) ≤ 1 / 2 := by
  have positive := (by decide : (0 : Rational) < 1).trans_le (linear_bounds point inside).1
  refine ⟨Field.div_nonneg_direct inside.1 positive.le, (Field.div_le_iff_pos positive).mpr ?_⟩
  have half : (1 / 2 : Rational) * point.re ≤ 1 / 2 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2.1 (by decide : (0 : Rational) ≤ 1 / 2)).trans_eq
      (by decide)
  calc
    point.re = ((1 / 2 : Rational) + 1 / 2) * point.re :=
      (show point.re = 1 * point.re by ring1).trans
        (congrArg (fun scalar : Rational => scalar * point.re) (show (1 : Rational) = 1 / 2 + 1 / 2 by decide))
    _ = (1 / 2 : Rational) * point.re + (1 / 2 : Rational) * point.re := by ring1
    _ ≤ (1 / 2 : Rational) + (1 / 2 : Rational) * point.re :=
      Arithmetic.add_le_add_direct half (Basic.le_refl _)
    _ = _ := by ring1

/-- Each original image box retains its actual horizontal shift and common full ordinate interval. -/
@[expose] public def imageBox (cell : Fin 2) : Box :=
  ⟨shift cell, shift cell + 1 / 2, 0, 1,
    (show shift cell = shift cell + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide : (0 : Rational) ≤ 1 / 2)), by decide⟩

/-- The horizontal coordinate of an original map, evaluated at the supplied abscissa. -/
@[expose] public def mapAbscissa (cell : Fin 2) (value : Rational) : Rational :=
  ((maps.get cell).eval ⟨value, 0⟩).x

/-- The original map's horizontal coordinate has its actual shifted quotient on the source domain. -/
private theorem mapAbscissa_value (cell : Fin 2) (value : Rational) (nonnegative : 0 ≤ value) :
    mapAbscissa cell value = shift cell + value / (1 + value) := by
  have positive : 0 < 1 + value :=
    (show (0 : Rational) < 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative)
  change ((maps.get cell).eval ⟨value, 0⟩).x = _
  rewrite [map_value, shifted_ratio cell value positive.ne']
  rfl

/-- The first original map reads its unshifted rational abscissa on the source domain. -/
public theorem mapAbscissa_first (value : Rational) (nonnegative : 0 ≤ value) :
    mapAbscissa 0 value = value / (1 + value) := by
  have actual := mapAbscissa_value 0 value nonnegative
  change mapAbscissa 0 value = 0 + value / (1 + value) at actual
  exact actual.trans (by ring1)

/-- The second original map retains its half-unit horizontal shift on the source domain. -/
public theorem mapAbscissa_second (value : Rational) (nonnegative : 0 ≤ value) :
    mapAbscissa 1 value = 1 / 2 + value / (1 + value) := by
  have actual := mapAbscissa_value 1 value nonnegative
  exact actual

/-- Each original horizontal map is increasing on the nonnegative rational half-line. -/
public theorem mapAbscissa_mono (cell : Fin 2) (first last : Rational)
    (nonnegative : 0 ≤ first) (ordered : first ≤ last) : mapAbscissa cell first ≤ mapAbscissa cell last := by
  have lastNonnegative := nonnegative.trans ordered
  have firstPositive : 0 < 1 + first :=
    (show (0 : Rational) < 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative)
  have lastPositive : 0 < 1 + last :=
    (show (0 : Rational) < 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) lastNonnegative)
  have cross : first * (1 + last) ≤ last * (1 + first) :=
    (show first * (1 + last) = first + first * last by ring1).trans_le
      ((Arithmetic.add_le_add_direct ordered (Basic.le_refl _)).trans_eq (by ring1))
  have ratio := Field.div_le_div_of_cross firstPositive lastPositive cross
  rewrite [mapAbscissa_value cell first nonnegative, mapAbscissa_value cell last lastNonnegative]
  exact Arithmetic.add_le_add_direct (Basic.le_refl _) ratio

/-- The actual increasing image of a source refinement retains its original four endpoint values. -/
@[expose] public def imageSubbox (cell : Fin 2) (small : Box) (within : small.Refines box) : Box :=
  small.mapCoordinatesIncreasing (mapAbscissa cell) id
    (mapAbscissa_mono cell small.xLower small.xUpper (by
      have lower := within.1
      change 0 ≤ small.xLower at lower
      exact lower) small.x_valid) small.y_valid

/-- The actual image subbox reads its source endpoints in increasing coordinate order. -/
public theorem imageSubbox_coordinates (cell : Fin 2) (small : Box) (within : small.Refines box) :
    (imageSubbox cell small within).xLower = mapAbscissa cell small.xLower ∧
    (imageSubbox cell small within).xUpper = mapAbscissa cell small.xUpper ∧
    (imageSubbox cell small within).yLower = small.yLower ∧
    (imageSubbox cell small within).yUpper = small.yUpper := ⟨rfl, rfl, rfl, rfl⟩

/-- The endpoint difference of either original horizontal map is its positive rational secant times the source width. -/
public theorem mapAbscissa_difference (cell : Fin 2) (first last : Rational)
    (firstNonnegative : 0 ≤ first) (lastNonnegative : 0 ≤ last) :
    mapAbscissa cell last - mapAbscissa cell first =
      (last - first) / ((1 + first) * (1 + last)) := by
  have firstPositive : 0 < 1 + first :=
    (show (0 : Rational) < 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) firstNonnegative)
  have lastPositive : 0 < 1 + last :=
    (show (0 : Rational) < 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) lastNonnegative)
  rewrite [mapAbscissa_value cell first firstNonnegative, mapAbscissa_value cell last lastNonnegative]
  have difference : shift cell + last / (1 + last) - (shift cell + first / (1 + first)) =
      last / (1 + last) - first / (1 + first) := by ring1
  rewrite [difference, Fraction.Field.div_sub_div_direct _ _ _ _ lastPositive.ne' firstPositive.ne']
  apply Fraction.Field.div_eq_div_of_cross _ _ _ _
    (Fraction.Field.mul_ne_zero_direct lastPositive.ne' firstPositive.ne')
    (Fraction.Field.mul_ne_zero_direct firstPositive.ne' lastPositive.ne')
  ring1

/-- Strict source abscissa order gives strict order under either original horizontal map. -/
public theorem mapAbscissa_strict (cell : Fin 2) (first last : Rational)
    (nonnegative : 0 ≤ first) (ordered : first < last) : mapAbscissa cell first < mapAbscissa cell last := by
  have lastNonnegative := nonnegative.trans ordered.le
  have firstPositive : 0 < 1 + first :=
    (show (0 : Rational) < 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative)
  have lastPositive : 0 < 1 + last :=
    (show (0 : Rational) < 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) lastNonnegative)
  apply Arithmetic.lt_of_sub_pos_direct
  rewrite [mapAbscissa_difference cell first last nonnegative lastNonnegative]
  exact Field.div_pos_direct (Arithmetic.sub_pos_direct ordered) (Arithmetic.mul_pos_direct firstPositive lastPositive)

/-- An original horizontal map reflects weak order between nonnegative source abscissae. -/
public theorem mapAbscissa_reflects (cell : Fin 2) (first last : Rational)
    (lastNonnegative : 0 ≤ last)
    (ordered : mapAbscissa cell first ≤ mapAbscissa cell last) : first ≤ last := by
  by_cases result : first ≤ last
  · exact result
  · have strict : last < first := Arithmetic.lt_of_not_ge_direct result
    exact ((mapAbscissa_strict cell last first lastNonnegative strict).2 ordered).elim

/-- The endpoint secant of each original source refinement is strictly positive. -/
public theorem imageSubbox_secant_positive (small : Box) (within : small.Refines box) :
    0 < (1 : Rational) / ((1 + small.xLower) * (1 + small.xUpper)) := by
  have lower : 0 ≤ small.xLower := by
    have actual := within.1
    change 0 ≤ small.xLower at actual
    exact actual
  have upper := lower.trans small.x_valid
  have first : 0 < 1 + small.xLower :=
    (show (0 : Rational) < 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) lower)
  have last : 0 < 1 + small.xUpper :=
    (show (0 : Rational) < 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) upper)
  exact Field.div_pos_direct (by decide) (Arithmetic.mul_pos_direct first last)

/-- The original increasing image has exactly the original source content times its endpoint secant. -/
public theorem imageSubbox_content (cell : Fin 2) (small : Box) (within : small.Refines box) :
    Content.boxContent (imageSubbox cell small within) = Content.boxContent small *
      (1 / ((1 + small.xLower) * (1 + small.xUpper))) := by
  have lower : 0 ≤ small.xLower := by
    have actual := within.1
    change 0 ≤ small.xLower at actual
    exact actual
  have upper := lower.trans small.x_valid
  have difference := mapAbscissa_difference cell small.xLower small.xUpper lower upper
  change (mapAbscissa cell small.xUpper - mapAbscissa cell small.xLower) *
    (small.yUpper - small.yLower) = _
  rewrite [difference]
  dsimp only [Content.boxContent, widthX, widthY]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original map tables have the separated fractional coefficients used by their actual expressions. -/
private theorem map_fractional_tables (cell : Fin 2) :
    (maps.get cell).x.numerator = Sparse.add
      (Sparse.mul (Sparse.constant (1 + shift cell)) (Sparse.atom 0)) (Sparse.constant (shift cell)) ∧
    (maps.get cell).x.denominator = Sparse.add
      (Sparse.mul (Sparse.constant 1) (Sparse.atom 0)) (Sparse.constant 1) ∧
    (maps.get cell).y.denominator = Sparse.constant 1 ∧
    (maps.get cell).y.numerator = Sparse.add (Sparse.mul (Sparse.constant 1) (Sparse.atom 1)) (Sparse.constant 0) := by
  have first : (maps.get cell).x.numerator.terms = (Sparse.add
      (Sparse.mul (Sparse.constant (1 + shift cell)) (Sparse.atom 0)) (Sparse.constant (shift cell))).terms := by
    rcases cell_cases cell with rfl | rfl <;> decide
  have second : (maps.get cell).x.denominator.terms = (Sparse.add
      (Sparse.mul (Sparse.constant 1) (Sparse.atom 0)) (Sparse.constant 1)).terms := by
    rcases cell_cases cell with rfl | rfl <;> decide
  have third : (maps.get cell).y.denominator.terms = (Sparse.constant 1 : Sparse Rational 2).terms := by
    rcases cell_cases cell with rfl | rfl <;> decide
  have fourth : (maps.get cell).y.numerator.terms =
      (Sparse.add (Sparse.mul (Sparse.constant 1) (Sparse.atom 1)) (Sparse.constant 0) : Sparse Rational 2).terms := by
    rcases cell_cases cell with rfl | rfl <;> decide
  exact ⟨Sparse.ext (fun index => congrArg (Purelib.Polynomial.Multivariate.Terms.coefficient index) first),
    Sparse.ext (fun index => congrArg (Purelib.Polynomial.Multivariate.Terms.coefficient index) second),
    Sparse.ext (fun index => congrArg (Purelib.Polynomial.Multivariate.Terms.coefficient index) third),
    Sparse.ext (fun index => congrArg (Purelib.Polynomial.Multivariate.Terms.coefficient index) fourth)⟩

/-- The true secant differs from the actual Jacobian at an original point by at most twice the source width. -/
public theorem imageSubbox_secant_error (cell : Fin 2) (small : Box) (within : small.Refines box)
    (point : Canonical) (inside : small.Contains point) :
    -(2 * small.widthX) ≤ 1 / ((1 + small.xLower) * (1 + small.xUpper)) -
      (expressions.get cell).determinant.eval (Point.environment ⟨point.re, point.im⟩) ∧
    1 / ((1 + small.xLower) * (1 + small.xUpper)) -
      (expressions.get cell).determinant.eval (Point.environment ⟨point.re, point.im⟩) ≤ 2 * small.widthX := by
  have lower : 0 ≤ small.xLower := by
    have actual := within.1
    change 0 ≤ small.xLower at actual
    exact actual
  have floor : (1 : Rational) ≤ 1 * small.xLower + 1 :=
    (show (1 : Rational) = 1 * 0 + 1 by ring1).trans_le
      (Arithmetic.add_le_add_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct lower (by decide : (0 : Rational) ≤ 1)) 1)
  have tables := map_fractional_tables cell
  have determinantPositive : 0 < (1 + shift cell) * 1 - shift cell * 1 := by
    have same : (1 + shift cell) * 1 - shift cell * 1 = 1 := by ring1
    rewrite [same]
    decide
  have result := mapCoordinatesIncreasing_fractional_secant (map := maps.get cell)
    (1 + shift cell) (shift cell) 1 1 0 1 tables.1 tables.2.1 tables.2.2.1 tables.2.2.2
    (expressions.get cell) small point inside 1 (by decide) floor (by decide) determinantPositive (by decide)
  have scalar : (2 * (1 : Rational) * ((1 + shift cell) * 1 - shift cell * 1) * 1 / (1 * 1 * 1)) = 2 := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    have inverse : ((1 : Rational) * 1 * 1)⁻¹ = 1 := by decide
    rewrite [inverse]
    ring1
  have numerator : (1 : Rational) * ((1 + shift cell) * 1 - shift cell * 1) = 1 := by ring1
  rewrite [scalar, numerator] at result
  have first : (1 : Rational) * small.xLower + 1 = 1 + small.xLower := by ring1
  have last : (1 : Rational) * small.xUpper + 1 = 1 + small.xUpper := by ring1
  rewrite [first, last] at result
  exact result

/-- The secant defect squared is bounded using the same original subbox width and Jacobian point. -/
public theorem imageSubbox_secant_error_sq (cell : Fin 2) (small : Box) (within : small.Refines box)
    (point : Canonical) (inside : small.Contains point) :
    (1 / ((1 + small.xLower) * (1 + small.xUpper)) -
      (expressions.get cell).determinant.eval (Point.environment ⟨point.re, point.im⟩)) ^ 2 ≤
      (2 * small.widthX) ^ 2 := by
  have actual := imageSubbox_secant_error cell small within point inside
  exact Bounds.Square.sq_le_sq_of_bounds actual.1 actual.2

/-- Every point of a refining source subbox remains in the original map domain with positive Jacobian. -/
public theorem imageSubbox_admitted (cell : Fin 2) (small : Box) (within : small.Refines box)
    (point : Canonical) (inside : small.Contains point) :
    (expressions.get cell).Admitted ⟨point.re, point.im⟩ ∧
      0 < (expressions.get cell).determinant.eval (Point.environment ⟨point.re, point.im⟩) :=
  ⟨map_admitted cell ⟨point.re, point.im⟩ (within.contains inside),
    determinant_positive cell point (within.contains inside)⟩

/-- The original map sends each actual source-subbox point into its retained increasing image subbox. -/
public theorem imageSubbox_contains (cell : Fin 2) (small : Box) (within : small.Refines box)
    (point : Canonical) (inside : small.Contains point) :
    (imageSubbox cell small within).Contains
      ⟨((maps.get cell).eval ⟨point.re, point.im⟩).x, ((maps.get cell).eval ⟨point.re, point.im⟩).y⟩ := by
  have lower : 0 ≤ small.xLower := by
    have actual := within.1
    change 0 ≤ small.xLower at actual
    exact actual
  have pointNonnegative := lower.trans inside.1
  have pointPositive : 0 < 1 + point.re :=
    (show (0 : Rational) < 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) pointNonnegative)
  have mapped : ((maps.get cell).eval ⟨point.re, point.im⟩).x = mapAbscissa cell point.re := by
    rewrite [map_value, shifted_ratio cell point.re pointPositive.ne', mapAbscissa_value cell point.re pointNonnegative]
    rfl
  have ordinate : ((maps.get cell).eval ⟨point.re, point.im⟩).y = point.im := by
    rewrite [map_value]
    rfl
  change mapAbscissa cell small.xLower ≤ ((maps.get cell).eval ⟨point.re, point.im⟩).x ∧
    ((maps.get cell).eval ⟨point.re, point.im⟩).x ≤ mapAbscissa cell small.xUpper ∧
    small.yLower ≤ ((maps.get cell).eval ⟨point.re, point.im⟩).y ∧
    ((maps.get cell).eval ⟨point.re, point.im⟩).y ≤ small.yUpper
  rewrite [mapped, ordinate]
  exact ⟨mapAbscissa_mono cell _ _ lower inside.1,
    mapAbscissa_mono cell _ _ pointNonnegative inside.2.1, inside.2.2⟩

/-- The original image's horizontal width is at most the source width, and its vertical width is unchanged. -/
public theorem imageSubbox_width (cell : Fin 2) (small : Box) (within : small.Refines box) :
    (imageSubbox cell small within).widthX ≤ small.widthX ∧
      (imageSubbox cell small within).widthY = small.widthY := by
  have lower : 0 ≤ small.xLower := by
    have actual := within.1
    change 0 ≤ small.xLower at actual
    exact actual
  have upper := lower.trans small.x_valid
  have first : 1 ≤ 1 + small.xLower :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) lower)
  have last : 1 ≤ 1 + small.xUpper :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) upper)
  have product : 1 ≤ (1 + small.xLower) * (1 + small.xUpper) :=
    (show (1 : Rational) = 1 * 1 by ring1).trans_le
      (Arithmetic.mul_le_mul_direct first last (by decide) ((by decide : (0 : Rational) < 1).trans_le first).le)
  constructor
  · change mapAbscissa cell small.xUpper - mapAbscissa cell small.xLower ≤ small.widthX
    rewrite [mapAbscissa_difference cell small.xLower small.xUpper lower upper]
    exact Field.divide_le_self (Arithmetic.sub_nonneg_direct small.x_valid) product
  · rfl

/-- The actual source-box endpoints map to the retained original image-box endpoints. -/
public theorem imageBox_map_endpoints (cell : Fin 2) :
    (imageBox cell).xLower = mapAbscissa cell box.xLower ∧
    (imageBox cell).xUpper = mapAbscissa cell box.xUpper ∧
    (imageBox cell).yLower = box.yLower ∧ (imageBox cell).yUpper = box.yUpper := by
  rcases cell_cases cell with rfl | rfl <;> decide

/-- An actual source refinement maps inside the same original cell's image box. -/
public theorem imageSubbox_refines (cell : Fin 2) (small : Box) (within : small.Refines box) :
    (imageSubbox cell small within).Refines (imageBox cell) := by
  have root := imageBox_map_endpoints cell
  change (imageBox cell).xLower ≤ mapAbscissa cell small.xLower ∧
    mapAbscissa cell small.xUpper ≤ (imageBox cell).xUpper ∧
    (imageBox cell).yLower ≤ small.yLower ∧ small.yUpper ≤ (imageBox cell).yUpper
  rewrite [root.1, root.2.1, root.2.2.1, root.2.2.2]
  exact ⟨mapAbscissa_mono cell _ _ (by decide) within.1,
    mapAbscissa_mono cell _ _ (by
      have lower := within.1
      change 0 ≤ small.xLower at lower
      exact lower.trans small.x_valid) within.2.1, within.2.2⟩

/-- Each original image box starts at a nonnegative abscissa and has span three halves. -/
public theorem imageBox_geometry (cell : Fin 2) :
    0 ≤ (imageBox cell).xLower ∧
      (imageBox cell).widthX + (imageBox cell).widthY = 3 / 2 := by
  rcases cell_cases cell with rfl | rfl <;> decide

/-- The original two image boxes have their exact horizontal and vertical bounds. -/
public theorem imageBox_coordinates :
    (imageBox 0).xLower = 0 ∧ (imageBox 0).xUpper = 1 / 2 ∧
      (imageBox 0).yLower = 0 ∧ (imageBox 0).yUpper = 1 ∧
      (imageBox 1).xLower = 1 / 2 ∧ (imageBox 1).xUpper = 1 ∧
      (imageBox 1).yLower = 0 ∧ (imageBox 1).yUpper = 1 := by
  decide

/-- Every actual source point maps into its same retained original image box. -/
public theorem image_contains (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    (imageBox cell).Contains
      ⟨((maps.get cell).eval ⟨point.re, point.im⟩).x, ((maps.get cell).eval ⟨point.re, point.im⟩).y⟩ := by
  have positive := (by decide : (0 : Rational) < 1).trans_le (linear_bounds point inside).1
  rewrite [map_value, shifted_ratio cell point.re positive.ne']
  have ratio := ratio_bounds point inside
  exact ⟨(show shift cell = shift cell + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl _) ratio.1),
    Arithmetic.add_le_add_direct (Basic.le_refl _) ratio.2, inside.2.2⟩

/-- Each actual map image has nonnegative abscissa throughout its original source box. -/
public theorem map_image_nonnegative (cell : Fin 2) (point : Point Rational)
    (inside : box.Contains ⟨point.x, point.y⟩) : 0 ≤ ((maps.get cell).eval point).x :=
  (shift_bounds cell).1.trans (image_contains cell ⟨point.x, point.y⟩ inside).1

/-- The original target form has a genuine positive denominator on every actual map image. -/
public theorem target_defined (cell : Fin 2) (point : Canonical) (inside : box.Contains point)
    (component : Fin 2) : (targetForms.get component).Defined
      (Point.environment ((maps.get cell).eval ⟨point.re, point.im⟩)) := by
  rcases cell_cases component with rfl | rfl
  · exact RationalFunction.defined_ofPolynomial _ _
  · have image := image_contains cell point inside
    have nonnegative := (shift_bounds cell).1.trans image.1
    have positive : 0 < 1 + ((maps.get cell).eval ⟨point.re, point.im⟩).x :=
      (show (0 : Rational) < 1 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative)
    change denominator.eval (Point.environment ((maps.get cell).eval ⟨point.re, point.im⟩)) ≠ 0
    dsimp only [denominator]
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
    exact positive.ne'

/-- Every original target derivative bank entry retains its actual coefficient and direction. -/
public theorem target_original (direction component : Fin 2) :
    (targetPartials.get direction).get component = (targetForms.get component).derivative direction := by
  rcases cell_cases direction with rfl | rfl <;> rcases cell_cases component with rfl | rfl <;> rfl

/-- The actual retained composed coefficient bank has its original map/form ownership. -/
public theorem composed_original (cell : Fin 2) : ComposedForm (maps.get cell) targetForms (composed.get cell) := by
  rewrite [show composed.get cell = _ from vectorOfFn_apply _ cell]
  exact composeForm_original _ _

/-- The actual source form bank is the original cached contraction at that same map occurrence. -/
public theorem forms_original (cell : Fin 2) : forms.get cell =
    pullbackForm (expressions.get cell) (composed.get cell) := vectorOfFn_apply _ cell

/-- Both genuine original area programs retain their derived target-curl times signed-Jacobian meaning. -/
public theorem mapped_integrates (cell : Fin 2) : Family.Integrates (boundaries cell)
    (fun point => targetCurl.eval (Point.environment ((maps.get cell).eval ⟨point.re, point.im⟩)) *
      (expressions.get cell).determinant.eval (environment point)) (Family.reciprocalCurlScale data)
    (areaPrograms.get cell) := by
  have original := integrates cell
  have identity (point : Canonical) (inside : box.Contains point) :
      (densities.get cell).eval (environment point) =
        targetCurl.eval (Point.environment ((maps.get cell).eval ⟨point.re, point.im⟩)) *
          (expressions.get cell).determinant.eval (environment point) := by
    have first := (partials_eq cell).1
    have second := (partials_eq cell).2
    rewrite [forms_original cell] at first second
    exact pullbackForm_curl_eval (expressions.get cell) (composed_original cell) ⟨point.re, point.im⟩
      (map_defined cell point inside) (target_defined cell point inside) targetPartials target_original
      (partials.get cell) first second (densities.get cell) targetCurl (density_eq cell) rfl
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have paid := original.residual stage point inside
  rewrite [identity point inside] at paid
  exact paid

/-- The true rational inverse parameter is defined by the same original image displacement. -/
public def inversePoint (cell : Fin 2) (point : Canonical) : Canonical :=
  let displacement := point.re - shift cell
  ⟨displacement / (1 - displacement), point.im⟩

/-- Every original image abscissa has its actual bounded half-unit displacement. -/
private theorem image_displacement (cell : Fin 2) (point : Canonical)
    (inside : (imageBox cell).Contains point) :
    0 ≤ point.re - shift cell ∧ point.re - shift cell ≤ 1 / 2 :=
  ⟨Arithmetic.sub_nonneg_direct inside.1,
    (Arithmetic.sub_le_sub_right_direct
      (show point.re ≤ shift cell + 1 / 2 from inside.2.1) (shift cell)).trans_eq (by ring1)⟩

/-- The genuine inverse denominator has a common positive floor on the entire original image. -/
private theorem inverse_floor (cell : Fin 2) (point : Canonical) (inside : (imageBox cell).Contains point) :
    1 / 2 ≤ 1 - (point.re - shift cell) :=
  (show (1 / 2 : Rational) = 1 - 1 / 2 by decide).trans_le
    (Arithmetic.sub_le_sub_left_direct (image_displacement cell point inside).2 1)

/-- The actual computed rational inverse remains in the same retained source box. -/
public theorem inverse_contains (cell : Fin 2) (point : Canonical) (inside : (imageBox cell).Contains point) :
    box.Contains (inversePoint cell point) := by
  have displacement := image_displacement cell point inside
  have positive := (by decide : (0 : Rational) < 1 / 2).trans_le (inverse_floor cell point inside)
  change 0 ≤ (point.re - shift cell) / (1 - (point.re - shift cell)) ∧
    (point.re - shift cell) / (1 - (point.re - shift cell)) ≤ 1 ∧ 0 ≤ point.im ∧ point.im ≤ 1
  refine ⟨Field.div_nonneg_direct displacement.1 positive.le, (Field.div_le_iff_pos positive).mpr ?_, inside.2.2⟩
  have twice : 2 * (point.re - shift cell) ≤ (1 : Rational) :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct displacement.2 (by decide : (0 : Rational) ≤ 2)).trans_eq
      (by decide)
  exact (show point.re - shift cell = 2 * (point.re - shift cell) - (point.re - shift cell) by ring1).trans_le
    ((Arithmetic.sub_le_sub_right_direct twice (point.re - shift cell)).trans_eq (by ring1))

/-- Original nonzero inverse denominators justify the genuine rational inverse identity. -/
private theorem inverse_ratio (value : Rational) (first : 1 - value ≠ 0)
    (second : 1 + value / (1 - value) ≠ 0) : (value / (1 - value)) / (1 + value / (1 - value)) = value := by
  apply Fraction.Field.mul_right_cancel_of_ne second
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ second]
  apply Fraction.Field.mul_right_cancel_of_ne first
  have cancel := Fraction.Field.div_mul_cancel_of_ne value (1 - value) first
  calc
    _ = value := cancel
    _ = value * (1 - value) + value * value := by ring1
    _ = value * (1 - value) + value * ((value / (1 - value)) * (1 - value)) := by
      rewrite [cancel]
      rfl
    _ = _ := by ring1

/-- The actual original map of the computed inverse returns the supplied original image point. -/
public theorem inverse_image (cell : Fin 2) (point : Canonical) (inside : (imageBox cell).Contains point) :
    (maps.get cell).eval ⟨(inversePoint cell point).re, (inversePoint cell point).im⟩ = ⟨point.re, point.im⟩ := by
  have first := (by decide : (0 : Rational) < 1 / 2).trans_le (inverse_floor cell point inside)
  have sourceInside := inverse_contains cell point inside
  have positive := (by decide : (0 : Rational) < 1).trans_le (linear_bounds _ sourceInside).1
  rewrite [map_value, shifted_ratio cell _ positive.ne']
  apply Point.ext
  · change shift cell + ((point.re - shift cell) / (1 - (point.re - shift cell))) /
      (1 + (point.re - shift cell) / (1 - (point.re - shift cell))) = point.re
    rewrite [inverse_ratio (point.re - shift cell) first.ne' positive.ne']
    ring1
  · rfl

/-- The original inverse of a point in an actual increasing image subbox lies in its same source subbox. -/
public theorem inverse_subbox (cell : Fin 2) (small : Box) (within : small.Refines box)
    (point : Canonical) (inside : (imageSubbox cell small within).Contains point) :
    small.Contains (inversePoint cell point) := by
  have rootInside : (imageBox cell).Contains point := (imageSubbox_refines cell small within).contains inside
  have sourceInside := inverse_contains cell point rootInside
  have sourceNonnegative : 0 ≤ (inversePoint cell point).re := sourceInside.1
  have lowerNonnegative : 0 ≤ small.xLower := by
    have actual := within.1
    change 0 ≤ small.xLower at actual
    exact actual
  have upperNonnegative := lowerNonnegative.trans small.x_valid
  have mapped := congrArg Point.x (inverse_image cell point rootInside)
  have sourcePositive : 0 < 1 + (inversePoint cell point).re :=
    (show (0 : Rational) < 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) sourceNonnegative)
  rewrite [map_value, shifted_ratio cell _ sourcePositive.ne'] at mapped
  have mappedAbscissa : mapAbscissa cell (inversePoint cell point).re = point.re :=
    (mapAbscissa_value cell _ sourceNonnegative).trans mapped
  change mapAbscissa cell small.xLower ≤ point.re ∧ point.re ≤ mapAbscissa cell small.xUpper ∧
    small.yLower ≤ point.im ∧ point.im ≤ small.yUpper at inside
  refine ⟨mapAbscissa_reflects cell _ _ sourceNonnegative ?_,
    mapAbscissa_reflects cell _ _ upperNonnegative ?_, ?_, ?_⟩
  · exact inside.1.trans_eq mappedAbscissa.symm
  · exact mappedAbscissa.trans_le inside.2.1
  · exact inside.2.2.1
  · exact inside.2.2.2

/-- The coordinatewise maximum of the lower bounds of two actual boxes. -/
@[expose] public def overlapPoint (first last : Box) : Canonical :=
  ⟨max first.xLower last.xLower, max first.yLower last.yLower⟩

/-- Positive image/target overlap supplies the actual common image point and its original source preimage.

The point is the coordinatewise maximum of the two original lower bounds. Its
source preimage is the original rational inverse, and lies in the same source
subbox; the target membership and map identity use that same point.
-/
public theorem overlap_preimage (cell : Fin 2) (small target : Box) (within : small.Refines box)
    (positive : 0 < Geometry.Rectangle.Partition.PreparedRectangleOverlap.content
      (imageSubbox cell small within) target) :
    let point := overlapPoint (imageSubbox cell small within) target
    small.Contains (inversePoint cell point) ∧ target.Contains point ∧
      (maps.get cell).eval ⟨(inversePoint cell point).re, (inversePoint cell point).im⟩ =
        ⟨point.re, point.im⟩ := by
  let point := overlapPoint (imageSubbox cell small within) target
  have common := Geometry.Rectangle.Partition.PreparedRectangleOverlap.point_contains_of_positive
    (imageSubbox cell small within) target point ⟨rfl, rfl⟩ positive
  exact ⟨inverse_subbox cell small within point common.1, common.2,
    inverse_image cell point ((imageSubbox_refines cell small within).contains common.1)⟩

/-- Each original map genuinely covers its retained original image by the computed bounded rational inverse. -/
public theorem covers (cell : Fin 2) (point : Canonical) (inside : (imageBox cell).Contains point) :
    ∃ original : Canonical, box.Contains original ∧
      (maps.get cell).eval ⟨original.re, original.im⟩ = ⟨point.re, point.im⟩ :=
  ⟨inversePoint cell point, inverse_contains cell point inside, inverse_image cell point inside⟩

/-- Both retained original image boxes cover the original unit box, with an explicit bounded cell witness. -/
theorem covers_unit (point : Canonical) (inside : box.Contains point) :
    ∃ cell : Fin 2, ∃ original : Canonical, box.Contains original ∧
      (maps.get cell).eval ⟨original.re, original.im⟩ = ⟨point.re, point.im⟩ := by
  by_cases first : point.re ≤ 1 / 2
  · exact ⟨0, covers 0 point ⟨inside.1, first, inside.2.2⟩⟩
  · have right : (1 / 2 : Rational) ≤ point.re := (lt_of_not_ge first).le
    exact ⟨1, covers 1 point ⟨right, inside.2.1, inside.2.2⟩⟩

/-- The two original image boxes meet precisely along the retained shared ordinate side. -/
theorem image_intersection (point : Canonical)
    (first : (imageBox 0).Contains point) (second : (imageBox 1).Contains point) : point.re = 1 / 2 :=
  Basic.le_antisymm _ _ first.2.1 second.1

/-- The original target curl has the exact varying negative reciprocal-square reading. -/
public theorem target_curl_value (point : Point Rational) :
    targetCurl.eval (Point.environment point) = -(1 / (1 + point.x) ^ 2) := by
  have top : targetCurl.numerator.terms = (Sparse.constant (-1) : Sparse Rational 2).terms := by decide
  have bottom : targetCurl.denominator.terms = (Sparse.pow denominator 2).terms := by decide
  change targetCurl.numerator.eval _ / targetCurl.denominator.eval _ = _
  rewrite [Sparse.eval_eq_of_terms_eq (Point.environment point) top, Sparse.eval_constant,
    Sparse.eval_eq_of_terms_eq (Point.environment point) bottom, Sparse.eval_pow]
  dsimp only [denominator]
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
  change (-1 : Rational) / (1 + point.x) ^ 2 = -(1 / (1 + point.x) ^ 2)
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual original horizontal pullback coefficient vanishes with its own retained denominator. -/
private theorem horizontal_value (cell : Fin 2) (point : Canonical) :
    ((forms.get cell).get 0).eval (environment point) = 0 := by
  change ((forms.get cell).get 0).numerator.eval _ / ((forms.get cell).get 0).denominator.eval _ = _
  rewrite [horizontal_numerator]
  exact Fraction.Field.zero_mul_direct _

/-- The original vertical pullback reads its true reduced quotient on its genuine whole-box domain. -/
private theorem vertical_value (cell : Fin 2) (point : Canonical) (inside : box.Contains point) :
    ((forms.get cell).get 1).eval (environment point) =
      (1 + point.re) / ((1 + shift cell) + (2 + shift cell) * point.re) := by
  have linearPositive := (by decide : (0 : Rational) < 1).trans_le (linear_bounds point inside).1
  have imagePositive := (by decide : (0 : Rational) < 1).trans_le (image_denominator_bounds cell point inside).1
  have denominatorNonzero := Fraction.Field.mul_ne_zero_direct
    (Fraction.Field.pow_ne_zero_direct (1 + point.re) linearPositive.ne' 2) imagePositive.ne'
  change ((forms.get cell).get 1).numerator.eval _ / ((forms.get cell).get 1).denominator.eval _ = _
  rewrite [vertical_numerator, source_denominator]
  apply Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ denominatorNonzero]
  have cancel := Fraction.Field.div_mul_cancel_of_ne (1 + point.re)
    ((1 + shift cell) + (2 + shift cell) * point.re) imagePositive.ne'
  calc
    _ = (1 + point.re) ^ 2 * (1 + point.re) := by ring1
    _ = (1 + point.re) ^ 2 * ((1 + point.re) /
        ((1 + shift cell) + (2 + shift cell) * point.re) *
        ((1 + shift cell) + (2 + shift cell) * point.re)) :=
      congrArg (fun last => (1 + point.re) ^ 2 * last) cancel.symm
    _ = _ := by ring1

/-- Every original side index is one of its four actual ordered positions. -/
public theorem side_cases (side : Fin 4) : side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by
  have all : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  exact all side

/-- Each original cell retains four distinct source-quotient occurrences in its actual positive boundary order. -/
public def sourceExpressions : VectorData (VectorData RationalPolynomial 4) 2 := vectorOfFn fun cell =>
  .cons ⟨⟨[]⟩, ⟨[1]⟩⟩
    (.cons ⟨⟨[2]⟩, ⟨[3 + 2 * shift cell]⟩⟩
    (.cons ⟨⟨[0, 0]⟩, ⟨[1]⟩⟩
    (.cons ⟨⟨[-1]⟩, ⟨[1 + shift cell]⟩⟩ .nil)))

/-- Read each original source numerator from its actual stored coefficient list. -/
public theorem source_numerator (cell : Fin 2) (side : Fin 4) (time : Rational) :
    scalarEval time ((sourceExpressions.get cell).get side).numerator =
      ((.cons 0 (.cons 2 (.cons 0 (.cons (-1) .nil)))) : VectorData Rational 4).get side := by
  rewrite [show sourceExpressions.get cell = _ from vectorOfFn_apply _ cell]
  rcases side_cases side with rfl | rfl | rfl | rfl
  · rfl
  · change 2 + time * 0 = (2 : Rational)
    ring1
  · change 0 + time * (0 + time * 0) = (0 : Rational)
    ring1
  · change -1 + time * 0 = (-1 : Rational)
    ring1

/-- Read the independent original source denominators without replacing their stored quotients. -/
public theorem source_denominator_value (cell : Fin 2) (side : Fin 4) (time : Rational) :
    scalarEval time ((sourceExpressions.get cell).get side).denominator =
      ((.cons 1 (.cons (3 + 2 * shift cell) (.cons 1 (.cons (1 + shift cell) .nil)))) :
        VectorData Rational 4).get side := by
  rewrite [show sourceExpressions.get cell = _ from vectorOfFn_apply _ cell]
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change 1 + time * 0 = (1 : Rational)
    ring1
  · change (3 + 2 * shift cell) + time * 0 = 3 + 2 * shift cell
    ring1
  · change 1 + time * 0 = (1 : Rational)
    ring1
  · change (1 + shift cell) + time * 0 = 1 + shift cell
    ring1

/-- Every actual independent source has a genuine positive whole-unit denominator and numerator bound. -/
public theorem source_bounds (cell : Fin 2) (side : Fin 4) :
    RefinementProgram.RationalBounds ((sourceExpressions.get cell).get side) 1 4 4 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time _ _
  rewrite [source_numerator, source_denominator_value]
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- Materialize all eight actual independent rational source programs once from their stored quotient occurrences. -/
@[expose] public def programs : VectorData (VectorData RefinementProgram 4) 2 := vectorOfFn fun cell =>
  vectorOfFn fun side => RefinementProgram.ofRational ((sourceExpressions.get cell).get side) 1 4 4
    (source_bounds cell side)

/-- Each original bank lookup retains the exact original source quotient and its actual program factory. -/
public theorem programs_original (cell : Fin 2) (side : Fin 4) : (programs.get cell).get side =
    RefinementProgram.ofRational ((sourceExpressions.get cell).get side) 1 4 4 (source_bounds cell side) := by
  rewrite [show programs.get cell = _ from vectorOfFn_apply _ cell]
  exact vectorOfFn_apply _ side

/-- Read the original four boundary contractions with their genuine increasing and descending displacements. -/
@[expose] public def boundaryCoefficient (cell : Fin 2) (side : Fin 4) (time : Rational) : Canonical :=
  if side.val = 0 then bottomCoefficient box ((forms.get cell).get 0) time
  else if side.val = 1 then rightCoefficient box ((forms.get cell).get 1) time
  else if side.val = 2 then topCoefficient box ((forms.get cell).get 0) time
  else leftCoefficient box ((forms.get cell).get 1) time

/-- Every actual source quotient reads the true physical pulled coefficient on its original oriented box side. -/
public theorem source_physical (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((sourceExpressions.get cell).get side).eval ⟨time, 0⟩ = boundaryCoefficient cell side time := by
  have bounded := (source_bounds cell side).2.2 time lower upper
  have positive := (by decide : (0 : Rational) < 1).trans_le bounded.1
  rewrite [((sourceExpressions.get cell).get side).eval_scalar time positive.ne',
    source_numerator, source_denominator_value]
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change (⟨0 / 1, 0⟩ : Canonical) =
      ⟨(1 - 0) * ((forms.get cell).get 0).eval (environment ⟨0 + time * (1 - 0), 0⟩), 0⟩
    rewrite [horizontal_value]
    apply Canonical.ext
    · change (0 : Rational) * _ = (1 - 0) * 0
      ring1
    · rfl
  · change (⟨2 / (3 + 2 * shift cell), 0⟩ : Canonical) =
      ⟨(1 - 0) * ((forms.get cell).get 1).eval (environment ⟨1, 0 + time * (1 - 0)⟩), 0⟩
    have inside : box.Contains (⟨1, 0 + time * (1 - 0)⟩ : Canonical) := by
      change (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1 ∧
        0 ≤ 0 + time * (1 - 0) ∧ 0 + time * (1 - 0) ≤ 1
      rewrite [show (0 : Rational) + time * (1 - 0) = time by ring1]
      exact ⟨by decide, by decide, lower, upper⟩
    rewrite [vertical_value cell _ inside,
      show ((1 : Rational) + shift cell) + (2 + shift cell) * 1 = 3 + 2 * shift cell by ring1]
    apply Canonical.ext
    · change (2 : Rational) * _ = (1 - 0) * ((1 + 1) * _)
      ring1
    · rfl
  · change (⟨0 / 1, 0⟩ : Canonical) =
      ⟨(0 - 1) * ((forms.get cell).get 0).eval (environment ⟨1 + time * (0 - 1), 1⟩), 0⟩
    rewrite [horizontal_value]
    apply Canonical.ext
    · change (0 : Rational) * _ = (0 - 1) * 0
      ring1
    · rfl
  · change (⟨-1 / (1 + shift cell), 0⟩ : Canonical) =
      ⟨(0 - 1) * ((forms.get cell).get 1).eval (environment ⟨0, 1 + time * (0 - 1)⟩), 0⟩
    have same : 1 + time * ((0 : Rational) - 1) = 1 - time := by ring1
    have inside : box.Contains (⟨0, 1 + time * (0 - 1)⟩ : Canonical) := by
      rewrite [same]
      change (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 ∧ 0 ≤ 1 - time ∧ 1 - time ≤ 1
      exact ⟨by decide, by decide, Arithmetic.sub_nonneg_direct upper,
        (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)⟩
    rewrite [vertical_value cell _ inside,
      show ((1 : Rational) + shift cell) + (2 + shift cell) * 0 = 1 + shift cell by ring1]
    apply Canonical.ext
    · change (-1 : Rational) * _ = (0 - 1) * ((1 + 0) * _)
      ring1
    · rfl

/-- Genuine rational source admissions keep each independent original program and original oriented box coefficient. -/
public theorem side_admitted (cell : Fin 2) (side : Fin 4) :
    ((programs.get cell).get side).Admits (boundaryCoefficient cell side) := by
  rewrite [programs_original cell side]
  exact (RefinementProgram.ofRational_admits ((sourceExpressions.get cell).get side) 1 4 4
    (source_bounds cell side)).congr (source_physical cell side)

/-- Retain the four actual normalized side maps in positive unit-box boundary order. -/
@[expose] public def parameterMaps : VectorData RationalMap 4 :=
  .cons ⟨RationalFunction.coordinate 0, RationalFunction.constant 0⟩
    (.cons ⟨RationalFunction.constant 1, RationalFunction.coordinate 0⟩
    (.cons ⟨RationalFunction.ofPolynomial (Sparse.sub (Sparse.constant 1) (Sparse.atom 0)),
      RationalFunction.constant 1⟩
    (.cons ⟨RationalFunction.constant 0,
      RationalFunction.ofPolynomial (Sparse.sub (Sparse.constant 1) (Sparse.atom 0))⟩ .nil)))

/-- The actual source side points retain both increasing and descending original coordinates. -/
@[expose] public def sourcePoints (time : Rational) : VectorData (Point Rational) 4 :=
  .cons ⟨time, 0⟩ (.cons ⟨1, time⟩ (.cons ⟨1 - time, 1⟩ (.cons ⟨0, 1 - time⟩ .nil)))

/-- Every original source side parameter map reads its actual original physical source point. -/
public theorem parameter_value (side : Fin 4) (time : Rational) :
    (parameterMaps.get side).eval ⟨time, 0⟩ = (sourcePoints time).get side := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> apply Point.ext <;>
    dsimp only [parameterMaps, sourcePoints, VectorData.get, RationalMap.eval, RationalFunction.coordinate,
      RationalFunction.constant] <;>
    simp only [-eq_self, -iff_self, eval_ofPolynomial, Sparse.eval_sub, Sparse.eval_constant,
      Sparse.eval_atom, Point.environment_zero] <;> rfl

/-- The original source parameter maps have no denominator obstruction anywhere. -/
public theorem parameter_defined (side : Fin 4) (time : Rational) :
    (parameterMaps.get side).Defined ⟨time, 0⟩ := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;>
    constructor <;> exact RationalFunction.defined_ofPolynomial _ _

/-- Every actual source side remains in the retained whole unit box at its true unit parameter. -/
public theorem source_inside (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    box.Contains ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩ := by
  have complementLower := Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change 0 ≤ time ∧ time ≤ 1 ∧ (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1
    exact ⟨lower, upper, by decide, by decide⟩
  · change (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1 ∧ 0 ≤ time ∧ time ≤ 1
    exact ⟨by decide, by decide, lower, upper⟩
  · change 0 ≤ 1 - time ∧ 1 - time ≤ 1 ∧ (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1
    exact ⟨complementLower, complementUpper, by decide, by decide⟩
  · change (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 ∧ 0 ≤ 1 - time ∧ 1 - time ≤ 1
    exact ⟨by decide, by decide, complementLower, complementUpper⟩

/-- Materialize all eight actual map-composition occurrences once over the same original cell and side indices. -/
@[expose] public def sideMaps : VectorData (VectorData RationalMap 4) 2 := vectorOfFn fun cell =>
  vectorOfFn fun side => (maps.get cell).compose (parameterMaps.get side)

/-- Each retained actual side map has its original map and parameter-map provenance. -/
public theorem sideMaps_original (cell : Fin 2) (side : Fin 4) :
    (sideMaps.get cell).get side = (maps.get cell).compose (parameterMaps.get side) := by
  rewrite [show sideMaps.get cell = _ from vectorOfFn_apply _ cell]
  exact vectorOfFn_apply _ side

/-- The same composed map denominator domains hold on every actual full side occurrence. -/
public theorem side_defined (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : ((sideMaps.get cell).get side).Defined ⟨time, 0⟩ := by
  rewrite [sideMaps_original cell side]
  apply RationalMap.compose_defined _ _ _ (parameter_defined side time)
  rewrite [parameter_value side time]
  exact map_defined cell ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩
    (source_inside side time lower upper)

/-- Retain every original horizontal-restriction construction bank once at its original map occurrence. -/
@[expose] public def sideCurves : DependentVector (fun cell => DependentVector
    (fun side => Horizontal ((sideMaps.get cell).get side) 0)) :=
  .ofFn fun cell => .ofFn fun side => Horizontal.ofMap ((sideMaps.get cell).get side) 0

/-- Read the same actual stored rational curves into their original ordered occurrence bank. -/
@[expose] public def curves : VectorData (VectorData RationalCurve 4) 2 := vectorOfFn fun cell =>
  vectorOfFn fun side => ((sideCurves.get cell).get side).curve

/-- Each curve occurrence reads the exact original stored restriction cache. -/
public theorem curves_original (cell : Fin 2) (side : Fin 4) :
    (curves.get cell).get side = ((sideCurves.get cell).get side).curve := by
  rewrite [show curves.get cell = _ from vectorOfFn_apply _ cell]
  exact vectorOfFn_apply _ side

/-- Cache the original first and second expression banks of all eight actual side-map occurrences once. -/
public def sideExpressions : DependentVector (fun cell => DependentVector
    (fun side => Expressions ((sideMaps.get cell).get side))) :=
  .ofFn fun cell => .ofFn fun side => Expressions.ofMap ((sideMaps.get cell).get side)

/-- Retain each original genuine quotient differential once at the same original curve occurrence. -/
@[expose] public def differentials : Family.SourceComparison.Differentials curves :=
  .ofFn fun cell => .ofFn fun side => RationalCurve.Differential.ofCurve ((curves.get cell).get side)

/-- Every actual retained side curve has its genuine original denominator domain on the whole unit interval. -/
public theorem curve_defined (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : ((curves.get cell).get side).denominatorAt time ≠ 0 := by
  rewrite [curves_original cell side]
  exact ((sideCurves.get cell).get side).defined time (side_defined cell side time lower upper)

/-- Materialize the eight actual quotient-rule tangent curves from the same original supplied side differentials. -/
@[expose] public def tangentCurves : VectorData (VectorData RationalCurve 4) 2 := vectorOfFn fun cell =>
  vectorOfFn fun side => ((differentials.get cell).get side).tangentCurve

/-- Each retained tangent curve adopts the same original numerator and denominator derivative tables. -/
public theorem tangentCurves_original (cell : Fin 2) (side : Fin 4) :
    (tangentCurves.get cell).get side = ((differentials.get cell).get side).tangentCurve := by
  rewrite [show tangentCurves.get cell = _ from vectorOfFn_apply _ cell]
  exact vectorOfFn_apply _ side

/-- Every actual tangent-curve point is the genuine physical derivative of its same original mapped side. -/
public theorem tangent_curve_point (cell : Fin 2) (side : Fin 4) (time : Rational) :
    ((tangentCurves.get cell).get side).point time = ((differentials.get cell).get side).tangent time := by
  rewrite [tangentCurves_original]
  exact RationalCurve.Differential.tangentCurve_point _ _

/-- All original full-side denominator witnesses give genuine domains for the corresponding retained tangent curves. -/
public theorem tangent_curve_defined (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : ((tangentCurves.get cell).get side).denominatorAt time ≠ 0 := by
  rewrite [tangentCurves_original]
  exact RationalCurve.Differential.tangentCurve_defined _ _ (curve_defined cell side time lower upper)

/-- The original quotient curve reads its genuine original map image at the actual source-side point. -/
public theorem side_point (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((curves.get cell).get side).point time =
      ⟨((maps.get cell).eval ((sourcePoints time).get side)).x,
        ((maps.get cell).eval ((sourcePoints time).get side)).y⟩ := by
  have imageDomain : (maps.get cell).Defined ((parameterMaps.get side).eval ⟨time, 0⟩) := by
    rewrite [parameter_value side time]
    exact map_defined cell _ (source_inside side time lower upper)
  have image := RationalMap.compose_eval (maps.get cell) (parameterMaps.get side) ⟨time, 0⟩
    (parameter_defined side time) imageDomain
  rewrite [parameter_value side time] at image
  have same := congrArg (fun original : RationalMap => original.eval ⟨time, 0⟩) (sideMaps_original cell side)
  rewrite [curves_original cell side]
  exact (((sideCurves.get cell).get side).point time (side_defined cell side time lower upper)).trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical)) (same.trans image))

/-- The same retained original curve differential reads the supplied side-map first bank. -/
private theorem side_tangent (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((differentials.get cell).get side).tangent time =
      ⟨((((sideExpressions.get cell).get side).first.get 0).get 0).eval (Point.environment ⟨time, 0⟩),
        ((((sideExpressions.get cell).get side).first.get 0).get 1).eval (Point.environment ⟨time, 0⟩)⟩ := by
  have original := ((sideCurves.get cell).get side).tangent
    (((differentials.get cell).get side).cast (curves_original cell side))
    ((sideExpressions.get cell).get side) time (side_defined cell side time lower upper)
  rewrite [RationalCurve.Differential.cast_tangent] at original
  exact original

/-- Each original ordinate tangent has its genuine increasing, constant or descending side reading. -/
public theorem side_tangent_imaginary (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (((differentials.get cell).get side).tangent time).im =
      ((.cons 0 (.cons 1 (.cons 0 (.cons (-1) .nil)))) : VectorData Rational 4).get side := by
  rewrite [side_tangent cell side time lower upper]
  change ((((sideExpressions.get cell).get side).first.get 0).get 1).eval (Point.environment ⟨time, 0⟩) = _
  have top : ((((sideExpressions.get cell).get side).first.get 0).get 1).numerator.terms =
      (Sparse.constant (((.cons 0 (.cons 1 (.cons 0 (.cons (-1) .nil)))) :
        VectorData Rational 4).get side)).terms := by
    rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide
  have bottom : ((((sideExpressions.get cell).get side).first.get 0).get 1).denominator.terms =
      (Sparse.constant 1 : Sparse Rational 2).terms := by
    rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide
  change _ / _ = _
  rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) top, Sparse.eval_constant,
    Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) bottom, Sparse.eval_constant,
    Fraction.Field.div_eq_mul_inv_direct]
  rewrite [show (1 : Rational)⁻¹ = 1 by decide]
  ring1

/-- Retain the actual affine denominator of each original oriented side's abscissa coordinate. -/
private def tangentDenominator (side : Fin 4) : Sparse Rational 2 :=
  if side.val = 0 then Sparse.add (Sparse.constant 1) (Sparse.atom 0)
  else if side.val = 1 then Sparse.constant 2
  else if side.val = 2 then Sparse.sub (Sparse.constant 2) (Sparse.atom 0)
  else Sparse.constant 1

/-- The actual original abscissa tangent numerator retains its increasing, zero or decreasing scalar. -/
private theorem tangent_numerator (cell : Fin 2) (side : Fin 4) :
    ((((sideExpressions.get cell).get side).first.get 0).get 0).numerator.terms =
      (Sparse.constant (((.cons 1 (.cons 0 (.cons (-1) (.cons 0 .nil)))) :
        VectorData Rational 4).get side)).terms := by
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The genuine original abscissa tangent denominator is the square of its same retained affine side denominator. -/
private theorem tangent_denominator (cell : Fin 2) (side : Fin 4) :
    ((((sideExpressions.get cell).get side).first.get 0).get 0).denominator.terms =
      (Sparse.pow (tangentDenominator side) 2).terms := by
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- Every original mapped side has its actual increasing, vertical or descending horizontal velocity. -/
public theorem side_tangent_real (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (((differentials.get cell).get side).tangent time).re =
      (((.cons (1 / (1 + time) ^ 2) (.cons 0 (.cons (-1 / (2 - time) ^ 2) (.cons 0 .nil)))) :
        VectorData Rational 4).get side) := by
  rewrite [side_tangent cell side time lower upper]
  change ((((sideExpressions.get cell).get side).first.get 0).get 0).eval (Point.environment ⟨time, 0⟩) = _
  change _ / _ = _
  rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) (tangent_numerator cell side),
    Sparse.eval_constant, Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩)
      (tangent_denominator cell side), Sparse.eval_pow]
  have denominatorReading : (tangentDenominator side).eval (Point.environment ⟨time, 0⟩) =
      (((.cons (1 + time) (.cons 2 (.cons (2 - time) (.cons 1 .nil)))) : VectorData Rational 4).get side) := by
    rcases side_cases side with rfl | rfl | rfl | rfl
    · rewrite [tangentDenominator, ite_eq_left (by decide : (0 : Fin 4).val = 0), Sparse.eval_add,
        Sparse.eval_constant, Sparse.eval_atom]
      rfl
    · rewrite [tangentDenominator, ite_eq_right (by decide : (1 : Fin 4).val ≠ 0),
        ite_eq_left (by decide : (1 : Fin 4).val = 1), Sparse.eval_constant]
      rfl
    · rewrite [tangentDenominator, ite_eq_right (by decide : (2 : Fin 4).val ≠ 0),
        ite_eq_right (by decide : (2 : Fin 4).val ≠ 1), ite_eq_left (by decide : (2 : Fin 4).val = 2),
        Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom]
      rfl
    · rewrite [tangentDenominator, ite_eq_right (by decide : (3 : Fin 4).val ≠ 0),
        ite_eq_right (by decide : (3 : Fin 4).val ≠ 1), ite_eq_right (by decide : (3 : Fin 4).val ≠ 2),
        Sparse.eval_constant]
      rfl
  rewrite [denominatorReading]
  rcases side_cases side with rfl | rfl | rfl | rfl
  · rfl
  · exact Fraction.Field.zero_mul_direct _
  · rfl
  · exact Fraction.Field.zero_mul_direct _

/-- Both actual varying horizontal side speeds are strictly positive on the original unit interval. -/
private theorem horizontal_speeds_positive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < 1 / (1 + time) ^ 2 ∧ 0 < 1 / (2 - time) ^ 2 := by
  have first : 0 < 1 + time := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) lower
  have last : 0 < 2 - time := (by decide : (0 : Rational) < 1).trans_le
    ((show (1 : Rational) = 2 - 1 by decide).trans_le (Arithmetic.sub_le_sub_left_direct upper 2))
  exact ⟨Field.div_pos_direct (by decide) (Arithmetic.pow_pos_direct first 2),
    Field.div_pos_direct (by decide) (Arithmetic.pow_pos_direct last 2)⟩

/-- Every genuine original physical side tangent is nonzero throughout its full retained domain. -/
public theorem side_tangent_nonzero (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : ((differentials.get cell).get side).tangent time ≠ 0 := by
  intro zero
  have real := congrArg Canonical.re zero
  have imaginary := congrArg Canonical.im zero
  rewrite [side_tangent_real cell side time lower upper] at real
  rewrite [side_tangent_imaginary cell side time lower upper] at imaginary
  have speeds := horizontal_speeds_positive time lower upper
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact speeds.1.ne' real
  · exact (show (1 : Rational) ≠ 0 by decide) imaginary
  · have negative : 0 < -((-1 : Rational) / (2 - time) ^ 2) := by
      have scalar : -((-1 : Rational) / (2 - time) ^ 2) = 1 / (2 - time) ^ 2 := by
        change -((-1 : Rational) * _) = 1 * _
        ring1
      exact scalar.symm ▸ speeds.2
    have scalar := congrArg Neg.neg real
    exact negative.ne' (scalar.trans (show -(0 : Rational) = 0 by decide))
  · exact (show (-1 : Rational) ≠ 0 by decide) imaginary

/-- The same original zero-excluding physical tangent witnesses apply to all eight retained tangent curves. -/
public theorem tangent_curve_nonzero (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : ((tangentCurves.get cell).get side).point time ≠ 0 := by
  rewrite [tangent_curve_point]
  exact side_tangent_nonzero cell side time lower upper

/-- Retain each actual tangent curve's own derivative and denominator-cleared polynomial preparation once. -/
@[expose] public def tangentPreparations : DependentVector (fun cell => DependentVector
    (fun side => RationalCurve.Turning.Prepared ((tangentCurves.get cell).get side) 0 1)) :=
  .ofFn fun cell => .ofFn fun side => RationalCurve.Turning.Prepared.ofCurve ((tangentCurves.get cell).get side) 0 1

/-- The same retained tangent-curve and acceleration tables lie on one genuine coordinate axis.

The denominator and its retained derivative are real. Both the original
numerator and its actual cached derivative have the same zero coordinate;
these are finite coefficient identities, independent of any turning claim.
-/
public theorem tangent_axis_tables (cell : Fin 2) (side : Fin 4) :
    (Components.imagPart ((tangentCurves.get cell).get side).denominator).isZero = true ∧
      (Components.imagPart ((tangentPreparations.get cell).get side).differential.denominatorDerivative).isZero = true ∧
      (((Components.imagPart ((tangentCurves.get cell).get side).numerator).isZero = true ∧
          (Components.imagPart ((tangentPreparations.get cell).get side).differential.numeratorDerivative).isZero =
            true) ∨
        ((Components.realPart ((tangentCurves.get cell).get side).numerator).isZero = true ∧
          (Components.realPart ((tangentPreparations.get cell).get side).differential.numeratorDerivative).isZero =
            true)) := by
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- An actual real-coordinate quotient preserves the zero imaginary coordinate of its supplied numerator. -/
private theorem quotient_imaginary_zero (numerator denominator : Canonical)
    (numeratorAxis : numerator.im = 0) (denominatorAxis : denominator.im = 0) :
    (numerator / denominator).im = 0 := by
  change numerator.re * (-denominator.im / Canonical.normSq denominator) +
    numerator.im * (denominator.re / Canonical.normSq denominator) = 0
  rewrite [numeratorAxis, denominatorAxis, show -(0 : Rational) = 0 by decide,
    Fraction.Field.zero_div_direct]
  ring1

/-- An actual real-denominator quotient preserves the zero real coordinate of its supplied numerator. -/
private theorem quotient_real_zero (numerator denominator : Canonical)
    (numeratorAxis : numerator.re = 0) (denominatorAxis : denominator.im = 0) :
    (numerator / denominator).re = 0 := by
  change numerator.re * (denominator.re / Canonical.normSq denominator) -
    numerator.im * (-denominator.im / Canonical.normSq denominator) = 0
  rewrite [numeratorAxis, denominatorAxis, show -(0 : Rational) = 0 by decide,
    Fraction.Field.zero_div_direct]
  ring1

/-- Each original physical side tangent has zero ordinary angular coefficient with its same retained acceleration.

The actual quotient-rule acceleration consumes the derivative bank already
retained by the tangent preparation. Its zero alternating coordinate product
is derived from the original coefficient tables, with no assumed source or
turning equality and no new derivative construction.
-/
public theorem tangent_ordinary_eta (cell : Fin 2) (side : Fin 4) (time : Rational) :
    Turn.Differential.eta
      (⟨(((tangentCurves.get cell).get side).point time).re,
        (((tangentCurves.get cell).get side).point time).im⟩ : Pair Rational 1)
      ⟨((((tangentPreparations.get cell).get side).differential.tangent time)).re,
        ((((tangentPreparations.get cell).get side).differential.tangent time)).im⟩ = 0 := by
  have tables := tangent_axis_tables cell side
  have imaginary (polynomial : DensePolynomial Canonical)
      (zero : (Components.imagPart polynomial).isZero = true) :
      (polynomial.eval (Cast.Path.ofCoordinate time)).im = 0 :=
    (Components.eval_imagPart polynomial time).symm.trans (DensePolynomial.eval_eq_zero_of_isZero zero time)
  have real (polynomial : DensePolynomial Canonical)
      (zero : (Components.realPart polynomial).isZero = true) :
      (polynomial.eval (Cast.Path.ofCoordinate time)).re = 0 :=
    (Components.eval_realPart polynomial time).symm.trans (DensePolynomial.eval_eq_zero_of_isZero zero time)
  have denominatorAxis : (((tangentCurves.get cell).get side).denominatorAt time).im = 0 := imaginary _ tables.1
  have denominatorDerivativeAxis := imaginary _ tables.2.1
  rcases tables.2.2 with horizontal | vertical
  · have numeratorAxis : (((tangentCurves.get cell).get side).numeratorAt time).im = 0 :=
      imaginary _ horizontal.1
    have numeratorDerivativeAxis := imaginary _ horizontal.2
    have pointAxis : (((tangentCurves.get cell).get side).point time).im = 0 :=
      quotient_imaginary_zero _ _ numeratorAxis denominatorAxis
    have accelerationAxis : (((tangentPreparations.get cell).get side).differential.tangent time).im = 0 := by
      apply quotient_imaginary_zero
      · rewrite [Basic.sub_im, Basic.mul_im, Basic.mul_im, numeratorAxis, numeratorDerivativeAxis,
          denominatorAxis, denominatorDerivativeAxis]
        ring1
      · rewrite [Basic.mul_im, denominatorAxis]
        ring1
    dsimp only [Turn.Differential.eta]
    rewrite [pointAxis, accelerationAxis]
    have numerator : (((tangentCurves.get cell).get side).point time).re * 0 -
        0 * (((tangentPreparations.get cell).get side).differential.tangent time).re = 0 := by ring1
    rewrite [numerator, Fraction.Field.zero_div_direct]
    rfl
  · have numeratorAxis : (((tangentCurves.get cell).get side).numeratorAt time).re = 0 :=
      real _ vertical.1
    have numeratorDerivativeAxis := real _ vertical.2
    have pointAxis : (((tangentCurves.get cell).get side).point time).re = 0 :=
      quotient_real_zero _ _ numeratorAxis denominatorAxis
    have accelerationAxis : (((tangentPreparations.get cell).get side).differential.tangent time).re = 0 := by
      apply quotient_real_zero
      · rewrite [Basic.sub_re, Basic.mul_re, Basic.mul_re, numeratorAxis, numeratorDerivativeAxis,
          denominatorAxis, denominatorDerivativeAxis]
        ring1
      · rewrite [Basic.mul_im, denominatorAxis]
        ring1
    dsimp only [Turn.Differential.eta]
    rewrite [pointAxis, accelerationAxis]
    have numerator : 0 * (((tangentPreparations.get cell).get side).differential.tangent time).im -
        (((tangentCurves.get cell).get side).point time).im * 0 = 0 := by ring1
    rewrite [numerator, Fraction.Field.zero_div_direct]
    rfl

/-- Exact coefficient readbacks bind every original cleared tangent path's real polynomial to its same finite table. -/
private theorem tangent_real_coefficients (cell : Fin 2) (side : Fin 4) :
    (((tangentPreparations.get cell).get side).edge.realPart).coeffs =
      (((.cons [1, 2, 1] (.cons [] (.cons [-1, 4, -4] (.cons [] .nil)))) :
        VectorData (List Rational) 4).get side) := by
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- Exact coefficient readbacks retain the distinct positive and negative original vertical tangent polynomials. -/
private theorem tangent_imaginary_coefficients (cell : Fin 2) (side : Fin 4) :
    (((tangentPreparations.get cell).get side).edge.imagPart).coeffs =
      (((.cons [] (.cons [16] (.cons [] (.cons [-1] .nil)))) : VectorData (List Rational) 4).get side) := by
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The actual cleared tangent paths keep their genuine nonconstant horizontal scales and signed vertical axes. -/
private theorem tangent_edge_values (cell : Fin 2) (side : Fin 4) (time : Rational) :
    ((tangentPreparations.get cell).get side).edge.realPart.eval time =
        (((.cons ((1 + time) ^ 2) (.cons 0 (.cons (-((2 - time) ^ 2)) (.cons 0 .nil)))) :
          VectorData Rational 4).get side) ∧
      ((tangentPreparations.get cell).get side).edge.imagPart.eval time =
        (((.cons 0 (.cons 16 (.cons 0 (.cons (-1) .nil)))) : VectorData Rational 4).get side) := by
  constructor
  · change DensePolynomial.evalCoeffs time _ = _
    rewrite [tangent_real_coefficients]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · change ((0 * time + 1) * time + 2) * time + 1 = (1 + time) ^ 2
      ring1
    · rfl
    · change ((0 * time + (-1)) * time + 4) * time + (-4) = -((2 - time) ^ 2)
      ring1
    · rfl
  · change DensePolynomial.evalCoeffs time _ = _
    rewrite [tangent_imaginary_coefficients]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · rfl
    · change 0 * time + (16 : Rational) = 16
      ring1
    · rfl
    · change 0 * time + (-1 : Rational) = -1
      ring1

/-- The original tangent-path coefficient tables give a true whole-interval squared clearance of one. -/
public def tangentClearance (cell : Fin 2) (side : Fin 4) :
    Purelib.Polynomial.Clearance.Pair.Basic.Certificate
      ((tangentPreparations.get cell).get side).edge.realPart
      ((tangentPreparations.get cell).get side).edge.imagPart ⟨0, 1, by decide⟩ := by
  refine ⟨1, by decide, ?_⟩
  intro time inside
  rewrite [(tangent_edge_values cell side time).1, (tangent_edge_values cell side time).2]
  have first : (1 : Rational) ≤ 1 + time :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) inside.1)
  have last : (1 : Rational) ≤ 2 - time :=
    (show (1 : Rational) = 2 - 1 by decide).trans_le (Arithmetic.sub_le_sub_left_direct inside.2 2)
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change (1 : Rational) ≤ ((1 + time) ^ 2) ^ 2 + 0 ^ 2
    have bound := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1)
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) first 2) 2
    have scalar (value : Rational) : value = value + (0 : Rational) ^ 2 := by ring1
    exact bound.trans_eq (scalar _)
  · change (1 : Rational) ≤ 0 ^ 2 + 16 ^ 2
    decide
  · change (1 : Rational) ≤ (-((2 - time) ^ 2)) ^ 2 + 0 ^ 2
    have bound := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1)
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) last 2) 2
    have scalar (value : Rational) : value ^ 2 = (-value) ^ 2 + (0 : Rational) ^ 2 := by ring1
    exact bound.trans_eq (scalar _)
  · change (1 : Rational) ≤ 0 ^ 2 + (-1) ^ 2
    decide

/-- Each retained tangent clearance certificate has unit squared floor. -/
public theorem tangentClearance_floor (cell : Fin 2) (side : Fin 4) :
    (tangentClearance cell side).bound = 1 := by rfl

/-- Independently scan all eight actual original polynomial tangent paths, retaining their own whole-cell covers. -/
public def tangentComparisons : DependentVector (fun cell => DependentVector
    (fun side => Turn.Path.Winding.Comparison ((tangentPreparations.get cell).get side).edge 1)) :=
  .ofFn fun cell => .ofFn fun side => Turn.Path.Winding.Comparison.ofResolution (by decide)
    ((tangentPreparations.get cell).get side).edge_start.symm
    ((tangentPreparations.get cell).get side).edge_stop.symm
    (Turn.Path.Winding.Resolution.scan (tangentClearance cell side) (by decide))

/-- The four original side positions select their actual oriented coordinate axes. -/
@[expose] public def tangentAxes : VectorData (Pair Rational 1) 4 :=
  .cons ⟨1, 0⟩ (.cons ⟨0, 1⟩ (.cons ⟨-1, 0⟩ (.cons ⟨0, -1⟩ .nil)))

/-- Read the positive physical speed of the same original mapped side occurrence. -/
@[expose] public def tangentSpeed (side : Fin 4) (time : Rational) : Rational :=
  (((.cons (1 / (1 + time) ^ 2) (.cons 1 (.cons (1 / (2 - time) ^ 2) (.cons 1 .nil)))) :
    VectorData Rational 4).get side)

/-- Every retained original side has strictly positive physical speed, including both descending sides. -/
public theorem tangent_speed_positive (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : 0 < tangentSpeed side time := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact (horizontal_speeds_positive time lower upper).1
  · exact (by decide : (0 : Rational) < 1)
  · exact (horizontal_speeds_positive time lower upper).2
  · exact (by decide : (0 : Rational) < 1)

/-- Retain four distinct constant-axis polynomial paths as independent geometric comparison inputs. -/
private def tangentReferences : VectorData PolynomialEdge 4 := vectorOfFn fun side =>
  ⟨DensePolynomial.constant (tangentAxes.get side).re, DensePolynomial.constant (tangentAxes.get side).im, 0, 1⟩

/-- Each original constant reference path reads its actual stored axis at every original parameter. -/
private theorem tangent_reference_value (side : Fin 4) (time : Rational) :
    Turn.Path.value (tangentReferences.get side) 1 time = tangentAxes.get side := by
  rewrite [show tangentReferences.get side = _ from vectorOfFn_apply _ side]
  apply Pair.ext <;> exact DensePolynomial.eval_constant _ _

/-- Each original constant-axis path has its true whole-interval squared clearance one. -/
private def referenceClearance (side : Fin 4) : Purelib.Polynomial.Clearance.Pair.Basic.Certificate
    (tangentReferences.get side).realPart (tangentReferences.get side).imagPart ⟨0, 1, by decide⟩ := by
  refine ⟨1, by decide, ?_⟩
  intro time _
  have actual := tangent_reference_value side time
  have first := congrArg Pair.re actual
  have second := congrArg Pair.im actual
  change (tangentReferences.get side).realPart.eval time = _ at first
  change (tangentReferences.get side).imagPart.eval time = _ at second
  rewrite [first, second]
  have axes : ∀ side : Fin 4, (1 : Rational) ≤ (tangentAxes.get side).re ^ 2 + (tangentAxes.get side).im ^ 2 := by
    decide
  exact axes side

/-- Scan every retained original reference axis independently, preserving its own cover and normalized endpoints. -/
private def referenceComparisons : DependentVector (fun side =>
    Turn.Path.Winding.Comparison (tangentReferences.get side) 1) := .ofFn fun side =>
  Turn.Path.Winding.Comparison.ofResolution (by decide)
    (by rewrite [show tangentReferences.get side = _ from vectorOfFn_apply _ side]; rfl)
    (by rewrite [show tangentReferences.get side = _ from vectorOfFn_apply _ side]; rfl)
    (Turn.Path.Winding.Resolution.scan (referenceClearance side) (by decide))

/-- Every independently retained reference scanner keeps its original closed unit parameter interval. -/
private theorem reference_interval (side : Fin 4) :
    (referenceComparisons.get side).interval = ⟨0, 1, by decide⟩ := by
  dsimp only [referenceComparisons]
  rewrite [DependentVector.ofFn_get]
  exact Turn.Path.Winding.Comparison.ofResolution_interval _ _ _ _

/-- Every retained actual tangent scanner keeps its original closed unit parameter interval. -/
private theorem tangent_interval (cell : Fin 2) (side : Fin 4) :
    ((tangentComparisons.get cell).get side).interval = ⟨0, 1, by decide⟩ := by
  dsimp only [tangentComparisons]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact Turn.Path.Winding.Comparison.ofResolution_interval _ _ _ _

/-- All actual tangent scans and their separate reference scans retain the same original unit parameter interval. -/
private theorem tangent_comparison_intervals (cell : Fin 2) (side : Fin 4) :
    (referenceComparisons.get side).interval = ((tangentComparisons.get cell).get side).interval := by
  exact (reference_interval side).trans (tangent_interval cell side).symm

/-- The same original tangent quotient is a positive pointwise multiple of its independent actual reference path. -/
private theorem tangent_position_scale (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((tangentPreparations.get cell).get side).position 1 time =
      Pair.scale (tangentSpeed side time) (Turn.Path.value (tangentReferences.get side) 1 time) := by
  rewrite [tangent_reference_value]
  change (⟨(((tangentCurves.get cell).get side).point time).re,
    (((tangentCurves.get cell).get side).point time).im⟩ : Pair Rational 1) = _
  rewrite [tangent_curve_point]
  apply Pair.ext
  · change (((differentials.get cell).get side).tangent time).re = _
    rewrite [side_tangent_real cell side time lower upper]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · change 1 / (1 + time) ^ 2 = (1 / (1 + time) ^ 2) * 1
      exact (Fraction.Field.mul_one_direct _).symm
    · change (0 : Rational) = 1 * 0
      exact (Fraction.Field.mul_zero_direct _).symm
    · change (-1 : Rational) / (2 - time) ^ 2 = (1 / (2 - time) ^ 2) * (-1)
      change (-1 : Rational) * _ = (1 * _) * (-1)
      ring1
    · change (0 : Rational) = 1 * 0
      exact (Fraction.Field.mul_zero_direct _).symm
  · change (((differentials.get cell).get side).tangent time).im = _
    rewrite [side_tangent_imaginary cell side time lower upper]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · change (0 : Rational) = (1 / (1 + time) ^ 2) * 0
      exact (Fraction.Field.mul_zero_direct _).symm
    · change (1 : Rational) = 1 * 1
      decide
    · change (0 : Rational) = (1 / (2 - time) ^ 2) * 0
      exact (Fraction.Field.mul_zero_direct _).symm
    · change (-1 : Rational) = 1 * (-1)
      decide

/-- Both independently retained actual scans have the same original lifted side turn by genuine positive rescaling. -/
private theorem tangent_turn_reference (cell : Fin 2) (side : Fin 4) :
    ((tangentComparisons.get cell).get side).traversal.turn = (referenceComparisons.get side).traversal.turn := by
  apply ((tangentPreparations.get cell).get side).turn_eq_of_position_scale
    (referenceComparisons.get side) ((tangentComparisons.get cell).get side)
    (tangent_comparison_intervals cell side) (tangentSpeed side)
  · intro time inside
    rewrite [reference_interval] at inside
    exact tangent_curve_defined cell side time inside.1 inside.2
  · intro time inside
    rewrite [reference_interval] at inside
    exact tangent_speed_positive side time inside.1 inside.2
  · intro time inside
    rewrite [reference_interval] at inside
    exact tangent_position_scale cell side time inside.1 inside.2

/-- The four independently scanned constant-axis paths compute zero actual positive-cut crossings. -/
private theorem reference_crossings (side : Fin 4) : (referenceComparisons.get side).traversal.crossings = 0 := by
  have all : ∀ side : Fin 4, (referenceComparisons.get side).traversal.crossings = 0 := by decide
  exact all side

/-- Actual constant reference values close each original path before its independent crossing reading is consumed. -/
private theorem reference_turn_zero (side : Fin 4) :
    (referenceComparisons.get side).traversal.turn = Turn.Lifted.zero (by decide : (0 : Rational) < 1) := by
  have closed := (tangent_reference_value side (tangentReferences.get side).stop).trans
    (tangent_reference_value side (tangentReferences.get side).start).symm
  rewrite [(referenceComparisons.get side).turn_of_closed closed, reference_crossings]
  rfl

/-- Each original constant reference polynomial computes zero raw winding, including all four axis conventions. -/
private theorem reference_raw_zero (side : Fin 4) : (tangentReferences.get side).doubledWinding = 0 := by
  have all : ∀ side : Fin 4, (tangentReferences.get side).doubledWinding = 0 := by decide
  exact all side

/-- Genuine whole-cell scans give zero side displacement and raw winding for all eight original tangent paths.

The actual two independent scan banks agree through positive pointwise
rescaling of the same physical tangent quotient. Included axes, original
endpoint phases and raw normalization by four are retained by that proved
comparison; no desired zero turn is used to construct a scan.
-/
public theorem scanned_tangent_readings (cell : Fin 2) (side : Fin 4) :
    ((tangentComparisons.get cell).get side).traversal.turn =
        Turn.Lifted.zero (by decide : (0 : Rational) < 1) ∧
      ((tangentComparisons.get cell).get side).traversal.crossings = 0 ∧
      ((tangentPreparations.get cell).get side).edge.doubledWinding = 0 := by
  have defined : ∀ time, (referenceComparisons.get side).interval.Contains time →
      ((tangentCurves.get cell).get side).denominatorAt time ≠ 0 := by
    intro time inside
    rewrite [reference_interval] at inside
    exact tangent_curve_defined cell side time inside.1 inside.2
  have positive : ∀ time, (referenceComparisons.get side).interval.Contains time → 0 < tangentSpeed side time := by
    intro time inside
    rewrite [reference_interval] at inside
    exact tangent_speed_positive side time inside.1 inside.2
  have original : ∀ time, (referenceComparisons.get side).interval.Contains time →
      ((tangentPreparations.get cell).get side).position 1 time =
        Pair.scale (tangentSpeed side time) (Turn.Path.value (tangentReferences.get side) 1 time) := by
    intro time inside
    rewrite [reference_interval] at inside
    exact tangent_position_scale cell side time inside.1 inside.2
  exact ⟨(tangent_turn_reference cell side).trans (reference_turn_zero side),
    (((tangentPreparations.get cell).get side).crossings_eq_of_position_scale
      (referenceComparisons.get side) ((tangentComparisons.get cell).get side)
      (tangent_comparison_intervals cell side) (tangentSpeed side) defined positive original).trans
        (reference_crossings side),
    (((tangentPreparations.get cell).get side).raw_eq_of_position_scale
      (referenceComparisons.get side) ((tangentComparisons.get cell).get side)
      (tangent_comparison_intervals cell side) (tangentSpeed side) defined positive original).trans
        (reference_raw_zero side)⟩

/-- The actual retained constant-axis reference samples read their original unit axis at both endpoints. -/
private theorem reference_directions (side : Fin 4) :
    (referenceComparisons.get side).traversal.initial.direction.value = tangentAxes.get side ∧
      (referenceComparisons.get side).traversal.terminal.direction.value = tangentAxes.get side := by
  have all : ∀ side : Fin 4,
      (referenceComparisons.get side).traversal.initial.direction.value = tangentAxes.get side ∧
        (referenceComparisons.get side).traversal.terminal.direction.value = tangentAxes.get side := by decide
  exact all side

/-- Both original endpoint samples of every physical tangent scan keep the same proved axis directions. -/
public theorem tangent_endpoint_directions (cell : Fin 2) (side : Fin 4) :
    ((tangentComparisons.get cell).get side).traversal.initial.direction.value = tangentAxes.get side ∧
      ((tangentComparisons.get cell).get side).traversal.terminal.direction.value = tangentAxes.get side := by
  have actual := ((tangentPreparations.get cell).get side).directions_eq_of_position_scale
    (referenceComparisons.get side) ((tangentComparisons.get cell).get side)
    (tangent_comparison_intervals cell side) (tangentSpeed side)
    (by
      intro time inside
      rewrite [reference_interval] at inside
      exact tangent_curve_defined cell side time inside.1 inside.2)
    (by
      intro time inside
      rewrite [reference_interval] at inside
      exact tangent_speed_positive side time inside.1 inside.2)
    (by
      intro time inside
      rewrite [reference_interval] at inside
      exact tangent_position_scale cell side time inside.1 inside.2)
  exact ⟨(congrArg Turn.Direction.value actual.1).trans (reference_directions side).1,
    (congrArg Turn.Direction.value actual.2).trans (reference_directions side).2⟩

/-- The physical coefficient reads the same target form and the same original point and tangent caches. -/
@[expose] public def physicalCoefficient (cell : Fin 2) (side : Fin 4) : Rational → Canonical :=
  RationalForm.coefficient targetForms ((curves.get cell).get side) ((differentials.get cell).get side)

/-- The actual target form reads its true reciprocal ordinate contraction on the original curve. -/
public theorem physical_value (cell : Fin 2) (side : Fin 4) (time : Rational) :
    physicalCoefficient cell side time =
      ⟨(((differentials.get cell).get side).tangent time).im /
        (1 + (((curves.get cell).get side).point time).re), 0⟩ := by
  dsimp only [physicalCoefficient, RationalForm.coefficient, RationalForm.value]
  change (⟨_ * (RationalFunction.constant 0).eval _ + _ *
    (⟨Sparse.constant 1, denominator⟩ : RationalFunction 2).eval _, 0⟩ : Canonical) = _
  rewrite [RationalFunction.eval_constant]
  change (⟨_ * 0 + _ * ((Sparse.constant 1).eval _ / denominator.eval _), 0⟩ : Canonical) = _
  dsimp only [denominator]
  rewrite [Sparse.eval_constant, Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom,
    Point.environment_zero]
  apply Canonical.ext
  · change _ * 0 + _ * (1 / (1 + _)) = _ / (1 + _)
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rfl

/-- Read the genuine source-side unit velocity from the same retained oriented axis bank. -/
private def sourceVelocity (side : Fin 4) : Point Rational :=
  ⟨(tangentAxes.get side).re, (tangentAxes.get side).im⟩

/-- Every original formal physical side tangent is the actual chart Jacobian acting on its source velocity.

Both original map partial banks and the independently retained quotient
differential supply the readings. The four original increasing and
descending side parameters retain their actual signs.
-/
private theorem side_tangent_jacobian (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((differentials.get cell).get side).tangent time =
      (⟨(Point.Vector.transform (Matrix.RationalFunctions.eval
          (Point.environment ((sourcePoints time).get side)) (expressions.get cell).jacobian)
            (sourceVelocity side)).x,
        (Point.Vector.transform (Matrix.RationalFunctions.eval
          (Point.environment ((sourcePoints time).get side)) (expressions.get cell).jacobian)
            (sourceVelocity side)).y⟩ : Canonical) := by
  let point : Canonical := ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩
  have first := jacobian_first cell point
  have second := jacobian_second cell point
  have firstX : (((expressions.get cell).first.get 0).get 0).eval
      (Point.environment ((sourcePoints time).get side)) =
      1 / (1 + ((sourcePoints time).get side).x) ^ 2 :=
    (RationalFunction.eval_congr (((expressions.get cell).first.get 0).get 0)
      (Point.environment ((sourcePoints time).get side)) (environment point) (fun _ => rfl)).trans first.1
  have firstY : (((expressions.get cell).first.get 0).get 1).eval
      (Point.environment ((sourcePoints time).get side)) = 0 :=
    (RationalFunction.eval_congr (((expressions.get cell).first.get 0).get 1)
      (Point.environment ((sourcePoints time).get side)) (environment point) (fun _ => rfl)).trans first.2
  have secondX : (((expressions.get cell).first.get 1).get 0).eval
      (Point.environment ((sourcePoints time).get side)) = 0 :=
    (RationalFunction.eval_congr (((expressions.get cell).first.get 1).get 0)
      (Point.environment ((sourcePoints time).get side)) (environment point) (fun _ => rfl)).trans second.1
  have secondY : (((expressions.get cell).first.get 1).get 1).eval
      (Point.environment ((sourcePoints time).get side)) = 1 :=
    (RationalFunction.eval_congr (((expressions.get cell).first.get 1).get 1)
      (Point.environment ((sourcePoints time).get side)) (environment point) (fun _ => rfl)).trans second.2
  apply Canonical.ext
  · rewrite [side_tangent_real cell side time lower upper, (expressions.get cell).jacobian_eq]
    dsimp only [Point.Vector.transform, Matrix.RationalFunctions.eval, Matrix.map]
    rewrite [firstX, secondX]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · change 1 / (1 + time) ^ 2 = (1 / (1 + time) ^ 2) * 1 + 0 * 0
      ring1
    · change (0 : Rational) = (1 / (1 + 1) ^ 2) * 0 + 0 * 1
      ring1
    · change -1 / (2 - time) ^ 2 = (1 / (1 + (1 - time)) ^ 2) * (-1) + 0 * 0
      rewrite [show (1 : Rational) + (1 - time) = 2 - time by ring1]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    · change (0 : Rational) = (1 / (1 + 0) ^ 2) * 0 + 0 * (-1)
      ring1
  · rewrite [side_tangent_imaginary cell side time lower upper, (expressions.get cell).jacobian_eq]
    dsimp only [Point.Vector.transform, Matrix.RationalFunctions.eval, Matrix.map]
    rewrite [firstY, secondY]
    rcases side_cases side with rfl | rfl | rfl | rfl <;>
      dsimp only [sourceVelocity, sourcePoints, tangentAxes, VectorData.get] <;> ring1

/-- The true source-side velocity contracts the original pulled form with its retained boundary displacement. -/
private theorem source_boundary_contraction (cell : Fin 2) (side : Fin 4) (time : Rational) :
    (⟨RationalForm.value (forms.get cell) ((sourcePoints time).get side) (sourceVelocity side), 0⟩ : Canonical) =
      boundaryCoefficient cell side time := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change (⟨1 * ((forms.get cell).get 0).eval (environment ⟨time, 0⟩) +
        0 * ((forms.get cell).get 1).eval (environment ⟨time, 0⟩), 0⟩ : Canonical) =
      ⟨(1 - 0) * ((forms.get cell).get 0).eval (environment ⟨0 + time * (1 - 0), 0⟩), 0⟩
    rewrite [show (0 : Rational) + time * (1 - 0) = time by ring1]
    apply Canonical.ext
    · ring1
    · rfl
  · change (⟨0 * ((forms.get cell).get 0).eval (environment ⟨1, time⟩) +
        1 * ((forms.get cell).get 1).eval (environment ⟨1, time⟩), 0⟩ : Canonical) =
      ⟨(1 - 0) * ((forms.get cell).get 1).eval (environment ⟨1, 0 + time * (1 - 0)⟩), 0⟩
    rewrite [show (0 : Rational) + time * (1 - 0) = time by ring1]
    apply Canonical.ext
    · ring1
    · rfl
  · change (⟨(-1) * ((forms.get cell).get 0).eval (environment ⟨1 - time, 1⟩) +
        0 * ((forms.get cell).get 1).eval (environment ⟨1 - time, 1⟩), 0⟩ : Canonical) =
      ⟨(0 - 1) * ((forms.get cell).get 0).eval (environment ⟨1 + time * (0 - 1), 1⟩), 0⟩
    rewrite [show (1 : Rational) + time * (0 - 1) = 1 - time by ring1]
    apply Canonical.ext
    · ring1
    · rfl
  · change (⟨0 * ((forms.get cell).get 0).eval (environment ⟨0, 1 - time⟩) +
        (-1) * ((forms.get cell).get 1).eval (environment ⟨0, 1 - time⟩), 0⟩ : Canonical) =
      ⟨(0 - 1) * ((forms.get cell).get 1).eval (environment ⟨0, 1 + time * (0 - 1)⟩), 0⟩
    rewrite [show (1 : Rational) + time * (0 - 1) = 1 - time by ring1]
    apply Canonical.ext
    · ring1
    · rfl

/-- Every actual source program admits the same target form on its genuine original quotient curve and tangent. -/
public theorem physical_eq_boundary (cell : Fin 2) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    physicalCoefficient cell side time = boundaryCoefficient cell side time := by
  let point : Canonical := ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩
  have inside : box.Contains point := source_inside side time lower upper
  have mapDomain : (maps.get cell).Defined ((sourcePoints time).get side) := map_defined cell point inside
  have formDomain : ∀ component, (targetForms.get component).Defined
      (Point.environment ((maps.get cell).eval ((sourcePoints time).get side))) :=
    fun component => target_defined cell point inside component
  have transported := pullbackForm_curveCoefficient (map := maps.get cell) (forms := targetForms)
    (composed := composed.get cell) (expressions.get cell) (composed_original cell)
    ((differentials.get cell).get side) time ((sourcePoints time).get side) (sourceVelocity side)
    mapDomain formDomain (side_point cell side time lower upper) (side_tangent_jacobian cell side time lower upper)
  rewrite [← forms_original cell] at transported
  exact transported.trans (source_boundary_contraction cell side time)

/-- Physical admission transports the same eight original programs without constructing any replacement producer. -/
public theorem physical_admitted (cell : Fin 2) (side : Fin 4) :
    ((programs.get cell).get side).Admits (physicalCoefficient cell side) :=
  (side_admitted cell side).congr (fun time lower upper => (physical_eq_boundary cell side time lower upper).symm)

/-- Both original internal-side abscissa tangent readings genuinely vanish. -/
private theorem shared_tangent_real (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (((differentials.get 0).get 1).tangent time).re = 0 ∧
      (((differentials.get 1).get 3).tangent time).re = 0 := by
  constructor
  · rewrite [side_tangent 0 1 time lower upper]
    have top : ((((sideExpressions.get 0).get 1).first.get 0).get 0).numerator.terms =
        (Sparse.constant 0 : Sparse Rational 2).terms := by decide
    change _ / _ = (0 : Rational)
    rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) top, Sparse.eval_constant]
    exact Fraction.Field.zero_mul_direct _
  · rewrite [side_tangent 1 3 time lower upper]
    have top : ((((sideExpressions.get 1).get 3).first.get 0).get 0).numerator.terms =
        (Sparse.constant 0 : Sparse Rational 2).terms := by decide
    change _ / _ = (0 : Rational)
    rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) top, Sparse.eval_constant]
    exact Fraction.Field.zero_mul_direct _

/-- The two genuinely retained physical sides have actual complementary-parameter point agreement. -/
private theorem shared_point (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((curves.get 1).get 3).point time = ((curves.get 0).get 1).point (1 - time) := by
  have complementLower := Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  rewrite [side_point 1 3 time lower upper, side_point 0 1 (1 - time) complementLower complementUpper,
    map_value, map_value]
  apply Canonical.ext
  · change ((1 / 2 : Rational) + (1 + 1 / 2) * 0) / (1 + 0) =
      (0 + (1 + 0) * 1) / (1 + 1)
    decide
  · rfl

/-- The original supplied quotient differentials have genuine opposite velocities at complementary parameters. -/
private theorem shared_tangent (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((differentials.get 1).get 3).tangent time = -((differentials.get 0).get 1).tangent (1 - time) := by
  have complementLower := Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  apply Canonical.ext
  · rewrite [(shared_tangent_real time lower upper).2, Basic.neg_re,
      (shared_tangent_real (1 - time) complementLower complementUpper).1]
    decide
  · rewrite [side_tangent_imaginary 1 3 time lower upper, Basic.neg_im,
      side_tangent_imaginary 0 1 (1 - time) complementLower complementUpper]
    rfl

/-- Both actual internal physical coefficients are the original independent nonzero signed two-thirds readings. -/
theorem shared_coefficients (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    physicalCoefficient 0 1 time = ⟨2 / 3, 0⟩ ∧ physicalCoefficient 1 3 time = ⟨-2 / 3, 0⟩ := by
  constructor
  · rewrite [physical_value, side_point 0 1 time lower upper, map_value,
      side_tangent_imaginary 0 1 time lower upper]
    change (⟨1 / (1 + (0 + (1 + 0) * 1) / (1 + 1)), 0⟩ : Canonical) = ⟨2 / 3, 0⟩
    decide
  · rewrite [physical_value, side_point 1 3 time lower upper, map_value,
      side_tangent_imaginary 1 3 time lower upper]
    change (⟨-1 / (1 + (1 / 2 + (1 + 1 / 2) * 0) / (1 + 0)), 0⟩ : Canonical) = ⟨-2 / 3, 0⟩
    decide

/-- Retain the six actual original mesh vertices shared by both varying chart images. -/
@[expose] public def vertices : VectorData Canonical 6 :=
  .cons ⟨0, 0⟩ (.cons ⟨1 / 2, 0⟩ (.cons ⟨1 / 2, 1⟩
    (.cons ⟨0, 1⟩ (.cons ⟨1, 0⟩ (.cons ⟨1, 1⟩ .nil)))))

/-- Both original quadrilateral owners retain the actual shared vertex indices and positive cell orders. -/
public def cells : VectorData (IndexedQuadrilateral 6) 2 :=
  .cons ⟨0, 1, 2, 3⟩ (.cons ⟨1, 4, 5, 2⟩ .nil)

/-- Retain the actual four original triangle occurrences obtained from the two supplied indexed quadrilaterals. -/
public def triangleFaces : VectorData (Purelib.Topology.Polygon.Stokes.OrientedTriangle 6) 4 :=
  .cons (cells.get 0).firstTriangle (.cons (cells.get 0).secondTriangle
    (.cons (cells.get 1).firstTriangle (.cons (cells.get 1).secondTriangle .nil)))

/-- Materialize the genuine original triangle incidence and cancellation banks before any curvature reading. -/
public def triangleOwner := Purelib.Topology.Mesh.EdgeCancellation.triangulateFaces triangleFaces.get

/-- The actual original finite incidence has six boundary edges and three internal edge cells. -/
theorem triangle_cell_counts : triangleOwner.boundary.length = 6 ∧ triangleOwner.internalEdges.length = 3 := by
  constructor <;> decide

/-- Six original vertices, nine actual edge cells and four original triangles give independent Euler number one. -/
public theorem triangle_euler : triangleOwner.eulerCharacteristic = 1 := by decide

/-- Every original side curve starts and stops at its same original indexed mesh edge endpoints. -/
public theorem endpoints (cell : Fin 2) (side : Fin 4) :
    ((curves.get cell).get side).point 0 = vertices.get ((cells.get cell).boundaryEdge side).start ∧
    ((curves.get cell).get side).point 1 = vertices.get ((cells.get cell).boundaryEdge side).finish := by
  rewrite [side_point cell side 0 (by decide) (by decide), side_point cell side 1 (by decide) (by decide),
    map_value, map_value]
  rcases cell_cases cell with rfl | rfl <;> rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- Retain both actual original area output objects once before any global comparison. -/
@[expose] public def areaOutputs : VectorData CoherentNamed 2 := vectorOfFn fun cell => (areaPrograms.get cell).output

/-- Each retained area output is the output of its original indexed program. -/
public theorem area_output_original (cell : Fin 2) :
    areaOutputs.get cell = (areaPrograms.get cell).output := vectorOfFn_apply _ cell

/-- Materialize each original side's actual observation once for ordered boundary and source-addition readers. -/
@[expose] public def sideObservations : VectorData (VectorData CoherentNamed 4) 2 :=
  vectorOfFn fun cell => vectorOfFn fun side => ((programs.get cell).get side).output

/-- The supplied side observation is the exact output of its same original program occurrence. -/
public theorem side_observation_original (cell : Fin 2) (side : Fin 4) :
    (sideObservations.get cell).get side = ((programs.get cell).get side).output := by
  change ((vectorOfFn fun cell => vectorOfFn fun side => ((programs.get cell).get side).output).get cell).get side = _
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Fold the same four retained original side observations once in each actual cell order. -/
public def sideOutputs : VectorData CoherentNamed 2 := vectorOfFn fun cell =>
  Coherent.Additive.Sum.sumList [(sideObservations.get cell).get 0, (sideObservations.get cell).get 1,
    (sideObservations.get cell).get 2, (sideObservations.get cell).get 3]

/-- The retained original four-side fold keeps its exact program-bank identity. -/
public theorem side_output_original (cell : Fin 2) :
    sideOutputs.get cell = RefinementProgram.outputSum (Family.sidePrograms (programs.get cell)) := by
  rewrite [show sideOutputs.get cell = Coherent.Additive.Sum.sumList
    [(sideObservations.get cell).get 0, (sideObservations.get cell).get 1,
      (sideObservations.get cell).get 2, (sideObservations.get cell).get 3] from vectorOfFn_apply _ cell]
  change CoherentNamed.add ((sideObservations.get cell).get 0)
    (CoherentNamed.add ((sideObservations.get cell).get 1)
      (CoherentNamed.add ((sideObservations.get cell).get 2)
        (CoherentNamed.add ((sideObservations.get cell).get 3) (CoherentNamed.Coherence.exact 0)))) = _
  rewrite [side_observation_original cell 0, side_observation_original cell 1,
    side_observation_original cell 2, side_observation_original cell 3]
  rfl

/-- Genuine original raw bounds and physical admissions construct both local comparisons over the supplied caches. -/
@[expose] public def localComparisons : Family.SourceComparison.Bank areaPrograms programs := .ofFn fun cell =>
  Family.reciprocal_source_comparison (boundaries cell) (bounds cell) (models cell)
    (mapped_integrates cell) (programs.get cell) (side_admitted cell 0) (side_admitted cell 1)
    (side_admitted cell 2) (side_admitted cell 3) (areaOutputs.get cell) (sideOutputs.get cell)
    (vectorOfFn_apply _ cell) (side_output_original cell)

/-- Add the same original area/boundary cache pairs in the two original cell occurrences. -/
public def summed := Family.SourceComparison.sum localComparisons [0, 1]

/-- The actual original outer boundary follows all six retained mesh sides in positive order. -/
@[expose] public def outer : List (Fin 2 × Fin 4) := [(0, 0), (1, 0), (1, 1), (1, 2), (0, 2), (0, 3)]

/-- Form the six genuine cyclic corner occurrences from the same retained outer side word. -/
@[expose] public def cornerPairs := outer.zip (outer.tail ++ outer.take 1)

/-- Every actual outer corner keeps the same original mesh vertex and both genuine physical curve endpoints. -/
theorem outer_corner_meeting (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) (member : pair ∈ cornerPairs) :
    ((curves.get pair.1.1).get pair.1.2).point 1 = ((curves.get pair.2.1).get pair.2.2).point 0 := by
  have incidence : ∀ pair ∈ cornerPairs,
      ((cells.get pair.1.1).boundaryEdge pair.1.2).finish =
        ((cells.get pair.2.1).boundaryEdge pair.2.2).start := by decide
  exact (endpoints pair.1.1 pair.1.2).2.trans
    ((congrArg vertices.get (incidence pair member)).trans (endpoints pair.2.1 pair.2.2).1.symm)

/-- Read the actual principal exterior turn from the two retained physical tangent endpoint directions at one corner. -/
@[expose] public def cornerTurn (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.positiveTurn (by decide) (Turn.Direction.multiply (by decide)
    ((tangentComparisons.get pair.1.1).get pair.1.2).traversal.terminal.direction.conjugate
    ((tangentComparisons.get pair.2.1).get pair.2.2).traversal.initial.direction)

/-- The four displayed axis directions retain their true L1 normalization in the same original unit parameter. -/
@[expose] public def axisDirection (side : Fin 4) : Turn.Direction (1 : Rational) :=
  ⟨tangentAxes.get side, by
    have all : ∀ side : Fin 4, (tangentAxes.get side).l1Norm = 1 := by decide
    exact all side⟩

/-- Read the same finite exterior turn directly from its two proved original endpoint axes. -/
@[expose] public def axisCorner (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.positiveTurn (by decide) (Turn.Direction.multiply (by decide)
    (axisDirection pair.1.2).conjugate (axisDirection pair.2.2))

/-- The actual independently scanned physical endpoint caches identify the same original corner's exterior turn. -/
public theorem corner_turn_axes (pair : (Fin 2 × Fin 4) × (Fin 2 × Fin 4)) : cornerTurn pair = axisCorner pair := by
  have source : ((tangentComparisons.get pair.1.1).get pair.1.2).traversal.terminal.direction =
      axisDirection pair.1.2 := Turn.Direction.ext (tangent_endpoint_directions pair.1.1 pair.1.2).2
  have target : ((tangentComparisons.get pair.2.1).get pair.2.2).traversal.initial.direction =
      axisDirection pair.2.2 := Turn.Direction.ext (tangent_endpoint_directions pair.2.1 pair.2.2).1
  dsimp only [cornerTurn, axisCorner]
  rewrite [source, target]
  rfl

/-- A single positive coordinate quarter turn retains the original unit parameter and zero winding. -/
@[expose] public def quarterTurn : Turn.Lifted (1 : Rational) :=
  Turn.Lifted.positiveTurn (by decide) ⟨⟨0, 1⟩, by decide⟩

/-- Two actual coordinate quarters compose to the original positive half turn. -/
public theorem quarter_half : Turn.Lifted.compose quarterTurn quarterTurn = Turn.Lifted.halfTurn (by decide) := by
  apply Turn.Lifted.ext
  · apply Turn.Direction.ext
    decide
  · decide

/-- The six original cyclic corner positions compute four positive quarters and two straight turns individually. -/
private theorem axis_corner_values :
    axisCorner ((0, 0), (1, 0)) = Turn.Lifted.zero (by decide) ∧
      axisCorner ((1, 0), (1, 1)) = quarterTurn ∧
      axisCorner ((1, 1), (1, 2)) = quarterTurn ∧
      axisCorner ((1, 2), (0, 2)) = Turn.Lifted.zero (by decide) ∧
      axisCorner ((0, 2), (0, 3)) = quarterTurn ∧
      axisCorner ((0, 3), (0, 0)) = quarterTurn := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Turn.Lifted.ext
  all_goals rfl

/-- Actual corner readbacks and the original lifted group laws give one complete signed turn. -/
private theorem axis_corners_full : Turn.Lifted.sum (by decide : (0 : Rational) < 1) axisCorner cornerPairs =
    Turn.Lifted.fullTurn (by decide) := by
  change Turn.Lifted.compose (axisCorner ((0, 0), (1, 0)))
    (Turn.Lifted.compose (axisCorner ((1, 0), (1, 1)))
    (Turn.Lifted.compose (axisCorner ((1, 1), (1, 2)))
    (Turn.Lifted.compose (axisCorner ((1, 2), (0, 2)))
    (Turn.Lifted.compose (axisCorner ((0, 2), (0, 3)))
    (Turn.Lifted.compose (axisCorner ((0, 3), (0, 0))) (Turn.Lifted.zero (by decide))))))) = _
  rewrite [axis_corner_values.1, axis_corner_values.2.1, axis_corner_values.2.2.1,
    axis_corner_values.2.2.2.1, axis_corner_values.2.2.2.2.1, axis_corner_values.2.2.2.2.2,
    Turn.Lifted.zero_compose, Turn.Lifted.zero_compose, Turn.Lifted.compose_zero,
    ← Turn.Lifted.compose_assoc, quarter_half, Turn.Lifted.halfTurn_compose]
  rfl

/-- The genuine physical exterior corners compose to one complete signed turn, retaining the actual scan endpoints. -/
theorem physical_corners_full : Turn.Lifted.sum (by decide : (0 : Rational) < 1) cornerTurn cornerPairs =
    Turn.Lifted.fullTurn (by decide) :=
  (Turn.Lifted.sum_congr (by decide) cornerPairs cornerTurn axisCorner
    (fun pair _ => corner_turn_axes pair)).trans axis_corners_full

/-- The retained outer tangent charge composes every original side displacement and all its genuine exterior corners. -/
@[expose] public def physicalTangentCharge : Turn.Lifted (1 : Rational) := Turn.Lifted.compose
  (Turn.Lifted.sum (by decide) (fun occurrence : Fin 2 × Fin 4 =>
    ((tangentComparisons.get occurrence.1).get occurrence.2).traversal.turn) outer)
  (Turn.Lifted.sum (by decide) cornerTurn cornerPairs)

/-- Every actual original side turn vanishes before the independently computed corner charge is consumed. -/
theorem physical_tangent_charge : physicalTangentCharge = Turn.Lifted.fullTurn (by decide) := by
  have sides := Turn.Lifted.sum_congr (by decide : (0 : Rational) < 1) outer
    (fun occurrence : Fin 2 × Fin 4 => ((tangentComparisons.get occurrence.1).get occurrence.2).traversal.turn)
    (fun _ => Turn.Lifted.zero (by decide))
    (fun occurrence _ => (scanned_tangent_readings occurrence.1 occurrence.2).1)
  change Turn.Lifted.compose _ _ = _
  rewrite [sides, Turn.Lifted.sum_zero, physical_corners_full]
  exact Turn.Lifted.zero_compose _ _

/-- The independent original triangle Euler count agrees with the actual physical tangent and corner charge. -/
public theorem tangent_charge_euler : physicalTangentCharge =
    Turn.Lifted.integerTurns (by decide) triangleOwner.eulerCharacteristic := by
  rewrite [triangle_euler]
  exact physical_tangent_charge

/-- Adopt the same four original independently scanned circle quarters as actual exterior-corner reference curves. -/
private def cornerReferenceTurn := Circle.unitTurn reduction0 reduction1 reduction2 reduction3

/-- Read both actual circle-quarter endpoint caches through their original retained quotient positions. -/
private theorem circle_endpoint_directions (base : Canonical)
    (prepared : RationalCurve.Turning.Prepared (Circle.circle base) 0 1)
    (reduction : RationalCurve.Turning.Reduction prepared Circle.kernel (1 : Rational)) :
    reduction.1.traversal.initial.direction.value =
        Turn.Direction.normalizedPair (⟨base.re, base.im⟩ : Pair Rational 1) ∧
      reduction.1.traversal.terminal.direction.value =
        Turn.Direction.normalizedPair (⟨(base * imaginaryUnit).re,
          (base * imaginaryUnit).im⟩ : Pair Rational 1) := by
  have initial := congrArg Turn.Direction.value reduction.initial_direction_eq
  have terminal := congrArg Turn.Direction.value reduction.terminal_direction_eq
  change _ = Turn.Direction.normalizedPair (prepared.position 1 reduction.1.interval.lower) at initial
  change _ = Turn.Direction.normalizedPair (prepared.position 1 reduction.1.interval.upper) at terminal
  have start : reduction.1.interval.lower = 0 :=
    reduction.1.start_eq.trans (congrArg PolynomialEdge.start prepared.edge_eq)
  have stop : reduction.1.interval.upper = 1 :=
    reduction.1.stop_eq.trans (congrArg PolynomialEdge.stop prepared.edge_eq)
  have initial := initial.trans (congrArg (fun time =>
    Turn.Direction.normalizedPair (prepared.position 1 time)) start)
  have terminal := terminal.trans (congrArg (fun time =>
    Turn.Direction.normalizedPair (prepared.position 1 time)) stop)
  change _ = Turn.Direction.normalizedPair
    (⟨((Circle.circle base).point 0).re, ((Circle.circle base).point 0).im⟩ : Pair Rational 1) at initial
  change _ = Turn.Direction.normalizedPair
    (⟨((Circle.circle base).point 1).re, ((Circle.circle base).point 1).im⟩ : Pair Rational 1) at terminal
  rewrite [Circle.circle_point_zero] at initial
  rewrite [Circle.circle_point_one] at terminal
  exact ⟨initial, terminal⟩

/-- Each original corner-reference quarter starts and stops on its same actual positive coordinate axes. -/
private theorem circle_axis_directions :
    reduction0.1.traversal.initial.direction.value = tangentAxes.get 0 ∧
      reduction0.1.traversal.terminal.direction.value = tangentAxes.get 1 ∧
      reduction1.1.traversal.initial.direction.value = tangentAxes.get 1 ∧
      reduction1.1.traversal.terminal.direction.value = tangentAxes.get 2 ∧
      reduction2.1.traversal.initial.direction.value = tangentAxes.get 2 ∧
      reduction2.1.traversal.terminal.direction.value = tangentAxes.get 3 ∧
      reduction3.1.traversal.initial.direction.value = tangentAxes.get 3 ∧
      reduction3.1.traversal.terminal.direction.value = tangentAxes.get 0 := by
  have first := circle_endpoint_directions 1 prepared0 reduction0
  have second := circle_endpoint_directions imaginaryUnit prepared1 reduction1
  have third := circle_endpoint_directions (-1) prepared2 reduction2
  have fourth := circle_endpoint_directions (-imaginaryUnit) prepared3 reduction3
  exact ⟨first.1, first.2, second.1, second.2, third.1, third.2, fourth.1, fourth.2⟩

/-- The four actual nonstraight physical corners retain the same endpoint rays as their supplied circle quarters. -/
theorem physical_corner_references :
    ((tangentComparisons.get 1).get 0).traversal.terminal.direction =
        reduction0.1.traversal.initial.direction ∧
      ((tangentComparisons.get 1).get 1).traversal.initial.direction =
        reduction0.1.traversal.terminal.direction ∧
      ((tangentComparisons.get 1).get 1).traversal.terminal.direction =
        reduction1.1.traversal.initial.direction ∧
      ((tangentComparisons.get 1).get 2).traversal.initial.direction =
        reduction1.1.traversal.terminal.direction ∧
      ((tangentComparisons.get 0).get 2).traversal.terminal.direction =
        reduction2.1.traversal.initial.direction ∧
      ((tangentComparisons.get 0).get 3).traversal.initial.direction =
        reduction2.1.traversal.terminal.direction ∧
      ((tangentComparisons.get 0).get 3).traversal.terminal.direction =
        reduction3.1.traversal.initial.direction ∧
      ((tangentComparisons.get 0).get 0).traversal.initial.direction =
        reduction3.1.traversal.terminal.direction := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Turn.Direction.ext ((tangent_endpoint_directions 1 0).2.trans circle_axis_directions.1.symm)
  · exact Turn.Direction.ext ((tangent_endpoint_directions 1 1).1.trans circle_axis_directions.2.1.symm)
  · exact Turn.Direction.ext ((tangent_endpoint_directions 1 1).2.trans circle_axis_directions.2.2.1.symm)
  · exact Turn.Direction.ext ((tangent_endpoint_directions 1 2).1.trans circle_axis_directions.2.2.2.1.symm)
  · exact Turn.Direction.ext ((tangent_endpoint_directions 0 2).2.trans circle_axis_directions.2.2.2.2.1.symm)
  · exact Turn.Direction.ext ((tangent_endpoint_directions 0 3).1.trans circle_axis_directions.2.2.2.2.2.1.symm)
  · exact Turn.Direction.ext ((tangent_endpoint_directions 0 3).2.trans circle_axis_directions.2.2.2.2.2.2.1.symm)
  · exact Turn.Direction.ext ((tangent_endpoint_directions 0 0).1.trans circle_axis_directions.2.2.2.2.2.2.2.symm)

/-- The original physical side/corner charge agrees with the retained original four-quarter curve charge. -/
theorem tangent_circle_charge : physicalTangentCharge = cornerReferenceTurn :=
  physical_tangent_charge.trans (Circle.unitTurn_eq_fullTurn reduction0 reduction1 reduction2 reduction3).symm

/-- Retain all four original corner-reference raw readings in the same actual curve order. -/
private def cornerRaw := (prepared0.edge.doubledWinding + prepared1.edge.doubledWinding) +
  (prepared2.edge.doubledWinding + prepared3.edge.doubledWinding)

/-- The original four retained corner scans supply raw factor four for the actual physical tangent charge. -/
theorem corner_raw_charge : cornerRaw = 4 * physicalTangentCharge.winding := by
  have original := Circle.unitTurn_raw_eq reduction0 reduction1 reduction2 reduction3
  change cornerRaw = 4 * cornerReferenceTurn.winding at original
  exact original.trans (congrArg (fun turn : Turn.Lifted (1 : Rational) => 4 * turn.winding)
    tangent_circle_charge.symm)

/-- The independent original mesh Euler number agrees with the actual corner raw winding normalization. -/
theorem corner_raw_euler : cornerRaw = 4 * triangleOwner.eulerCharacteristic :=
  corner_raw_charge.trans
    (congrArg (fun turn : Turn.Lifted (1 : Rational) => 4 * turn.winding) tangent_charge_euler)

/-- Retain the original exact unit anchor as the actual source-period seed before constructing any program entries. -/
private def cornerSeed := Logarithm.Chart.Anchor.Unit.exactOneAnchor

/-- Construct the original twelve-program anchored loop once and retain its actual terminal branch and source path. -/
private def cornerPeriod := Circle.Logarithm.unitLoop cornerSeed

/-- Retain the literal real eta source word by scaling the same twelve original logarithm programs by minus i. -/
private def realCornerPrograms := cornerPeriod.2.programs.map (fun program => program.scale (-imaginaryUnit))

/-- The actual retained real corner word contains the original twelve source occurrences in their original order. -/
theorem real_corner_program_count : realCornerPrograms.length = 12 :=
  (Purelib.Data.List.Map.length_map _ cornerPeriod.2.programs).trans (Circle.Logarithm.unitLoop_programs_length _)

/-- Materialize each actual original real source output once at its bounded original program occurrence. -/
private def realCornerObservations : VectorData CoherentNamed realCornerPrograms.length :=
  vectorOfFn fun index => (realCornerPrograms[index.val]'index.isLt).output

/-- Every stored original source observation retains the same actual original program output identity. -/
private theorem real_corner_observation_original (index : Fin realCornerPrograms.length) :
    realCornerObservations.get index = (realCornerPrograms[index.val]'index.isLt).output :=
  vectorOfFn_apply _ index

/-- Add the same stored twelve output observations once, preserving their original bounded order. -/
public def realCornerOutput := Coherent.Additive.Sum.sumList
  (List.ofFn fun index : Fin realCornerPrograms.length => realCornerObservations.get index)

/-- The retained output fold has exactly the original ordered twelve-program output meaning. -/
private theorem real_corner_output_original : realCornerOutput = RefinementProgram.outputSum realCornerPrograms := by
  have entries : (List.ofFn fun index : Fin realCornerPrograms.length => realCornerObservations.get index) =
      realCornerPrograms.map (fun program => program.output) :=
    (OfFn.Basic.ofFn_congr (fun index => real_corner_observation_original index)).trans
      ((OfFn.Basic.map_ofFn (function := fun index : Fin realCornerPrograms.length =>
        realCornerPrograms[index.val]'index.isLt) (transform := fun program => program.output)).symm.trans
          (congrArg (List.map (fun program => program.output)) (OfFn.Basic.ofFn_getElem realCornerPrograms)))
  exact (congrArg Coherent.Additive.Sum.sumList entries).trans
    (RefinementProgram.outputSum_eq_sumList realCornerPrograms).symm

/-- Retain the original same-stage geometric fold of those same twelve actual real source programs once. -/
private def realCornerGeometric := RefinementProgram.geometricSum realCornerPrograms

/-- The original geometric fold keeps exactly the actual retained real source-program bank. -/
private theorem real_corner_geometric_original :
    realCornerGeometric = RefinementProgram.geometricSum realCornerPrograms := rfl

/-- Retain one original admitted circle-kernel controller before constructing any corner occurrence. -/
@[expose] public def cornerKernelProgram := Circle.Source.program

/-- Retain the same original kernel controller's actual output once for every physical corner reference. -/
@[expose] public def cornerKernelObservation := cornerKernelProgram.output

/-- The four genuine corner references share one original kernel controller in their actual cyclic order. -/
private def cornerKernelPrograms :=
  [cornerKernelProgram, cornerKernelProgram, cornerKernelProgram, cornerKernelProgram]

/-- Every bounded original corner occurrence reads the same retained original kernel controller. -/
private theorem corner_kernel_program_at (index : Fin cornerKernelPrograms.length) :
    cornerKernelPrograms[index.val]'index.isLt = cornerKernelProgram := by
  have cases : index = (0 : Fin 4) ∨ index = (1 : Fin 4) ∨ index = (2 : Fin 4) ∨ index = (3 : Fin 4) := by
    have all : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
    exact all index
  rcases cases with rfl | rfl | rfl | rfl <;> rfl

/-- Materialize the four actual kernel observations by adopting the same original cached output pointer. -/
private def cornerKernelObservations : VectorData CoherentNamed cornerKernelPrograms.length :=
  vectorOfFn fun _ => cornerKernelObservation

/-- Each original physical corner observation retains its same original actual program output equation. -/
private theorem corner_kernel_observation_original (index : Fin cornerKernelPrograms.length) :
    cornerKernelObservations.get index = (cornerKernelPrograms[index.val]'index.isLt).output :=
  (vectorOfFn_apply _ index).trans (congrArg RefinementProgram.output (corner_kernel_program_at index)).symm

/-- Add the four actual retained kernel observations once, preserving their physical cyclic order. -/
public def cornerKernelOutput := Coherent.Additive.Sum.sumList
  (List.ofFn fun index : Fin cornerKernelPrograms.length => cornerKernelObservations.get index)

/-- The same stored four-corner output fold has the original ordered program meaning. -/
private theorem corner_kernel_output_original :
    cornerKernelOutput = RefinementProgram.outputSum cornerKernelPrograms := by
  have entries : (List.ofFn fun index : Fin cornerKernelPrograms.length => cornerKernelObservations.get index) =
      cornerKernelPrograms.map (fun program => program.output) :=
    (OfFn.Basic.ofFn_congr (fun index => corner_kernel_observation_original index)).trans
      ((OfFn.Basic.map_ofFn (function := fun index : Fin cornerKernelPrograms.length =>
        cornerKernelPrograms[index.val]'index.isLt) (transform := fun program => program.output)).symm.trans
          (congrArg (List.map (fun program => program.output)) (OfFn.Basic.ofFn_getElem cornerKernelPrograms)))
  exact (congrArg Coherent.Additive.Sum.sumList entries).trans
    (RefinementProgram.outputSum_eq_sumList cornerKernelPrograms).symm

/-- Retain the actual same-stage geometric fold of the four original corner kernel occurrences once. -/
private def cornerKernelGeometric := RefinementProgram.geometricSum cornerKernelPrograms

/-- The actual twelve-source word retains its original literal minus-imaginary scaling. -/
private theorem real_corner_programs_original : realCornerPrograms =
    (Circle.Logarithm.unitLoop cornerSeed).2.programs.map
      (fun program => program.scale (⟨0, -1⟩ : Canonical)) :=
  Purelib.Data.List.Map.map_congr_left (fun program _ =>
    congrArg program.scale (show (-imaginaryUnit : Canonical) = ⟨0, -1⟩ by decide))

/-- Genuine source FTC compares the actual physical corner kernels with the same retained original logarithm period.

The original four circle differentials and their actual endpoint-ray
correspondence supply the physical corner references. Their original kernel
program admissions, twelve restoring-window admissions and finite source
bounds derive this operational equality independently of winding or Euler.
-/
public def corner_source_period : Equivalence.NamedEquivalent cornerKernelOutput.name realCornerOutput.name :=
  Circle.Logarithm.unitLoop_source_output_equivalent cornerSeed
    prepared0.differential prepared1.differential prepared2.differential prepared3.differential
    cornerKernelProgram Circle.Source.admitted cornerKernelPrograms realCornerPrograms rfl
    real_corner_programs_original cornerKernelObservations realCornerObservations
    corner_kernel_observation_original real_corner_observation_original cornerKernelOutput realCornerOutput
    cornerKernelGeometric realCornerGeometric corner_kernel_output_original real_corner_output_original
    rfl real_corner_geometric_original

/-- The genuine actual corner source has the signed period coefficient computed from the physical tangent charge. -/
private def corner_source_tangent_period : Equivalence.NamedEquivalent cornerKernelOutput.name
    (Multiple.intMultiple physicalTangentCharge.winding realCornerOutput).name := by
  have count : physicalTangentCharge.winding = 1 := congrArg Turn.Lifted.winding physical_tangent_charge
  have one : Equivalence.NamedEquivalent realCornerOutput.name
      (Multiple.intMultiple (1 : Int) realCornerOutput).name :=
    (Arithmetic.Add.coherentAdd_zero_right realCornerOutput).symm
  exact corner_source_period.trans (count.symm ▸ one)

/-- Source FTC and the independent original finite Euler count derive this actual corner word's period coefficient. -/
private def corner_source_euler_period : Equivalence.NamedEquivalent cornerKernelOutput.name
    (Multiple.intMultiple triangleOwner.eulerCharacteristic realCornerOutput).name := by
  have one : Equivalence.NamedEquivalent realCornerOutput.name
      (Multiple.intMultiple (1 : Int) realCornerOutput).name :=
    (Arithmetic.Add.coherentAdd_zero_right realCornerOutput).symm
  exact corner_source_period.trans (triangle_euler.symm ▸ one)

/-- The single original internal incidence retains both independently constructed oriented side occurrences. -/
public def pairs : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)) := [((0, 1), (1, 3))]

/-- The actual original occurrence inventory permutes to its outer boundary and the genuine opposite internal pair. -/
public theorem incidence : List.Perm (Family.SourceComparison.occurrences cells [0, 1])
    (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])) := by
  exact .cons (0, 0)
    ((Permutation.move_head ((0, 1) : Fin 2 × Fin 4)
      [(0, 2), (0, 3), (1, 0), (1, 1), (1, 2)] [(1, 3)]).trans
        (Permutation.append_swap [(0, 2), (0, 3)] [(1, 0), (1, 1), (1, 2)] [(0, 1), (1, 3)]))

/-- Actual original indexed edge reversal, point equality and tangent negation certify the retained internal pair. -/
public theorem opposite : ∀ pair ∈ pairs, Family.SourceComparison.Opposite cells curves differentials pair := by
  intro pair member
  have same : pair = ((0, 1), (1, 3)) := by
    cases member with
    | head => rfl
    | tail _ member => cases member
  cases same
  exact ⟨rfl, fun time lower upper => ⟨shared_point time lower upper, shared_tangent time lower upper⟩⟩

/-- Cache the exact original outer source word output once before incidence sewing. -/
public def outerOutput := Coherent.Additive.Sum.sumList
  (outer.map (fun occurrence => (sideObservations.get occurrence.1).get occurrence.2))

/-- Reading retained original side observations gives the same ordered source-program fold. -/
private theorem observed_word_original : ∀ word : List (Fin 2 × Fin 4),
    Coherent.Additive.Sum.sumList
      (word.map (fun occurrence => (sideObservations.get occurrence.1).get occurrence.2)) =
        RefinementProgram.outputSum (word.map (Family.SourceComparison.occurrenceProgram programs))
  | [] => rfl
  | occurrence :: remaining =>
      congrArg₂ CoherentNamed.add (side_observation_original occurrence.1 occurrence.2)
        (observed_word_original remaining)

/-- The actual outer cache retains the original program word and occurrence order. -/
public theorem outer_output_original : outerOutput = RefinementProgram.outputSum
    (outer.map (Family.SourceComparison.occurrenceProgram programs)) := observed_word_original outer

/-- The two actual varying original area programs equal the six genuine original outer source occurrences operationally.

Local rational Stokes derives the same two area/boundary comparisons from
whole-box raw bounds and original side admissions. Actual full-side reversal
and finite polynomial FTC cancel the nonzero internal sources through the
original occurrence permutation. There is no global integral balance premise.
-/
def stokes : Equivalence.NamedEquivalent summed.area.name outerOutput.name :=
  Family.SourceComparison.sewn cells summed targetForms curves differentials physical_admitted
    sideObservations side_observation_original outer pairs incidence opposite outerOutput outer_output_original

/-- Retain a genuine exact polynomial reference for each displayed shared-side reading. -/
@[expose] public def constantProgram (value : Canonical) := RefinementProgram.exactPolynomial 0 1
  (Purelib.Polynomial.Ascending.Gaussian.Basic.constant value)

/-- Every finite exact reference sample is its genuine polynomial FTC value. -/
public theorem constant_sample (value : Canonical) (stage : Nat) :
    ((constantProgram value).model stage).integralSample = value := by
  change (Purelib.Integration.Polynomial.Gaussian.Path.Basic.PathModel.mk
    [Purelib.Integration.Polynomial.Gaussian.Cell.Basic.CellModel.exact 0 1
      (Purelib.Polynomial.Ascending.Gaussian.Basic.constant value)]).integralSample = value
  rewrite [Purelib.Integration.Polynomial.Gaussian.Path.Basic.PathModel.singleton_integralSample,
    Purelib.Integration.Polynomial.Gaussian.Cell.Basic.CellModel.exact_integralSample,
    Purelib.Polynomial.Ascending.Gaussian.Integral.definiteIntegral_constant]
  ring1

/-- Genuine constant polynomial admission uses its true displaced value throughout the same unit cell. -/
public theorem constant_admitted (value : Canonical) : (constantProgram value).Admits (fun _ => value) :=
  (RefinementProgram.Admits.exactPolynomial 0 1
    (Purelib.Polynomial.Ascending.Gaussian.Basic.constant value)).congr (by
      intro time _ _
      rewrite [Purelib.Polynomial.Ascending.Gaussian.Evaluation.eval_constant]
      ring1)

/-- Finite exact polynomial samples identify the actual reference output with its original constant name. -/
@[expose] public def constant_output (value : Canonical) :
    Equivalence.NamedEquivalent (constantProgram value).output.name (CoherentNamed.Coherence.exact value).name :=
  (Program.Comparison.output_equivalent_geometric _).trans
    ((Program.Comparison.geometricNamed_equivalent_of_samples_close _ (Geometric.GeometricApproximation.exact value)
      0 (by decide) (by
        intro stage
        change Norm.Basic.normSq (((constantProgram value).model stage).integralSample - value) ≤ _
        rewrite [constant_sample, Basic.sub_self, Norm.Basic.normSq_zero,
          quarterRadius_eq_mul_pow, Fraction.Field.zero_mul_direct]
        exact Basic.le_refl 0)).trans
      (Geometric.Coherent.Comparison.geometricExact_equivalent_exact value))

/-- The two actual independent nonzero shared programs have their genuine signed rational operational values. -/
def shared_outputs :
    Equivalence.NamedEquivalent ((programs.get 0).get 1).output.name
      (CoherentNamed.Coherence.exact ⟨2 / 3, 0⟩).name ×
    Equivalence.NamedEquivalent ((programs.get 1).get 3).output.name
      (CoherentNamed.Coherence.exact ⟨-2 / 3, 0⟩).name :=
  ⟨Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent output.name
      (CoherentNamed.Coherence.exact ⟨2 / 3, 0⟩).name)
      (((physical_admitted 0 1).congr (fun time lower upper =>
        (shared_coefficients time lower upper).1)).output_equivalent_exact_ofOutput ⟨2 / 3, 0⟩
          ((sideObservations.get 0).get 1) (side_observation_original 0 1)) (side_observation_original 0 1),
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent output.name
      (CoherentNamed.Coherence.exact ⟨-2 / 3, 0⟩).name)
      (((physical_admitted 1 3).congr (fun time lower upper =>
        (shared_coefficients time lower upper).2)).output_equivalent_exact_ofOutput ⟨-2 / 3, 0⟩
          ((sideObservations.get 1).get 3) (side_observation_original 1 3)) (side_observation_original 1 3)⟩

/-- Both shared source outputs are operationally nonzero, as proved from their genuine finite rational FTC readings. -/
public theorem shared_outputs_nonzero :
    (Equivalence.NamedEquivalent ((programs.get 0).get 1).output.name
      (CoherentNamed.Coherence.exact 0).name → False) ∧
    (Equivalence.NamedEquivalent ((programs.get 1).get 3).output.name
      (CoherentNamed.Coherence.exact 0).name → False) := by
  have nonzero (value : Canonical) (different : value ≠ 0)
      (same : Equivalence.NamedEquivalent (CoherentNamed.Coherence.exact value).name
        (CoherentNamed.Coherence.exact 0).name) : False :=
    different (same.constant_samples_eq value 0
      (fun stage => Sequence.Name.Exact.exactNamedSample value stage)
      (fun stage => Sequence.Name.Exact.exactNamedSample 0 stage))
  exact ⟨fun zero => nonzero _ (by decide) (shared_outputs.1.symm.trans zero),
    fun zero => nonzero _ (by decide) (shared_outputs.2.symm.trans zero)⟩

end Purelib.Examples.RationalFunctions.MappedBoxSewing
