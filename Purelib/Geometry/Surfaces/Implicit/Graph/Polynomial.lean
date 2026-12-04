module

public import Purelib.Geometry.Surfaces.Implicit.Jet
public import Purelib.Geometry.Plane.Metric.Field.Admission
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Induced rational metrics of polynomial graph charts -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The two exact formal partials of the retained polynomial graph height. -/
@[expose] public def polynomialSlope (height : Sparse Rational 2) (point : Point Rational) : Point Rational :=
  ⟨(height.derivative 0).eval point.environment, (height.derivative 1).eval point.environment⟩

/-- The Euclidean induced metric of the original polynomial graph in its transverse coordinates.

The same two formal height derivatives supply all three entries. Each
coefficient is computed as one polynomial quotient with denominator one.
-/
@[expose] public def polynomialMetric (height : Sparse Rational 2) : Field :=
  let horizontal := height.derivative 0
  let vertical := height.derivative 1
  ⟨RationalFunction.ofPolynomial ((Sparse.constant 1).add (horizontal.mul horizontal)),
    RationalFunction.ofPolynomial (horizontal.mul vertical),
    RationalFunction.ofPolynomial ((Sparse.constant 1).add (vertical.mul vertical))⟩

/-- The three coefficient polynomials remain defined at every original parameter point. -/
public theorem polynomialMetric_defined (height : Sparse Rational 2) (point : Point Rational) :
    (polynomialMetric height).Defined point :=
  ⟨RationalFunction.defined_ofPolynomial _ _, RationalFunction.defined_ofPolynomial _ _,
    RationalFunction.defined_ofPolynomial _ _⟩

/-- Each metric coefficient is the Euclidean pairing of the corresponding exact graph tangents. -/
public theorem polynomialMetric_formAt (height : Sparse Rational 2) (point : Point Rational) :
    (polynomialMetric height).formAt point = gram (polynomialSlope height point) := by
  rw [Field.formAt, polynomialMetric]
  dsimp only
  rw [RationalFunction.eval_ofPolynomial, RationalFunction.eval_ofPolynomial,
    RationalFunction.eval_ofPolynomial]
  rw [Sparse.eval_add, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul,
    Sparse.eval_constant]
  change Gram.ofCoefficients (1 + (polynomialSlope height point).x * (polynomialSlope height point).x)
    ((polynomialSlope height point).x * (polynomialSlope height point).y)
    (1 + (polynomialSlope height point).y * (polynomialSlope height point).y) = _
  let slope := polynomialSlope height point
  have xx : (tangentX slope).dot (tangentX slope) = 1 + slope.x * slope.x := by
    dsimp only [tangentX, Vector3.dot]
    ring1
  have xy : (tangentX slope).dot (tangentY slope) = slope.x * slope.y := by
    dsimp only [tangentX, tangentY, Vector3.dot]
    ring1
  have yy : (tangentY slope).dot (tangentY slope) = 1 + slope.y * slope.y := by
    dsimp only [tangentY, Vector3.dot]
    ring1
  change _ = gram slope
  rw [gram, xx, xy, yy]

/-- The polynomial graph metric has unit coefficient denominators and unit principal-minor floors.

The analytic floors apply on any original parameter domain. In particular
they can be retained directly on each integration cell of the chart.
-/
public def polynomialMetric_admission (height : Sparse Rational 2) (domain : Point Rational → Prop) :
    (polynomialMetric height).Admission domain := by
  have positive : (0 : Rational) < 1 := by decide +kernel
  have denominator (point : Point Rational) :
      (1 : Rational) ≤ ((Sparse.constant 1 : Sparse Rational 2).eval point.environment) ^ 2 := by
    rw [Sparse.eval_constant]
    decide +kernel
  refine ⟨⟨1, positive, fun point _ => denominator point⟩, ⟨1, positive, fun point _ => denominator point⟩,
    ⟨1, positive, fun point _ => denominator point⟩, ⟨1, positive, ?_⟩, ⟨1, positive, ?_⟩⟩
  · intro point _
    change (1 : Rational) ≤ ((polynomialMetric height).formAt point).matrix.a
    rw [polynomialMetric_formAt]
    let slope := polynomialSlope height point
    have first : (gram slope).matrix.a = 1 + slope.x ^ 2 := by
      rw [gram, Gram.ofCoefficients_matrix]
      dsimp only [tangentX, Vector3.dot]
      ring1
    rw [first]
    have bound := Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct slope.x) 1
    have zero : (0 : Rational) + 1 = 1 := by decide +kernel
    have commute : slope.x ^ 2 + 1 = 1 + slope.x ^ 2 := by ring1
    exact zero ▸ commute ▸ bound
  · intro point _
    change (1 : Rational) ≤ ((polynomialMetric height).formAt point).determinant
    rw [polynomialMetric_formAt]
    exact gram_determinant_floor _

/-- The polynomial graph metric is everywhere positive definite on its original parameter plane. -/
public theorem polynomialMetric_admitted (height : Sparse Rational 2) (point : Point Rational) :
    (polynomialMetric height).Admitted point :=
  (polynomialMetric_admission height (fun _ => True)).admitted point True.intro

end Purelib.Geometry.Surfaces.Implicit.Graph
