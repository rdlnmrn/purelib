module

public import Purelib.Examples.Geometry.Paraboloid.Triangle
public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.Chart
public import Purelib.Geometry.Surfaces.Atlas
-- Read the original exact diagonal coordinate function.
public import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-! # Exact polynomial coordinates of the original trimmed paraboloid -/

namespace Purelib.Examples.Geometry.Paraboloid.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.Graph (Patch)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The exact graph height in the original transverse variables. -/
public def height : Sparse Rational 2 :=
  let horizontal : Sparse Rational 2 := Sparse.atom 0
  let vertical : Sparse Rational 2 := Sparse.atom 1
  (horizontal.mul horizontal).add (vertical.mul vertical)

/-- The two coordinates of the original graph add their exact squared heights. -/
public theorem height_eval (point : Point Rational) :
    height.eval point.environment = point.x * point.x + point.y * point.y := by
  dsimp only [height]
  rw [Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_atom, Sparse.eval_atom]
  rfl

/-- The graph position retains the original transverse coordinates and literal polynomial height. -/
public def position (point : Point Rational) : Vector3 Rational :=
  Graph.polynomialPosition height 2 point

/-- Read the exact three original graph coordinates at the retained parameter. -/
public theorem position_eq (point : Point Rational) :
    position point = ⟨point.x, point.y, point.x * point.x + point.y * point.y⟩ := by
  change (⟨point.x, point.y, height.eval point.environment⟩ : Vector3 Rational) = _
  rw [height_eval]

/-- Regard the same finite Cartesian triple as an input to the original implicit equation. -/
@[expose] public def spatialCoordinate (point : Vector3 Rational) (coordinate : Fin 3) : Rational :=
  Graph.ambientCoordinate point coordinate

/-- Project the original spatial point by the original admitted graph coordinates. -/
public def parameter (patch : Patch equation ambient 2) (point : Vector3 Rational) : Point Rational :=
  patch.project (spatialCoordinate point)

/-- The trimmed level set retains the original ambient box, polynomial and transverse cut. -/
@[expose] public def Trimmed (patch : Patch equation ambient 2) (point : Vector3 Rational) : Prop :=
  ambient.Contains (spatialCoordinate point) ∧ equation.eval (spatialCoordinate point) = 0 ∧
    trim.Contains (parameter patch point)

/-- The actual polynomial chart projects to its exact original parameter. -/
public theorem position_project (patch : Patch equation ambient 2) (point : Point Rational) :
    parameter patch (position point) = point :=
  Graph.polynomialCoordinates_position height 2 point

/-- The original triangle’s polynomial lift stays in the admitted ambient box. -/
private theorem position_inside (patch : Patch equation ambient 2) (point : Point Rational)
    (inside : trim.Contains point) : ambient.Contains (spatialCoordinate (position point)) := by
  have admitted : (0 ≤ point.x ∧ point.x ≤ 1) ∧ (0 ≤ point.y ∧ point.y ≤ 1) :=
    patch.triangle_contains trim (verticesInside patch) inside
  intro coordinate
  rcases Purelib.Data.Fin.Cases.three coordinate with rfl | rfl | rfl
  · exact admitted.1
  · exact admitted.2
  · change (-1 : Rational) ≤ height.eval point.environment ∧ height.eval point.environment ≤ 3
    rw [height_eval]
    have hor := Arithmetic.mul_nonneg_direct admitted.1.1 admitted.1.1
    have ver := Arithmetic.mul_nonneg_direct admitted.2.1 admitted.2.1
    have nonneg := (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct hor ver)
    have upperHor := (Arithmetic.mul_le_mul_of_nonneg_left_direct admitted.1.2 admitted.1.1).trans_eq
      (Fraction.Field.mul_one_direct _)
    have upperVer := (Arithmetic.mul_le_mul_of_nonneg_left_direct admitted.2.2 admitted.2.1).trans_eq
      (Fraction.Field.mul_one_direct _)
    exact ⟨(show (-1 : Rational) ≤ 0 by decide +kernel).trans nonneg,
      (Arithmetic.add_le_add_direct upperHor upperVer).trans
        (((contains_iff point).mp inside).2.2.trans (by decide +kernel))⟩

/-- The given paraboloid equation reads the canonical polynomial graph in its original axes. -/
private theorem equation_readback (point : Vector3 Rational) :
    equation.eval (spatialCoordinate point) = (Graph.polynomialEquation height 2).eval (spatialCoordinate point) := by
  rw [equation_eval, Graph.polynomialEquation_eval]
  change point.s - (point.t * point.t + point.r * point.r) =
    point.s - height.eval (⟨point.t, point.r⟩ : Point Rational).environment
  rw [height_eval]

/-- The original chart identifies exactly the trimmed level set in the original ambient box. -/
public theorem chart (patch : Patch equation ambient 2) :
    Chart position (parameter patch) trim.Contains (Trimmed patch) :=
  Graph.polynomialChartOfReadback height 2 equation ambient trim.Contains (position_inside patch)
    (fun point _ => equation_readback point)

/-- An original oriented trim edge has its exact level-set point at every original unit clock. -/
public theorem edge_position (patch : Patch equation ambient 2) (side : Fin 3) {time : Rational}
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Trimmed patch (position (trim.edge side time)) :=
  (chart patch).image_mem _ (trim.edge_contains side time lower upper)

/-- The chart's oriented diagonal reads every coordinate of the original curved zero trace. -/
public theorem diagonal_position (time : Rational) (coordinate : Fin 3) :
    spatialCoordinate (position (trim.edge 1 time)) coordinate = diagonalPoint time coordinate := by
  rw [diagonal_project]
  rcases Purelib.Data.Fin.Cases.three coordinate with rfl | rfl | rfl
  · rfl
  · rfl
  · exact height_eval _

/-- An original coordinate atom has its exact sparse formal derivative. -/
private theorem atom_partial (environment : Fin 2 → Rational) (coordinate direction : Fin 2) :
    (Sparse.derivative direction (Sparse.atom coordinate)).eval environment =
      if coordinate = direction then 1 else 0 :=
  (RationalFunction.derivative_eval_ofPolynomial direction environment (Sparse.atom coordinate)).symm.trans
    (RationalFunction.derivative_eval_coordinate environment coordinate direction)

/-- The two formal slope components of the original chart are twice the respective coordinates. -/
public theorem height_slope (point : Point Rational) :
    Graph.polynomialSlope height point = ⟨2 * point.x, 2 * point.y⟩ := by
  apply Point.ext
  · change (height.derivative 0).eval point.environment = 2 * point.x
    unfold height
    rw [Sparse.eval_partial_add, Sparse.eval_partial_mul, Sparse.eval_partial_mul]
    rw [atom_partial, atom_partial, Sparse.eval_atom, Sparse.eval_atom]
    change 1 * point.x + point.x * 1 + (0 * point.y + point.y * 0) = _
    ring1
  · change (height.derivative 1).eval point.environment = 2 * point.y
    unfold height
    rw [Sparse.eval_partial_add, Sparse.eval_partial_mul, Sparse.eval_partial_mul]
    rw [atom_partial, atom_partial, Sparse.eval_atom, Sparse.eval_atom]
    change 0 * point.x + point.x * 0 + (1 * point.y + point.y * 1) = _
    ring1

/-- The retained metric is the induced field of the exact original polynomial chart. -/
@[expose] public def metric : Field := Graph.polynomialMetric height

/-- The induced metric's three entries are the exact tangent pairings of this paraboloid. -/
public theorem metric_formAt (point : Point Rational) :
    metric.formAt point = Gram.ofCoefficients (1 + 4 * point.x ^ 2)
      (4 * point.x * point.y) (1 + 4 * point.y ^ 2) := by
  rw [metric, Graph.polynomialMetric_formAt, height_slope, Graph.gram]
  change Gram.ofCoefficients (1 * 1 + 0 * 0 + (2 * point.x) * (2 * point.x))
    (1 * 0 + 0 * 1 + (2 * point.x) * (2 * point.y))
    (0 * 0 + 1 * 1 + (2 * point.y) * (2 * point.y)) = _
  congr 1 <;> ring1

/-- Retain the exact global induced metric floors on any original chart domain. -/
public def metricAdmission (domain : Point Rational → Prop) : metric.Admission domain :=
  Graph.polynomialMetric_admission height domain

/-- The exact induced metric has no poles and is positive on the whole original chart. -/
public theorem metric_admitted (point : Point Rational) : metric.Admitted point :=
  (metricAdmission (fun _ => True)).admitted point True.intro

end Purelib.Examples.Geometry.Paraboloid.Triangle
