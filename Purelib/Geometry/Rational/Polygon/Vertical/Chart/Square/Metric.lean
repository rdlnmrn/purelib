module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square
public import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Field.Admission
public import Purelib.Geometry.Plane.Metric.Field.Admission.BoxCheck
import Purelib.RationalFunctions.Multivariate.Composition.Denominator
import Purelib.Geometry.Plane.Point.BoxBounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # The original selected plane metric on regular polygon square cells -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane.Metric.Field (Admission)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Triangles

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- The concrete square chart is admitted everywhere on its original unit square. -/
theorem squareChart_admitted (surface : triangles.Surface) (cell : SquareCell triangles)
    (expressions : RationalMap.Expressions (surface.squareMap cell)) (point : Point Rational)
    (inside : BarycentricSquare.Domain point) : expressions.Admitted point :=
  let area := surface.positive cell.1
  let floor := Arithmetic.mul_pos_direct area (show (0 : Rational) < 1 / 27 by decide)
  ⟨surface.squareMap_defined cell point inside,
    (floor.trans_le (surface.squareDeterminantFloor cell expressions point inside)).ne'⟩

/-- Original physical metric admission transports to the same regular square chart's actual pulled metric.

The original field and supplied chart partials remain indices of the
pullback. Exact cell image containment invokes the physical metric
hypothesis only at the square's actual physical point.
-/
theorem squareMetric_admitted (surface : triangles.Surface) (cell : SquareCell triangles)
    {metric : Field} {expressions : RationalMap.Expressions (surface.squareMap cell)}
    (pullback : Field.Pullback metric expressions)
    (admitted : ∀ physical, faceContains (triangles.faces[cell.1.val]'cell.1.isLt) physical →
      metric.Admitted physical)
    (point : Point Rational) (inside : BarycentricSquare.Domain point) : pullback.source.Admitted point := by
  let original := surface.squareChart_admitted cell expressions point inside
  let data := RationalMap.Differential.ofPoint expressions point original
  have belongs := (surface.squareImages cell (mem_squareCells _ _) point inside).2
  have physical := admitted ((surface.squareMap cell).eval point) belongs
  exact pullback.source_admitted data (data.image_eq.symm ▸ physical)

/-- Check the original composed field on its exact generated square and finite requested budget.

Successful floors and unresolved cells keep their original unit parameters.
The field coefficients are composed with the physical chart without
changing the Gram matrix by congruence.
-/
def checkSquareMetric (surface : triangles.Surface) (cell : SquareCell triangles)
    (metric : Field) (depth : Nat) : Admission.BoxCheck Box.unit
      (metric.compose (surface.squareMap cell)) depth :=
  Admission.prepareBox Box.unit (metric.compose (surface.squareMap cell)) depth

/-- A checked native failure gives a physical violation at the same original square image. -/
theorem squareMetricViolation (surface : triangles.Surface) (cell : SquareCell triangles)
    (metric : Field)
    (witness : Admission.BoxViolation Box.unit (metric.compose (surface.squareMap cell))) :
    ¬ metric.Admitted ((surface.squareMap cell).eval witness.point) := by
  intro admitted
  let map := surface.squareMap cell
  have inside : BarycentricSquare.Domain witness.point := witness.inside
  have defined := surface.squareMap_defined cell witness.point inside
  apply witness.excluded
  exact ⟨metric.compose_defined map witness.point defined admitted.1,
    (metric.compose_form map witness.point defined admitted.1).symm ▸ admitted.2⟩

/-- A stock unit-box check of the composed physical coefficients admits the original metric at every cell image.

The composed field here does not change the matrix by a Jacobian. Its
unreduced quotient domains recover the original coefficient denominators
via the same actual chart coordinates. The physical Gram form then reads
the same first coefficient and determinant admitted by the unit-box check.
-/
theorem squareImageMetric_admitted (surface : triangles.Surface) (cell : SquareCell triangles)
    (metric : Field)
    (admission : (metric.compose (surface.squareMap cell)).Admission (Admission.BoxDomain Box.unit))
    (point : Point Rational) (inside : BarycentricSquare.Domain point) :
    metric.Admitted ((surface.squareMap cell).eval point) := by
  let map := surface.squareMap cell
  let source := metric.compose map
  have sourceAdmitted : source.Admitted point := admission.admitted point inside
  have mapDefined : map.Defined point := surface.squareMap_defined cell point inside
  have coordinateDefined := map.coordinate_defined point mapDefined
  have coefficient (expression : RationalFunction 2)
      (domain : (expression.compose (environment map)).Defined (environment point)) :
      expression.Defined (environment (map.eval point)) :=
    RationalFunction.defined_congr expression _ _ (fun index => (map.coordinate_eval point index).symm)
      ((RationalFunction.defined_compose_iff expression _ _ coordinateDefined).mp domain)
  have defined : metric.Defined (map.eval point) :=
    ⟨coefficient metric.xx sourceAdmitted.1.1, coefficient metric.xy sourceAdmitted.1.2.1,
      coefficient metric.yy sourceAdmitted.1.2.2⟩
  exact ⟨defined, (metric.compose_form map point mapDefined defined) ▸ sourceAdmitted.2⟩

/-- Reflect a composed coefficient floor to the original quotient on the exact square image.

The two original clearing denominators are bounded on the native square.
The stock quotient floor can then be divided by their positive upper
bounds, keeping the original physical coefficient's denominator.
-/
def squareImageDenominatorFloor (surface : triangles.Surface) (cell : SquareCell triangles)
    (input : RationalFunction 2)
    (retained : Field.FloorOn (Admission.BoxDomain Box.unit)
      (fun point => (input.compose (environment (surface.squareMap cell))).denominator.eval (environment point) ^ 2)) :
    {lower : Rational // 0 < lower ∧ ∀ point, BarycentricSquare.Domain point →
      lower ≤ input.denominator.eval (environment ((surface.squareMap cell).eval point)) ^ 2} := by
  let map := surface.squareMap cell
  let firstTable := (input.numerator.substitute (environment map)).denominator
  let lastTable := (input.denominator.substitute (environment map)).denominator
  let bound (table : Sparse Rational 2) := (Sparse.Bounds.bounds table Box.unit.coordinateSqBound).value
  let firstUpper := max 1 (bound firstTable)
  let lastUpper := max 1 (bound lastTable)
  have positive (table : Sparse Rational 2) : 0 < max 1 (bound table) :=
    (show (0 : Rational) < 1 by decide).trans_le (Basic.le_max_left _ _)
  refine ⟨retained.val / (firstUpper * lastUpper),
    div_pos_direct retained.property.1 (Arithmetic.mul_pos_direct (positive _) (positive _)), ?_⟩
  intro point inside
  let limit (table : Sparse Rational 2) :
      table.eval (environment point) ^ 2 ≤ max 1 (bound table) := by
    have unitMember : Box.unit.Contains (⟨point.x, point.y⟩ : Canonical) := inside
    exact (Sparse.Bounds.value_sq_le table _ Box.unit.coordinateSqBound_nonneg
      (environment point) (point.environment_sq_le_coordinateSqBound Box.unit unitMember)).trans
      (Basic.le_max_right _ _)
  have defined := map.coordinate_defined point (surface.squareMap_defined cell point inside)
  have physical := input.imageDenominatorFloor_le (environment map) (environment point) defined
    (positive firstTable) (positive lastTable) (limit firstTable) (limit lastTable)
    (retained.property.2 point inside)
  exact physical.trans_eq (congrArg (fun value : Rational => value ^ 2)
    (Sparse.eval_congr _ _ _ (fun index => (map.coordinate_eval point index).symm)))

/-- The original physical principal minors inherit the checked composed field's positive floors. -/
theorem squareImagePrincipalLower (surface : triangles.Surface) (cell : SquareCell triangles)
    (metric : Field)
    (admission : (metric.compose (surface.squareMap cell)).Admission (Admission.BoxDomain Box.unit))
    (point : Point Rational) (inside : BarycentricSquare.Domain point) :
    let original := metric.formAt ((surface.squareMap cell).eval point)
    admission.firstLower ≤ original.matrix.a ∧ admission.determinantLower ≤ original.determinant := by
  have physical := surface.squareImageMetric_admitted cell metric admission point inside
  have form := metric.compose_form (surface.squareMap cell) point (surface.squareMap_defined cell point inside)
    physical.1
  rw [← form]
  exact ⟨admission.first.property.2 point inside, admission.determinant.property.2 point inside⟩

/-- Recover all five original physical metric floors on the exact same generated square image.

Each of the original coefficient denominator floors is reflected from its
actual composed expression. The two principal floor values use the same
Gram form at the same original physical image.
-/
def squareAdmission (surface : triangles.Surface) (cell : SquareCell triangles)
    (metric : Field)
    (retained : (metric.compose (surface.squareMap cell)).Admission (Admission.BoxDomain Box.unit)) :
    metric.Admission (surface.squareImage cell) := by
  let map := surface.squareMap cell
  let original (input : RationalFunction 2) (composed : Field.FloorOn (Admission.BoxDomain Box.unit)
      (fun point => (input.compose (environment map)).denominator.eval (environment point) ^ 2)) :
      Field.FloorOn (surface.squareImage cell) (fun point => input.denominator.eval (environment point) ^ 2) :=
    let paid := surface.squareImageDenominatorFloor cell input composed
    ⟨paid.val, paid.property.1, fun _ physical => by
      obtain ⟨native, inside, image⟩ := physical
      exact image ▸ paid.property.2 native inside⟩
  refine ⟨original metric.xx retained.xxDenominator, original metric.xy retained.xyDenominator,
    original metric.yy retained.yyDenominator, ⟨retained.firstLower, retained.first.property.1, ?_⟩,
    ⟨retained.determinantLower, retained.determinant.property.1, ?_⟩⟩
  · intro point physical
    obtain ⟨native, inside, image⟩ := physical
    exact image ▸ (surface.squareImagePrincipalLower cell metric retained native inside).1
  · intro point physical
    obtain ⟨native, inside, image⟩ := physical
    exact image ▸ (surface.squareImagePrincipalLower cell metric retained native inside).2

/-- The original varying field is admitted on the exact union of the generated square charts.

Each stock metric check concerns only the corresponding composed
coefficients on a native unit box. The original physical point's
computed square preimage gives its genuine outer field admission.
-/
theorem squareFaceMetric_admitted (surface : triangles.Surface) (metric : Field)
    (admission : ∀ cell : SquareCell triangles,
      (metric.compose (surface.squareMap cell)).Admission (Admission.BoxDomain Box.unit))
    (face : Fin triangles.faces.length) (physical : Point Rational)
    (inside : faceContains (triangles.faces[face.val]'face.isLt) physical) :
    metric.Admitted physical := by
  let selected := surface.squareCoverage face physical inside
  let cell := selected.1
  let parameter := selected.2.val
  have unitMember : BarycentricSquare.Domain parameter := selected.2.property.2.2.1
  have image : (surface.squareMap cell).eval parameter = physical := selected.2.property.2.2.2.2
  exact image ▸ surface.squareImageMetric_admitted cell metric (admission cell) parameter unitMember

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

end
