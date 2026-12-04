module

public import Purelib.Geometry.Plane.Metric.Field.Admission
public import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Point.RationalMap.Polynomial
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Composition.Denominator
import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds

/-! # Metric margins under the original polynomial coordinate map -/

namespace Purelib.Geometry.Plane.Metric.Field.Admission

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- A polynomial coordinate map preserves the original denominator reading of a composed coefficient. -/
private theorem denominator_at (map : RationalMap) (unit : map.UnitDenominators)
    (input : RationalFunction 2) (point : Point Rational) :
    (input.compose (environment map)).denominator.eval (environment point) =
      input.denominator.eval (environment (map.eval point)) := by
  have components (index : Fin 2) : (environment map index).denominator.eval (environment point) = 1 := by
    rw [unit.coordinate_denominator, Sparse.eval_constant]
  exact (input.compose_denominator_of_unit_coordinates (environment map) _ components).trans
    (Sparse.eval_congr _ _ _ (fun index => (map.coordinate_eval point index).symm))

/-- Reflect the five retained margins through the given original polynomial coordinate map.

The preimage is selected for each point of the actual target domain. Unit
coordinate denominators preserve all three original metric denominators.
Composition of coefficients preserves the same Gram form and its minors.
-/
public def ofUnitComposition {metric : Field} {native physical : Point Rational → Prop}
    (map : RationalMap) (unit : map.UnitDenominators)
    (preimage : ∀ point, physical point → {tag : Point Rational // native tag ∧ map.eval tag = point})
    (saved : (metric.compose map).Admission native) : metric.Admission physical := by
  let transfer (input : RationalFunction 2)
      (floor : FloorOn native (fun point =>
        (input.compose (environment map)).denominator.eval (environment point) ^ 2)) :
      FloorOn physical (fun point => input.denominator.eval (environment point) ^ 2) :=
    ⟨floor.val, floor.property.1, fun point inside => by
      let original := preimage point inside
      have denominator := denominator_at map unit input original.val
      rw [original.property.2] at denominator
      exact (floor.property.2 original.val original.property.1).trans_eq (congrArg (· ^ 2) denominator)⟩
  let xx := transfer metric.xx saved.xxDenominator
  let xy := transfer metric.xy saved.xyDenominator
  let yy := transfer metric.yy saved.yyDenominator
  have defined (point : Point Rational) (inside : physical point) : metric.Defined point :=
    ⟨metric.xx.defined_of_square_lower _ _ xx.property.1 (xx.property.2 point inside),
      metric.xy.defined_of_square_lower _ _ xy.property.1 (xy.property.2 point inside),
      metric.yy.defined_of_square_lower _ _ yy.property.1 (yy.property.2 point inside)⟩
  have form (point : Point Rational) (inside : physical point) :
      let original := preimage point inside
      (metric.compose map).formAt original.val = metric.formAt point := by
    let original := preimage point inside
    have actual : metric.Defined (map.eval original.val) := original.property.2.symm ▸ defined point inside
    exact (metric.compose_form map original.val (unit.defined original.val) actual).trans
      (congrArg metric.formAt original.property.2)
  exact ⟨xx, xy, yy,
    ⟨saved.firstLower, saved.first.property.1, fun point inside =>
      (saved.first.property.2 (preimage point inside).val (preimage point inside).property.1).trans_eq
        (congrArg (fun value => value.matrix.a) (form point inside))⟩,
    ⟨saved.determinantLower, saved.determinant.property.1, fun point inside =>
      (saved.determinant.property.2 (preimage point inside).val (preimage point inside).property.1).trans_eq
        (congrArg (·.determinant) (form point inside))⟩⟩

/-- Transport the original metric margins to its scalar composition on a covered chart domain.

The original coordinate denominator squares bound the two clearing
factors in each actual composed quotient. The original principal minors
are evaluated at the same physical point, so their floor values are kept.
-/
public def compose {metric : Field} {native physical : Point Rational → Prop}
    (saved : metric.Admission physical) (map : RationalMap)
    (coordinateFloor : Fin 2 → Rational) (positive : ∀ index, 0 < coordinateFloor index)
    (defined : ∀ point, native point → map.Defined point)
    (covered : ∀ point, native point → physical (map.eval point))
    (bounded : ∀ point, native point → ∀ index,
      coordinateFloor index ≤ (environment map index).denominator.eval (environment point) ^ 2) :
    (metric.compose map).Admission native := by
  let transfer (input : RationalFunction 2)
      (outer : FloorOn physical (fun point => input.denominator.eval (environment point) ^ 2)) :
      FloorOn native (fun point => (input.compose (environment map)).denominator.eval (environment point) ^ 2) :=
    ⟨input.compositionDenominatorFloor coordinateFloor outer.val,
      input.compositionDenominatorFloor_pos coordinateFloor outer.val positive outer.property.1,
      fun point inside => by
        have outerRead := (outer.property.2 (map.eval point) (covered point inside)).trans_eq
          (congrArg (· ^ 2) (Sparse.eval_congr _ _ _ (map.coordinate_eval point)))
        exact input.compositionDenominatorFloor_le (environment map) (environment point) coordinateFloor outer.val
          (map.coordinate_defined point (defined point inside)) positive (bounded point inside) outer.property.1
          outerRead⟩
  have form (point : Point Rational) (inside : native point) :
      (metric.compose map).formAt point = metric.formAt (map.eval point) :=
    metric.compose_form map point (defined point inside) (saved.defined _ (covered point inside))
  exact ⟨transfer metric.xx saved.xxDenominator, transfer metric.xy saved.xyDenominator,
    transfer metric.yy saved.yyDenominator,
    ⟨saved.firstLower, saved.first.property.1, fun point inside =>
      (saved.first.property.2 (map.eval point) (covered point inside)).trans_eq
        (congrArg (fun value => value.matrix.a) (form point inside).symm)⟩,
    ⟨saved.determinantLower, saved.determinant.property.1, fun point inside =>
      (saved.determinant.property.2 (map.eval point) (covered point inside)).trans_eq
        (congrArg (·.determinant) (form point inside).symm)⟩⟩

end Purelib.Geometry.Plane.Metric.Field.Admission
