module

public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.RationalFunctions.Multivariate.Composition
public import Purelib.RationalFunctions.Multivariate.Identity
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Data.Vector.Basic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix
public import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Original rational plane maps and retained Jacobian expressions

A rational map is the original plane point whose two coordinates are rational
functions. Its actual partial banks retain those original coordinate owners.
The Jacobian, its partials, determinant and inverse consume those same banks,
with every defining identity preserved at the original finite indices.
-/

public section

namespace Purelib.Geometry.Plane.Point

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- A rational plane map retains the original point owner with its two original rational-function coordinates. -/
abbrev RationalMap := Point (RationalFunction 2)

namespace RationalMap

/-- Both original map coordinate denominators are nonzero at the original source point. -/
@[expose] def Defined (map : RationalMap) (point : Point Rational) : Prop :=
  map.x.Defined (Point.environment point) ∧ map.y.Defined (Point.environment point)

/-- Decide the same original two map denominator conditions by exact rational arithmetic. -/
instance definedDecidable (map : RationalMap) (point : Point Rational) : Decidable (map.Defined point) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Read the original rational map coordinates at the same original source point. -/
@[expose] def eval (map : RationalMap) (point : Point Rational) : Point Rational :=
  ⟨map.x.eval (Point.environment point), map.y.eval (Point.environment point)⟩

/-- Compose the original outer coordinate owners with the original inner map coordinate environment. -/
@[expose] def compose (outer inner : RationalMap) : RationalMap :=
  let coordinates := Point.environment inner
  ⟨outer.x.compose coordinates, outer.y.compose coordinates⟩

/-- Each original finite map coordinate is defined on the same original two-coordinate domain. -/
theorem coordinate_defined (map : RationalMap) (point : Point Rational) (defined : map.Defined point)
    (index : Fin 2) : (Point.environment map index).Defined (Point.environment point) := by
  dsimp only [Point.environment]
  split
  · exact defined.1
  · exact defined.2

/-- The original image point reads the same actual rational coordinate at every original finite index. -/
theorem coordinate_eval (map : RationalMap) (point : Point Rational) (index : Fin 2) :
    Point.environment (map.eval point) index = (Point.environment map index).eval (Point.environment point) := by
  by_cases first : index.val = 0
  · have value : index = 0 := Fin.ext first
    rewrite [value, Point.environment_zero, Point.environment_zero]
    rfl
  · have second : index.val = 1 := by omega0
    have value : index = 1 := Fin.ext second
    rewrite [value, Point.environment_one, Point.environment_one]
    rfl

/-- Every original composed map coordinate is the quotient composition of those same original coordinate owners. -/
theorem coordinate_compose (outer inner : RationalMap) (index : Fin 2) :
    Point.environment (outer.compose inner) index =
      (Point.environment outer index).compose (Point.environment inner) := by
  by_cases first : index.val = 0
  · have value : index = 0 := Fin.ext first
    rewrite [value, Point.environment_zero, Point.environment_zero]
    rfl
  · have second : index.val = 1 := by omega0
    have value : index = 1 := Fin.ext second
    rewrite [value, Point.environment_one, Point.environment_one]
    rfl

/-- Original inner coordinate and outer image domains define both actual composed coordinate owners. -/
theorem compose_defined (outer inner : RationalMap) (point : Point Rational) (innerDefined : inner.Defined point)
    (outerDefined : outer.Defined (inner.eval point)) : (outer.compose inner).Defined point :=
  ⟨RationalFunction.defined_compose _ _ _ (inner.coordinate_defined point innerDefined)
      (RationalFunction.defined_congr outer.x _ _ (inner.coordinate_eval point) outerDefined.1),
    RationalFunction.defined_compose _ _ _ (inner.coordinate_defined point innerDefined)
      (RationalFunction.defined_congr outer.y _ _ (inner.coordinate_eval point) outerDefined.2)⟩

/-- The actual original composed map image equals the two successive original map images on their same domains. -/
theorem compose_eval (outer inner : RationalMap) (point : Point Rational) (innerDefined : inner.Defined point)
    (outerDefined : outer.Defined (inner.eval point)) :
    (outer.compose inner).eval point = outer.eval (inner.eval point) := by
  apply Point.ext
  · exact (RationalFunction.eval_compose _ _ _ (inner.coordinate_defined point innerDefined)
      (RationalFunction.defined_congr outer.x _ _ (inner.coordinate_eval point) outerDefined.1)).trans
        (RationalFunction.eval_congr outer.x _ _ (fun index => (inner.coordinate_eval point index).symm))
  · exact (RationalFunction.eval_compose _ _ _ (inner.coordinate_defined point innerDefined)
      (RationalFunction.defined_congr outer.y _ _ (inner.coordinate_eval point) outerDefined.2)).trans
        (RationalFunction.eval_congr outer.y _ _ (fun index => (inner.coordinate_eval point index).symm))

/-- The original first partial bank retains the two coordinate directions and two original map components. -/
abbrev FirstDerivatives := Data.Vector (Data.Vector (RationalFunction 2) 2) 2

namespace FirstDerivatives

/-- The supplied original first bank differentiates the same original map coordinate at every finite index. -/
@[expose] def Equations (map : RationalMap) (bank : FirstDerivatives) : Prop :=
  ∀ direction component, (bank.get direction).get component =
    (Point.environment map component).derivative direction

/-- Materialize the four genuine original first partials once without constructing any second or inverse bank. -/
@[expose] def ofMap (map : RationalMap) : FirstDerivatives :=
  vectorOfFn (fun direction => vectorOfFn (fun component =>
    (Point.environment map component).derivative direction))

/-- Each stored original first-partial occurrence reads its same original quotient-derivative procedure. -/
theorem ofMap_get (map : RationalMap) (direction component : Fin 2) :
    ((ofMap map).get direction).get component = (Point.environment map component).derivative direction := by
  dsimp only [ofMap]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The computing first bank has its exact original map-coordinate derivative equations. -/
theorem ofMap_equations (map : RationalMap) : Equations map (ofMap map) := ofMap_get map

/-- The same original literal derivative equations identify complete retained first-bank vectors. -/
theorem unique {map : RationalMap} (first second : FirstDerivatives)
    (firstEquations : Equations map first) (secondEquations : Equations map second) : first = second := by
  apply Purelib.Data.Vector.Basic.vector_ext
  intro direction
  apply Purelib.Data.Vector.Basic.vector_ext
  intro component
  exact (firstEquations direction component).trans (secondEquations direction component).symm

/-- Every supplied genuine first partial retains its original coordinate denominator domain. -/
theorem defined {map : RationalMap} (bank : FirstDerivatives) (equations : Equations map bank)
    (point : Point Rational) (admitted : map.Defined point) (direction component : Fin 2) :
    ((bank.get direction).get component).Defined (Point.environment point) := by
  rewrite [equations direction component]
  exact RationalFunction.defined_derivative _ _ _ (map.coordinate_defined point admitted component)

end FirstDerivatives

/-- The original second partial bank retains both ordered directions and the original map component. -/
abbrev SecondDerivatives := Data.Vector FirstDerivatives 2

set_option genInjectivity false in
/-- Defining partial-derivative, Jacobian, determinant and inverse equations for rational map expressions. -/
structure ExpressionsLaws (map : RationalMap) (first : FirstDerivatives) (second : SecondDerivatives)
    (jacobian : Matrix (RationalFunction 2)) (jacobianDerivatives : Data.Vector (Matrix (RationalFunction 2)) 2)
    (determinant : RationalFunction 2) (inverse : Matrix (RationalFunction 2)) : Prop where
  /-- Each first partial differentiates its actual original map coordinate. -/
  first_eq : ∀ direction component, (first.get direction).get component =
    (Point.environment map component).derivative direction
  /-- Each second partial consumes the original first-bank entry. -/
  second_eq : ∀ direction previous component, ((second.get direction).get previous).get component =
    ((first.get previous).get component).derivative direction
  /-- All Jacobian entries consume those exact first-bank occurrences. -/
  jacobian_eq : jacobian = ⟨(first.get 0).get 0, (first.get 1).get 0,
    (first.get 0).get 1, (first.get 1).get 1⟩
  /-- Every Jacobian partial reads the original retained second-bank occurrences. -/
  jacobianDerivatives_eq : ∀ direction, jacobianDerivatives.get direction =
    ⟨((second.get direction).get 0).get 0, ((second.get direction).get 1).get 0,
      ((second.get direction).get 0).get 1, ((second.get direction).get 1).get 1⟩
  /-- The determinant consumes the same retained Jacobian. -/
  determinant_eq : determinant = jacobian.determinant
  /-- One retained reciprocal determinant scales the same original Jacobian adjugate. -/
  inverse_eq : inverse = Matrix.scalarScale (RationalFunction.inv determinant) jacobian.adjugate

set_option genInjectivity false in
/-- Retained actual rational map partials and Jacobian expressions with their original coordinate owner as index.

Second partials differentiate the retained first bank. The Jacobian and its
coordinate partials read those same ordered banks. Determinant and inverse
expressions consume the same retained Jacobian and its determinant cache.
-/
structure Expressions (map : RationalMap) where
  /-- The actual retained first coordinate partials of both original map components. -/
  first : FirstDerivatives
  /-- The actual second partials of those same retained first entries. -/
  second : SecondDerivatives
  /-- The retained rational Jacobian with original component rows and coordinate-direction columns. -/
  jacobian : Matrix (RationalFunction 2)
  /-- The actual coordinate partial matrices of the same original Jacobian. -/
  jacobianDerivatives : Data.Vector (Matrix (RationalFunction 2)) 2
  /-- The retained original rational Jacobian determinant. -/
  determinant : RationalFunction 2
  /-- The original rational inverse Jacobian expression. -/
  inverse : Matrix (RationalFunction 2)
  /-- Defining partial-derivative, Jacobian, determinant and inverse equations. -/
  laws : ExpressionsLaws map first second jacobian jacobianDerivatives determinant inverse

constructive_injectivity Expressions

namespace Expressions

variable {map : RationalMap}

/-- Each first partial differentiates its actual original map coordinate. -/
theorem first_eq (expressions : Expressions map) :
    ∀ direction component, (expressions.first.get direction).get component =
      (Point.environment map component).derivative direction :=
  expressions.laws.first_eq

/-- Each second partial consumes the original first-bank entry. -/
theorem second_eq (expressions : Expressions map) :
    ∀ direction previous component, ((expressions.second.get direction).get previous).get component =
      ((expressions.first.get previous).get component).derivative direction :=
  expressions.laws.second_eq

/-- All Jacobian entries consume those exact first-bank occurrences. -/
theorem jacobian_eq (expressions : Expressions map) :
    expressions.jacobian = ⟨(expressions.first.get 0).get 0, (expressions.first.get 1).get 0,
      (expressions.first.get 0).get 1, (expressions.first.get 1).get 1⟩ :=
  expressions.laws.jacobian_eq

/-- Every Jacobian partial reads the original retained second-bank occurrences. -/
theorem jacobianDerivatives_eq (expressions : Expressions map) :
    ∀ direction, expressions.jacobianDerivatives.get direction =
      ⟨((expressions.second.get direction).get 0).get 0, ((expressions.second.get direction).get 1).get 0,
        ((expressions.second.get direction).get 0).get 1, ((expressions.second.get direction).get 1).get 1⟩ :=
  expressions.laws.jacobianDerivatives_eq

/-- The determinant consumes the same retained Jacobian. -/
theorem determinant_eq (expressions : Expressions map) :
    expressions.determinant = expressions.jacobian.determinant :=
  expressions.laws.determinant_eq

/-- One retained reciprocal determinant scales the same original Jacobian adjugate. -/
theorem inverse_eq (expressions : Expressions map) :
    expressions.inverse = Matrix.scalarScale (RationalFunction.inv expressions.determinant)
      expressions.jacobian.adjugate :=
  expressions.laws.inverse_eq

/-- Construct the actual ordered partial banks, Jacobian and inverse expressions once from the original map. -/
@[expose] def ofMap (map : RationalMap) : Expressions map :=
  let first := FirstDerivatives.ofMap map
  let second := vectorOfFn (fun direction => vectorOfFn (fun previous => vectorOfFn (fun component =>
    ((first.get previous).get component).derivative direction)))
  let jacobian := ⟨(first.get 0).get 0, (first.get 1).get 0,
    (first.get 0).get 1, (first.get 1).get 1⟩
  let jacobianDerivatives := vectorOfFn (fun direction =>
    ⟨((second.get direction).get 0).get 0, ((second.get direction).get 1).get 0,
      ((second.get direction).get 0).get 1, ((second.get direction).get 1).get 1⟩)
  let determinant := jacobian.determinant
  let reciprocal := RationalFunction.inv determinant
  let inverse := Matrix.scalarScale reciprocal jacobian.adjugate
  ⟨first, second, jacobian, jacobianDerivatives, determinant, inverse,
    ⟨fun direction component => by
        change (vectorOfFn (fun direction => vectorOfFn (fun component =>
          (Point.environment map component).derivative direction)) direction).get component = _
        rewrite [vectorOfFn_apply]
        exact vectorOfFn_apply _ component,
      fun direction previous component => by
        change ((vectorOfFn (fun direction => vectorOfFn (fun previous => vectorOfFn (fun component =>
          ((first.get previous).get component).derivative direction))) direction).get previous).get component = _
        rewrite [vectorOfFn_apply, vectorOfFn_apply]
        exact vectorOfFn_apply _ component,
      rfl, fun direction => vectorOfFn_apply _ direction, rfl, rfl⟩⟩

/-- Full expression construction retains the same one materialized original first-bank builder result. -/
theorem ofMap_first (map : RationalMap) : (ofMap map).first = FirstDerivatives.ofMap map := rfl

/-- Independent expression banks of the same map have the same Jacobian expression.

Each retained bank supplies its own defining first-partial and Jacobian equations. Their complete
records remain independent; only the two original Jacobian expressions are compared.
-/
theorem jacobian_eq_of_map_eq {first last : RationalMap}
    (firstExpressions : RationalMap.Expressions first) (lastExpressions : RationalMap.Expressions last)
    (same : last = first) : lastExpressions.jacobian = firstExpressions.jacobian := by
  cases same
  rw [lastExpressions.jacobian_eq, firstExpressions.jacobian_eq]
  apply Matrix.ext
  · exact (lastExpressions.first_eq 0 0).trans (firstExpressions.first_eq 0 0).symm
  · exact (lastExpressions.first_eq 1 0).trans (firstExpressions.first_eq 1 0).symm
  · exact (lastExpressions.first_eq 0 1).trans (firstExpressions.first_eq 0 1).symm
  · exact (lastExpressions.first_eq 1 1).trans (firstExpressions.first_eq 1 1).symm

/-- The retained second partial differentiates its original map coordinate in the same ordered directions. -/
theorem second_original (expressions : Expressions map) (direction previous component : Fin 2) :
    ((expressions.second.get direction).get previous).get component =
      ((Point.environment map component).derivative previous).derivative direction :=
  (expressions.second_eq direction previous component).trans
    (congrArg (RationalFunction.derivative direction) (expressions.first_eq previous component))

/-- Both orders of the same retained map second partial have identical actual rational readings. -/
theorem second_commute (expressions : Expressions map) (point : Point Rational)
    (direction previous component : Fin 2) :
    (((expressions.second.get direction).get previous).get component).eval (Point.environment point) =
      (((expressions.second.get previous).get direction).get component).eval (Point.environment point) := by
  rewrite [expressions.second_original, expressions.second_original]
  exact RationalFunction.derivative_eval_commute direction previous _ _

/-- Every retained Jacobian partial is the actual entrywise partial of that same original Jacobian cache. -/
theorem jacobian_derivative_original (expressions : Expressions map) (direction : Fin 2) :
    expressions.jacobianDerivatives.get direction =
      Matrix.map (RationalFunction.derivative direction) expressions.jacobian := by
  rewrite [expressions.jacobianDerivatives_eq, expressions.jacobian_eq]
  exact Matrix.ext (expressions.second_eq direction 0 0) (expressions.second_eq direction 1 0)
    (expressions.second_eq direction 0 1) (expressions.second_eq direction 1 1)

/-- Adopt the complete supplied expression bank at an equal original map index without rebuilding any cache. -/
@[expose] def cast {source target : RationalMap} (original : Expressions source) (same : source = target) :
    Expressions target := same ▸ original

/-- Exact map-index transport preserves the complete original expression record. -/
theorem cast_original {source target : RationalMap} (original : Expressions source) (same : source = target) :
    HEq (original.cast same) original := by
  cases same
  rfl

/-- Exact map-index transport retains the actual supplied first-partial bank. -/
theorem cast_first {source target : RationalMap} (original : Expressions source) (same : source = target) :
    (original.cast same).first = original.first := by
  cases same
  rfl

/-- The same original map-index transport retains the actual supplied second-partial bank. -/
theorem cast_second {source target : RationalMap} (original : Expressions source) (same : source = target) :
    (original.cast same).second = original.second := by
  cases same
  rfl

/-- Exact map-index transport retains the same cached Jacobian expression. -/
theorem cast_jacobian {source target : RationalMap} (original : Expressions source) (same : source = target) :
    (original.cast same).jacobian = original.jacobian := by
  cases same
  rfl

/-- Exact map-index transport retains the same cached determinant expression. -/
theorem cast_determinant {source target : RationalMap} (original : Expressions source) (same : source = target) :
    (original.cast same).determinant = original.determinant := by
  cases same
  rfl

/-- Every retained first partial remains on its same original coordinate denominator domain. -/
theorem first_defined (expressions : Expressions map) (point : Point Rational) (defined : map.Defined point)
    (direction component : Fin 2) : ((expressions.first.get direction).get component).Defined
      (Point.environment point) :=
  FirstDerivatives.defined expressions.first expressions.first_eq point defined direction component

/-- Every retained second partial remains on the same actual first-bank denominator domain. -/
theorem second_defined (expressions : Expressions map) (point : Point Rational) (defined : map.Defined point)
    (direction previous component : Fin 2) :
    (((expressions.second.get direction).get previous).get component).Defined (Point.environment point) := by
  rewrite [expressions.second_eq]
  exact RationalFunction.defined_derivative _ _ _ (expressions.first_defined point defined previous component)

/-- The actual retained Jacobian is defined on the original map coordinate domain. -/
theorem jacobian_defined (expressions : Expressions map) (point : Point Rational) (defined : map.Defined point) :
    Matrix.RationalFunctions.Defined expressions.jacobian (Point.environment point) := by
  rewrite [expressions.jacobian_eq]
  exact ⟨expressions.first_defined point defined 0 0, expressions.first_defined point defined 1 0,
    expressions.first_defined point defined 0 1, expressions.first_defined point defined 1 1⟩

/-- Every actual cached Jacobian partial is defined on those same original map coordinate domains. -/
theorem jacobian_derivatives_defined (expressions : Expressions map) (point : Point Rational)
    (defined : map.Defined point) (direction : Fin 2) :
    Matrix.RationalFunctions.Defined (expressions.jacobianDerivatives.get direction) (Point.environment point) := by
  rewrite [expressions.jacobianDerivatives_eq]
  exact ⟨expressions.second_defined point defined direction 0 0,
    expressions.second_defined point defined direction 1 0, expressions.second_defined point defined direction 0 1,
    expressions.second_defined point defined direction 1 1⟩

/-- The same retained original determinant expression is defined on that Jacobian entry domain. -/
theorem determinant_defined (expressions : Expressions map) (point : Point Rational) (defined : map.Defined point) :
    expressions.determinant.Defined (Point.environment point) := by
  rewrite [expressions.determinant_eq]
  exact Matrix.RationalFunctions.defined_determinant _ _ (expressions.jacobian_defined point defined)

/-- The same original determinant expression reads the determinant of the actual cached Jacobian entries. -/
theorem determinant_eval (expressions : Expressions map) (point : Point Rational) (defined : map.Defined point) :
    expressions.determinant.eval (Point.environment point) =
      (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian).determinant := by
  rewrite [expressions.determinant_eq]
  exact Matrix.RationalFunctions.eval_determinant _ _ (expressions.jacobian_defined point defined)

/-- The actual inverse expression retains the original Jacobian domains and the same nonzero determinant reading. -/
theorem inverse_defined (expressions : Expressions map) (point : Point Rational) (defined : map.Defined point)
    (nonzero : expressions.determinant.eval (Point.environment point) ≠ 0) :
    Matrix.RationalFunctions.Defined expressions.inverse (Point.environment point) := by
  rewrite [expressions.inverse_eq]
  exact Matrix.RationalFunctions.defined_scalarScale _ _ _ (RationalFunction.defined_inv _ _ nonzero)
    (Matrix.RationalFunctions.defined_adjugate _ _ (expressions.jacobian_defined point defined))

/-- Every composite first partial reads the original outer partial bank times the same inner coordinate variations. -/
theorem first_compose {outer inner : RationalMap} (outerExpressions : Expressions outer)
    (innerExpressions : Expressions inner) (compositeExpressions : Expressions (outer.compose inner))
    (point : Point Rational) (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point))
    (direction component : Fin 2) :
    ((compositeExpressions.first.get direction).get component).eval (Point.environment point) =
      ((outerExpressions.first.get 0).get component).eval (Point.environment (inner.eval point)) *
        ((innerExpressions.first.get direction).get 0).eval (Point.environment point) +
      ((outerExpressions.first.get 1).get component).eval (Point.environment (inner.eval point)) *
        ((innerExpressions.first.get direction).get 1).eval (Point.environment point) := by
  rewrite [compositeExpressions.first_eq, coordinate_compose,
    RationalFunction.derivative_eval_compose _ _ _ (inner.coordinate_defined point innerDefined)
      (RationalFunction.defined_congr _ _ _ (inner.coordinate_eval point)
        (outer.coordinate_defined (inner.eval point) outerDefined component)) direction,
    outerExpressions.first_eq 0 component, outerExpressions.first_eq 1 component,
    innerExpressions.first_eq direction 0, innerExpressions.first_eq direction 1]
  have first := RationalFunction.eval_congr ((Point.environment outer component).derivative 0) _ _
    (fun index => (inner.coordinate_eval point index).symm)
  have second := RationalFunction.eval_congr ((Point.environment outer component).derivative 1) _ _
    (fun index => (inner.coordinate_eval point index).symm)
  exact congrArg₂ (fun left right : Rational =>
    left * ((Point.environment inner 0).derivative direction).eval (Point.environment point) +
      right * ((Point.environment inner 1).derivative direction).eval (Point.environment point)) first second

/-- Every actual composite second partial reads the four original Hessian and two original inner-second terms.

The retained ordered first/second banks supply each occurrence. Genuine
rational quotient composition and the original inner/outer denominator
domains prove the chain law without replacing any coordinate or partial bank. -/
theorem second_compose {outer inner : RationalMap} (outerExpressions : Expressions outer)
    (innerExpressions : Expressions inner) (compositeExpressions : Expressions (outer.compose inner))
    (point : Point Rational) (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point))
    (direction previous component : Fin 2) :
    (((compositeExpressions.second.get direction).get previous).get component).eval (Point.environment point) =
      (((outerExpressions.second.get 0).get 0).get component).eval (Point.environment (inner.eval point)) *
        ((innerExpressions.first.get direction).get 0).eval (Point.environment point) *
        ((innerExpressions.first.get previous).get 0).eval (Point.environment point) +
      (((outerExpressions.second.get 1).get 0).get component).eval (Point.environment (inner.eval point)) *
        ((innerExpressions.first.get direction).get 1).eval (Point.environment point) *
        ((innerExpressions.first.get previous).get 0).eval (Point.environment point) +
      ((((outerExpressions.second.get 0).get 1).get component).eval (Point.environment (inner.eval point)) *
        ((innerExpressions.first.get direction).get 0).eval (Point.environment point) *
        ((innerExpressions.first.get previous).get 1).eval (Point.environment point) +
        (((outerExpressions.second.get 1).get 1).get component).eval (Point.environment (inner.eval point)) *
          ((innerExpressions.first.get direction).get 1).eval (Point.environment point) *
          ((innerExpressions.first.get previous).get 1).eval (Point.environment point)) +
      (((outerExpressions.first.get 0).get component).eval (Point.environment (inner.eval point)) *
        (((innerExpressions.second.get direction).get previous).get 0).eval (Point.environment point) +
        ((outerExpressions.first.get 1).get component).eval (Point.environment (inner.eval point)) *
          (((innerExpressions.second.get direction).get previous).get 1).eval (Point.environment point)) := by
  rewrite [compositeExpressions.second_original, coordinate_compose,
    RationalFunction.derivative_eval_second_compose _ _ _ (inner.coordinate_defined point innerDefined)
      (RationalFunction.defined_congr _ _ _ (inner.coordinate_eval point)
        (outer.coordinate_defined (inner.eval point) outerDefined component)) direction previous]
  repeat rewrite [outerExpressions.second_original]
  repeat rewrite [innerExpressions.second_original]
  repeat rewrite [outerExpressions.first_eq]
  repeat rewrite [innerExpressions.first_eq]
  have a00 := RationalFunction.eval_congr (((Point.environment outer component).derivative 0).derivative 0) _ _
    (fun index => (inner.coordinate_eval point index).symm)
  have a10 := RationalFunction.eval_congr (((Point.environment outer component).derivative 0).derivative 1) _ _
    (fun index => (inner.coordinate_eval point index).symm)
  have a01 := RationalFunction.eval_congr (((Point.environment outer component).derivative 1).derivative 0) _ _
    (fun index => (inner.coordinate_eval point index).symm)
  have a11 := RationalFunction.eval_congr (((Point.environment outer component).derivative 1).derivative 1) _ _
    (fun index => (inner.coordinate_eval point index).symm)
  have a0 := RationalFunction.eval_congr ((Point.environment outer component).derivative 0) _ _
    (fun index => (inner.coordinate_eval point index).symm)
  have a1 := RationalFunction.eval_congr ((Point.environment outer component).derivative 1) _ _
    (fun index => (inner.coordinate_eval point index).symm)
  rewrite [a00, a10, a01, a11, a0, a1]
  rfl

/-- The actual original composite Jacobian is the product of the same outer image and inner source Jacobian readings. -/
theorem jacobian_compose {outer inner : RationalMap} (outerExpressions : Expressions outer)
    (innerExpressions : Expressions inner) (compositeExpressions : Expressions (outer.compose inner))
    (point : Point Rational) (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point)) :
    Matrix.RationalFunctions.eval (Point.environment point) compositeExpressions.jacobian =
      Matrix.mul (Matrix.RationalFunctions.eval (Point.environment (inner.eval point)) outerExpressions.jacobian)
        (Matrix.RationalFunctions.eval (Point.environment point) innerExpressions.jacobian) := by
  have first := first_compose outerExpressions innerExpressions compositeExpressions point innerDefined outerDefined 0 0
  have upper := first_compose outerExpressions innerExpressions compositeExpressions point innerDefined outerDefined 1 0
  have lower := first_compose outerExpressions innerExpressions compositeExpressions point innerDefined outerDefined 0 1
  have last := first_compose outerExpressions innerExpressions compositeExpressions point innerDefined outerDefined 1 1
  rewrite [compositeExpressions.jacobian_eq, outerExpressions.jacobian_eq, innerExpressions.jacobian_eq]
  exact Matrix.ext first upper lower last

/-- The actual composite Jacobian determinant is the product of the original signed outer and inner factors. -/
theorem determinant_compose {outer inner : RationalMap} (outerExpressions : Expressions outer)
    (innerExpressions : Expressions inner) (compositeExpressions : Expressions (outer.compose inner))
    (point : Point Rational) (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point)) :
    compositeExpressions.determinant.eval (Point.environment point) =
      outerExpressions.determinant.eval (Point.environment (inner.eval point)) *
        innerExpressions.determinant.eval (Point.environment point) := by
  rewrite [compositeExpressions.determinant_eval point (compose_defined outer inner point innerDefined outerDefined),
    jacobian_compose outerExpressions innerExpressions compositeExpressions point innerDefined outerDefined,
    Matrix.determinant_mul, outerExpressions.determinant_eval (inner.eval point) outerDefined,
    innerExpressions.determinant_eval point innerDefined]
  rfl

/-- The original map coordinate domains and same actual Jacobian determinant are admitted at this source point. -/
@[expose] def Admitted (expressions : Expressions map) (point : Point Rational) : Prop :=
  map.Defined point ∧ expressions.determinant.eval (Point.environment point) ≠ 0

/-- Decide the actual original map domains and cached Jacobian determinant condition. -/
instance admittedDecidable (expressions : Expressions map) (point : Point Rational) :
    Decidable (expressions.Admitted point) := inferInstanceAs (Decidable (_ ∧ _))

end Expressions

set_option genInjectivity false in
/-- The specification equalities retained by `Differential`. -/
structure DifferentialLaws {map : RationalMap} (expressions : Expressions map) (point image : Point Rational)
    (jacobian : Matrix Rational) (factor : Rational) (inverse : Matrix Rational)
    (derivatives : Data.Vector (Matrix Rational) 2) : Prop where
  /-- The image retains its exact original map evaluation. -/
  image_eq : image = map.eval point
  /-- The Jacobian consumes its same original rational expression cache. -/
  jacobian_eq : jacobian = Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian
  /-- The factor is the determinant of that same original Jacobian cache. -/
  factor_eq : factor = jacobian.determinant
  /-- One reciprocal factor scales that same original Jacobian adjugate. -/
  inverse_eq : inverse = Matrix.scalarScale factor⁻¹ jacobian.adjugate
  /-- Every numeric partial consumes the same actual retained rational partial matrix. -/
  derivatives_eq : ∀ direction, derivatives.get direction = Matrix.RationalFunctions.eval
    (Point.environment point) (expressions.jacobianDerivatives.get direction)

set_option genInjectivity false in
/-- The original rational map image, Jacobian, inverse and actual Jacobian partials at its same admitted source point.

The original map expression bank and point remain indices. Image and Jacobian
read those exact caches once. Its determinant factor is retained separately,
and one reciprocal factor scales the same original Jacobian adjugate.
-/
structure Differential {map : RationalMap} (expressions : Expressions map) (point : Point Rational)
    (admitted : expressions.Admitted point) where
  /-- The actual original target point read from the same map and source point. -/
  image : Point Rational
  /-- The actual retained original numeric Jacobian. -/
  jacobian : Matrix Rational
  /-- The retained signed original Jacobian determinant. -/
  factor : Rational
  /-- The retained actual inverse of the same original Jacobian. -/
  inverse : Matrix Rational
  /-- Both original numeric Jacobian coordinate partials. -/
  derivatives : Data.Vector (Matrix Rational) 2
  /-- The retained specification equalities for the rational map differential caches. -/
  laws : DifferentialLaws expressions point image jacobian factor inverse derivatives

constructive_injectivity Differential

namespace Differential

variable {map : RationalMap} {expressions : Expressions map} {point : Point Rational}
variable {admitted : expressions.Admitted point}

/-- The image retains its exact original map evaluation. -/
theorem image_eq (data : Differential expressions point admitted) : data.image = map.eval point :=
  data.laws.image_eq

/-- The Jacobian consumes its same original rational expression cache. -/
theorem jacobian_eq (data : Differential expressions point admitted) :
    data.jacobian = Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian :=
  data.laws.jacobian_eq

/-- The factor is the determinant of that same original Jacobian cache. -/
theorem factor_eq (data : Differential expressions point admitted) :
    data.factor = data.jacobian.determinant :=
  data.laws.factor_eq

/-- One reciprocal factor scales that same original Jacobian adjugate. -/
theorem inverse_eq (data : Differential expressions point admitted) :
    data.inverse = Matrix.scalarScale data.factor⁻¹ data.jacobian.adjugate :=
  data.laws.inverse_eq

/-- Every numeric partial consumes the same actual retained rational partial matrix. -/
theorem derivatives_eq (data : Differential expressions point admitted) (direction : Fin 2) :
    data.derivatives.get direction = Matrix.RationalFunctions.eval
      (Point.environment point) (expressions.jacobianDerivatives.get direction) :=
  data.laws.derivatives_eq direction

/-- Read the same original map image, Jacobian and partial caches, retaining one determinant-scaled inverse. -/
@[expose] def ofPoint (expressions : Expressions map) (point : Point Rational) (admitted : expressions.Admitted point) :
    Differential expressions point admitted :=
  let image := map.eval point
  let jacobian := Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian
  let factor := jacobian.determinant
  let reciprocal := factor⁻¹
  let inverse := Matrix.scalarScale reciprocal jacobian.adjugate
  let derivatives := vectorOfFn (fun direction => Matrix.RationalFunctions.eval
    (Point.environment point) (expressions.jacobianDerivatives.get direction))
  ⟨image, jacobian, factor, inverse, derivatives,
    ⟨rfl, rfl, rfl, rfl, fun direction => vectorOfFn_apply _ direction⟩⟩

/-- Every finite target-image coordinate reads the same original map coefficient at its same source point. -/
theorem image_original (data : Differential expressions point admitted) (component : Fin 2) :
    Point.environment data.image component = (Point.environment map component).eval (Point.environment point) :=
  (congrArg (fun image => Point.environment image component) data.image_eq).trans (map.coordinate_eval point component)

/-- Read the actual original coordinate-direction map variation directly from the retained numeric Jacobian. -/
@[expose] def coordinateDerivative (data : Differential expressions point admitted) (direction : Fin 2) :
    Point Rational :=
  if direction.val = 0 then ⟨data.jacobian.a, data.jacobian.c⟩ else ⟨data.jacobian.b, data.jacobian.d⟩

/-- Each original coordinate-direction variation reads the same original map first-bank occurrences. -/
theorem coordinateDerivative_eq (data : Differential expressions point admitted) (direction : Fin 2) :
    data.coordinateDerivative direction =
      ⟨((expressions.first.get direction).get 0).eval (Point.environment point),
        ((expressions.first.get direction).get 1).eval (Point.environment point)⟩ := by
  by_cases first : direction.val = 0
  · have index : direction = 0 := Fin.ext first
    rewrite [index, coordinateDerivative, data.jacobian_eq, expressions.jacobian_eq]
    rfl
  · have second : direction.val = 1 := by omega0
    have index : direction = 1 := Fin.ext second
    rewrite [index, coordinateDerivative, data.jacobian_eq, expressions.jacobian_eq]
    rfl

/-- Read an actual coordinate second variation directly from the same retained Jacobian partial bank. -/
@[expose] def coordinateSecondDerivative (data : Differential expressions point admitted) (outer inner : Fin 2) :
    Point Rational :=
  let variation := data.derivatives.get outer
  if inner.val = 0 then ⟨variation.a, variation.c⟩ else ⟨variation.b, variation.d⟩

/-- The coordinate second variation reads the same original ordered map second-bank occurrences. -/
theorem coordinateSecondDerivative_eq (data : Differential expressions point admitted) (outer inner : Fin 2) :
    data.coordinateSecondDerivative outer inner =
      ⟨(((expressions.second.get outer).get inner).get 0).eval (Point.environment point),
        (((expressions.second.get outer).get inner).get 1).eval (Point.environment point)⟩ := by
  by_cases first : inner.val = 0
  · have index : inner = 0 := Fin.ext first
    rewrite [index, coordinateSecondDerivative, data.derivatives_eq, expressions.jacobianDerivatives_eq]
    rfl
  · have second : inner.val = 1 := by omega0
    have index : inner = 1 := Fin.ext second
    rewrite [index, coordinateSecondDerivative, data.derivatives_eq, expressions.jacobianDerivatives_eq]
    rfl

/-- The retained Jacobian partial reads the actual entrywise partial of that same original rational Jacobian. -/
theorem derivative_original (data : Differential expressions point admitted) (direction : Fin 2) :
    data.derivatives.get direction = Matrix.RationalFunctions.eval (Point.environment point)
      (Matrix.map (RationalFunction.derivative direction) expressions.jacobian) :=
  (data.derivatives_eq direction).trans (congrArg (Matrix.RationalFunctions.eval (Point.environment point))
    (expressions.jacobian_derivative_original direction))

/-- The same original map second partials make both retained Jacobian cross-direction columns agree. -/
theorem mixed_derivatives (data : Differential expressions point admitted) :
    (data.derivatives.get 0).b = (data.derivatives.get 1).a ∧
      (data.derivatives.get 0).d = (data.derivatives.get 1).c := by
  rewrite [data.derivatives_eq 0, data.derivatives_eq 1,
    expressions.jacobianDerivatives_eq 0, expressions.jacobianDerivatives_eq 1]
  exact ⟨expressions.second_commute point 0 1 0, expressions.second_commute point 0 1 1⟩

/-- The retained signed factor reads the same original rational determinant expression. -/
theorem factor_original (data : Differential expressions point admitted) :
    data.factor = expressions.determinant.eval (Point.environment point) :=
  data.factor_eq.trans ((congrArg Matrix.determinant data.jacobian_eq).trans
    (expressions.determinant_eval point admitted.1).symm)

/-- The same retained Jacobian factor is nonzero by the original admitted determinant certificate. -/
theorem factor_ne_zero (data : Differential expressions point admitted) : data.factor ≠ 0 :=
  fun zero => admitted.2 (data.factor_original.symm.trans zero)

/-- A certified view retains the exact original Jacobian cache as its invertible matrix. -/
@[expose] def invertible (data : Differential expressions point admitted) : Matrix.Invertible Rational :=
  ⟨data.jacobian, fun zero => data.factor_ne_zero (data.factor_eq.trans zero)⟩

/-- The original retained inverse cache equals the inverse of that same certified original Jacobian view. -/
theorem inverse_original (data : Differential expressions point admitted) :
    data.inverse = data.invertible.inverse.matrix := by
  rewrite [data.inverse_eq, data.factor_eq]
  rfl

/-- The actual inverse cache times its same original Jacobian is the identity. -/
theorem inverse_mul (data : Differential expressions point admitted) :
    Matrix.mul data.inverse data.jacobian = Matrix.identity := by
  rewrite [data.inverse_original]
  exact data.invertible.inverse_mul_matrix

/-- The original Jacobian times its same retained inverse cache is the identity. -/
theorem mul_inverse (data : Differential expressions point admitted) :
    Matrix.mul data.jacobian data.inverse = Matrix.identity := by
  rewrite [data.inverse_original]
  exact data.invertible.mul_inverse_matrix

/-- The actual original rational inverse expression reads the same retained numeric inverse cache. -/
theorem inverse_eval (data : Differential expressions point admitted) :
    Matrix.RationalFunctions.eval (Point.environment point) expressions.inverse = data.inverse := by
  rewrite [expressions.inverse_eq, Matrix.RationalFunctions.eval_scalarScale,
    Matrix.RationalFunctions.eval_adjugate, RationalFunction.eval_inv _ _
      (expressions.determinant_defined point admitted.1) admitted.2,
    ← data.jacobian_eq, ← data.factor_original]
  exact data.inverse_eq.symm

/-- Contract the same original cached Jacobian partials with an actual coordinate velocity. -/
@[expose] def jacobianVariation (data : Differential expressions point admitted)
    (velocity : Point Rational) : Matrix Rational :=
  Matrix.add (Matrix.scalarScale velocity.x (data.derivatives.get 0))
    (Matrix.scalarScale velocity.y (data.derivatives.get 1))

/-- The product-rule derivative of a pushed field reads the same retained Jacobian and its actual partials. -/
@[expose] def pushforwardDerivative (data : Differential expressions point admitted)
    (velocity value derivative : Point Rational) : Point Rational :=
  let first := Vector.transform data.jacobian derivative
  let second := Vector.transform (data.jacobianVariation velocity) value
  ⟨first.x + second.x, first.y + second.y⟩

/-- Coordinate identities identify the original chart images and Jacobians at one genuinely admitted point.

Both maps, expression banks and numeric differentials remain independent original owners. Each
coordinate identity compares finite cross-products; the two admitted map domains supply the actual
nonzero denominators for both the value and derivative readbacks.
-/
theorem readings_of_identities {firstMap lastMap : RationalMap}
    (firstExpressions : RationalMap.Expressions firstMap) (lastExpressions : RationalMap.Expressions lastMap)
    (firstPoint lastPoint : Point Rational) (firstAdmitted : firstExpressions.Admitted firstPoint)
    (lastAdmitted : lastExpressions.Admitted lastPoint)
    (first : RationalMap.Differential firstExpressions firstPoint firstAdmitted)
    (last : RationalMap.Differential lastExpressions lastPoint lastAdmitted)
    (samePoint : lastPoint = firstPoint)
    (identities : ∀ component : Fin 2, (Point.environment lastMap component).Identity
      (Point.environment firstMap component)) :
    last.image = first.image ∧ last.jacobian = first.jacobian := by
  subst lastPoint
  have domains (component : Fin 2) :
      (Point.environment lastMap component).Defined (Point.environment firstPoint) ∧
      (Point.environment firstMap component).Defined (Point.environment firstPoint) :=
    ⟨lastMap.coordinate_defined firstPoint lastAdmitted.1 component,
      firstMap.coordinate_defined firstPoint firstAdmitted.1 component⟩
  have values (component : Fin 2) :
      (Point.environment lastMap component).eval (Point.environment firstPoint) =
        (Point.environment firstMap component).eval (Point.environment firstPoint) :=
    (identities component).eval _ (domains component).1 (domains component).2
  have derivatives (direction component : Fin 2) :
      ((Point.environment lastMap component).derivative direction).eval (Point.environment firstPoint) =
        ((Point.environment firstMap component).derivative direction).eval (Point.environment firstPoint) :=
    (identities component).derivative_eval direction _ (domains component).1 (domains component).2
  constructor
  · rw [last.image_eq, first.image_eq]
    apply Point.ext
    · exact values 0
    · exact values 1
  · rw [last.jacobian_eq, first.jacobian_eq, lastExpressions.jacobian_eq, firstExpressions.jacobian_eq]
    apply Matrix.ext
    · change ((lastExpressions.first.get 0).get 0).eval _ = ((firstExpressions.first.get 0).get 0).eval _
      rw [lastExpressions.first_eq 0 0, firstExpressions.first_eq 0 0]
      exact derivatives 0 0
    · change ((lastExpressions.first.get 1).get 0).eval _ = ((firstExpressions.first.get 1).get 0).eval _
      rw [lastExpressions.first_eq 1 0, firstExpressions.first_eq 1 0]
      exact derivatives 1 0
    · change ((lastExpressions.first.get 0).get 1).eval _ = ((firstExpressions.first.get 0).get 1).eval _
      rw [lastExpressions.first_eq 0 1, firstExpressions.first_eq 0 1]
      exact derivatives 0 1
    · change ((lastExpressions.first.get 1).get 1).eval _ = ((firstExpressions.first.get 1).get 1).eval _
      rw [lastExpressions.first_eq 1 1, firstExpressions.first_eq 1 1]
      exact derivatives 1 1

end Differential

open Purelib.Data.Rat

/-- Genuine first jets and the same quadratic norm make the actual angular quotient form closed.

The supplied form and norm retain their original rational-function owners.
Their exact quotient, value and first-partial equations concern the same
coordinate map and its retained genuine first jets. Mixed partials commute
on those original coordinates; neither a metric-frame nor an invertible
Jacobian, integral, source or boundary relation is assumed.
-/
theorem angular_curl_zero (coordinates : RationalMap) (first : FirstDerivatives)
    (first_original : FirstDerivatives.Equations coordinates first)
    (norm : RationalFunction 2) (forms : Data.Vector (RationalFunction 2) 2)
    (forms_original : ∀ direction, forms.get direction = RationalFunction.div (RationalFunction.sub
      (RationalFunction.mul coordinates.x ((first.get direction).get 1))
      (RationalFunction.mul coordinates.y ((first.get direction).get 0))) norm)
    (parameter : Rational) (point : Point Rational) (defined : coordinates.Defined point)
    (normDefined : norm.Defined (Point.environment point))
    (normNonzero : norm.eval (Point.environment point) ≠ 0)
    (normValue : norm.eval (Point.environment point) =
      (coordinates.eval point).x * (coordinates.eval point).x +
        parameter * (coordinates.eval point).y * (coordinates.eval point).y)
    (normFirst : ∀ direction, (norm.derivative direction).eval (Point.environment point) =
      2 * (coordinates.eval point).x * ((first.get direction).get 0).eval (Point.environment point) +
        2 * parameter * (coordinates.eval point).y * ((first.get direction).get 1).eval (Point.environment point)) :
    ((forms.get 1).derivative 0).eval (Point.environment point) -
      ((forms.get 0).derivative 1).eval (Point.environment point) = 0 := by
  have derivative (outer inner : Fin 2) :
      ((forms.get inner).derivative outer).eval (Point.environment point) =
        ((((first.get outer).get 0).eval (Point.environment point) *
              ((first.get inner).get 1).eval (Point.environment point) +
            (coordinates.eval point).x *
              (((first.get inner).get 1).derivative outer).eval (Point.environment point) -
          (((first.get outer).get 1).eval (Point.environment point) *
              ((first.get inner).get 0).eval (Point.environment point) +
            (coordinates.eval point).y *
              (((first.get inner).get 0).derivative outer).eval (Point.environment point))) *
            norm.eval (Point.environment point) -
          ((coordinates.eval point).x * ((first.get inner).get 1).eval (Point.environment point) -
            (coordinates.eval point).y * ((first.get inner).get 0).eval (Point.environment point)) *
              (norm.derivative outer).eval (Point.environment point)) /
          (norm.eval (Point.environment point) * norm.eval (Point.environment point)) := by
    have firstX := congrArg (fun input : RationalFunction 2 => input.eval (Point.environment point))
      (first_original outer 0)
    have firstY := congrArg (fun input : RationalFunction 2 => input.eval (Point.environment point))
      (first_original outer 1)
    rewrite [Point.environment_zero] at firstX
    rewrite [Point.environment_one] at firstY
    have innerX := FirstDerivatives.defined first first_original point defined inner 0
    have innerY := FirstDerivatives.defined first first_original point defined inner 1
    rewrite [forms_original, RationalFunction.derivative_eval_div _ _ _ _
      (RationalFunction.defined_sub _ _ _
        (RationalFunction.defined_mul _ _ _ defined.1 innerY)
        (RationalFunction.defined_mul _ _ _ defined.2 innerX)) normDefined normNonzero,
      RationalFunction.derivative_eval_sub _ _ _ _
        (RationalFunction.defined_mul _ _ _ defined.1 innerY)
        (RationalFunction.defined_mul _ _ _ defined.2 innerX),
      RationalFunction.derivative_eval_mul _ _ _ _ defined.1 innerY,
      RationalFunction.derivative_eval_mul _ _ _ _ defined.2 innerX,
      RationalFunction.eval_sub _ _ _
        (RationalFunction.defined_mul _ _ _ defined.1 innerY)
        (RationalFunction.defined_mul _ _ _ defined.2 innerX),
      RationalFunction.eval_mul, RationalFunction.eval_mul, ← firstX, ← firstY]
    rfl
  have mixed (component : Fin 2) :
      (((first.get 1).get component).derivative 0).eval (Point.environment point) =
        (((first.get 0).get component).derivative 1).eval (Point.environment point) := by
    rewrite [first_original 1 component, first_original 0 component]
    exact RationalFunction.derivative_eval_commute 0 1 (Point.environment point) _
  have nonzero := Fraction.Field.mul_ne_zero_direct normNonzero normNonzero
  rewrite [derivative 0 1, derivative 1 0, mixed 0, mixed 1, normFirst 0, normFirst 1]
  let p := (coordinates.eval point).x
  let q := (coordinates.eval point).y
  let px := ((first.get 0).get 0).eval (Point.environment point)
  let qx := ((first.get 0).get 1).eval (Point.environment point)
  let py := ((first.get 1).get 0).eval (Point.environment point)
  let qy := ((first.get 1).get 1).eval (Point.environment point)
  let mixedP := (((first.get 0).get 0).derivative 1).eval (Point.environment point)
  let mixedQ := (((first.get 0).get 1).derivative 1).eval (Point.environment point)
  let n := norm.eval (Point.environment point)
  let upper := ((px * qy + p * mixedQ - (qx * py + q * mixedP)) * n -
    (p * qy - q * py) * (2 * p * px + 2 * parameter * q * qx))
  let lower := ((py * qx + p * mixedQ - (qy * px + q * mixedP)) * n -
    (p * qx - q * px) * (2 * p * py + 2 * parameter * q * qy))
  change upper / (n * n) - lower / (n * n) = 0
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = (upper / (n * n)) * (n * n) - (lower / (n * n)) * (n * n) := by ring1
    _ = upper - lower := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      rfl
    _ = _ := by
      change n = p * p + parameter * q * q at normValue
      dsimp only [upper, lower]
      rewrite [normValue]
      ring1

end RationalMap

end Purelib.Geometry.Plane.Point

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Contract a retained rational coefficient matrix with the same original rational coordinate pair.

Only the two actual row products are constructed. No field instance for
raw rational functions, ambient extension, derivative bank or inverse is
introduced. Both original guarded coefficient owners remain inputs.
-/
@[expose] def matrixAction (matrix : Matrix (RationalFunction 2)) (coordinates : RationalMap) : RationalMap :=
  ⟨RationalFunction.add (RationalFunction.mul matrix.a coordinates.x) (RationalFunction.mul matrix.b coordinates.y),
    RationalFunction.add (RationalFunction.mul matrix.c coordinates.x) (RationalFunction.mul matrix.d coordinates.y)⟩

/-- The complete constructor is the first column of the original matrix product, without extra computed columns. -/
theorem matrixAction_original (matrix : Matrix (RationalFunction 2)) (coordinates : RationalMap) :
    matrixAction matrix coordinates =
      let product := Matrix.mul matrix (⟨coordinates.x, RationalFunction.constant 0,
        coordinates.y, RationalFunction.constant 0⟩ : Matrix (RationalFunction 2))
      (⟨product.a, product.c⟩ : RationalMap) := by rfl

/-- The two genuine input denominator domains admit their same retained matrix action. -/
theorem matrixAction_defined (matrix : Matrix (RationalFunction 2)) (coordinates : RationalMap)
    (point : Point Rational) (matrixDefined : Matrix.RationalFunctions.Defined matrix (environment point))
    (defined : coordinates.Defined point) : (matrixAction matrix coordinates).Defined point := by
  have product := Matrix.RationalFunctions.defined_mul (environment point) matrix
    (⟨coordinates.x, RationalFunction.constant 0, coordinates.y, RationalFunction.constant 0⟩ :
      Matrix (RationalFunction 2)) matrixDefined
    ⟨defined.1, RationalFunction.defined_constant _ _, defined.2, RationalFunction.defined_constant _ _⟩
  exact ⟨product.1, product.2.2.1⟩

/-- The original two rational row products read the same numeric matrix action at the genuine point. -/
theorem matrixAction_eval (matrix : Matrix (RationalFunction 2)) (coordinates : RationalMap)
    (point : Point Rational) (matrixDefined : Matrix.RationalFunctions.Defined matrix (environment point))
    (defined : coordinates.Defined point) :
    (matrixAction matrix coordinates).eval point =
      Vector.transform (Matrix.RationalFunctions.eval (environment point) matrix) (coordinates.eval point) := by
  have product := Matrix.RationalFunctions.eval_mul (environment point) matrix
    (⟨coordinates.x, RationalFunction.constant 0, coordinates.y, RationalFunction.constant 0⟩ :
      Matrix (RationalFunction 2)) matrixDefined
    ⟨defined.1, RationalFunction.defined_constant _ _, defined.2, RationalFunction.defined_constant _ _⟩
  exact Point.ext (congrArg Matrix.a product) (congrArg Matrix.c product)

/-- The genuine partial of the same retained action obeys the original matrix product rule.

The independent coefficient matrix and coordinate quotients retain their
actual denominators and formal partials. The result needs only a supplied
coordinate direction, not an invertible or higher derivative bank.
-/
theorem matrixAction_partial (matrix : Matrix (RationalFunction 2)) (coordinates : RationalMap)
    (point : Point Rational) (matrixDefined : Matrix.RationalFunctions.Defined matrix (environment point))
    (defined : coordinates.Defined point) (direction : Fin 2) :
    (⟨((matrixAction matrix coordinates).x.derivative direction).eval (environment point),
      ((matrixAction matrix coordinates).y.derivative direction).eval (environment point)⟩ : Point Rational) =
      let first := Vector.transform
        (Matrix.RationalFunctions.eval (environment point) (Matrix.map (RationalFunction.derivative direction) matrix))
        (coordinates.eval point)
      let last := Vector.transform (Matrix.RationalFunctions.eval (environment point) matrix)
        (⟨(coordinates.x.derivative direction).eval (environment point),
          (coordinates.y.derivative direction).eval (environment point)⟩ : Point Rational)
      (⟨first.x + last.x, first.y + last.y⟩ : Point Rational) := by
  have product := Matrix.RationalFunctions.derivative_eval_mul direction (environment point) matrix
    (⟨coordinates.x, RationalFunction.constant 0, coordinates.y, RationalFunction.constant 0⟩ :
      Matrix (RationalFunction 2)) matrixDefined
    ⟨defined.1, RationalFunction.defined_constant _ _, defined.2, RationalFunction.defined_constant _ _⟩
  exact Point.ext (congrArg Matrix.a product) (congrArg Matrix.c product)

section DenominatorBounds

open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)

/-- Genuine input-denominator floors bound both retained matrix-action denominators quantitatively.

The result follows the actual unreduced multiplication and addition
factories. Both supplied coefficient and coordinate owners remain inputs;
no rational identity or canceled-pole interpretation substitutes a domain.
Nonnegative floors are allowed, and positivity remains a separate input
when a later construction needs denominator exclusion.
-/
theorem matrixAction_denominator_lower (matrix : Matrix (RationalFunction 2)) (coordinates : RationalMap)
    (point : Point Rational) (matrixFloor vectorFloor : Rational)
    (matrixNonnegative : 0 ≤ matrixFloor) (vectorNonnegative : 0 ≤ vectorFloor)
    (matrixBounds : matrixFloor ≤ matrix.a.denominator.eval (Point.environment point) ∧
      matrixFloor ≤ matrix.b.denominator.eval (Point.environment point) ∧
      matrixFloor ≤ matrix.c.denominator.eval (Point.environment point) ∧
      matrixFloor ≤ matrix.d.denominator.eval (Point.environment point))
    (vectorBounds : vectorFloor ≤ coordinates.x.denominator.eval (Point.environment point) ∧
      vectorFloor ≤ coordinates.y.denominator.eval (Point.environment point)) :
    (matrixFloor * vectorFloor) ^ 2 ≤
        (matrixAction matrix coordinates).x.denominator.eval (Point.environment point) ∧
      (matrixFloor * vectorFloor) ^ 2 ≤
        (matrixAction matrix coordinates).y.denominator.eval (Point.environment point) := by
  have nonnegative := Arithmetic.mul_nonneg_direct matrixNonnegative vectorNonnegative
  have term (first last : RationalFunction 2)
      (firstBound : matrixFloor ≤ first.denominator.eval (Point.environment point))
      (lastBound : vectorFloor ≤ last.denominator.eval (Point.environment point)) :
      matrixFloor * vectorFloor ≤ first.denominator.eval (Point.environment point) *
        last.denominator.eval (Point.environment point) :=
    Arithmetic.mul_le_mul_direct firstBound lastBound vectorNonnegative (matrixNonnegative.trans firstBound)
  have product (first last : Rational) (firstBound : matrixFloor * vectorFloor ≤ first)
      (lastBound : matrixFloor * vectorFloor ≤ last) :
      (matrixFloor * vectorFloor) ^ 2 ≤ first * last :=
    (show (matrixFloor * vectorFloor) ^ 2 = (matrixFloor * vectorFloor) *
      (matrixFloor * vectorFloor) by ring1).trans_le
        (Arithmetic.mul_le_mul_direct firstBound lastBound nonnegative (nonnegative.trans firstBound))
  constructor
  · change _ ≤ ((matrix.a.denominator.mul coordinates.x.denominator).mul
      (matrix.b.denominator.mul coordinates.y.denominator)).eval (Point.environment point)
    rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
    exact product _ _ (term _ _ matrixBounds.1 vectorBounds.1) (term _ _ matrixBounds.2.1 vectorBounds.2)
  · change _ ≤ ((matrix.c.denominator.mul coordinates.x.denominator).mul
      (matrix.d.denominator.mul coordinates.y.denominator)).eval (Point.environment point)
    rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
    exact product _ _ (term _ _ matrixBounds.2.2.1 vectorBounds.1) (term _ _ matrixBounds.2.2.2 vectorBounds.2)

end DenominatorBounds

end Purelib.Geometry.Plane.Point.RationalMap

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Expressions

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The genuine composite second partials give the full variation of the same retained Jacobian product.

The original outer, inner and composite expression banks are retained.
Both actual coordinate domains are required, and every matrix entry is
read from the original scalar quotient chain law.
-/
theorem jacobianDerivative_compose {outer inner : RationalMap}
    (outerExpressions : Expressions outer) (innerExpressions : Expressions inner)
    (compositeExpressions : Expressions (outer.compose inner))
    (point : Point Rational) (innerDefined : inner.Defined point)
    (outerDefined : outer.Defined (inner.eval point)) (direction : Fin 2) :
    Matrix.RationalFunctions.eval (Point.environment point)
        (compositeExpressions.jacobianDerivatives.get direction) =
      Matrix.add
        (Matrix.mul
          (Matrix.add
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 0).eval (Point.environment point))
              (Matrix.RationalFunctions.eval (Point.environment (inner.eval point))
                (outerExpressions.jacobianDerivatives.get 0)))
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 1).eval (Point.environment point))
              (Matrix.RationalFunctions.eval (Point.environment (inner.eval point))
                (outerExpressions.jacobianDerivatives.get 1))))
          (Matrix.RationalFunctions.eval (Point.environment point) innerExpressions.jacobian))
        (Matrix.mul
          (Matrix.RationalFunctions.eval (Point.environment (inner.eval point)) outerExpressions.jacobian)
          (Matrix.RationalFunctions.eval (Point.environment point)
            (innerExpressions.jacobianDerivatives.get direction))) := by
  have entry := second_compose outerExpressions innerExpressions compositeExpressions
    point innerDefined outerDefined direction
  rewrite [compositeExpressions.jacobianDerivatives_eq, outerExpressions.jacobianDerivatives_eq 0,
    outerExpressions.jacobianDerivatives_eq 1, innerExpressions.jacobianDerivatives_eq,
    outerExpressions.jacobian_eq, innerExpressions.jacobian_eq]
  apply Matrix.ext
  · exact (entry 0 0).trans (by
      dsimp only [Matrix.RationalFunctions.eval, Matrix.map, Matrix.add, Matrix.mul, Matrix.scalarScale]
      ring1)
  · exact (entry 1 0).trans (by
      dsimp only [Matrix.RationalFunctions.eval, Matrix.map, Matrix.add, Matrix.mul, Matrix.scalarScale]
      ring1)
  · exact (entry 0 1).trans (by
      dsimp only [Matrix.RationalFunctions.eval, Matrix.map, Matrix.add, Matrix.mul, Matrix.scalarScale]
      ring1)
  · exact (entry 1 1).trans (by
      dsimp only [Matrix.RationalFunctions.eval, Matrix.map, Matrix.add, Matrix.mul, Matrix.scalarScale]
      ring1)

end Purelib.Geometry.Plane.Point.RationalMap.Expressions

end

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Differential

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane.Point.Vector (transform scale)

/-- Actual retained first and second jet composition transports the derivative of an arbitrary pushed field.

All three original differential caches remain operands. Their actual
Jacobian product and two coefficient-variation readbacks derive the full
product rule; the field can differ from the base velocity.
-/
private theorem pushforward_chain_values {innerMap outerMap resultMap : RationalMap}
    {innerExpressions : Expressions innerMap} {outerExpressions : Expressions outerMap}
    {resultExpressions : Expressions resultMap} {innerPoint outerPoint resultPoint : Point Rational}
    {innerAdmitted : innerExpressions.Admitted innerPoint} {outerAdmitted : outerExpressions.Admitted outerPoint}
    {resultAdmitted : resultExpressions.Admitted resultPoint}
    (inner : Differential innerExpressions innerPoint innerAdmitted)
    (outer : Differential outerExpressions outerPoint outerAdmitted)
    (result : Differential resultExpressions resultPoint resultAdmitted)
    (jacobian : result.jacobian = Matrix.mul outer.jacobian inner.jacobian)
    (variations : ∀ direction : Fin 2, result.derivatives.get direction =
      Matrix.add (Matrix.mul
        (outer.jacobianVariation (if direction = 0 then ⟨inner.jacobian.a, inner.jacobian.c⟩
          else ⟨inner.jacobian.b, inner.jacobian.d⟩)) inner.jacobian)
        (Matrix.mul outer.jacobian (inner.derivatives.get direction)))
    (velocity field derivative : Point Rational) :
    result.pushforwardDerivative velocity field derivative =
      outer.pushforwardDerivative (transform inner.jacobian velocity) (transform inner.jacobian field)
        (inner.pushforwardDerivative velocity field derivative) := by
  have first := variations 0
  have last := variations 1
  change result.derivatives.get 0 = Matrix.add
    (Matrix.mul (outer.jacobianVariation ⟨inner.jacobian.a, inner.jacobian.c⟩) inner.jacobian)
    (Matrix.mul outer.jacobian (inner.derivatives.get 0)) at first
  change result.derivatives.get 1 = Matrix.add
    (Matrix.mul (outer.jacobianVariation ⟨inner.jacobian.b, inner.jacobian.d⟩) inner.jacobian)
    (Matrix.mul outer.jacobian (inner.derivatives.get 1)) at last
  dsimp only [pushforwardDerivative, jacobianVariation]
  rewrite [jacobian, first, last]
  apply Point.ext
  all_goals
    dsimp only [jacobianVariation, transform, Matrix.mul, Matrix.add, Matrix.scalarScale]
    ring1

/-- The original expression-bank composition laws derive the full pushed-field chain on the same retained datums.

The supplied point-image, Jacobian and formal second-partial readbacks
belong to the original map caches. Numeric data are adopted through their
own defining equations; no replacement datum, curve or derivative bank
is constructed.
-/
theorem pushforward_chain {innerMap outerMap resultMap : RationalMap}
    {innerExpressions : Expressions innerMap} {outerExpressions : Expressions outerMap}
    {resultExpressions : Expressions resultMap} {point outerPoint : Point Rational}
    {innerAdmitted : innerExpressions.Admitted point} {outerAdmitted : outerExpressions.Admitted outerPoint}
    {resultAdmitted : resultExpressions.Admitted point}
    (inner : Differential innerExpressions point innerAdmitted)
    (outer : Differential outerExpressions outerPoint outerAdmitted)
    (result : Differential resultExpressions point resultAdmitted)
    (image : outerPoint = innerMap.eval point)
    (jacobianOriginal : Matrix.RationalFunctions.eval (Point.environment point) resultExpressions.jacobian =
      Matrix.mul (Matrix.RationalFunctions.eval (Point.environment (innerMap.eval point)) outerExpressions.jacobian)
        (Matrix.RationalFunctions.eval (Point.environment point) innerExpressions.jacobian))
    (variationsOriginal : ∀ direction : Fin 2,
      Matrix.RationalFunctions.eval (Point.environment point) (resultExpressions.jacobianDerivatives.get direction) =
        Matrix.add (Matrix.mul
          (Matrix.add
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 0).eval (Point.environment point))
              (Matrix.RationalFunctions.eval (Point.environment (innerMap.eval point))
                (outerExpressions.jacobianDerivatives.get 0)))
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 1).eval (Point.environment point))
              (Matrix.RationalFunctions.eval (Point.environment (innerMap.eval point))
                (outerExpressions.jacobianDerivatives.get 1))))
          (Matrix.RationalFunctions.eval (Point.environment point) innerExpressions.jacobian))
          (Matrix.mul
            (Matrix.RationalFunctions.eval (Point.environment (innerMap.eval point)) outerExpressions.jacobian)
            (Matrix.RationalFunctions.eval (Point.environment point)
              (innerExpressions.jacobianDerivatives.get direction))))
    (velocity field derivative : Point Rational) :
    result.pushforwardDerivative velocity field derivative =
      outer.pushforwardDerivative (transform inner.jacobian velocity) (transform inner.jacobian field)
        (inner.pushforwardDerivative velocity field derivative) := by
  have outerJacobian := outer.jacobian_eq.trans
    (congrArg (fun position => Matrix.RationalFunctions.eval (Point.environment position) outerExpressions.jacobian)
      image)
  have outerDerivative (direction : Fin 2) := (outer.derivatives_eq direction).trans
    (congrArg (fun position => Matrix.RationalFunctions.eval (Point.environment position)
      (outerExpressions.jacobianDerivatives.get direction)) image)
  have jacobian : result.jacobian = Matrix.mul outer.jacobian inner.jacobian := by
    rewrite [outerJacobian, inner.jacobian_eq]
    exact result.jacobian_eq.trans jacobianOriginal
  have variations (direction : Fin 2) : result.derivatives.get direction =
      Matrix.add (Matrix.mul
        (outer.jacobianVariation (if direction = 0 then ⟨inner.jacobian.a, inner.jacobian.c⟩
          else ⟨inner.jacobian.b, inner.jacobian.d⟩)) inner.jacobian)
        (Matrix.mul outer.jacobian (inner.derivatives.get direction)) := by
    have actual := variationsOriginal direction
    rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) direction with rfl | rfl
    all_goals
      dsimp only [jacobianVariation]
      rewrite [result.derivatives_eq, outerDerivative 0, outerDerivative 1, outerJacobian,
        inner.jacobian_eq, inner.derivatives_eq]
      rewrite [innerExpressions.jacobian_eq] at actual ⊢
      exact actual
  exact pushforward_chain_values inner outer result jacobian variations velocity field derivative

/-- Signed-speed factors retain squared acceleration and speed-derivative velocity terms.

The original differential datum acts on the same velocity and acceleration.
Its bilinear Jacobian-variation term scales quadratically, while the actual
speed derivative contributes the separate pushed velocity term.
-/
theorem acceleration_scale {map : RationalMap} {expressions : Expressions map} {point : Point Rational}
    {admitted : expressions.Admitted point} (data : Differential expressions point admitted)
    (velocity acceleration : Point Rational) (speed speedDerivative : Rational) :
    data.pushforwardDerivative (scale speed velocity) (scale speed velocity)
        ⟨speed * speed * acceleration.x + speedDerivative * velocity.x,
          speed * speed * acceleration.y + speedDerivative * velocity.y⟩ =
      (let first := data.pushforwardDerivative velocity velocity acceleration
       let last := transform data.jacobian velocity
       (⟨speed * speed * first.x + speedDerivative * last.x,
         speed * speed * first.y + speedDerivative * last.y⟩ : Point Rational)) := by
  apply Point.ext
  all_goals
    dsimp only [pushforwardDerivative, jacobianVariation, transform, scale,
      Matrix.mul, Matrix.add, Matrix.scalarScale]
    ring1

end Purelib.Geometry.Plane.Point.RationalMap.Differential

end
