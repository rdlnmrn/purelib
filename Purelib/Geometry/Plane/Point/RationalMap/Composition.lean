module

public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.RationalFunctions.Multivariate.Composition.Realization
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained realizations of original rational map compositions

The output remains the original rational point owner. Its two coordinate
construction certificates share the same supplied original source clearing
bank. Both literal composition and guarded homogeneous construction obey
the same original domain, point and supplied-partial chain laws.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Composition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source Guarded)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition
  renaming Realization → ScalarRealization
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The original map domain supplies both coordinate guards of its same shared clearing bank. -/
theorem source_defined (inner : RationalMap) (source : Source (Point.environment inner))
    (point : Point Rational) (defined : inner.Defined point) : source.Defined (Point.environment point) :=
  ⟨defined.1, defined.2⟩

set_option genInjectivity false in
/-- Actual coordinate-construction provenance indexed by both original maps and the same original output point.

Both scalar realizations consume the identical supplied source clearing
bank. They retain the actual guarded caches or literal construction
equations; no replacement map or assumed point/derivative law is supplied.
-/
structure Realization (outer inner : RationalMap) (source : Source (Point.environment inner))
    (result : RationalMap) where
  /-- The original first output coordinate retains its actual original construction. -/
  first : ScalarRealization outer.x source result.x
  /-- The second output coordinate shares the same original source bank. -/
  second : ScalarRealization outer.y source result.y

constructive_injectivity Realization

namespace Realization

variable {outer inner result : RationalMap} {source : Source (Point.environment inner)}

/-- Adopt the two supplied coordinate constructions at their same original output point. -/
@[expose] def ofCaches (outer inner : RationalMap) (source : Source (Point.environment inner))
    (result : RationalMap) (first : ScalarRealization outer.x source result.x)
    (second : ScalarRealization outer.y source result.y) : Realization outer inner source result :=
  ⟨first, second⟩

/-- Adopt a supplied literal original map composition without changing its original coordinate owners. -/
@[expose] def ofOriginal (outer inner : RationalMap) (source : Source (Point.environment inner))
    (result : RationalMap) (same : result = outer.compose inner) : Realization outer inner source result :=
  ⟨.original (congrArg Point.x same), .original (congrArg Point.y same)⟩

/-- Adopt both actual guarded coordinate banks and retain their original point result once. -/
@[expose] def ofGuarded (first : Guarded outer.x source) (second : Guarded outer.y source) :
    Σ result : RationalMap, Realization outer inner source result :=
  let result : RationalMap := ⟨first.result, second.result⟩
  ⟨result, ofCaches outer inner source result (.ofGuarded first) (.ofGuarded second)⟩

/-- Compute the two actual guarded coordinate banks using one supplied original source cache. -/
@[expose] def ofMaps (outer inner : RationalMap) (source : Source (Point.environment inner)) :
    Σ result : RationalMap, Realization outer inner source result :=
  let first := Guarded.ofInput outer.x source
  let second := Guarded.ofInput outer.y source
  ofGuarded first second

/-- The guarded map constructor retains the same supplied first-coordinate quotient cache. -/
theorem ofGuarded_first (first : Guarded outer.x source) (second : Guarded outer.y source) :
    (ofGuarded first second).1.x = first.result := rfl

/-- The guarded map constructor retains the same supplied second-coordinate quotient cache. -/
theorem ofGuarded_second (first : Guarded outer.x source) (second : Guarded outer.y source) :
    (ofGuarded first second).1.y = second.result := rfl

/-- Both actual result coordinates are defined on the original source and outer image domains. -/
theorem defined (value : Realization outer inner source result) (point : Point Rational)
    (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point)) : result.Defined point :=
  ⟨value.first.defined _ (source_defined inner source point innerDefined)
      (RationalFunction.defined_congr outer.x _ _ (inner.coordinate_eval point) outerDefined.1),
    value.second.defined _ (source_defined inner source point innerDefined)
      (RationalFunction.defined_congr outer.y _ _ (inner.coordinate_eval point) outerDefined.2)⟩

/-- The actual retained result reads the same successive original rational map images. -/
theorem eval (value : Realization outer inner source result) (point : Point Rational)
    (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point)) :
    result.eval point = outer.eval (inner.eval point) := by
  apply Point.ext
  · exact (value.first.eval _ (source_defined inner source point innerDefined)
      (RationalFunction.defined_congr outer.x _ _ (inner.coordinate_eval point) outerDefined.1)).trans
        (RationalFunction.eval_congr outer.x _ _ (fun axis => (inner.coordinate_eval point axis).symm))
  · exact (value.second.eval _ (source_defined inner source point innerDefined)
      (RationalFunction.defined_congr outer.y _ _ (inner.coordinate_eval point) outerDefined.2)).trans
        (RationalFunction.eval_congr outer.y _ _ (fun axis => (inner.coordinate_eval point axis).symm))

/-- The computing guarded map retains exactly both original source and actual outer image domains. -/
theorem ofMaps_defined_iff (outer inner : RationalMap) (source : Source (Point.environment inner))
    (point : Point Rational) : (ofMaps outer inner source).1.Defined point ↔
      inner.Defined point ∧ outer.Defined (inner.eval point) := by
  constructor
  · intro defined
    have first := ((Guarded.ofInput outer.x source).defined_iff (Point.environment point)).mp defined.1
    have second := ((Guarded.ofInput outer.y source).defined_iff (Point.environment point)).mp defined.2
    refine ⟨⟨first.1.1, first.1.2⟩, ?_⟩
    constructor
    · exact RationalFunction.defined_congr outer.x _ _
        (fun axis => (inner.coordinate_eval point axis).symm) first.2
    · exact RationalFunction.defined_congr outer.y _ _
        (fun axis => (inner.coordinate_eval point axis).symm) second.2
  · intro defined
    exact (ofMaps outer inner source).2.defined point defined.1 defined.2

/-- Each actual result coordinate has the genuine original two-coordinate quotient chain derivative. -/
private theorem derivative_eval (value : Realization outer inner source result) (point : Point Rational)
    (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point))
    (direction component : Fin 2) :
    ((Point.environment result component).derivative direction).eval (Point.environment point) =
      ((Point.environment outer component).derivative 0).eval
          (fun axis => (Point.environment inner axis).eval (Point.environment point)) *
        ((Point.environment inner 0).derivative direction).eval (Point.environment point) +
      ((Point.environment outer component).derivative 1).eval
          (fun axis => (Point.environment inner axis).eval (Point.environment point)) *
        ((Point.environment inner 1).derivative direction).eval (Point.environment point) := by
  rcases component with ⟨component, bounded⟩
  cases component with
  | zero =>
      exact value.first.derivative_eval _ (source_defined inner source point innerDefined)
        (RationalFunction.defined_congr outer.x _ _ (inner.coordinate_eval point) outerDefined.1) direction
  | succ component =>
      cases component with
      | zero =>
          exact value.second.derivative_eval _ (source_defined inner source point innerDefined)
            (RationalFunction.defined_congr outer.y _ _ (inner.coordinate_eval point) outerDefined.2) direction
      | succ component => omega0

/-- Any supplied genuine first banks obey the original map chain rule through the actual retained realization.

The output bank differentiates the original result coordinates. The chain
equation follows from their construction provenance and the original source
and outer banks, without requiring either map to have an invertible Jacobian.
-/
theorem first_compose_of_partials (value : Realization outer inner source result)
    (outerPartials : FirstDerivatives) (outerEquations : FirstDerivatives.Equations outer outerPartials)
    (innerPartials : FirstDerivatives) (innerEquations : FirstDerivatives.Equations inner innerPartials)
    (resultPartials : FirstDerivatives) (resultEquations : FirstDerivatives.Equations result resultPartials)
    (point : Point Rational)
    (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point))
    (direction component : Fin 2) :
    ((resultPartials.get direction).get component).eval (Point.environment point) =
      ((outerPartials.get 0).get component).eval (Point.environment (inner.eval point)) *
        ((innerPartials.get direction).get 0).eval (Point.environment point) +
      ((outerPartials.get 1).get component).eval (Point.environment (inner.eval point)) *
        ((innerPartials.get direction).get 1).eval (Point.environment point) := by
  rewrite [resultEquations direction component,
    value.derivative_eval point innerDefined outerDefined direction component,
    outerEquations 0 component, outerEquations 1 component,
    innerEquations direction 0, innerEquations direction 1]
  have first := RationalFunction.eval_congr ((Point.environment outer component).derivative 0) _ _
    (fun axis => (inner.coordinate_eval point axis).symm)
  have second := RationalFunction.eval_congr ((Point.environment outer component).derivative 1) _ _
    (fun axis => (inner.coordinate_eval point axis).symm)
  exact congrArg₂ (fun left right : Rational =>
    left * ((Point.environment inner 0).derivative direction).eval (Point.environment point) +
      right * ((Point.environment inner 1).derivative direction).eval (Point.environment point)) first second

/-- Supplied full expression banks adopt their exact original first projections in the genuine retained chain rule. -/
theorem first_compose (value : Realization outer inner source result) (outerExpressions : Expressions outer)
    (innerExpressions : Expressions inner) (resultExpressions : Expressions result) (point : Point Rational)
    (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point))
    (direction component : Fin 2) :
    ((resultExpressions.first.get direction).get component).eval (Point.environment point) =
      ((outerExpressions.first.get 0).get component).eval (Point.environment (inner.eval point)) *
        ((innerExpressions.first.get direction).get 0).eval (Point.environment point) +
      ((outerExpressions.first.get 1).get component).eval (Point.environment (inner.eval point)) *
        ((innerExpressions.first.get direction).get 1).eval (Point.environment point) :=
  value.first_compose_of_partials outerExpressions.first outerExpressions.first_eq
    innerExpressions.first innerExpressions.first_eq resultExpressions.first resultExpressions.first_eq
    point innerDefined outerDefined direction component

/-- The retained result Jacobian is the product of the original outer and inner Jacobian readings.

Both guarded and literal coordinate constructions use their same supplied
expression banks and original domains. The four genuine coordinate chain
laws determine the whole matrix, including at singular Jacobians; no map
replacement or inverse is required.
-/
theorem jacobian_compose (value : Realization outer inner source result)
    (outerExpressions : Expressions outer) (innerExpressions : Expressions inner)
    (resultExpressions : Expressions result) (point : Point Rational)
    (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point)) :
    Matrix.RationalFunctions.eval (Point.environment point) resultExpressions.jacobian =
      Matrix.mul (Matrix.RationalFunctions.eval (Point.environment (inner.eval point)) outerExpressions.jacobian)
        (Matrix.RationalFunctions.eval (Point.environment point) innerExpressions.jacobian) := by
  have first := value.first_compose outerExpressions innerExpressions resultExpressions point
    innerDefined outerDefined 0 0
  have upper := value.first_compose outerExpressions innerExpressions resultExpressions point
    innerDefined outerDefined 1 0
  have lower := value.first_compose outerExpressions innerExpressions resultExpressions point
    innerDefined outerDefined 0 1
  have last := value.first_compose outerExpressions innerExpressions resultExpressions point
    innerDefined outerDefined 1 1
  rewrite [resultExpressions.jacobian_eq, outerExpressions.jacobian_eq, innerExpressions.jacobian_eq]
  exact Matrix.ext first upper lower last

/-- The retained signed determinant reads the product of the same original outer and inner determinants.

Actual coordinate construction provides the result domain. The whole
Jacobian product then determines its signed determinant, retaining zero and
negative factors without an orientation or nonvanishing assumption.
-/
theorem determinant_compose (value : Realization outer inner source result)
    (outerExpressions : Expressions outer) (innerExpressions : Expressions inner)
    (resultExpressions : Expressions result) (point : Point Rational)
    (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point)) :
    resultExpressions.determinant.eval (Point.environment point) =
      outerExpressions.determinant.eval (Point.environment (inner.eval point)) *
        innerExpressions.determinant.eval (Point.environment point) := by
  rewrite [resultExpressions.determinant_eval point (value.defined point innerDefined outerDefined),
    value.jacobian_compose outerExpressions innerExpressions resultExpressions point innerDefined outerDefined,
    Matrix.determinant_mul, outerExpressions.determinant_eval (inner.eval point) outerDefined,
    innerExpressions.determinant_eval point innerDefined]
  rfl

/-- Genuine admitted inner and outer expression banks admit the same retained composite result.

The construction retains the original source and image domains. Its signed
determinant is the proved product of the two actual nonzero determinants,
so no result-domain or result-invertibility certificate is assumed.
-/
theorem admitted (value : Realization outer inner source result)
    (outerExpressions : Expressions outer) (innerExpressions : Expressions inner)
    (resultExpressions : Expressions result) (point : Point Rational)
    (innerAdmitted : innerExpressions.Admitted point)
    (outerAdmitted : outerExpressions.Admitted (inner.eval point)) : resultExpressions.Admitted point := by
  refine ⟨value.defined point innerAdmitted.1 outerAdmitted.1, ?_⟩
  have actual := value.determinant_compose outerExpressions innerExpressions resultExpressions point
    innerAdmitted.1 outerAdmitted.1
  intro zero
  exact Fraction.mul_ne_zero outerAdmitted.2 innerAdmitted.2 (actual.symm.trans zero)

/-- A retained map composition excludes exactly the outer denominators on the same original inner domain.

Both result-coordinate exclusions come from their literal or guarded
construction owners. They recover the actual outer-image domain without
an inverse chart, determinant condition or independently supplied overlap.
-/
theorem defined_iff (value : Realization outer inner source result) (point : Point Rational)
    (innerDefined : inner.Defined point) :
    result.Defined point ↔ outer.Defined (inner.eval point) := by
  constructor
  · intro defined
    have sourceDefined := source_defined inner source point innerDefined
    have first := (value.first.defined_iff (Point.environment point) sourceDefined).mp defined.1
    have second := (value.second.defined_iff (Point.environment point) sourceDefined).mp defined.2
    exact ⟨RationalFunction.defined_congr outer.x _ _
      (fun axis => (inner.coordinate_eval point axis).symm) first,
      RationalFunction.defined_congr outer.y _ _
        (fun axis => (inner.coordinate_eval point axis).symm) second⟩
  · exact value.defined point innerDefined

end Realization

end Purelib.Geometry.Plane.Point.RationalMap.Composition
