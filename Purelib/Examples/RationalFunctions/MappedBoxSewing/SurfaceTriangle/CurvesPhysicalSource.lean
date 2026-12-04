module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesCoordinateBounds

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Curves

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.RationalFunctions.Curve.Differential

import Purelib.RationalFunctions.Curve.Turning
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.PhysicalSource

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- The four saved coordinate-Horner certificates exclude the same original quotient denominator on both sides. -/
public theorem curve_nonzero (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (curves.get index).curve.denominatorAt time ≠ 0 := by
  intro zero
  have floor := CoordinateBounds.curve_floor index time
    ⟨lower, upper, (show (0 : Rational) ≤ 0 by decide), (show (0 : Rational) ≤ 1 by decide)⟩
  rewrite [zero] at floor
  change (1 : Rational) ≤ 0 at floor
  exact (by decide : ¬ (1 : Rational) ≤ 0) floor

/-- The same retained mapped position is the original physical chart image at its original side occurrence. -/
public theorem image_original (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (positions.get index).1.eval (⟨time, 0⟩ : Point Rational) =
      (unitMapData (index.castLE (by decide)) time lower upper).image := by
  have defined : slopeMap.Defined ((parameterMaps.get (index.castLE (by decide))).eval
      (⟨time, 0⟩ : Point Rational)) := by
    rewrite [parameter_value]
    exact slope_defined ⟨((sourcePoints time).get (index.castLE (by decide))).x,
      ((sourcePoints time).get (index.castLE (by decide))).y⟩
  have actual := (positions.get index).2.eval (⟨time, 0⟩ : Point Rational)
    (parameter_defined (index.castLE (by decide)) time) defined
  rewrite [parameter_value, ← source_point (index.castLE (by decide)) time] at actual
  exact actual.trans (unitMapData (index.castLE (by decide)) time lower upper).image_eq.symm

/-- The original physical coefficients keep their actual metric and density domains at each saved image. -/
private theorem physical_defined (index component : Fin 2) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : (flatScaled.forms.get component).Defined
      (Point.environment ((positions.get index).1.eval (⟨time, 0⟩ : Point Rational))) := by
  rewrite [image_original index time lower upper]
  exact flatScaled.forms_defined _ (unitTargetAdmitted (index.castLE (by decide)) time lower upper)
    (flatFactor.density_defined _ (unitTargetAdmitted (index.castLE (by decide)) time lower upper)) component

/-- The flat target reads zero at those images, independently of the nonzero source and Trace forms. -/
private theorem physical_zero (index component : Fin 2) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : (flatScaled.forms.get component).eval
      (Point.environment ((positions.get index).1.eval (⟨time, 0⟩ : Point Rational))) = 0 := by
  rewrite [image_original index time lower upper]
  exact unit_target_zero (index.castLE (by decide)) time lower upper component

/-- Each adopted zero coefficient has its original exact scalar domain at every source point. -/
private theorem composed_defined (component : Fin 2) (point : Point Rational) :
    (zeroForms.get component).Defined (Point.environment point) := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) component <;>
    exact defined_constant _ _

/-- The original zero coefficient table reads the actual physical target form at the same admitted image. -/
private theorem composed_value (index component : Fin 2) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (zeroForms.get component).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      (flatScaled.forms.get component).eval
        (Point.environment ((positions.get index).1.eval (⟨time, 0⟩ : Point Rational))) := by
  rewrite [physical_zero index component time lower upper]
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) component <;>
    exact eval_constant _ _

/-- Cache only the two missing contractions of the old first jets with the independently identified target forms. -/
private def contractions : VectorData (RationalFunction 2) 2 := vectorOfFn fun index =>
  RationalFunction.add (RationalFunction.mul (((firsts.get index).get 0).get 0) (zeroForms.get 0))
    (RationalFunction.mul (((firsts.get index).get 0).get 1) (zeroForms.get 1))

/-- Each complete contraction keeps the actual old partials and original zero coefficient owners. -/
private theorem contraction_original (index : Fin 2) : contractions.get index =
    RationalFunction.add (RationalFunction.mul (((firsts.get index).get 0).get 0) (zeroForms.get 0))
      (RationalFunction.mul (((firsts.get index).get 0).get 1) (zeroForms.get 1)) :=
  vectorOfFn_apply _ index

/-- Cache only the two missing original horizontal restrictions of those same scalar contractions. -/
private def expressions : VectorData RationalPolynomial 2 :=
  vectorOfFn fun index => (contractions.get index).horizontal 0

/-- Every restricted coefficient retains its complete original contraction table. -/
private theorem expression_original (index : Fin 2) : expressions.get index =
    (contractions.get index).horizontal 0 := vectorOfFn_apply _ index

/-- Old coordinate floors and coefficient domains admit the same scalar expression on the unit side. -/
private theorem expression_defined (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (expressions.get index).Defined ⟨time, 0⟩ :=
  (curves.get index).formExpression_defined (firsts.get index) (first_equations index) zeroForms
    (contractions.get index) (contraction_original index) (expressions.get index) (expression_original index)
    time (curve_nonzero index time lower upper) (fun component => composed_defined component _)

/-- The same restriction is the physical target coefficient on the original quotient curve and saved first jet. -/
private theorem coefficient (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (expressions.get index).eval ⟨time, 0⟩ =
      RationalForm.coefficient flatScaled.forms (curves.get index).curve (differentials.get index) time :=
  (curves.get index).formExpression_value (firsts.get index) (first_equations index) zeroForms
    (contractions.get index) (contraction_original index) (expressions.get index) (expression_original index)
    flatScaled.forms (differentials.get index) time (curve_nonzero index time lower upper)
    (fun component => composed_defined component _) (fun component => composed_value index component time lower upper)

/-- The actual retained expression has zero coefficient by its original contraction tables and admitted domains. -/
private theorem expression_zero (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (expressions.get index).eval ⟨time, 0⟩ = 0 := by
  have mapDefined := ((curves.get index).defined_iff time).mp (curve_nonzero index time lower upper)
  have integrandDefined := contractedForm_defined (firsts.get index) (first_equations index) zeroForms 0
    (contractions.get index) (contraction_original index) (⟨time, 0⟩ : Point Rational) mapDefined
    (fun component => composed_defined component _)
  rewrite [expression_original, horizontal_eval _ _ _ integrandDefined]
  change (⟨(contractions.get index).eval (Point.environment (⟨time, 0⟩ : Point Rational)), 0⟩ : Canonical) = 0
  rewrite [contraction_original, eval_add _ _ _
    (defined_mul _ _ _ ((firsts.get index).defined (first_equations index) _ mapDefined 0 0)
      (composed_defined 0 _))
    (defined_mul _ _ _ ((firsts.get index).defined (first_equations index) _ mapDefined 0 1)
      (composed_defined 1 _)), eval_mul, eval_mul]
  change (⟨_ * (RationalFunction.constant 0).eval _ + _ * (RationalFunction.constant 0).eval _, 0⟩ : Canonical) = 0
  rewrite [eval_constant]
  apply Canonical.ext
  · change _ * 0 + _ * 0 = (0 : Rational)
    ring1
  · rfl

/-- The original physical zero programmes admit these exact retained coefficient restrictions. -/
private theorem expression_admitted (index : Fin 2) : (zeroPrograms.get (index.castLE (by decide))).Admits
    (fun time => (expressions.get index).eval ⟨time, 0⟩) := by
  have zero : (zeroPrograms.get (index.castLE (by decide))).Admits (fun _ => (0 : Canonical)) := by
    refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) index <;>
      exact constant_admitted 0
  exact zero.congr (fun time lower upper => (expression_zero index time lower upper).symm)

/-- The same original programme owners admit the genuine physical coefficient on both original mapped curves. -/
public theorem admitted (index : Fin 2) : (zeroPrograms.get (index.castLE (by decide))).Admits
    (RationalForm.coefficient flatScaled.forms (curves.get index).curve (differentials.get index)) :=
  (expression_admitted index).congr (coefficient index)

/-- Both actual programme occurrences retain their original saved output heads without observing again. -/
private theorem head_original (index : Fin 2) : zeroHeads.get (index.castLE (by decide)) =
    (zeroPrograms.get (index.castLE (by decide))).output := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) index <;> rfl


end Jacobian.Boundary.SurfaceReference.Triangle.Curves.PhysicalSource

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
