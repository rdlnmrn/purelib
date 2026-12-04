module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Curves

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.RationalFunctions.Curve.Differential

import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Algebra.Quadratic.Pair.Parameter
public import Purelib.Data.Gaussian.Basic
public import Purelib.Geometry.Plane.Point.RationalMap.Composition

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

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.Four

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Point.RationalMap.Composition renaming Realization → MapRealization
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.RationalFunctions.Curve (RationalCurve)

/-- The missing position occurrences are exactly the original signed top and left sides. -/
@[expose] public def missing : VectorData (Fin 4) 2 := .cons 2 (.cons 3 .nil)

/-- Each clearing field retains its original source-side coordinate owner. -/
@[expose] public def Clearing (side : Fin 4) : Type := Source (Point.environment (parameterMaps.get side))

/-- Adopt the old two clearings and compute only the two missing source-coordinate products. -/
@[expose] public def clearings : DependentVector Clearing :=
  .cons (Curves.clearings.get 0) (.cons (Curves.clearings.get 1)
    (.cons (Source.ofCoordinates (Point.environment (parameterMaps.get 2)))
      (.cons (Source.ofCoordinates (Point.environment (parameterMaps.get 3))) .nil)))

/-- The complete clearing vector retains its two old entries before the two missing constructors. -/
private theorem clearings_factory : clearings =
    DependentVector.cons (Curves.clearings.get 0) (DependentVector.cons (Curves.clearings.get 1)
      (DependentVector.cons (Source.ofCoordinates (Point.environment (parameterMaps.get 2)))
        (DependentVector.cons (Source.ofCoordinates (Point.environment (parameterMaps.get 3))) .nil))) := by rfl

/-- Each position field keeps the same original chart, side map and selected clearing. -/
@[expose] public def Position (side : Fin 4) : Type :=
  (result : RationalMap) × MapRealization slopeMap (parameterMaps.get side) (clearings.get side) result

/-- Materialize the two missing mapped positions once, outside all-four entry readers. -/
public def missingPositions : DependentVector fun index : Fin 2 => Position (missing.get index) :=
  .ofFn fun index => MapRealization.ofMaps slopeMap (parameterMaps.get (missing.get index))
    (clearings.get (missing.get index))

/-- Every missing position retains the complete nearest factory on its original side and clearing. -/
private theorem missing_position_factory (index : Fin 2) : missingPositions.get index =
    MapRealization.ofMaps slopeMap (parameterMaps.get (missing.get index))
      (clearings.get (missing.get index)) := DependentVector.ofFn_get _ index

/-- The all-four view adopts both old complete positions and both newly retained positions verbatim. -/
@[expose] public def positions : DependentVector Position :=
  .cons (Curves.positions.get 0) (.cons (Curves.positions.get 1)
    (.cons (missingPositions.get 0) (.cons (missingPositions.get 1) .nil)))

/-- The first original mapped-position tuple is retained completely. -/
private theorem position_first : positions.get 0 = Curves.positions.get 0 := by rfl

/-- The second original mapped-position tuple is retained completely. -/
private theorem position_second : positions.get 1 = Curves.positions.get 1 := by rfl

/-- Each horizontal field retains the actual result map of its original occurrence. -/
@[expose] public def HorizontalField (side : Fin 4) : Type := Horizontal (positions.get side).1 0

/-- Restrict only the two missing mapped positions, retaining their actual coordinate tables. -/
public def missingCurves : DependentVector fun index : Fin 2 => HorizontalField (missing.get index) :=
  .ofFn fun index => Horizontal.ofMap (positions.get (missing.get index)).1 0

/-- Every missing horizontal cache has its complete original result-map factory equation. -/
private theorem missing_curve_factory (index : Fin 2) : missingCurves.get index =
    Horizontal.ofMap (positions.get (missing.get index)).1 0 := DependentVector.ofFn_get _ index

/-- Adopt both old horizontal curves before selecting the two missing retained curves. -/
@[expose] public def curves : DependentVector HorizontalField :=
  .cons (Curves.curves.get 0) (.cons (Curves.curves.get 1)
    (.cons (missingCurves.get 0) (.cons (missingCurves.get 1) .nil)))

/-- The first old horizontal curve retains its complete original fields and quotient owner. -/
private theorem curve_first : curves.get 0 = Curves.curves.get 0 := by rfl

/-- The second old horizontal curve retains its complete original fields and quotient owner. -/
private theorem curve_second : curves.get 1 = Curves.curves.get 1 := by rfl

/-- Each differential field is indexed by that same retained horizontal quotient. -/
@[expose] public def DifferentialField (side : Fin 4) : Type := (curves.get side).curve.Differential

/-- Compute only the two missing formal quotient derivatives once. -/
public def missingDifferentials : DependentVector fun index : Fin 2 => DifferentialField (missing.get index) :=
  .ofFn fun index => RationalCurve.Differential.ofCurve (curves.get (missing.get index)).curve

/-- The missing quotient derivatives retain the complete original constructor values. -/
private theorem missing_differential_factory (index : Fin 2) : missingDifferentials.get index =
    RationalCurve.Differential.ofCurve (curves.get (missing.get index)).curve := DependentVector.ofFn_get _ index

/-- Both old quotient differentials are adopted unchanged in the all-four view. -/
@[expose] public def differentials : DependentVector DifferentialField :=
  .cons (Curves.differentials.get 0) (.cons (Curves.differentials.get 1)
    (.cons (missingDifferentials.get 0) (.cons (missingDifferentials.get 1) .nil)))

/-- The first old quotient derivative remains the complete supplied cache. -/
private theorem differential_first : differentials.get 0 = Curves.differentials.get 0 := by rfl

/-- The second old quotient derivative remains the complete supplied cache. -/
private theorem differential_second : differentials.get 1 = Curves.differentials.get 1 := by rfl

/-- Materialize only the two missing original result-map first banks. -/
private def missingFirsts : VectorData FirstDerivatives 2 :=
  vectorOfFn fun index => FirstDerivatives.ofMap (positions.get (missing.get index)).1

/-- Read an original or missing saved first bank by its actual side occurrence. -/
public def firstAt (side : Fin 4) : FirstDerivatives :=
  Fin.cases (Curves.firsts.get 0) (fun next => Fin.cases (Curves.firsts.get 1)
    (fun next => Fin.cases (missingFirsts.get 0)
      (fun last => Fin.cases (missingFirsts.get 1) (fun empty => Fin.elim0 empty) last) next) next) side

/-- Both old first banks are adopted before reading the two stored missing first banks. -/
@[expose] public def firsts : VectorData FirstDerivatives 4 := vectorOfFn firstAt

/-- The first-bank vector materializes only the original retained entry selector. -/
private theorem firsts_factory : firsts = vectorOfFn firstAt := by rfl

/-- Each new first bank keeps the complete original result-map derivative factory. -/
private theorem missing_first_factory (index : Fin 2) : missingFirsts.get index =
    FirstDerivatives.ofMap (positions.get (missing.get index)).1 := vectorOfFn_apply _ index

/-- The first old first bank is retained as a complete cache entry. -/
private theorem first_first : firsts.get 0 = Curves.firsts.get 0 :=
  vectorOfFn_apply firstAt 0

/-- The second old first bank is retained as a complete cache entry. -/
private theorem first_second : firsts.get 1 = Curves.firsts.get 1 :=
  vectorOfFn_apply firstAt 1

/-- The top occurrence reads its saved missing first bank without evaluating a new factory. -/
private theorem first_top : firsts.get 2 = missingFirsts.get 0 :=
  vectorOfFn_apply firstAt 2

/-- The left occurrence reads its saved missing first bank without evaluating a new factory. -/
private theorem first_left : firsts.get 3 = missingFirsts.get 1 :=
  vectorOfFn_apply firstAt 3

/-- Each missing first bank satisfies its original result-map equations before the all-four view is introduced. -/
private theorem missing_first_equations (index : Fin 2) :
    FirstDerivatives.Equations (positions.get (missing.get index)).1 (missingFirsts.get index) :=
  Eq.mp (congrArg (FirstDerivatives.Equations (positions.get (missing.get index)).1)
    (missing_first_factory index).symm) (FirstDerivatives.ofMap_equations _)

/-- The compact proposition retains the exact all-four position and first-bank owners. -/
@[expose] public def FirstEquations (side : Fin 4) : Prop :=
  FirstDerivatives.Equations (positions.get side).1 (firsts.get side)

/-- Every adopted or missing first bank has its actual original result-map equations. -/
public theorem first_equations (side : Fin 4) : FirstEquations side := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_
    (fun next => Fin.cases ?_ (fun last => Fin.cases ?_ (fun empty => Fin.elim0 empty) last) next) next) side
  · have original := Eq.mp (congrArg (fun result => FirstDerivatives.Equations result (Curves.firsts.get 0))
      (congrArg (fun value : Position 0 => value.1) position_first).symm) (Curves.first_equations 0)
    exact Eq.mp (congrArg (FirstDerivatives.Equations (positions.get 0).1) first_first.symm) original
  · have original := Eq.mp (congrArg (fun result => FirstDerivatives.Equations result (Curves.firsts.get 1))
      (congrArg (fun value : Position 1 => value.1) position_second).symm) (Curves.first_equations 1)
    exact Eq.mp (congrArg (FirstDerivatives.Equations (positions.get 1).1) first_second.symm) original
  · exact Eq.mp (congrArg (FirstDerivatives.Equations (positions.get 2).1) first_top.symm)
      (missing_first_equations 0)
  · exact Eq.mp (congrArg (FirstDerivatives.Equations (positions.get 3).1) first_left.symm)
      (missing_first_equations 1)

/-- The old polynomial chart is defined at each original ordered source-side point. -/
public theorem outer_defined (side : Fin 4) (time : Rational) :
    slopeMap.Defined ((parameterMaps.get side).eval (⟨time, 0⟩ : Point Rational)) := by
  rewrite [parameter_value]
  exact slope_defined ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩

/-- The actual retained realization gives each same image-position map its exact coordinate domain. -/
private theorem map_defined (side : Fin 4) (time : Rational) :
    (positions.get side).1.Defined (⟨time, 0⟩ : Point Rational) :=
  (positions.get side).2.defined _ (parameter_defined side time) (outer_defined side time)

/-- Every original image quotient denominator is excluded without a new uniform-bound or preparation search. -/
public theorem defined (side : Fin 4) (time : Rational) :
    (curves.get side).curve.denominatorAt time ≠ 0 := (curves.get side).defined time (map_defined side time)

/-- Each all-four position reads the same original numeric chart image, including the two descending sides. -/
public theorem point (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((curves.get side).curve.point time).re, ((curves.get side).curve.point time).im⟩ : Point Rational) =
      (unitMapData side time lower upper).image := by
  have image := (positions.get side).2.eval (⟨time, 0⟩ : Point Rational)
    (parameter_defined side time) (outer_defined side time)
  rewrite [parameter_value, ← source_point side time] at image
  have actual := (curves.get side).point time (map_defined side time)
  rewrite [image, ← (unitMapData side time lower upper).image_eq] at actual
  have eq := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) actual
  exact eq.trans (by cases (unitMapData side time lower upper).image; rfl)

/-- The all-four original formal jets give the genuine signed chart-Jacobian action.

Both descending source velocities remain the original source tangent
readings. A constant component or constant target velocity is allowed;
no derivative is inferred from endpoint or position equality.
-/
public theorem tangent (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((differentials.get side).tangent time).re, ((differentials.get side).tangent time).im⟩ : Point Rational) =
      Point.Vector.transform (unitMapData side time lower upper).jacobian
        ((sourcePreparations.get side).chartTangent time) := by
  have actual := Horizontal.tangent_of_realization (positions.get side).2 (sourceSides.get side) (curves.get side)
    (sourcePreparations.get side).differential (differentials.get side) slopeExpressions.first slopeExpressions.first_eq
    (sourceExpressions.get side).first (sourceExpressions.get side).first_eq
    (firsts.get side) (first_equations side) time (parameter_defined side time) (outer_defined side time)
  rewrite [parameter_value, ← source_point side time] at actual
  rewrite [(unitMapData side time lower upper).jacobian_eq, slopeExpressions.jacobian_eq]
  exact actual

/-- The descending top position has its true constant downward velocity. -/
private theorem top_tangent (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((differentials.get 2).tangent time).re,
      ((differentials.get 2).tangent time).im⟩ : Point Rational) = ⟨0, -2⟩ := by
  rewrite [tangent 2 time lower upper, (unitMapData 2 time lower upper).jacobian_eq,
    Jacobian.jacobian_value, source_point, source_tangent]
  apply Point.ext
  all_goals dsimp only [Point.Vector.transform, sourcePoints, sourceVelocities, VectorData.get]
  all_goals ring1

/-- The descending left occurrence retains its original negative ordinate velocity in the same chart first jet. -/
private theorem left_tangent (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((differentials.get 3).tangent time).re, ((differentials.get 3).tangent time).im⟩ : Point Rational) =
      ⟨2 * (1 - time), -2⟩ := by
  rewrite [tangent 3 time lower upper, (unitMapData 3 time lower upper).jacobian_eq,
    Jacobian.jacobian_value, source_point, source_tangent]
  apply Point.ext
  all_goals dsimp only [Point.Vector.transform, sourcePoints, sourceVelocities, VectorData.get]
  all_goals ring1

/-- The same independently owned image curves admit the original physical zero programmes at all four occurrences. -/
public theorem physical_admitted (side : Fin 4) : (zeroPrograms.get side).Admits
    (RationalForm.coefficient flatScaled.forms (curves.get side).curve (differentials.get side)) := by
  have zero : (zeroPrograms.get side).Admits (fun _ => (0 : Canonical)) := by
    rcases side_cases side with rfl | rfl | rfl | rfl <;> exact constant_admitted 0
  apply zero.congr
  intro time lower upper
  dsimp only [RationalForm.coefficient]
  have actual := point side time lower upper
  rewrite [actual]
  exact (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (RationalForm.value_zero_of_coefficients flatScaled.forms (unitMapData side time lower upper).image
      (⟨((differentials.get side).tangent time).re, ((differentials.get side).tangent time).im⟩ : Point Rational)
      (unit_target_zero side time lower upper))).symm

/-- Each original source coefficient splits into its true image coefficient and original frame correction. -/
private theorem coefficients (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    RationalForm.coefficient sourceScaled.forms (sourceSides.get side).curve
      (sourcePreparations.get side).differential time =
      RationalForm.coefficient flatScaled.forms (curves.get side).curve (differentials.get side) time +
        (⟨physicalChange.alongCurve (sourcePreparations.get side) time, 0⟩ : Canonical) := by
  have actual := Scaled.FrameChange.forms_pullback_value_of_maps
    (mapData := unitMapData side time lower upper) (pullback := physicalPullback)
    (targetDifferential := unitTargetDifferential side time lower upper)
    (sourceDifferential := unitSourceDifferential side time lower upper)
    (parameterMap := unitParameterMap side time lower upper) (mapFactor := rfl)
    (frame := unitFrame side time lower upper)
    (targetScaled := flatScaled) (sourceScaled := sourceScaled) (change := physicalChange)
    (targetDefined := flatFactor.density_defined _ (unitTargetAdmitted side time lower upper))
    (sourceDefined := localFactor.density_defined _ (unitSourceAdmitted side time lower upper)
      (source_domain side time lower upper))
    (targetPositive := flatFactor.density_positive _ (unitTargetAdmitted side time lower upper))
    (sourcePositive := localFactor.density_positive _ (unitSourceAdmitted side time lower upper)
      (source_domain side time lower upper))
    1 (by decide) (unit_orientation side time lower upper) ((sourcePreparations.get side).chartTangent time)
  rewrite [← point side time lower upper, ← tangent side time lower upper] at actual
  apply Canonical.ext
  · change RationalForm.value sourceScaled.forms ((sourcePreparations.get side).chartPoint time)
      ((sourcePreparations.get side).chartTangent time) = RationalForm.value flatScaled.forms
        ⟨((curves.get side).curve.point time).re, ((curves.get side).curve.point time).im⟩
        ⟨((differentials.get side).tangent time).re, ((differentials.get side).tangent time).im⟩ +
      RationalForm.value physicalChange.forms ((sourcePreparations.get side).chartPoint time)
        ((sourcePreparations.get side).chartTangent time)
    rewrite [Purelib.Data.Rat.Fraction.one_mul] at actual
    exact actual
  · change (0 : Rational) = 0 + 0
    decide

end Jacobian.Boundary.SurfaceReference.Triangle.Curves.Four

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
