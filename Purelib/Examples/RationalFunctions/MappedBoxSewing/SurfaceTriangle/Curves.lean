module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.ConnectorSources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Interpolation

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.RationalFunctions.Curve.Differential

import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Multivariate.Identity
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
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

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Point.RationalMap.Composition renaming Realization → MapRealization
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.Algebra.Quadratic (Pair)

/-- The two actual original source maps retain their missing composition clearing banks once. -/
@[expose] public def clearings : DependentVector fun index : Fin 2 =>
    Source (Point.environment (parameterMaps.get (index.castLE (by decide)))) :=
  .ofFn fun index => Source.ofCoordinates (Point.environment (parameterMaps.get (index.castLE (by decide))))

/-- Each actual image-position map retains its genuine composition with the original nonlinear chart. -/
@[expose] public def positions : DependentVector fun index : Fin 2 =>
    (result : RationalMap) × MapRealization slopeMap (parameterMaps.get (index.castLE (by decide)))
      (clearings.get index) result :=
  .ofFn fun index => MapRealization.ofMaps slopeMap (parameterMaps.get (index.castLE (by decide)))
    (clearings.get index)

/-- The two original mapped position curves retain their actual horizontal restriction tables. -/
@[expose] public def curves : DependentVector fun index : Fin 2 => RationalMap.Horizontal (positions.get index).1 0 :=
  .ofFn fun index => RationalMap.Horizontal.ofMap (positions.get index).1 0

/-- Retain only the missing quotient derivatives of those actual mapped position curves. -/
@[expose] public def differentials : DependentVector fun index : Fin 2 => (curves.get index).curve.Differential :=
  .ofFn fun index => .ofCurve (curves.get index).curve

/-- Retain the actual first partials of each same mapped position without constructing a second or inverse bank. -/
@[expose] public def firsts : VectorData FirstDerivatives 2 :=
  vectorOfFn fun index => FirstDerivatives.ofMap (positions.get index).1

/-- The missing clearing bank is computed from each same retained original source map once. -/
private theorem clearing_original (index : Fin 2) : clearings.get index =
    Source.ofCoordinates (Point.environment (parameterMaps.get (index.castLE (by decide)))) :=
  DependentVector.ofFn_get _ index

/-- Every mapped position restriction keeps its complete original factory value. -/
private theorem curve_original (index : Fin 2) : curves.get index =
    RationalMap.Horizontal.ofMap (positions.get index).1 0 :=
  DependentVector.ofFn_get _ index

/-- Every mapped quotient derivative keeps its complete original factory value. -/
private theorem differential_original (index : Fin 2) : differentials.get index =
    RationalCurve.Differential.ofCurve (curves.get index).curve :=
  DependentVector.ofFn_get _ index

/-- Every position composition retains its same supplied original map and clearing operands. -/
private theorem position_original (index : Fin 2) : positions.get index =
    MapRealization.ofMaps slopeMap (parameterMaps.get (index.castLE (by decide))) (clearings.get index) :=
  DependentVector.ofFn_get _ index

/-- The retained first bank has its exact original mapped-coordinate derivative equations. -/
public theorem first_equations (index : Fin 2) :
    FirstDerivatives.Equations (positions.get index).1 (firsts.get index) := by
  rewrite [show firsts.get index = FirstDerivatives.ofMap (positions.get index).1 from vectorOfFn_apply _ index]
  exact FirstDerivatives.ofMap_equations _

/-- The original two source-coordinate tables retain the same affine side restriction at every cut parameter. -/
public theorem coordinate_identities (index : Fin 2) :
    (parameterMaps.get (index.castLE (by decide))).x.Identity
      (RationalFunction.add (RationalFunction.constant (starts.get (index.castLE (by decide))).re)
        (RationalFunction.mul (RationalFunction.coordinate 0)
          (RationalFunction.constant ((finishes.get (index.castLE (by decide))).re -
            (starts.get (index.castLE (by decide))).re)))) ∧
    (parameterMaps.get (index.castLE (by decide))).y.Identity
      (RationalFunction.add (RationalFunction.constant (starts.get (index.castLE (by decide))).im)
        (RationalFunction.mul (RationalFunction.coordinate 0)
          (RationalFunction.constant ((finishes.get (index.castLE (by decide))).im -
            (starts.get (index.castLE (by decide))).im)))) := by
  refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) index
  · constructor <;> decide
  · constructor <;> decide

/-- Each same source-side displacement is its actual original tangent ray. -/
private theorem ray_original (index : Fin 2) :
    (⟨(finishes.get (index.castLE (by decide))).re - (starts.get (index.castLE (by decide))).re,
      (finishes.get (index.castLE (by decide))).im - (starts.get (index.castLE (by decide))).im⟩ : Point Rational) =
      Point.Vector.scale 1 (sourceVelocities.get (index.castLE (by decide))) := by
  refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) index
  · apply Point.ext <;> decide
  · apply Point.ext <;> decide

/-- The first original triangle side is the positively cleared true quotient velocity of its actual nonlinear image.

The old field, complete preparation, filling and whole comparisons remain
unchanged. Only the missing mapped position and first-jet caches above
are used; no new vector preparation, scan or source observation is made.
-/
private theorem first_velocity (time : Rational) :
    let square := firstOriginal.field.source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2
    0 < square ∧ Point.Vector.scale square
      (⟨((differentials.get 0).tangent time).re, ((differentials.get 0).tangent time).im⟩ : Point Rational) =
        Grid.image (firstOriginal.field.coordinates 0) (firstOriginal.field.coordinates 1) ⟨1, time⟩ := by
  have mapDefined : slopeMap.Defined ((parameterMaps.get 0).eval (⟨time, 0⟩ : Point Rational)) := by
    rewrite [parameter_value]
    exact slope_defined ⟨((sourcePoints time).get 0).x, ((sourcePoints time).get 0).y⟩
  have actual := firstOriginal.field.terminal_tangent_of_realization (positions.get 0).2
    (sourceSides.get 0) (curves.get 0) (sourcePreparations.get 0).differential (differentials.get 0)
    (sourceExpressions.get 0).first (sourceExpressions.get 0).first_eq (firsts.get 0) (first_equations 0)
    (RationalFunction.coordinate 0) ((RationalFunction.coordinate 0).derivative 0) rfl
    (coordinate_identities 0).1 (coordinate_identities 0).2 1 (ray_original 0)
    time (parameter_defined 0 time) (RationalFunction.defined_ofPolynomial _ _ ) mapDefined
  have positive := actual.1
  have velocity := actual.2
  have speed := RationalFunction.derivative_eval_coordinate
    (Point.environment (⟨time, 0⟩ : Point Rational)) (0 : Fin 2) (0 : Fin 2)
  change ((RationalFunction.coordinate 0).derivative 0).eval
    (Point.environment (⟨time, 0⟩ : Point Rational)) = 1 at speed
  rewrite [RationalFunction.eval_coordinate, Point.environment_zero] at positive velocity
  rewrite [speed, show (1 : Rational) * 1 = 1 by decide] at velocity
  exact ⟨positive, velocity.trans (Point.Vector.scale_one _)⟩

/-- The independent second original triangle side retains its actual nonlinear image velocity and clearing square. -/
private theorem second_velocity (time : Rational) :
    let square := secondOriginal.field.source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2
    0 < square ∧ Point.Vector.scale square
      (⟨((differentials.get 1).tangent time).re, ((differentials.get 1).tangent time).im⟩ : Point Rational) =
        Grid.image (secondOriginal.field.coordinates 0) (secondOriginal.field.coordinates 1) ⟨1, time⟩ := by
  have mapDefined : slopeMap.Defined ((parameterMaps.get 1).eval (⟨time, 0⟩ : Point Rational)) := by
    rewrite [parameter_value]
    exact slope_defined ⟨((sourcePoints time).get 1).x, ((sourcePoints time).get 1).y⟩
  have actual := secondOriginal.field.terminal_tangent_of_realization (positions.get 1).2
    (sourceSides.get 1) (curves.get 1) (sourcePreparations.get 1).differential (differentials.get 1)
    (sourceExpressions.get 1).first (sourceExpressions.get 1).first_eq (firsts.get 1) (first_equations 1)
    (RationalFunction.coordinate 0) ((RationalFunction.coordinate 0).derivative 0) rfl
    (coordinate_identities 1).1 (coordinate_identities 1).2 1 (ray_original 1)
    time (parameter_defined 1 time) (RationalFunction.defined_ofPolynomial _ _) mapDefined
  have positive := actual.1
  have velocity := actual.2
  have speed := RationalFunction.derivative_eval_coordinate
    (Point.environment (⟨time, 0⟩ : Point Rational)) (0 : Fin 2) (0 : Fin 2)
  change ((RationalFunction.coordinate 0).derivative 0).eval
    (Point.environment (⟨time, 0⟩ : Point Rational)) = 1 at speed
  rewrite [RationalFunction.eval_coordinate, Point.environment_zero] at positive velocity
  rewrite [speed, show (1 : Rational) * 1 = 1 by decide] at velocity
  exact ⟨positive, velocity.trans (Point.Vector.scale_one _)⟩

/-- The same retained first physical scan reads the positive-cleared genuine mapped curve velocity. -/
private theorem first_scan_value (time : Rational) :
    Pair.scale (firstOriginal.field.source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
      (⟨((differentials.get 0).tangent time).re, ((differentials.get 0).tangent time).im⟩ : Pair Rational 1) =
        Path.value (PhysicalSources.edge false 0) 1 time := by
  have velocity := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (first_velocity time).2
  have original := (Connectors.whole false 0).value 1 time
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.1, parameters.2.2.2.1, NativeFrame.Interpolation.right_parameter] at original
  exact velocity.trans original.symm

/-- The independent second physical scan retains its own positive clearing and actual mapped velocity. -/
private theorem second_scan_value (time : Rational) :
    Pair.scale (secondOriginal.field.source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
      (⟨((differentials.get 1).tangent time).re, ((differentials.get 1).tangent time).im⟩ : Pair Rational 1) =
        Path.value (PhysicalSources.edge false 1) 1 time := by
  have velocity := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (second_velocity time).2
  have original := (Connectors.whole false 1).value 1 time
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [parameters.2.2.1, parameters.2.2.2.1, NativeFrame.Interpolation.right_parameter] at original
  exact velocity.trans original.symm

/-- The first true mapped velocity is nonzero throughout the same original whole-scan interval. -/
private theorem first_nonzero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (differentials.get 0).tangent time ≠ 0 := by
  intro zero
  have velocity := first_scan_value time
  rewrite [zero] at velocity
  have vanished : Pair.scale
      (firstOriginal.field.source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
      (⟨(0 : Canonical).re, (0 : Canonical).im⟩ : Pair Rational 1) = 0 := by
    apply Pair.ext <;> change _ * (0 : Rational) = 0 <;> ring1
  have retained : Path.value (PhysicalSources.edge false 0) 1 time ≠ 0 :=
    whole_nonzero (Connectors.whole false 0) 1 time lower upper
  exact retained (velocity.symm.trans vanished)

/-- The second true mapped velocity retains its independent original whole-scan nonzero witness. -/
private theorem second_nonzero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (differentials.get 1).tangent time ≠ 0 := by
  intro zero
  have velocity := second_scan_value time
  rewrite [zero] at velocity
  have vanished : Pair.scale
      (secondOriginal.field.source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
      (⟨(0 : Canonical).re, (0 : Canonical).im⟩ : Pair Rational 1) = 0 := by
    apply Pair.ext <;> change _ * (0 : Rational) = 0 <;> ring1
  have retained : Path.value (PhysicalSources.edge false 1) 1 time ≠ 0 :=
    whole_nonzero (Connectors.whole false 1) 1 time lower upper
  exact retained (velocity.symm.trans vanished)

end Jacobian.Boundary.SurfaceReference.Triangle.Curves

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
