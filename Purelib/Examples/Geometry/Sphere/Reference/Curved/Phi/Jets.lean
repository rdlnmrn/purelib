module

import Purelib.Geometry.Plane.Metric.Field.Pullback

import Purelib.Geometry.Plane.Metric.Connection.Differential

import Purelib.Geometry.Plane.Point.RationalMap.InverseDerivatives
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Algebra.Field.ExplicitField
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Polynomial.Dense.Gaussian.Derivative

import Purelib.Integration.Program.Comparison
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights.Program
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Sources

/-!
# Reference Curved Phi Jets on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Field Gram Connection)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Examples.Geometry.Sphere.Ordinary
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

/-- The original source coframe image reads the actual native field and its varying-frame first jet.

The two original curve jets identify a genuine pushed field. Its inverse
pullback is derived through the retained inverse derivative bank, while
the local density factor identifies the original coframe variation.
-/
private theorem source_image_jet {curve : RationalCurve} (quarter : Quadrant) (row : Row quarter)
    (ray : Prepared curve 0 1) (position : RationalMap)
    (action : { value : Matrix (RationalFunction 2) //
      value = Sector.Triangle.compactFrameAction row.pullback })
    (along : Matrix (RationalFunction 2))
    (original : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment position)) action.val)
    (image : Prepared.MatrixImage ray along) (second : Prepared image.horizontal.curve 0 1)
    (imagePartials : RationalMap.FirstDerivatives)
    (imageEquations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction along image.coordinates.val) imagePartials)
    (time : Rational) (point : Point Rational) (rayDefined : curve.denominatorAt time ≠ 0)
    (positionDefined : position.Defined (⟨time, 0⟩ : Point Rational))
    (basePoint : position.eval (⟨time, 0⟩ : Point Rational) = point)
    (inside : Sector.Triangle.Contains quarter point)
    {mapAdmitted : row.expressions.Admitted point}
    (mapData : RationalMap.Differential row.expressions point mapAdmitted)
    (inverse : RationalMap.InverseDerivatives row.expressions)
    (values : RationalMap.InverseDerivatives.Values inverse mapData)
    {sourceAdmitted : row.pullback.source.Admitted point}
    (sourceData : Field.Differential row.pullback.source point sourceAdmitted)
    (connection : Connection sourceData)
    (frame : Gram.Frame sourceData.form ((density_on quarter row).parameterMap sourceData inside)
      (⟨1, 0⟩ : Point Rational))
    (velocity field derivative : Point Rational)
    (baseTangent : (⟨(position.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      (position.y.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) = velocity)
    (fieldOriginal : ray.chartPoint time = transform mapData.jacobian field)
    (derivativeOriginal : (⟨(ray.differential.tangent time).re,
      (ray.differential.tangent time).im⟩ : Point Rational) =
        mapData.pushforwardDerivative velocity field derivative) :
    second.position 1 time =
      (let result := transform frame.map.matrix field
       (⟨result.x, result.y⟩ : Pair Rational 1)) ∧
    second.tangent 1 time =
      (let first := transform (Connection.Frame.variation connection frame velocity) field
       let last := transform frame.map.matrix derivative
       (⟨first.x + last.x, first.y + last.y⟩ : Pair Rational 1)) := by
  have coframeDefined : Matrix.RationalFunctions.Defined row.coframe (Point.environment point) := by
    rewrite [row.coframe_eq]
    exact (density_on quarter row).frameExpressions_defined point sourceAdmitted inside
  have actionDefined : Matrix.RationalFunctions.Defined action.val (Point.environment point) := by
    rewrite [action.property]
    exact Sector.Triangle.compactFrameAction_defined row.pullback point mapAdmitted.1
      (Stereographic.metric_admitted _).1
  have identities := Sector.Triangle.compactFrameAction_identities row.pullback
  rewrite [← row.density_eq, ← row.coframe_eq, ← action.property] at identities
  have actual := Prepared.MatrixImage.inverse_pushforward_jet (parameter := 1)
    ray ray.differential position row.coframe action.val
    original image imagePartials imageEquations second time rayDefined point velocity field derivative
    positionDefined basePoint baseTangent mapAdmitted mapData inverse values coframeDefined actionDefined identities
    fieldOriginal derivativeOriginal
  have coframeValue : Matrix.RationalFunctions.eval (Point.environment point) row.coframe =
      frame.map.matrix := by
    rewrite [row.coframe_eq, frame.first_axis_matrix]
    apply Matrix.ext
    · exact (congrArg (fun form : Gram Rational => form.matrix.a) sourceData.form_eq).symm
    · exact (congrArg (fun form : Gram Rational => form.matrix.b) sourceData.form_eq).symm
    · exact RationalFunction.eval_constant _ _
    · exact ((density_on quarter row).parameterMap_factor sourceData inside).symm
  have variation : Matrix.add
      (Matrix.scalarScale velocity.x (Matrix.RationalFunctions.eval (Point.environment point)
        (Matrix.map (RationalFunction.derivative 0) row.coframe)))
      (Matrix.scalarScale velocity.y (Matrix.RationalFunctions.eval (Point.environment point)
        (Matrix.map (RationalFunction.derivative 1) row.coframe))) =
      Connection.Frame.variation connection frame velocity := by
    rewrite [row.coframe_eq]
    exact Connection.Frame.variation_of_expressions (density_on quarter row).factorization connection
      _ frame ((density_on quarter row).parameterMap_factor sourceData inside)
      ((density_on quarter row).density_defined point sourceAdmitted inside) velocity
  refine ⟨?_, ?_⟩
  · exact actual.2.1.trans (congrArg (fun matrix =>
      let result := transform matrix field
      (⟨result.x, result.y⟩ : Pair Rational 1)) coframeValue)
  · have tangent := actual.2.2
    rewrite [variation, coframeValue] at tangent
    exact tangent

/-- Read a native side's actual retained quotient velocity through the same saved coordinate conversion. -/
private theorem coordinate_tangent {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (coordinates : { value : RationalMap // value = prepared.rationalMap 0 })
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    (⟨(coordinates.val.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      (coordinates.val.y.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      prepared.chartTangent time := by
  have first : ((prepared.rationalMap 0).x.derivative 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) = (prepared.chartTangent time).x :=
    prepared.rationalMap_partial_x 0 0 _ defined
  have last : ((prepared.rationalMap 0).y.derivative 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) = (prepared.chartTangent time).y :=
    prepared.rationalMap_partial_y 0 0 _ defined
  apply Point.ext
  · exact (congrArg (fun map : RationalMap => (map.x.derivative 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational))) coordinates.property).trans first
  · exact (congrArg (fun map : RationalMap => (map.y.derivative 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational))) coordinates.property).trans last

/-- Select the same original native positional preparation and its once-retained acceleration. -/
@[expose] public def nativeSide (quarter : Quadrant) (side : Fin 3) :
    (curve : RationalCurve) × (prepared : Prepared curve 0 1) × Differential prepared.differential.tangentCurve :=
  Fin.cases ⟨_, (positions.get quarter).1, (nativeAccelerations.get quarter).1⟩
    (fun selected => Fin.cases ⟨_, (positions.get quarter).2.1, (nativeAccelerations.get quarter).2.1⟩
      (fun last => Fin.cases ⟨_, (positions.get quarter).2.2, (nativeAccelerations.get quarter).2.2⟩
        (fun empty => Fin.elim0 empty) last) selected) side

/-- Select the distinct original physical positional preparation and its original acceleration owner. -/
@[expose] public def targetSide (quarter : Quadrant) (side : Fin 3) :
    (curve : RationalCurve) × (prepared : Prepared curve 0 1) × Differential prepared.differential.tangentCurve :=
  Fin.cases ⟨_, (positions.get quarter).1, (nativeAccelerations.get quarter).1⟩
    (fun selected => Fin.cases ⟨_, (preparations.get quarter), targetAcceleration quarter⟩
      (fun last => Fin.cases ⟨_, (positions.get quarter).2.2, (nativeAccelerations.get quarter).2.2⟩
        (fun empty => Fin.elim0 empty) last) selected) side

/-- Every physical side selector retains its exact original boundary-curve owner. -/
public theorem target_side_curve (quarter : Quadrant) (side : Fin 3) :
    (targetSide quarter side).1 = boundaries.curve quarter side := by
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl <;> rfl

/-- The physical side and its genuine velocity curve retain their original denominator domains. -/
private theorem target_side_defined (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    (targetSide quarter side).1.denominatorAt time ≠ 0 := by
  rewrite [target_side_curve]
  exact boundaries.defined quarter side time

/-- The actual chronological side ray is the velocity of the same original physical side at every parameter. -/
private theorem side_ray_point (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    ((rays quarter).get (sideSlot side)).1.point time =
      (targetSide quarter side).2.1.differential.tangent time := by
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl
  · change (Line.segment (Sector.base quarter) (Sector.base quarter)).point time =
      (positions.get quarter).1.differential.tangent time
    rewrite [boundaries.radial_out_tangent]
    rewrite [Line.segment_point]
    apply Canonical.ext <;> dsimp only <;> ring1
  · change ((preparations.get quarter).differential.tangentCurve).point time =
      (preparations.get quarter).differential.tangent time
    exact (preparations.get quarter).differential.tangentCurve_point time
  · change (Line.segment (Sector.base (Radial.returningQuarter quarter))
      (Sector.base (Radial.returningQuarter quarter))).point time =
      (positions.get quarter).2.2.differential.tangent time
    rewrite [boundaries.radial_in_tangent, ← Radial.returning_base]
    rewrite [Line.segment_point]
    apply Canonical.ext <;> dsimp only <;> ring1

/-- The same chronological ray differential is the physical side acceleration by formal interval identity.

Both original quotient domains and the whole proper unit interval are
used before formal differentiation. No endpoint-only jet inference or
new velocity preparation is involved.
-/
public theorem side_ray_tangent (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    (((rays quarter).get (sideSlot side)).2.differential.tangent time) =
      (targetSide quarter side).2.2.tangent time := by
  have defined := (targetSide quarter side).2.1.differential.tangentCurve_defined time
    (target_side_defined quarter side time)
  apply Differential.tangent_eq_of_interval (targetSide quarter side).2.2
    ((rays quarter).get (sideSlot side)).2.differential 0 1 (by decide)
    (fun selected _lower _upper =>
      ⟨(targetSide quarter side).2.1.differential.tangentCurve_defined selected
        (target_side_defined quarter side selected), ray_defined quarter (sideSlot side) selected,
        (side_ray_point quarter side selected).trans
          ((targetSide quarter side).2.1.differential.tangentCurve_point selected).symm⟩)
    time defined (ray_defined quarter (sideSlot side) time)

/-- All three retained native and physical side pairs have their actual first and second chart jets. -/
public theorem side_chart_jets (quarter : Quadrant) (row : Row quarter) (side : Fin 3) (time : Rational)
    {admitted : row.expressions.Admitted ((nativeSide quarter side).2.1.chartPoint time)}
    (data : RationalMap.Differential row.expressions ((nativeSide quarter side).2.1.chartPoint time) admitted) :
    (targetSide quarter side).2.1.chartPoint time = data.image ∧
      (targetSide quarter side).2.1.chartTangent time = transform data.jacobian
        ((nativeSide quarter side).2.1.chartTangent time) ∧
      (⟨((targetSide quarter side).2.2.tangent time).re,
        ((targetSide quarter side).2.2.tangent time).im⟩ : Point Rational) =
        data.pushforwardDerivative ((nativeSide quarter side).2.1.chartTangent time)
          ((nativeSide quarter side).2.1.chartTangent time)
          ⟨((nativeSide quarter side).2.2.tangent time).re,
            ((nativeSide quarter side).2.2.tangent time).im⟩ := by
  rcases row with ⟨map, mapOriginal, expressions, pullback, density, _, frame, _⟩
  cases mapOriginal
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl
  · exact Sector.Triangle.radial_chart_jets boundaries quarter 0 (by decide) expressions
      (positions.get quarter).1.differential (nativeAccelerations.get quarter).1
      (positions.get quarter).1 (nativeAccelerations.get quarter).1 time data
  · exact Sector.Triangle.diagonal_chart_jets boundaries quarter expressions (chord_original quarter)
      (positions.get quarter).2.1.differential (nativeAccelerations.get quarter).2.1
      (preparations.get quarter) (targetAcceleration quarter) time data
  · exact Sector.Triangle.radial_chart_jets boundaries quarter 2 (by decide) expressions
      (positions.get quarter).2.2.differential (nativeAccelerations.get quarter).2.2
      (positions.get quarter).2.2 (nativeAccelerations.get quarter).2.2 time data

/-- The raw side ray and its derivative genuinely push forward the retained native velocity and acceleration. -/
private theorem side_ray_jets (quarter : Quadrant) (row : Row quarter) (side : Fin 3) (time : Rational)
    {admitted : row.expressions.Admitted ((nativeSide quarter side).2.1.chartPoint time)}
    (data : RationalMap.Differential row.expressions ((nativeSide quarter side).2.1.chartPoint time) admitted) :
    ((rays quarter).get (sideSlot side)).2.chartPoint time =
      transform data.jacobian ((nativeSide quarter side).2.1.chartTangent time) ∧
    (⟨((((rays quarter).get (sideSlot side)).2.differential.tangent time)).re,
      ((((rays quarter).get (sideSlot side)).2.differential.tangent time)).im⟩ : Point Rational) =
      data.pushforwardDerivative ((nativeSide quarter side).2.1.chartTangent time)
        ((nativeSide quarter side).2.1.chartTangent time)
        ⟨((nativeSide quarter side).2.2.tangent time).re,
          ((nativeSide quarter side).2.2.tangent time).im⟩ := by
  have actual := side_chart_jets quarter row side time data
  refine ⟨?_, ?_⟩
  · exact (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational))
      (side_ray_point quarter side time)).trans actual.2.1
  · exact (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational))
      (side_ray_tangent quarter side time)).trans actual.2.2

/-- Select the same whole saved native positional conversion for the original side. -/
private def sideCoordinates (quarter : Quadrant) (side : Fin 3) :
    { value : RationalMap // value = (nativeSide quarter side).2.1.rationalMap 0 } :=
  Fin.cases (positionCoordinates.get quarter).1
    (fun selected => Fin.cases (positionCoordinates.get quarter).2.1
      (fun last => Fin.cases (positionCoordinates.get quarter).2.2
        (fun empty => Fin.elim0 empty) last) selected) side

/-- The original native positional curve retains its genuine global denominator domain. -/
public theorem native_side_defined (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    (nativeSide quarter side).1.denominatorAt time ≠ 0 := by
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl
  · exact boundaries.defined quarter 0 time
  · change (chords quarter).denominatorAt time ≠ 0
    rewrite [chord_original]
    exact Line.segment_defined _ _ _
  · exact boundaries.defined quarter 2 time

/-- Every chronological native side position is in the actual reference triangle on its original unit interval. -/
public theorem native_side_inside (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Sector.Triangle.Contains quarter ((nativeSide quarter side).2.1.chartPoint time) := by
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl
  · exact outgoing_inside quarter time lower upper
  · exact chord_inside quarter time lower upper
  · exact returning_inside quarter time lower upper

/-- The chronological source base is literally the selected original saved side map. -/
private theorem side_base_original (quarter : Quadrant) (side : Fin 3) :
    (positionMaps quarter).1.get (sideSlot side) = (sideCoordinates quarter side).val := by
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl <;> rfl

/-- The same retained side coframe image has the physical velocity and acceleration frame jets.

The original native and target side curves, both acceleration owners,
actual map/metric datums and the original inverse partial values derive
the image equations. The coframe image's preparation and first bank remain
supplied caches; no ray equation, frame-jet equation or source identity is
assumed.
-/
private theorem side_image_jet_original (quarter : Quadrant) (side : Fin 3)
    (image : Image quarter (sideSlot side) false)
    (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction ((matrices quarter).1.get (sideSlot side)) image.1.coordinates.val) partials)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    {mapAdmitted : (caches.2.get quarter).expressions.Admitted ((nativeSide quarter side).2.1.chartPoint time)}
    (mapData : RationalMap.Differential (caches.2.get quarter).expressions
      ((nativeSide quarter side).2.1.chartPoint time) mapAdmitted)
    (inverse : RationalMap.InverseDerivatives (caches.2.get quarter).expressions)
    (values : RationalMap.InverseDerivatives.Values inverse mapData)
    {sourceAdmitted : (caches.2.get quarter).pullback.source.Admitted
      ((nativeSide quarter side).2.1.chartPoint time)}
    (sourceData : Field.Differential (caches.2.get quarter).pullback.source
      ((nativeSide quarter side).2.1.chartPoint time) sourceAdmitted)
    (connection : Connection sourceData)
    (frame : Gram.Frame sourceData.form
      ((density_on quarter (caches.2.get quarter)).parameterMap sourceData
        (native_side_inside quarter side time lower upper)) (⟨1, 0⟩ : Point Rational)) :
    image.2.position 1 time =
      (let result := transform frame.map.matrix ((nativeSide quarter side).2.1.chartTangent time)
       (⟨result.x, result.y⟩ : Pair Rational 1)) ∧
    image.2.tangent 1 time =
      (let velocity := (nativeSide quarter side).2.1.chartTangent time
       let first := transform (Connection.Frame.variation connection frame velocity) velocity
       let last := transform frame.map.matrix
         (⟨((nativeSide quarter side).2.2.tangent time).re,
           ((nativeSide quarter side).2.2.tangent time).im⟩ : Point Rational)
       (⟨first.x + last.x, first.y + last.y⟩ : Pair Rational 1)) := by
  have nativeDefined := native_side_defined quarter side time
  have coordinate := coordinate_position (nativeSide quarter side).2.1
    (sideCoordinates quarter side) time nativeDefined
  have domain : ((positionMaps quarter).1.get (sideSlot side)).Defined
      (⟨time, 0⟩ : Point Rational) :=
    (side_base_original quarter side).symm ▸ coordinate.1
  have point : ((positionMaps quarter).1.get (sideSlot side)).eval (⟨time, 0⟩ : Point Rational) =
      (nativeSide quarter side).2.1.chartPoint time :=
    (congrArg (fun map : RationalMap => map.eval (⟨time, 0⟩ : Point Rational))
      (side_base_original quarter side)).trans coordinate.2
  have velocity : (⟨(((positionMaps quarter).1.get (sideSlot side)).x.derivative 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((positionMaps quarter).1.get (sideSlot side)).y.derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      (nativeSide quarter side).2.1.chartTangent time := by
    exact (congrArg (fun map : RationalMap => (⟨(map.x.derivative 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)), (map.y.derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational))
      (side_base_original quarter side)).trans
        (coordinate_tangent (nativeSide quarter side).2.1 (sideCoordinates quarter side) time nativeDefined)
  have rays := side_ray_jets quarter (caches.2.get quarter) side time mapData
  exact source_image_jet quarter (caches.2.get quarter) ((Phi.rays quarter).get (sideSlot side)).2
    ((positionMaps quarter).1.get (sideSlot side)) (sourceAction quarter)
    ((matrices quarter).1.get (sideSlot side)) (source_matrix quarter (sideSlot side))
    image.1 image.2 partials equations time ((nativeSide quarter side).2.1.chartPoint time)
    (ray_defined quarter (sideSlot side) time) domain point (native_side_inside quarter side time lower upper)
    mapData inverse values sourceData connection frame
    ((nativeSide quarter side).2.1.chartTangent time) ((nativeSide quarter side).2.1.chartTangent time)
    ⟨((nativeSide quarter side).2.2.tangent time).re, ((nativeSide quarter side).2.2.tangent time).im⟩
    velocity rays.1 rays.2

/-- The original and compact frames have the same matrix and variation at the admitted point.

The three original coefficient identities give the matching first metric
data. The retained density factors and metric-compatible connections
then determine the frame and its directional variation.
-/
private theorem compact_frame_jet (quarter : Quadrant) (row : Row quarter) (point : Point Rational)
    (inside : Sector.Triangle.Contains quarter point)
    {originalAdmitted : row.pullback.source.Admitted point}
    (originalData : Field.Differential row.pullback.source point originalAdmitted)
    (originalConnection : Connection originalData)
    (originalFrame : Gram.Frame originalData.form
      ((density_on quarter row).parameterMap originalData inside) (⟨1, 0⟩ : Point Rational))
    {sourceAdmitted : (compactMetrics.get quarter).Admitted point}
    (sourceData : Field.Differential (compactMetrics.get quarter) point sourceAdmitted)
    (connection : Connection sourceData)
    (frame : Gram.Frame sourceData.form
      ((compact_density_on quarter).parameterMap sourceData inside) (⟨1, 0⟩ : Point Rational))
    (velocity : Point Rational) :
    originalFrame.map.matrix = frame.map.matrix ∧
      Connection.Frame.variation originalConnection originalFrame velocity =
        Connection.Frame.variation connection frame velocity := by
  have identities := compact_identities quarter row
  have metric : row.pullback.source.formAt point = (compactMetrics.get quarter).formAt point := by
    apply Gram.eq_of_matrix_eq
    exact Matrix.ext (identities.1.eval _ originalAdmitted.1.1 sourceAdmitted.1.1)
      (identities.2.1.eval _ originalAdmitted.1.2.1 sourceAdmitted.1.2.1)
      (identities.2.1.eval _ originalAdmitted.1.2.1 sourceAdmitted.1.2.1)
      (identities.2.2.eval _ originalAdmitted.1.2.2 sourceAdmitted.1.2.2)
  have form : originalData.form = sourceData.form := originalData.form_eq.trans (metric.trans sourceData.form_eq.symm)
  have first (direction : Fin 2) : originalData.first.get direction = sourceData.first.get direction := by
    apply (originalData.first_original direction).trans
    apply Eq.trans _ (sourceData.first_original direction).symm
    exact Matrix.ext (identities.1.derivative_eval direction _ originalAdmitted.1.1 sourceAdmitted.1.1)
      (identities.2.1.derivative_eval direction _ originalAdmitted.1.2.1 sourceAdmitted.1.2.1)
      (identities.2.1.derivative_eval direction _ originalAdmitted.1.2.1 sourceAdmitted.1.2.1)
      (identities.2.2.derivative_eval direction _ originalAdmitted.1.2.2 sourceAdmitted.1.2.2)
  have density := Field.DeterminantFactor.Factorization.density_eq_of_determinant
    (density_on quarter row).factorization (compact_density_on quarter).factorization point
    originalAdmitted sourceAdmitted
    ((density_on quarter row).density_defined point originalAdmitted inside)
    ((compact_density_on quarter).density_defined point sourceAdmitted inside)
    ((density_on quarter row).density_positive point originalAdmitted inside)
    ((compact_density_on quarter).density_positive point sourceAdmitted inside)
    (congrArg Gram.determinant metric)
  have frames : originalFrame.map.matrix = frame.map.matrix := by
    rewrite [originalFrame.first_axis_matrix, frame.first_axis_matrix]
    apply Matrix.ext
    · exact congrArg (fun value : Gram Rational => value.matrix.a) form
    · exact congrArg (fun value : Gram Rational => value.matrix.b) form
    · rfl
    · exact ((density_on quarter row).parameterMap_factor originalData inside).trans
        (density.trans ((compact_density_on quarter).parameterMap_factor sourceData inside).symm)
  let dx := Connection.formMatrix (originalConnection.coefficients.get 0) (originalConnection.coefficients.get 1) 0
  let dy := Connection.formMatrix (originalConnection.coefficients.get 0) (originalConnection.coefficients.get 1) 1
  have compatibility (direction : Fin 2) : sourceData.first.get direction = Matrix.add
      (Matrix.mul (Connection.formMatrix (originalConnection.coefficients.get 0)
        (originalConnection.coefficients.get 1) direction).transpose sourceData.form.matrix)
      (Matrix.mul sourceData.form.matrix (Connection.formMatrix (originalConnection.coefficients.get 0)
        (originalConnection.coefficients.get 1) direction)) := by
    have actual := originalConnection.form_metric_compatibility direction
    rewrite [first direction, form] at actual
    exact actual
  have compatible := connection.forms_eq_of_compatible dx dy
    (originalConnection.torsion_free 0).symm (originalConnection.torsion_free 1).symm
    (compatibility 0) (compatibility 1)
  have along (velocity : Point Rational) : originalConnection.along velocity = connection.along velocity := by
    dsimp only [Connection.along]
    rewrite [compatible.1, compatible.2]
    rfl
  have variation (velocity : Point Rational) : Connection.Frame.variation originalConnection originalFrame velocity =
      Connection.Frame.variation connection frame velocity := by
    dsimp only [Connection.Frame.variation, Field.Differential.firstVariation]
    rewrite [first 0, first 1, frames, along]
    rfl
  exact ⟨frames, variation velocity⟩

/-- The retained original side image has its actual jet in the compact metric frame.

The original map, inverse, coframe and image remain unchanged. Their frame
and variation are compared with the compact field at the same admitted point
using the three coefficient identities and both positive density factors.
-/
public theorem side_image_jet (quarter : Quadrant) (side : Fin 3)
    (image : Image quarter (sideSlot side) false)
    (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction ((matrices quarter).1.get (sideSlot side)) image.1.coordinates.val) partials)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    {mapAdmitted : (caches.2.get quarter).expressions.Admitted ((nativeSide quarter side).2.1.chartPoint time)}
    (mapData : RationalMap.Differential (caches.2.get quarter).expressions
      ((nativeSide quarter side).2.1.chartPoint time) mapAdmitted)
    (inverse : RationalMap.InverseDerivatives (caches.2.get quarter).expressions)
    (values : RationalMap.InverseDerivatives.Values inverse mapData)
    {sourceAdmitted : (compactMetrics.get quarter).Admitted ((nativeSide quarter side).2.1.chartPoint time)}
    (sourceData : Field.Differential (compactMetrics.get quarter)
      ((nativeSide quarter side).2.1.chartPoint time) sourceAdmitted)
    (connection : Connection sourceData)
    (frame : Gram.Frame sourceData.form
      ((compact_density_on quarter).parameterMap sourceData
        (native_side_inside quarter side time lower upper)) (⟨1, 0⟩ : Point Rational)) :
    image.2.position 1 time =
      (let result := transform frame.map.matrix ((nativeSide quarter side).2.1.chartTangent time)
       (⟨result.x, result.y⟩ : Pair Rational 1)) ∧
    image.2.tangent 1 time =
      (let velocity := (nativeSide quarter side).2.1.chartTangent time
       let first := transform (Connection.Frame.variation connection frame velocity) velocity
       let last := transform frame.map.matrix
         (⟨((nativeSide quarter side).2.2.tangent time).re,
           ((nativeSide quarter side).2.2.tangent time).im⟩ : Point Rational)
       (⟨first.x + last.x, first.y + last.y⟩ : Pair Rational 1)) := by
  let row := caches.2.get quarter
  let point := (nativeSide quarter side).2.1.chartPoint time
  have inside := native_side_inside quarter side time lower upper
  let originalAdmitted := row.pullback.source_admitted mapData (metric_admitted mapData.image)
  let originalPartials := Field.Expressions.ofMetric row.pullback.source
  let originalData := Field.Differential.ofPoint originalPartials point originalAdmitted
  let originalConnection := Connection.ofDifferential originalData
  let originalFrame := (density_on quarter row).frame originalData inside
  have same := compact_frame_jet quarter row point inside originalData originalConnection originalFrame
    sourceData connection frame ((nativeSide quarter side).2.1.chartTangent time)
  have actual := side_image_jet_original quarter side image partials equations time lower upper
    mapData inverse values originalData originalConnection originalFrame
  dsimp only at actual ⊢
  rewrite [same.2, same.1] at actual
  exact actual

/-- The original row's native side has pointwise zero intrinsic coefficient from its true map and metric jets. -/
private theorem native_coefficient_zero_original (quarter : Quadrant) (row : Row quarter)
    (banks : OriginalSourceExpressions quarter row) (side : Fin 3) {curve : RationalCurve}
    (original : curve = if side.val = 1
      then Line.segment (Sector.base quarter) (Sector.base (Quadrant.next quarter))
      else boundaries.curve quarter side)
    (source : Differential curve) (sourceAcceleration : Differential source.tangentCurve)
    (target : Prepared (boundaries.curve quarter side) 0 1)
    (targetSecond : Differential target.differential.tangentCurve)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ 1 → Sector.Triangle.Contains quarter
      (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Geodesic.expressionValue (density_on quarter row).factorization banks.2
      ⟨(curve.point time).re, (curve.point time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩ = 0 := by
  rcases row with ⟨map, mapOriginal, expressions, pullback, density, densityOriginal, frame, _⟩
  cases mapOriginal
  let mapDomains (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    Sector.Triangle.toSector_admitted quarter expressions _ (inside time lower upper)
  let maps (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    RationalMap.Differential.ofPoint expressions _ (mapDomains time lower upper)
  let targetDomains (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    metric_admitted (maps time lower upper).image
  let sourceDomains (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    pullback.source_admitted (maps time lower upper) (targetDomains time lower upper)
  exact Sector.Triangle.native_intrinsic_zero boundaries quarter side expressions pullback density densityOriginal
    connectionExpressions banks.2 scaled original source sourceAcceleration target targetSecond
    mapDomains maps targetDomains sourceDomains
    (fun time lower upper => Connection.Values.ofDifferential
      (Curvature.values (maps time lower upper).image).differential)
    (fun time lower upper => Connection.Values.ofExpressions banks.2 _ (sourceDomains time lower upper))
    time lower upper

/-- The same original native side has zero intrinsic reading in the compact metric. -/
private theorem native_coefficient_zero (quarter : Quadrant) (row : Row quarter)
    (banks : SourceExpressions quarter row) (side : Fin 3) {curve : RationalCurve}
    (original : curve = if side.val = 1
      then Line.segment (Sector.base quarter) (Sector.base (Quadrant.next quarter))
      else boundaries.curve quarter side)
    (source : Differential curve) (sourceAcceleration : Differential source.tangentCurve)
    (target : Prepared (boundaries.curve quarter side) 0 1)
    (targetSecond : Differential target.differential.tangentCurve)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ 1 → Sector.Triangle.Contains quarter
      (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Geodesic.expressionValue (compact_density_on quarter).factorization banks.2
      ⟨(curve.point time).re, (curve.point time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩ = 0 := by
  let originalPartials := Field.Expressions.ofMetric row.pullback.source
  let originalBanks : OriginalSourceExpressions quarter row :=
    ⟨originalPartials, Connection.Expressions.ofPartials originalPartials⟩
  have zero := native_coefficient_zero_original quarter row originalBanks side original
    source sourceAcceleration target targetSecond inside time lower upper
  have same := compact_intrinsic_reading quarter row originalBanks banks
    ⟨(curve.point time).re, (curve.point time).im⟩
    ⟨(source.tangent time).re, (source.tangent time).im⟩
    ⟨(source.tangent time).re, (source.tangent time).im⟩
    ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩
    (inside time lower upper)
  exact same.symm.trans zero

/-- All three original native sides have the pointwise intrinsic-zero reading under the same retained source banks. -/
public theorem native_side_zero (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Geodesic.expressionValue (compact_density_on quarter).factorization
      (sourceExpressions.get quarter).2 ((nativeSide quarter side).2.1.chartPoint time)
      ((nativeSide quarter side).2.1.chartTangent time) ((nativeSide quarter side).2.1.chartTangent time)
      ⟨((nativeSide quarter side).2.2.tangent time).re,
        ((nativeSide quarter side).2.2.tangent time).im⟩ = 0 := by
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl
  · exact native_coefficient_zero quarter (caches.2.get quarter) (sourceExpressions.get quarter) 0 rfl
      (positions.get quarter).1.differential (nativeAccelerations.get quarter).1
      (positions.get quarter).1 (nativeAccelerations.get quarter).1 (outgoing_inside quarter) time lower upper
  · exact native_coefficient_zero quarter (caches.2.get quarter) (sourceExpressions.get quarter) 1
      (chord_original quarter) (positions.get quarter).2.1.differential (nativeAccelerations.get quarter).2.1
      (preparations.get quarter) (targetAcceleration quarter) (chord_inside quarter) time lower upper
  · exact native_coefficient_zero quarter (caches.2.get quarter) (sourceExpressions.get quarter) 2 rfl
      (positions.get quarter).2.2.differential (nativeAccelerations.get quarter).2.2
      (positions.get quarter).2.2 (nativeAccelerations.get quarter).2.2 (returning_inside quarter) time lower upper

/-- The genuine native side velocity is nonzero by its retained physical ray and original clearance. -/
public theorem native_side_nonzero (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    {admitted : (caches.2.get quarter).expressions.Admitted ((nativeSide quarter side).2.1.chartPoint time)}
    (data : RationalMap.Differential (caches.2.get quarter).expressions
      ((nativeSide quarter side).2.1.chartPoint time) admitted) :
    (nativeSide quarter side).2.1.differential.tangent time ≠ 0 := by
  have positive := (rawFloor_positive quarter (sideSlot side)).trans_le
    (rawFloor_lower quarter (sideSlot side) time lower upper)
  have jets := side_ray_jets quarter (caches.2.get quarter) side time data
  intro zero
  have velocity : (nativeSide quarter side).2.1.chartTangent time = (⟨0, 0⟩ : Point Rational) := by
    change (⟨((nativeSide quarter side).2.1.differential.tangent time).re,
      ((nativeSide quarter side).2.1.differential.tangent time).im⟩ : Point Rational) = _
    rewrite [zero]
    rfl
  have rayZero : ((rays quarter).get (sideSlot side)).1.point time = (0 : Canonical) := by
    have first := jets.1
    rewrite [velocity, Point.Vector.transform_zero] at first
    exact Canonical.ext (congrArg Point.x first) (congrArg Point.y first)
  rewrite [rayZero] at positive
  exact (by decide : ¬ (0 : Rational) < 0) positive

/-- Each same retained native-side angular image coefficient is the negative physical connection coefficient.

The genuine positional velocity and acceleration, original inverse jets,
local metric frame and pointwise intrinsic-zero geometry derive the sign.
Neither a programme equality nor a source-period premise is supplied.
-/
private theorem side_angular_coefficient (quarter : Quadrant) (side : Fin 3)
    (image : Image quarter (sideSlot side) false)
    (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction ((matrices quarter).1.get (sideSlot side)) image.1.coordinates.val) partials)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    {mapAdmitted : (caches.2.get quarter).expressions.Admitted ((nativeSide quarter side).2.1.chartPoint time)}
    (mapData : RationalMap.Differential (caches.2.get quarter).expressions
      ((nativeSide quarter side).2.1.chartPoint time) mapAdmitted)
    (inverse : RationalMap.InverseDerivatives (caches.2.get quarter).expressions)
    (values : RationalMap.InverseDerivatives.Values inverse mapData)
    {sourceAdmitted : (compactMetrics.get quarter).Admitted
      ((nativeSide quarter side).2.1.chartPoint time)}
    (sourceData : Field.Differential (compactMetrics.get quarter)
      ((nativeSide quarter side).2.1.chartPoint time) sourceAdmitted)
    (connection : Connection sourceData)
    (retained : sourceData.expressions = (sourceExpressions.get quarter).1)
    (differential : Connection.Differential (sourceExpressions.get quarter).2 sourceData retained connection)
    {curvature : Metric.Curvature.Expressions (sourceExpressions.get quarter).2}
    (scaled : Connection.Scaled curvature (compact_density_on quarter).factorization)
    (frame : Gram.Frame sourceData.form
      ((compact_density_on quarter).parameterMap sourceData
        (native_side_inside quarter side time lower upper)) (⟨1, 0⟩ : Point Rational)) :
    image.2.turningCoefficient 1 time =
      -RationalForm.coefficient scaled.forms (nativeSide quarter side).1
        (nativeSide quarter side).2.1.differential time := by
  have jets := side_image_jet quarter side image partials equations time lower upper
    mapData inverse values sourceData connection frame
  have actual := Geodesic.curve_frame_coefficient (compact_density_on quarter).factorization
    (nativeSide quarter side).2.1.differential (nativeSide quarter side).2.2 image.2 time time
    (by ring1) ((nativeSide quarter side).2.1.chartPoint time) rfl differential scaled frame
    ((compact_density_on quarter).parameterMap_factor sourceData
      (native_side_inside quarter side time lower upper))
    (native_side_defined quarter side time) (source_image_defined quarter (sideSlot side) image time lower upper)
    (native_side_nonzero quarter side time lower upper mapData) jets.1 jets.2
  have zero := native_side_zero quarter side time lower upper
  dsimp only [Prepared.chartTangent] at zero
  rewrite [zero] at actual
  have width : (⟨(1 : Rational) - 0, 0⟩ : Canonical) = 1 := by decide
  rewrite [width, Basic.mul_one, Basic.mul_one] at actual
  change (0 : Canonical) = _ at actual
  let omega := RationalForm.coefficient scaled.forms (nativeSide quarter side).1
    (nativeSide quarter side).2.1.differential time
  calc
    _ = (image.2.turningCoefficient 1 time + omega) - omega := by
      apply Canonical.ext <;>
        dsimp only [Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im] <;> ring1
    _ = 0 - omega := congrArg (fun value : Canonical => value - omega) actual.symm
    _ = -omega := by
      apply Canonical.ext <;>
        dsimp only [Basic.sub_re, Basic.sub_im, Basic.zero_re, Basic.zero_im, Basic.neg_re, Basic.neg_im] <;> ring1

/-- The same retained angular programme admits the negative native physical connection on every original side.

Only actual map/metric values are read at the coefficient point. The
supplied original inverse partial and image first banks remain outside
that point callback, while the image, scan, source programme and complete
observation remain the exact original angular payloads.
-/
private theorem side_angular_program_admitted (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (side : Fin 3)
    (inverse : RationalMap.InverseDerivatives (caches.2.get quarter).expressions)
    (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction ((matrices quarter).1.get (sideSlot side))
        (images.get (sideSlot side)).1.coordinates.val) partials)
    {curvature : Metric.Curvature.Expressions (sourceExpressions.get quarter).2}
    (scaled : Connection.Scaled curvature (compact_density_on quarter).factorization) :
    (imageAngularProgram quarter images scans sources (sideSlot side)).Admits
      (fun time => -RationalForm.coefficient scaled.forms (nativeSide quarter side).1
        (nativeSide quarter side).2.1.differential time) := by
  apply (imageAngularProgram_admitted quarter images scans sources (sideSlot side)).congr
  intro time lower upper
  let row := caches.2.get quarter
  let point := (nativeSide quarter side).2.1.chartPoint time
  have inside := native_side_inside quarter side time lower upper
  let mapDomain := row_admitted quarter row point inside
  let mapData := RationalMap.Differential.ofPoint row.expressions point mapDomain
  let sourceDomain := compact_admitted quarter row point inside
  let actual := Connection.Values.ofExpressions (sourceExpressions.get quarter).2 point sourceDomain
  let frame := (compact_density_on quarter).frame actual.data inside
  exact side_angular_coefficient quarter side (images.get (sideSlot side)) partials equations time lower upper
    mapData inverse (RationalMap.InverseDerivatives.Values.ofPoint inverse mapData)
    actual.data actual.connection actual.retained actual.differential scaled frame

/-- The original zero, angular and physical connection observations receive their actual paid component comparison.

The completed angular observation is selected from the same six-entry
source payload. The connection programme retains its own genuine form
admission and independent complete observation. Existing three-observation
addition constructs the comparison without a new programme, observer,
source balance or period premise.
-/
private def side_angular_connection (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (side : Fin 3)
    (inverse : RationalMap.InverseDerivatives (caches.2.get quarter).expressions)
    (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction ((matrices quarter).1.get (sideSlot side))
        (images.get (sideSlot side)).1.coordinates.val) partials)
    {curvature : Metric.Curvature.Expressions (sourceExpressions.get quarter).2}
    (scaled : Connection.Scaled curvature (compact_density_on quarter).factorization)
    (connectionProgram : RefinementProgram) (connectionObservation : connectionProgram.Observation)
    (admitted : connectionProgram.Admits (RationalForm.coefficient scaled.forms (nativeSide quarter side).1
      (nativeSide quarter side).2.1.differential)) :
    NamedEquivalent Curvature.Signed.PhysicalSources.Intrinsic.zeroObserved.output.name
      (CoherentNamed.add (imageAngularObservation quarter images scans sources (sideSlot side)).output
        connectionObservation.output).name :=
  Phases.Source.zero_admitted.add_output_equivalent_ofObservations
    (side_angular_program_admitted quarter images scans sources side inverse partials equations scaled)
    admitted (fun _time _ _ => (Canonical.neg_add_cancel _).symm)
    Curvature.Signed.PhysicalSources.Intrinsic.zeroObserved
    (imageAngularObservation quarter images scans sources (sideSlot side)) connectionObservation

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.Ordinary
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Projective.Homography
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings
open Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings

/-- The retained coordinate map of an actual constant line has its genuine zero formal first jet. -/
private theorem constant_coordinate_jet (point : Canonical)
    (prepared : Prepared (Line.segment point point) 0 1)
    (coordinates : { value : RationalMap // value = prepared.rationalMap 0 }) (time : Rational) :
    (⟨(coordinates.val.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      (coordinates.val.y.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      ⟨0, 0⟩ := by
  have zero : prepared.differential.tangent time = 0 :=
    (Line.segment_tangent point point prepared.differential time).trans (by
      apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.sub_re, Basic.sub_im,
        Basic.zero_re, Basic.zero_im] <;> ring1)
  have first := prepared.rationalMap_partial_x 0 0 (⟨time, 0⟩ : Point Rational)
    (Line.segment_defined point point time)
  have last := prepared.rationalMap_partial_y 0 0 (⟨time, 0⟩ : Point Rational)
    (Line.segment_defined point point time)
  rewrite [ite_eq_left rfl, Point.environment_zero, zero] at first last
  apply Point.ext
  · exact (congrArg (fun value : RationalMap => (value.x.derivative 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational))) coordinates.property).trans first
  · exact (congrArg (fun value : RationalMap => (value.y.derivative 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational))) coordinates.property).trans last

/-- Each original stationary exterior base has zero velocity in its same saved rational coordinate map. -/
private theorem exterior_base_jet (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    let base := (positionMaps quarter).1.get (exteriorSlot side)
    (⟨(base.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      (base.y.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) = ⟨0, 0⟩ := by
  have choices : side = 0 ∨ side = 1 ∨ side = 2 :=
    (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
  rcases choices with rfl | rfl | rfl
  · exact constant_coordinate_jet _ (Radial.view (TangentWord.radials.get quarter).1)
      (radialCoordinates.get quarter) time
  · exact constant_coordinate_jet _ (Radial.view (TangentWord.radials.get (Quadrant.next quarter)).1)
      (radialCoordinates.get (Quadrant.next quarter)) time
  · change (⟨((RationalFunction.constant 0).derivative 0).eval _,
      ((RationalFunction.constant 0).derivative 0).eval _⟩ : Point Rational) = ⟨0, 0⟩
    apply Point.ext <;> exact RationalFunction.derivative_eval_constant _ _ _

/-- The original composed exterior action is constant and its actual formal matrix first jet is zero. -/
private theorem exterior_matrix_jet (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    let along := (matrices quarter).1.get (exteriorSlot side)
    let environment := Point.environment (⟨time, 0⟩ : Point Rational)
    Matrix.RationalFunctions.Defined along environment ∧
      Matrix.RationalFunctions.eval environment along =
        Matrix.RationalFunctions.eval (Point.environment (⟨0, 0⟩ : Point Rational)) along ∧
      Matrix.RationalFunctions.eval environment (Matrix.map (RationalFunction.derivative 0) along) =
        (⟨0, 0, 0, 0⟩ : Matrix Rational) := by
  intro along environment
  let base := (positionMaps quarter).1.get (exteriorSlot side)
  let point := base.eval (⟨0, 0⟩ : Point Rational)
  let action := (sourceAction quarter).val
  have coordinateDomain := base.coordinate_defined _ (position_maps quarter (exteriorSlot side) time).1
  have firstPoint := exterior_position quarter side time
  have readings (axis : Fin 2) : (Point.environment base axis).eval environment = Point.environment point axis :=
    (base.coordinate_eval _ axis).symm.trans (congrArg (fun value : Point Rational =>
      Point.environment value axis) firstPoint)
  have floors := source_action_denominators quarter point
  have positive : (0 : Rational) < 1 / 4 := by decide
  have actionDomain : Matrix.RationalFunctions.Defined action (Point.environment point) :=
    ⟨(positive.trans_le floors.1).ne', (positive.trans_le floors.2.1).ne',
      (positive.trans_le floors.2.2.1).ne', (positive.trans_le floors.2.2.2).ne'⟩
  have current := Matrix.RationalFunctions.eval_compose action (Point.environment base) environment
    (Point.environment point) coordinateDomain readings actionDomain
  have initialCoordinates := base.coordinate_defined _ (position_maps quarter (exteriorSlot side) 0).1
  have initialReadings (axis : Fin 2) : (Point.environment base axis).eval
      (Point.environment (⟨0, 0⟩ : Point Rational)) = Point.environment point axis :=
    (base.coordinate_eval _ axis).symm
  have initial := Matrix.RationalFunctions.eval_compose action (Point.environment base)
    (Point.environment (⟨0, 0⟩ : Point Rational)) (Point.environment point)
    initialCoordinates initialReadings actionDomain
  have formal := Matrix.RationalFunctions.derivative_eval_compose action (Point.environment base)
    environment (Point.environment point) coordinateDomain readings actionDomain 0
  have first : (base.x.derivative 0).eval environment = 0 :=
    congrArg Point.x (exterior_base_jet quarter side time)
  have last : (base.y.derivative 0).eval environment = 0 :=
    congrArg Point.y (exterior_base_jet quarter side time)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [along]
    rewrite [source_matrix]
    exact Matrix.RationalFunctions.defined_compose action (Point.environment base) environment
      (Point.environment point) coordinateDomain readings actionDomain
  · dsimp only [along]
    rewrite [source_matrix]
    exact current.trans initial.symm
  · dsimp only [along]
    rewrite [source_matrix]
    apply formal.trans
    rewrite [Point.environment_zero, Point.environment_one, first, last]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1

/-- The genuine differential of an original affine line is its exact endpoint difference. -/
private theorem line_endpoint_jet (first last : Canonical) (prepared : Prepared (Line.segment first last) 0 1)
    (time : Rational) : prepared.tangent 1 time = prepared.position 1 1 - prepared.position 1 0 := by
  change (⟨(prepared.differential.tangent time).re, (prepared.differential.tangent time).im⟩ : Pair Rational 1) = _
  rewrite [Line.segment_tangent]
  dsimp only [Prepared.position]
  rewrite [Line.segment_point, Line.segment_point]
  apply Pair.ext <;> simp only [-eq_self, -iff_self, Pair.sub_re, Pair.sub_im,
    Basic.sub_re, Basic.sub_im] <;> ring1

/-- The same chronological exterior ray retains its actual affine first jet at every parameter. -/
private theorem exterior_ray_jet (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    let ray := ((rays quarter).get (exteriorSlot side)).2
    ray.tangent 1 time = ray.position 1 1 - ray.position 1 0 := by
  have choices : side = 0 ∨ side = 1 ∨ side = 2 :=
    (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
  rcases choices with rfl | rfl | rfl <;> apply line_endpoint_jet

/-- Genuine constant-action matrix jets make the same retained exterior image tangent its actual endpoint difference. -/
private theorem exterior_image_jet (quarter : Quadrant) (side : Fin 3)
    (actual : Image quarter (exteriorSlot side) false) (time : Rational) :
    actual.2.tangent 1 time = actual.2.position 1 1 - actual.2.position 1 0 := by
  let index := exteriorSlot side
  let ray := ((rays quarter).get index).2
  let along := (matrices quarter).1.get index
  let matrix := Matrix.RationalFunctions.eval (Point.environment (⟨0, 0⟩ : Point Rational)) along
  have current := exterior_matrix_jet quarter side time
  have initial := exterior_matrix_jet quarter side 0
  have terminal := exterior_matrix_jet quarter side 1
  have first : actual.2.chartPoint 0 = transform matrix (ray.chartPoint 0) :=
    actual.1.point 0 (ray_defined quarter index 0) initial.1
  have last : actual.2.chartPoint 1 = transform matrix (ray.chartPoint 1) := by
    have value := actual.1.point 1 (ray_defined quarter index 1) terminal.1
    change actual.2.chartPoint 1 = transform
      (Matrix.RationalFunctions.eval (Point.environment (⟨1, 0⟩ : Point Rational)) along) (ray.chartPoint 1) at value
    rewrite [terminal.2.1] at value
    exact value
  have formal := actual.1.tangent ray.differential
    (RationalMap.FirstDerivatives.ofMap (RationalMap.matrixAction along actual.1.coordinates.val))
    (RationalMap.FirstDerivatives.ofMap_equations _) time (ray_defined quarter index time) current.1
  change (⟨(actual.1.differential.tangent time).re, (actual.1.differential.tangent time).im⟩ : Point Rational) =
    (let first := transform (Matrix.RationalFunctions.eval (Point.environment (⟨time, 0⟩ : Point Rational))
          (Matrix.map (Purelib.RationalFunctions.Multivariate.RationalFunction.derivative 0) along))
        (ray.chartPoint time)
     let last := transform (Matrix.RationalFunctions.eval (Point.environment (⟨time, 0⟩ : Point Rational)) along)
        (ray.chartTangent time)
     (⟨first.x + last.x, first.y + last.y⟩ : Point Rational)) at formal
  dsimp only at formal
  rewrite [current.2.1, current.2.2] at formal
  have same := (actual.2.differential.tangent_readback time).trans
    (actual.1.differential.tangent_readback time).symm
  have jet : actual.2.chartTangent time = transform matrix (ray.chartTangent time) := by
    change (⟨(actual.2.differential.tangent time).re, (actual.2.differential.tangent time).im⟩ : Point Rational) = _
    rewrite [same]
    exact formal.trans (by apply Point.ext <;> dsimp only [transform] <;> ring1)
  have original : ray.chartTangent time =
      ⟨(ray.chartPoint 1).x - (ray.chartPoint 0).x, (ray.chartPoint 1).y - (ray.chartPoint 0).y⟩ := by
    have tangent : ray.tangent 1 time = ray.position 1 1 - ray.position 1 0 :=
      exterior_ray_jet quarter side time
    apply Point.ext
    · change (ray.tangent 1 time).re = (ray.position 1 1).re - (ray.position 1 0).re
      exact (congrArg Pair.re tangent).trans (Pair.sub_re _ _)
    · change (ray.tangent 1 time).im = (ray.position 1 1).im - (ray.position 1 0).im
      exact (congrArg Pair.im tangent).trans (Pair.sub_im _ _)
  change (⟨(actual.2.chartTangent time).x, (actual.2.chartTangent time).y⟩ : Pair Rational 1) =
    (⟨(actual.2.chartPoint 1).x, (actual.2.chartPoint 1).y⟩ : Pair Rational 1) -
      ⟨(actual.2.chartPoint 0).x, (actual.2.chartPoint 0).y⟩
  rewrite [jet, original, first, last]
  apply Pair.ext <;> simp only [-eq_self, -iff_self, Pair.sub_re, Pair.sub_im] <;>
    dsimp only [transform] <;> ring1

/-- The same paid comparison and genuine curve domain exclude the original unit ray's zero position. -/
private theorem unit_position_nonzero {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (scan : Comparison prepared.edge 1) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (defined : curve.denominatorAt time ≠ 0) : prepared.position 1 time ≠ 0 := by
  have domain : prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop := by
    rewrite [prepared.edge_start, prepared.edge_stop]
    exact ⟨lower, upper⟩
  have actual := prepared.point_nonzero_of_comparison 1 scan time domain defined
  intro zero
  exact actual (Canonical.ext (congrArg Pair.re zero) (congrArg Pair.im zero))

/-- The genuine stationary image jet has exactly the old exterior's angular coefficient.

The retained product law is used at both original endpoints. The actual
constant-action differential supplies the image endpoint difference,
so the derivative product follows by linearity with the same constant
phase and positive metric factor. No derivative is inferred from a lone
pointwise identity, scan count or output meaning.
-/
private theorem exterior_image_coefficient (quarter : Quadrant) (side : Fin 3)
    (actual : Image quarter (exteriorSlot side) false) (scan : Comparison actual.2.edge 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    actual.2.turningCoefficient 1 time = ((rays quarter).get (exteriorSlot side)).2.turningCoefficient 1 time := by
  let index := exteriorSlot side
  let row := caches.2.get quarter
  let ray := ((rays quarter).get index).2
  let point := ((positionMaps quarter).1.get index).eval (⟨0, 0⟩ : Point Rational)
  let phase : Pair Rational 1 := ⟨((row.expressions.first.get 0).get 0).eval (Point.environment point),
    ((row.expressions.first.get 0).get 1).eval (Point.environment point)⟩
  let amount := row.pullback.source.xx.eval (Point.environment point)
  have products (parameter : Rational) (parameterLower : 0 ≤ parameter) (parameterUpper : parameter ≤ 1) :
      0 < amount ∧ phase * actual.2.position 1 parameter = Pair.scale amount (ray.position 1 parameter) := by
    have original := image_product quarter index actual parameter parameterLower parameterUpper
    change 0 < row.pullback.source.xx.eval
      (Point.environment (((positionMaps quarter).1.get index).eval (⟨parameter, 0⟩ : Point Rational))) ∧ _ at original
    rewrite [exterior_position quarter side parameter] at original
    exact original
  have derivative : phase * actual.2.tangent 1 time = Pair.scale amount (ray.tangent 1 time) := by
    rewrite [exterior_image_jet quarter side actual time, exterior_ray_jet quarter side time]
    have distribute (first last : Pair Rational 1) : phase * (first - last) = phase * first - phase * last := by
      apply Pair.ext <;> simp only [-eq_self, -iff_self, Pair.mul_re, Pair.mul_im, Pair.sub_re, Pair.sub_im] <;> ring1
    rewrite [distribute, (products 1 (by decide) (by decide)).2, (products 0 (by decide) (by decide)).2]
    apply Pair.ext <;> simp only [-eq_self, -iff_self, Pair.scale, Pair.sub_re, Pair.sub_im] <;> ring1
  have imageNonzero := unit_position_nonzero actual.2 scan time lower upper
    (source_image_defined quarter index actual time lower upper)
  have rawNonzero := unit_position_nonzero ray (rayScan quarter index) time lower upper (ray_defined quarter index time)
  have multiplied := Differential.multiply (by decide : (0 : Rational) < 1) phase
    (actual.2.position 1 time) (actual.2.tangent 1 time) (exterior_phase_nonzero quarter side) imageNonzero
  have scaled := Differential.scale_radial (by decide : (0 : Rational) < 1)
    (ray.position 1 time) (ray.tangent 1 time) rawNonzero amount 0 (products time lower upper).1.ne'
  have zeroVariation : Pair.scale amount (ray.tangent 1 time) + Pair.scale 0 (ray.position 1 time) =
      Pair.scale amount (ray.tangent 1 time) := by
    apply Pair.ext <;> simp only [-eq_self, -iff_self, Pair.scale, Pair.add_re, Pair.add_im] <;> ring1
  rewrite [zeroVariation] at scaled
  have coefficient := multiplied.symm.trans (by
    rewrite [(products time lower upper).2, derivative]
    exact scaled)
  rewrite [Prepared.turningCoefficient_unit, Prepared.turningCoefficient_unit]
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) coefficient

/-- The three chronological exterior rays select their actual original canonical quadrants. -/
@[expose] public def exteriorQuarter (quarter : Quadrant) (side : Fin 3) : Quadrant :=
  if side.val = 0 then quarter else if side.val = 1 then Quadrant.next (Quadrant.next quarter)
  else Quadrant.next (Quadrant.next (Quadrant.next quarter))

/-- The original circular initial velocity retains its genuine factor two at the first exterior. -/
public def exteriorTerminal (side : Fin 3) : Rational := if side.val = 0 then 2 else 1

/-- The old canonical curve is exactly its original two axis endpoints in the selected quadrant. -/
private theorem exterior_canonical_curve (quarter : Quadrant) (side : Fin 3) :
    Realized.Canonical.canonical.curves (exteriorQuarter quarter side) =
      Line.segment (Sector.base (exteriorQuarter quarter side))
        (Sector.base (Quadrant.next (exteriorQuarter quarter side))) := by
  rewrite [Realized.Canonical.canonical.curves_eq]
  have axes : ∀ selected : Quadrant,
      (⟨(Quadrant.axis selected).x, (Quadrant.axis selected).y⟩ : Canonical) = Sector.base selected := by decide
  change Line.segment _ _ = Line.segment _ _
  exact congrArg₂ Line.segment (axes _) (axes _)

/-- The actual old outgoing and incoming velocities give those original weighted canonical endpoints. -/
public theorem exterior_weighted_endpoints (quarter : Quadrant) (side : Fin 3) :
    Exterior.incoming quarter (Corner.nextPosition side) =
      (⟨1 * (Sector.base (exteriorQuarter quarter side)).re,
        1 * (Sector.base (exteriorQuarter quarter side)).im⟩ : Canonical) ∧
    Exterior.outgoing quarter (Corner.nextPosition side) =
      (⟨exteriorTerminal side * (Sector.base (Quadrant.next (exteriorQuarter quarter side))).re,
        exteriorTerminal side * (Sector.base (Quadrant.next (exteriorQuarter quarter side))).im⟩ : Canonical) := by
  have original := Corners.actual_pair quarter (Corner.nextPosition side)
  dsimp only [Exterior.incoming, Exterior.outgoing]
  rewrite [original.1, original.2]
  exact (by decide : ∀ (quarter : Quadrant) (side : Fin 3),
    -(Sector.base quarter * (if (Corner.nextPosition side).val = 0 then (⟨0, 1⟩ : Canonical)
      else if (Corner.nextPosition side).val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)) =
      (⟨1 * (Sector.base (exteriorQuarter quarter side)).re,
        1 * (Sector.base (exteriorQuarter quarter side)).im⟩ : Canonical) ∧
    Sector.base quarter * (if (Corner.nextPosition side).val = 0 then (⟨1, 0⟩ : Canonical)
      else if (Corner.nextPosition side).val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩) =
      (⟨exteriorTerminal side * (Sector.base (Quadrant.next (exteriorQuarter quarter side))).re,
        exteriorTerminal side * (Sector.base (Quadrant.next (exteriorQuarter quarter side))).im⟩ : Canonical))
      quarter side

/-- The original exterior preparation keeps its curve owner under the exact weighted endpoint equation. -/
public theorem exterior_weighted_curve (quarter : Quadrant) (side : Fin 3) :
    ((rays quarter).get (exteriorSlot side)).1 = Line.segment
      (⟨1 * (Sector.base (exteriorQuarter quarter side)).re,
        1 * (Sector.base (exteriorQuarter quarter side)).im⟩ : Canonical)
      ⟨exteriorTerminal side * (Sector.base (Quadrant.next (exteriorQuarter quarter side))).re,
        exteriorTerminal side * (Sector.base (Quadrant.next (exteriorQuarter quarter side))).im⟩ := by
  have original : ((rays quarter).get (exteriorSlot side)).1 = Line.segment
      (Exterior.incoming quarter (Corner.nextPosition side))
      (Exterior.outgoing quarter (Corner.nextPosition side)) := by
    have choices : side = 0 ∨ side = 1 ∨ side = 2 :=
      (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
    rcases choices with rfl | rfl | rfl <;> rfl
  exact original.trans (congrArg₂ Line.segment
    (exterior_weighted_endpoints quarter side).1 (exterior_weighted_endpoints quarter side).2)

/-- Adopt the same old canonical preparation at its genuine selected pair of axis endpoints. -/
private def exteriorCanonical (quarter : Quadrant) (side : Fin 3) :=
  (Realized.Canonical.canonical.preparations.get (exteriorQuarter quarter side)).cast
    (exterior_canonical_curve quarter side)

/-- Adopt the same original exterior preparation at its genuine weighted canonical presentation. -/
private def exteriorWeighted (quarter : Quadrant) (side : Fin 3) :=
  ((rays quarter).get (exteriorSlot side)).2.cast (exterior_weighted_curve quarter side)

/-- The original canonical programme admits the same genuine curve-index-adopted coefficient. -/
private theorem exterior_canonical_admitted (quarter : Quadrant) (side : Fin 3) :
    (Realized.Canonical.canonical.programs (exteriorQuarter quarter side)).Admits
      ((exteriorCanonical quarter side).turningCoefficient 1) :=
  (Realized.Canonical.canonical.admitted _).congr (fun time _ _ =>
    (Realized.Canonical.canonical.preparations.get _).turningCoefficient_congr
      (exteriorCanonical quarter side) (exterior_canonical_curve quarter side) rfl rfl 1 time)

/-- The same coframe image programme admits its old exterior's genuine weighted coefficient. -/
private theorem exterior_angular_admitted (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (side : Fin 3) :
    (imageAngularProgram quarter images scans sources (exteriorSlot side)).Admits
      ((exteriorWeighted quarter side).turningCoefficient 1) :=
  (imageAngularProgram_admitted quarter images scans sources _).congr (fun time lower upper =>
    (exterior_image_coefficient quarter side (images.get _) (scans.get _) time lower upper).trans
      (((rays quarter).get (exteriorSlot side)).2.turningCoefficient_congr
        (exteriorWeighted quarter side) (exterior_weighted_curve quarter side) rfl rfl 1 time))

/-- The original weighted-line controller identifies the same exterior image output with its old canonical-quarter head.

Both programmes and complete observations are the retained originals.
The positive endpoint weights and their finite homography estimates pay
the comparison; no canonical leaf, source programme, scan or observer is
constructed, and no period value is supplied as a premise.
-/
private def exterior_source_meaning (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (side : Fin 3) :
    NamedEquivalent (imageAngularObservation quarter images scans sources (exteriorSlot side)).output.name
      (Realized.Canonical.canonicalHeads (exteriorQuarter quarter side)).name := by
  let matrix := Parameter.endpointWeights 1 (exteriorTerminal side)
  let canonical := canonicalObservations.get (exteriorQuarter quarter side)
  let angular := imageAngularObservation quarter images scans sources (exteriorSlot side)
  have positive : 0 < exteriorTerminal side := (by decide : ∀ side : Fin 3, 0 < exteriorTerminal side) side
  have floor : (1 : Rational) = min 1 (exteriorTerminal side) :=
    (by decide : ∀ side : Fin 3, (1 : Rational) = min 1 (exteriorTerminal side)) side
  have nonzero (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
      (exteriorCanonical quarter side).position 1 time ≠ 0 := by
    rewrite [exteriorCanonical, Prepared.cast_position]
    exact ReferenceHalves.Coefficients.canonical_nonzero _ time
  let actual := Line.weighted_output_equivalent_ofObservations
    (Sector.base (exteriorQuarter quarter side)) (Sector.base (Quadrant.next (exteriorQuarter quarter side)))
    1 (exteriorTerminal side) (exteriorCanonical quarter side) (exteriorWeighted quarter side) matrix rfl
    (by decide) (by decide) positive 1 (matrix.determinant ^ 2 / 1 ^ 4)
    ((matrix.determinant * matrix.c) ^ 2 / 1 ^ 6) floor rfl rfl
    (Realized.Canonical.canonical.programs (exteriorQuarter quarter side))
    (imageAngularProgram quarter images scans sources (exteriorSlot side))
    (exterior_canonical_admitted quarter side) (exterior_angular_admitted quarter images scans sources side) nonzero
    canonical.output angular.output canonical.geometric angular.geometric
    canonical.output_original angular.output_original canonical.geometric_original angular.geometric_original
  have adopted := actual.symm
  change NamedEquivalent angular.output.name
    (canonicalObservations.get (exteriorQuarter quarter side)).output.name at adopted
  rewrite [canonicalObservations_output] at adopted
  exact adopted

/-- Retain the three genuine exterior-source controllers on the same original image and source row. -/
public def exteriorSourceMeanings (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) :=
  DependentVector.ofFn (exterior_source_meaning quarter images scans sources)

/-- Every exterior occurrence reads its same retained original-output comparison controller. -/
private theorem exteriorSourceMeanings_original (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (side : Fin 3) :
    (exteriorSourceMeanings quarter images scans sources).get side =
      exterior_source_meaning quarter images scans sources side :=
  DependentVector.ofFn_get _ _

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

/-- Each original connection programme admits the physical coefficient of its same selected native side. -/
public theorem native_connection_admitted (quarter : Quadrant) (side : Fin 3) :
    (connectionProgram quarter side).Admits
      (RationalForm.coefficient (sourceForms.get quarter).2.1.forms (nativeSide quarter side).1
        (nativeSide quarter side).2.1.differential) := by
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl
  · exact outgoing_connection_admitted quarter
  · exact chord_connection_admitted quarter
  · exact returning_connection_admitted quarter

/-- The same original angular, connection and zero observations retain their genuine paid side comparison. -/
private def native_side_compared (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) (side : Fin 3)
    (inverse : RationalMap.InverseDerivatives (caches.2.get quarter).expressions)
    (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction ((matrices quarter).1.get (sideSlot side))
        (images.get (sideSlot side)).1.coordinates.val) partials) :
    NamedEquivalent PhysicalSources.Intrinsic.zeroObserved.output.name
      (CoherentNamed.add (imageAngularObservation quarter images scans sources (sideSlot side)).output
        (connectionObservation quarter side).output).name :=
  side_angular_connection quarter images scans sources side inverse partials equations
    (sourceForms.get quarter).2.1 (connectionProgram quarter side) (connectionObservation quarter side)
    (native_connection_admitted quarter side)

/-- The original three native side observations index their actual paid component comparisons. -/
public abbrev NativeSideComparisons (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) :=
  DependentVector (fun side : Fin 3 =>
    NamedEquivalent PhysicalSources.Intrinsic.zeroObserved.output.name
      (CoherentNamed.add (imageAngularObservation quarter images scans sources (sideSlot side)).output
        (connectionObservation quarter side).output).name)

/-- Adopt the whole paid side family before constructing only missing genuine inverse and image first banks.

One original inverse-partial bank and the three image first banks precede
the component callbacks. All images, scans, source programmes, observations
and their controllers remain exact supplied or original caches.
-/
public def prepareNativeSideComparisons (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (cached : Option (NativeSideComparisons quarter images scans sources)) :
    NativeSideComparisons quarter images scans sources :=
  match cached with
  | some retained => retained
  | none =>
    let inverse := RationalMap.InverseDerivatives.ofExpressions (caches.2.get quarter).expressions
    let partials := DependentVector.ofFn fun side : Fin 3 => RationalMap.FirstDerivatives.ofMap
      (RationalMap.matrixAction ((matrices quarter).1.get (sideSlot side))
        (images.get (sideSlot side)).1.coordinates.val)
    .ofFn fun side => native_side_compared quarter images scans sources side inverse (partials.get side) (by
      rewrite [DependentVector.ofFn_get]
      exact RationalMap.FirstDerivatives.ofMap_equations _)

/-- Whole side-family adoption returns the original completed comparisons without any first-bank factory. -/
private theorem prepareNativeSideComparisons_saved (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (retained : NativeSideComparisons quarter images scans sources) :
    prepareNativeSideComparisons quarter images scans sources (some retained) = retained := by rfl

/-- Read the same already-paid comparison at its original quadrant and side index. -/
private def nativeSideCompared (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (retained : NativeSideComparisons quarter images scans sources) (side : Fin 3) :
    NamedEquivalent PhysicalSources.Intrinsic.zeroObserved.output.name
      (CoherentNamed.add (imageAngularObservation quarter images scans sources (sideSlot side)).output
        (connectionObservation quarter side).output).name := retained.get side

/-- The same original side cancellation identifies its angular output with the actual negative connection output. -/
private def native_side_negative (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (retained : NativeSideComparisons quarter images scans sources) (side : Fin 3) :
    NamedEquivalent (imageAngularObservation quarter images scans sources (sideSlot side)).output.name
      (CoherentNamed.neg (connectionObservation quarter side).output).name := by
  let angular := (imageAngularObservation quarter images scans sources (sideSlot side)).output
  let connection := (connectionObservation quarter side).output
  have zero : NamedEquivalent PhysicalSources.Intrinsic.zeroObserved.output.name
      (CoherentNamed.Coherence.exact 0).name := by
    rewrite [PhysicalSources.Intrinsic.zeroObserved.output_original]
    exact Phases.Source.output_reading
  exact equivalent_neg_of_add_zero connection angular
    ((Add.coherentAdd_comm connection angular).trans
      ((nativeSideCompared quarter images scans sources retained side).symm.trans zero))

/-- The cached native connection whole retains exactly the three original complete observation heads. -/
public theorem connection_whole_heads (quarter : Quadrant) :
    connectionWhole quarter = Sum.sumList ([0, 1, 2].map
      (fun side => (connectionObservation quarter side).output)) := by
  change connectionWhole quarter = CoherentNamed.add (connectionObservation quarter 0).output
    (CoherentNamed.add (connectionObservation quarter 1).output
      (CoherentNamed.add (connectionObservation quarter 2).output (CoherentNamed.Coherence.exact 0)))
  rewrite [(connectionObservation quarter 0).output_original, (connectionObservation quarter 1).output_original,
    (connectionObservation quarter 2).output_original]
  exact (connectionSums.get quarter).first_eq

/-- Genuine side comparisons identify the retained angular whole with the negative old arc output.

The existing signed-fold operation consumes the cached connection whole
and its original head identities. Its already-retained arc comparison is
then transported through actual operational negation; no connection fold,
programme, observation, scan or phase comparison is replayed.
-/
private def native_angular_whole (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (retained : NativeSideComparisons quarter images scans sources)
    (whole : CoherentNamed)
    (original : whole = Sum.sumList ([0, 1, 2].map
      (fun side => (imageAngularObservation quarter images scans sources (sideSlot side)).output))) :
    NamedEquivalent whole.name (CoherentNamed.neg SideSources.arcHead).name := by
  let factor := CoherentNamed.Coherence.exact (-1)
  let compared (side : Fin 3) :=
    (native_side_negative quarter images scans sources retained side).trans
      (Mul.coherentMul_minus_one_left (connectionObservation quarter side).output).symm
  let actual := Sum.scaled_ofObservations
    (fun side => (connectionObservation quarter side).output)
    (fun side => (imageAngularObservation quarter images scans sources (sideSlot side)).output)
    factor compared [0, 1, 2] (connectionWhole quarter) whole (connection_whole_heads quarter) original
  exact actual.trans ((Mul.coherentMul_minus_one_left (connectionWhole quarter)).trans
    (coherentNeg_respects (connectionWhole quarter) SideSources.arcHead (connectionWhole_arc quarter)))

/-- The actual new native-angular whole retains its exact original three-head word and paid arc meaning. -/
public abbrev NativeAngularMeaning (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans) :=
  (whole : CoherentNamed) ×
    {_meaning : NamedEquivalent whole.name (CoherentNamed.neg SideSources.arcHead).name //
      whole = Sum.sumList ([0, 1, 2].map
        (fun side => (imageAngularObservation quarter images scans sources (sideSlot side)).output))}

/-- Adopt the whole native-angular meaning or construct only its missing angular fold and comparison.

The original three source observations supply the new whole once. The
existing connection whole and cached connection-to-arc controller remain
operands of the signed-fold construction.
-/
public def prepareNativeAngularMeaning (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (retained : NativeSideComparisons quarter images scans sources)
    (cached : Option (NativeAngularMeaning quarter images scans sources)) :
    NativeAngularMeaning quarter images scans sources :=
  match cached with
  | some completed => completed
  | none =>
    let whole := Sum.sumList ([0, 1, 2].map
      (fun side => (imageAngularObservation quarter images scans sources (sideSlot side)).output))
    ⟨whole, ⟨native_angular_whole quarter images scans sources retained whole rfl, rfl⟩⟩

/-- Whole native-angular adoption returns the same productive output, word identity and paid controller. -/
private theorem prepareNativeAngularMeaning_saved (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (retained : NativeSideComparisons quarter images scans sources)
    (completed : NativeAngularMeaning quarter images scans sources) :
    prepareNativeAngularMeaning quarter images scans sources retained (some completed) = completed := by rfl

/-- Read the same retained native-angular whole without constructing another head or fold. -/
@[expose] public def nativeAngularWhole (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (completed : NativeAngularMeaning quarter images scans sources) : CoherentNamed := completed.1

/-- Read the original paid comparison of that same angular whole with the negative old arc output. -/
@[expose] public def nativeAngularMeaning (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (completed : NativeAngularMeaning quarter images scans sources) :
    NamedEquivalent (nativeAngularWhole quarter images scans sources completed).name
      (CoherentNamed.neg SideSources.arcHead).name := completed.2.val

/-- The native-angular whole retains the three original even chronological occurrences in their actual order. -/
public theorem nativeAngularWhole_heads (quarter : Quadrant)
    (images : DependentVector (fun index : Fin 6 => Image quarter index false))
    (scans : DependentVector (fun index : Fin 6 => Comparison (images.get index).2.edge 1))
    (sources : AngularSources quarter images scans)
    (completed : NativeAngularMeaning quarter images scans sources) :
    nativeAngularWhole quarter images scans sources completed = Sum.sumList ([0, 1, 2].map
      (fun side => (imageAngularObservation quarter images scans sources (sideSlot side)).output)) :=
  completed.2.property

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
