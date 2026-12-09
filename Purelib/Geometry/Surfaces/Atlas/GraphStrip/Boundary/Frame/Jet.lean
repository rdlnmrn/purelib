module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Curve.Turning.Frame
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-! # Actual moving-frame first jets of the directed graph-strip sides -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Connection Field Gram)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {parameter : Rational}

/-- The unit-clock time for the original directed side reads the same physical clock. -/
private theorem unit_time (time : Rational) : (0 : Rational) + (1 - 0) * time = time := by ring1

/-- The exact original side curve has its actual rational image point at the framed-source time. -/
public theorem sidePoint {side : Index} (native : Side strip side) (regular : strip.Regular)
    (unit : Rational) (lower : 0 ≤ unit) (upper : unit ≤ 1) :
    let time := (0 : Rational) + (1 - 0) * unit
    (⟨(native.curve.point time).re, (native.curve.point time).im⟩ : Point Rational) =
      (Boundary.image strip side).eval ⟨unit, 0⟩ := by
  dsimp only
  rw [unit_time, Side.image_eval regular unit lower upper]
  have original := native.eval regular unit lower upper
  exact Point.ext (congrArg Canonical.re original) (congrArg Canonical.im original)

namespace Image

variable {metric : Field} {density : RationalFunction 2} {curve : RationalCurve}
variable {positionMap : RationalMap} {source : Prepared curve 0 1}

/-- The retained triangular image has the full product-rule first jet on its original coefficient domains.

The physical clock speed contracts the two original matrix partials.
The resulting variation and matrix act on the retained direction and
its own tangent. Both actions use the same original point and caches.
-/
public theorem tangent_of_domains (saved : Image metric density positionMap source) (time : Rational)
    (curveDefined : curve.denominatorAt time ≠ 0) (positionDefined : positionMap.Defined ⟨time, 0⟩)
    (admitted : metric.Admitted (positionMap.eval ⟨time, 0⟩))
    (densityDefined : density.Defined (environment (positionMap.eval ⟨time, 0⟩))) :
    let point : Point Rational := ⟨time, 0⟩
    let base := positionMap.eval point
    let velocity : Point Rational := ⟨(positionMap.x.derivative 0).eval (environment point),
      (positionMap.y.derivative 0).eval (environment point)⟩
    let matrix := DeterminantFactor.frameExpressions metric density
    let variation := Matrix.add
      (Matrix.scalarScale velocity.x (Matrix.RationalFunctions.eval (environment base)
        (Matrix.map (RationalFunction.derivative 0) matrix)))
      (Matrix.scalarScale velocity.y (Matrix.RationalFunctions.eval (environment base)
        (Matrix.map (RationalFunction.derivative 1) matrix)))
    let first := transform variation (source.chartPoint time)
    let last := transform (Matrix.RationalFunctions.eval (environment base) matrix) (source.chartTangent time)
    saved.direction.chartTangent time = ⟨first.x + last.x, first.y + last.y⟩ := by
  let point : Point Rational := ⟨time, 0⟩
  let base := positionMap.eval point
  let matrix := DeterminantFactor.frameExpressions metric density
  have matrixDefined : Matrix.RationalFunctions.Defined matrix (environment base) :=
    ⟨admitted.1.1, admitted.1.2.1, RationalFunction.defined_constant _ _, densityDefined⟩
  have coordinatesDefined := positionMap.coordinate_defined point positionDefined
  have coordinateRead (axis : Fin 2) :
      (environment positionMap axis).eval (environment point) = environment base axis :=
    (positionMap.coordinate_eval point axis).symm
  have composedDefined : Matrix.RationalFunctions.Defined saved.coefficients (environment point) := by
    rw [saved.coefficients_eq, along_original]
    exact Matrix.RationalFunctions.defined_compose matrix _ _ _ coordinatesDefined coordinateRead matrixDefined
  have composedRead : Matrix.RationalFunctions.eval (environment point) saved.coefficients =
      Matrix.RationalFunctions.eval (environment base) matrix := by
    rw [saved.coefficients_eq, along_original]
    exact Matrix.RationalFunctions.eval_compose matrix _ _ _ coordinatesDefined coordinateRead matrixDefined
  have jet := Matrix.RationalFunctions.derivative_eval_compose matrix (environment positionMap)
    (environment point) (environment base) coordinatesDefined coordinateRead matrixDefined 0
  rw [← along_original, ← saved.coefficients_eq, Point.environment_zero, Point.environment_one] at jet
  let imageMap := RationalMap.matrixAction saved.coefficients saved.action.coordinates.val
  have tangent := saved.action.tangent source.differential (RationalMap.FirstDerivatives.ofMap imageMap)
    (RationalMap.FirstDerivatives.ofMap_equations imageMap) time curveDefined composedDefined
  rw [jet, composedRead] at tangent
  change (⟨(saved.direction.differential.tangent time).re,
    (saved.direction.differential.tangent time).im⟩ : Point Rational) = _
  rw [saved.differential_eq]
  exact tangent

/-- Read the exact Euclidean turning coefficient of a retained coframe image on a moving curve.

The position map and its physical clock velocity belong to the same
unit-interval parameter convention as the original direction curve. The
coframe first row and scale variations use the original metric data.
-/
public theorem turningCoefficient_of_curve_domains (framed : Image metric density positionMap source)
    {map : RationalMap} (positionEq : positionMap = map)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (baseDefined : map.Defined ⟨time, 0⟩)
    (admitted : metric.Admitted (map.eval ⟨time, 0⟩))
    (data : Field.Differential metric (map.eval ⟨time, 0⟩) admitted)
    (densityDefined : density.Defined (environment (map.eval ⟨time, 0⟩)))
    (clockVelocity : (⟨(map.x.derivative 0).eval (environment (⟨time, 0⟩ : Point Rational)),
      (map.y.derivative 0).eval (environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      source.chartPoint time) :
    let base := map.eval ⟨time, 0⟩
    let velocity := source.chartPoint time
    let derivative := source.chartTangent time
    let row := data.form.matrix
    let variation := data.firstVariation velocity
    let horizontal := row.a * velocity.x + row.b * velocity.y
    let horizontalTangent := variation.a * velocity.x + variation.b * velocity.y +
      (row.a * derivative.x + row.b * derivative.y)
    let scale := density.eval (environment base)
    let scaleTangent := velocity.x * (density.derivative 0).eval (environment base) +
      velocity.y * (density.derivative 1).eval (environment base)
    let point : Pair Rational 1 := ⟨horizontal, scale * velocity.y⟩
    let tangent : Pair Rational 1 := ⟨horizontalTangent, scale * derivative.y + scaleTangent * velocity.y⟩
    (framed.direction.turningCoefficient 1 time).re =
      Turn.Differential.eta point tangent := by
  let argument : Point Rational := ⟨time, 0⟩
  let base := map.eval argument
  let velocity := source.chartPoint time
  let derivative := source.chartTangent time
  let row := data.form.matrix
  let variation := data.firstVariation velocity
  let scale := density.eval (environment base)
  let scaleTangent := velocity.x * (density.derivative 0).eval (environment base) +
    velocity.y * (density.derivative 1).eval (environment base)
  let horizontal := row.a * velocity.x + row.b * velocity.y
  let horizontalTangent := variation.a * velocity.x + variation.b * velocity.y +
    (row.a * derivative.x + row.b * derivative.y)
  let point : Pair Rational 1 := ⟨horizontal, scale * velocity.y⟩
  let tangent : Pair Rational 1 := ⟨horizontalTangent, scale * derivative.y + scaleTangent * velocity.y⟩
  change (framed.direction.turningCoefficient 1 time).re = Turn.Differential.eta point tangent
  have framedDefined : positionMap.Defined argument := positionEq.symm ▸ baseDefined
  have framedAdmitted : metric.Admitted (positionMap.eval argument) :=
    positionEq.symm ▸ admitted
  have framedDensity : density.Defined (environment (positionMap.eval argument)) :=
    positionEq.symm ▸ densityDefined
  have positionRead := (framed.point_of_domains time sourceDefined framedDefined framedAdmitted framedDensity).2
  have tangentRead := framed.tangent_of_domains time sourceDefined framedDefined framedAdmitted framedDensity
  have physicalPoint := congrArg (fun coordinates : RationalMap => coordinates.eval argument) positionEq
  have clockX := congrArg
    (fun coordinates : RationalMap => (coordinates.x.derivative 0).eval (environment argument)) positionEq
  have clockY := congrArg
    (fun coordinates : RationalMap => (coordinates.y.derivative 0).eval (environment argument)) positionEq
  dsimp only at positionRead tangentRead
  rw [physicalPoint] at positionRead tangentRead
  rw [clockX, clockY] at tangentRead
  let actualMatrix := Matrix.RationalFunctions.eval (environment base)
    (DeterminantFactor.frameExpressions metric density)
  have matrixRead : actualMatrix = ⟨row.a, row.b, 0, scale⟩ := by
    apply Matrix.ext
    · exact (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
    · exact (congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq).symm
    · exact RationalFunction.eval_constant _ _
    · rfl
  let coefficients := DeterminantFactor.frameExpressions metric density
  let firstDerivative := Matrix.RationalFunctions.eval (environment base)
    (Matrix.map (RationalFunction.derivative 0) coefficients)
  let lastDerivative := Matrix.RationalFunctions.eval (environment base)
    (Matrix.map (RationalFunction.derivative 1) coefficients)
  have firstRow (direction : Fin 2) :
      let derivativeMatrix := Matrix.RationalFunctions.eval (environment base)
        (Matrix.map (RationalFunction.derivative direction) coefficients)
      derivativeMatrix.a = (data.first.get direction).a ∧ derivativeMatrix.b = (data.first.get direction).b := by
    rw [data.first_original direction]
    exact ⟨rfl, rfl⟩
  have firstLowerLeft : firstDerivative.c = 0 := RationalFunction.derivative_eval_constant _ _ _
  have lastLowerLeft : lastDerivative.c = 0 := RationalFunction.derivative_eval_constant _ _ _
  have derivativeMatrix : Matrix.add (Matrix.scalarScale velocity.x firstDerivative)
      (Matrix.scalarScale velocity.y lastDerivative) = ⟨variation.a, variation.b, 0, scaleTangent⟩ := by
    apply Matrix.ext
    · change velocity.x * firstDerivative.a + velocity.y * lastDerivative.a = _
      rw [(firstRow 0).1, (firstRow 1).1]
      rfl
    · change velocity.x * firstDerivative.b + velocity.y * lastDerivative.b = _
      rw [(firstRow 0).2, (firstRow 1).2]
      rfl
    · change velocity.x * firstDerivative.c + velocity.y * lastDerivative.c = 0
      rw [firstLowerLeft, lastLowerLeft]
      ring1
    · rfl
  have positionActual : framed.direction.position 1 time = point := by
    change framed.action.horizontal.curve.point time =
      (⟨(transform actualMatrix velocity).x, (transform actualMatrix velocity).y⟩ : Canonical) at positionRead
    rw [matrixRead] at positionRead
    apply Pair.ext
    · exact (congrArg Canonical.re positionRead)
    · exact (congrArg Canonical.im positionRead).trans (by dsimp only [transform, point]; ring1)
  have tangentActual : framed.direction.tangent 1 time = tangent := by
    let clock : Point Rational := ⟨(map.x.derivative 0).eval (environment argument),
      (map.y.derivative 0).eval (environment argument)⟩
    change framed.direction.chartTangent time =
      ⟨(transform (Matrix.add (Matrix.scalarScale clock.x firstDerivative)
          (Matrix.scalarScale clock.y lastDerivative)) velocity).x + (transform actualMatrix derivative).x,
       (transform (Matrix.add (Matrix.scalarScale clock.x firstDerivative)
          (Matrix.scalarScale clock.y lastDerivative)) velocity).y + (transform actualMatrix derivative).y⟩
      at tangentRead
    have clockRead : clock = velocity := clockVelocity
    rw [clockRead, derivativeMatrix, matrixRead] at tangentRead
    apply Pair.ext
    · exact (congrArg Point.x tangentRead)
    · exact (congrArg Point.y tangentRead).trans (by dsimp only [transform, tangent]; ring1)
  rw [Prepared.turningCoefficient_unit, positionActual, tangentActual]

end Image

namespace Bank

variable {metric : Field} {density : RationalFunction 2} {geometry : Boundary.Bank strip}
  {sides : ∀ side : Index, Prepared (geometry.get side).differential.tangentCurve 0 1}
  {corners : ∀ side : Index, Prepared (cornerCurve geometry side) 0 1}

/-- The same retained side and image caches give the exact physical framed position and tangent equations.

The native side owns velocity, its prepared tangent curve owns acceleration,
and the sampled metric and connection belong to the actual physical point.
The two same-map first partial banks derive the original varying-frame rule.
-/
public theorem side_jet (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains) (regular : strip.Regular)
    (side : Index) (unit : Rational) (lower : 0 ≤ unit) (upper : unit ≤ 1)
    (admitted : metric.Admitted ((Boundary.image strip side).eval ⟨unit, 0⟩))
    (data : Field.Differential metric ((Boundary.image strip side).eval ⟨unit, 0⟩) admitted)
    (connection : Connection data)
    (change : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form change (⟨1, 0⟩ : Point Rational))
    (densityOriginal : change.factor = density.eval (environment ((Boundary.image strip side).eval ⟨unit, 0⟩))) :
    Framed.PositionEquation (geometry.get side).differential (saved.get (.inl side)).direction frame unit ∧
      Framed.TangentEquation (geometry.get side).differential (sides side).differential
        (saved.get (.inl side)).direction connection frame unit := by
  let native := geometry.get side
  let framed := saved.get (.inl side)
  let base := Boundary.image strip side
  let input := sides side
  let output := framed.direction
  have baseDefined := Side.image_defined (side := side) regular unit lower upper
  have inside := Side.image_mem (side := side) regular unit lower upper
  have sourceDefined := native.differential.tangentCurve_defined unit (native.defined regular unit lower upper)
  have coefficients : framed.coefficients = Matrix.map
      (fun coefficient => coefficient.compose (environment base))
      (DeterminantFactor.frameExpressions metric density) := by
    rw [framed.coefficients_eq, along_original, position_side]
  have positionRead := framed.action.canonical_frame_position factor input base coefficients output unit
    sourceDefined baseDefined admitted inside data _ densityOriginal change rfl frame
  have tangentRead := framed.action.canonical_frame_tangent factor input input.differential base native.line
    native.differential (RationalMap.FirstDerivatives.ofMap base) (RationalMap.FirstDerivatives.ofMap_equations base)
    coefficients _ (RationalMap.FirstDerivatives.ofMap_equations _) output
    unit sourceDefined baseDefined admitted inside data connection change frame densityOriginal
  constructor
  · unfold Framed.PositionEquation
    rw [unit_time]
    have original := positionRead.2
    dsimp only [Prepared.chartPoint] at original
    rw [native.differential.tangentCurve_point] at original
    exact original
  · unfold Framed.TangentEquation
    rw [unit_time]
    dsimp only [Prepared.chartPoint] at tangentRead
    rw [native.differential.tangentCurve_point] at tangentRead
    exact tangentRead

/-- The actual side frame reads the original point and derivative with its retained vertical scale.

The metric first-row variation and the density derivative are contracted
against the original directed side velocity. The incoming tangent curve
supplies the same stored acceleration as the framed output.
-/
public theorem side_turningCoefficient_of_domains (saved : Bank metric density geometry sides corners)
    (regular : strip.Regular) (side : Index) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (admitted : metric.Admitted ((Boundary.image strip side).eval ⟨time, 0⟩))
    (data : Field.Differential metric ((Boundary.image strip side).eval ⟨time, 0⟩) admitted)
    (densityDefined : density.Defined (environment ((Boundary.image strip side).eval ⟨time, 0⟩))) :
    let base := (Boundary.image strip side).eval ⟨time, 0⟩
    let velocity := (sides side).chartPoint time
    let derivative := (sides side).chartTangent time
    let row := data.form.matrix
    let variation := data.firstVariation velocity
    let horizontal := row.a * velocity.x + row.b * velocity.y
    let horizontalTangent := variation.a * velocity.x + variation.b * velocity.y +
      (row.a * derivative.x + row.b * derivative.y)
    let scale := density.eval (environment base)
    let scaleTangent := velocity.x * (density.derivative 0).eval (environment base) +
      velocity.y * (density.derivative 1).eval (environment base)
    let point : Pair Rational 1 := ⟨horizontal, scale * velocity.y⟩
    let tangent : Pair Rational 1 := ⟨horizontalTangent, scale * derivative.y + scaleTangent * velocity.y⟩
    ((saved.get (.inl side)).direction.turningCoefficient 1 time).re =
      Turn.Differential.eta point tangent := by
  let native := geometry.get side
  let base := Boundary.image strip side
  have defined := Side.image_defined (side := side) regular time lower upper
  have originalDefined := native.differential.tangentCurve_defined time (native.defined regular time lower upper)
  have velocity : (⟨(base.x.derivative 0).eval (environment (⟨time, 0⟩ : Point Rational)),
      (base.y.derivative 0).eval (environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
        (sides side).chartPoint time := by
    have read := native.line.tangent_of_partials native.differential (RationalMap.FirstDerivatives.ofMap base)
      (RationalMap.FirstDerivatives.ofMap_equations base) time defined
    rw [RationalMap.FirstDerivatives.ofMap_get base 0 0, RationalMap.FirstDerivatives.ofMap_get base 0 1,
      Point.environment_zero, Point.environment_one] at read
    have original := (native.differential.tangentCurve_point time).trans read
    exact Point.ext (congrArg Canonical.re original).symm (congrArg Canonical.im original).symm
  exact (saved.get (.inl side)).turningCoefficient_of_curve_domains (position_side strip side)
    time originalDefined defined admitted data densityDefined velocity

end Bank

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
