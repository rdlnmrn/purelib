module

import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

import Purelib.Geometry.Plane.PolynomialForm.Pullback
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Boundary
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Rational.Composition
import Purelib.Polynomial.Multivariate.Rational.Integral.Iteration
import Purelib.Polynomial.Multivariate.Rational.Integral.Bounds
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial.Pullback
import Purelib.Geometry.Plane.Point.RationalMap.Polynomial
import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.Geometry.Rational.Box.Polynomial.Source
import Purelib.Geometry.Rational.Box.Basic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Vector.Dependent

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Turning
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Pullback
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Retained actual polynomial triangle maps and Jacobian banks

The original four maps and each original expression bank are computed once.
Their actual Jacobian determinant reads the original scale coordinate, and
the existing numeric differential adopts the same maps and caches. Original
triangle coverage and its exact inverse keep the original point owner.
-/

namespace TestPurelib.Geometry.SphereTriangleMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The same finite original quadrant map bank retains all four constructed polynomial maps. -/
private def maps := Triangle.Radial.Map.ofQuadrants

/-- Each original bounded map occurrence reads its same original polynomial construction. -/
private theorem maps_readback (index : Quadrant) :
    maps.get index = Triangle.Radial.Map.ofQuadrant index := Triangle.Radial.Map.ofQuadrants_get index

/-- Store the original first/second/Jacobian expression banks once for those exact same original maps. -/
private def expressions : DependentVector (fun index : Quadrant => RationalMap.Expressions (maps.get index)) :=
  DependentVector.ofFn (fun index => RationalMap.Expressions.ofMap (maps.get index))

/-- Retain four actual density-integration programs built from those same original maps and derivative banks. -/
private def densityPrograms := vectorOfFn (fun index : Quadrant =>
  Triangle.Integral.program (maps_readback index) (expressions.get index))

/-- Each actual stored density program retains its same original map and derivative bank construction. -/
private theorem densityPrograms_get (index : Quadrant) : densityPrograms.get index =
    Triangle.Integral.program (maps_readback index) (expressions.get index) := by
  dsimp only [densityPrograms]
  rewrite [vectorOfFn_apply]
  rfl

/-- The actual initial boundary occurrences are retained before their source programs are constructed. -/
private def initialBoundaries := DependentVector.ofFn
  (fun index : Quadrant => Triangle.Integral.boundary (expressions.get index) 0)

/-- The supplied original boundary family adopts its stored zero cache and produces the original later caches. -/
private def retainedBoundaries (index : Quadrant) : Triangle.Integral.ModelFamily (expressions.get index) :=
  fun
    | 0 => initialBoundaries.get index
    | depth + 1 => Triangle.Integral.boundary (expressions.get index) (depth + 1)

/-- Actual cache-adoption programs consume those same supplied original boundary families. -/
private def retainedPrograms := vectorOfFn (fun index : Quadrant =>
  Triangle.Integral.programOfFamily (maps_readback index) (expressions.get index) (retainedBoundaries index))

/-- Each stored adopted program retains its original supplied family and geometric construction. -/
private theorem retainedPrograms_get (index : Quadrant) : retainedPrograms.get index =
    Triangle.Integral.programOfFamily (maps_readback index) (expressions.get index) (retainedBoundaries index) := by
  dsimp only [retainedPrograms]
  rewrite [vectorOfFn_apply]
  rfl

/-- The adopted program's initial sample reads the actual pre-existing original boundary cache integral. -/
example (index : Quadrant) :
    (retainedPrograms.get index).approximation.sample 0 = (initialBoundaries.get index).integral := by
  rewrite [retainedPrograms_get]
  exact Triangle.Integral.programOfFamily_sample _ _ (retainedBoundaries index) 0

/-- The original shared source-stage constructor retains that same supplied original cache family. -/
example (index : Quadrant) (depth : Nat) :
    (retainedPrograms.get index).stage depth = PolynomialBoundary.Family.stages (retainedBoundaries index)
      ((retainedBoundaries index) 0).cachedModel rfl depth := by
  rewrite [retainedPrograms_get, Triangle.Integral.programOfFamily]
  exact PolynomialBoundary.Family.program_stage _ _ _ _ depth

/-- The actual stored density program equals the original chord source of any supplied compatible boundary cache. -/
example (index : Quadrant) (stage : Nat)
    (boundary : Triangle.Boundary.Model (expressions.get index) stage) :
    (densityPrograms.get index).approximation.sample stage = boundary.rightSource.integralSample := by
  rewrite [densityPrograms_get, Triangle.Integral.program_sample]
  exact Triangle.Boundary.moment_eq_chord (maps_readback index) (expressions.get index) stage boundary

/-- The same supplied original chord source reads the true model on its original directed axis chord. -/
example (index : Quadrant) (stage : Nat)
    (boundary : Triangle.Boundary.Model (expressions.get index) stage) (parameter : Rational) :
    Ascending.Gaussian.Evaluation.eval boundary.rightSource.polynomial ⟨parameter, 0⟩ =
      (⟨PolynomialForm.value (Primitive.Polynomial.coefficients (2 * stage))
        (Triangle.Radial.chord index parameter) (Point.Vector.displacement
          (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))), 0⟩ : Canonical) :=
  Triangle.Boundary.right_eval (maps_readback index) (expressions.get index) stage boundary parameter

/-- The original density program's samples read its genuine differentiated interior model moments. -/
example (index : Quadrant) (depth : Nat) :
    (densityPrograms.get index).approximation.sample depth =
      (⟨Triangle.Integral.moment (expressions.get index) depth, 0⟩ : Canonical) := by
  rewrite [densityPrograms_get]
  exact Triangle.Integral.program_sample (maps_readback index) (expressions.get index) depth

/-- The actual stored density program adopts its same original source-stage caches. -/
example (index : Quadrant) (depth : Nat) :
    (densityPrograms.get index).stage depth =
      PolynomialBoundary.Family.stages (Triangle.Integral.boundary (expressions.get index))
        (Triangle.Integral.boundary (expressions.get index) 0).cachedModel rfl depth := by
  rewrite [densityPrograms_get, Triangle.Integral.program, Triangle.Integral.programOfFamily]
  exact PolynomialBoundary.Family.program_stage _ _ _ _ depth

/-- Actual finite interior samples obey the computed geometric request from the same original density residuals. -/
example (index : Quadrant) {earlier later : Nat} (ordered : earlier ≤ later) :
    Norm.Basic.normSq ((densityPrograms.get index).approximation.sample later -
      (densityPrograms.get index).approximation.sample earlier) ≤ quarterRadius 1024 earlier := by
  rewrite [densityPrograms_get]
  exact PolynomialBoundary.Family.stages_later_close (Triangle.Integral.boundary (expressions.get index))
    Triangle.Integral.errorScale (Triangle.Integral.boundary_coherent (maps_readback index) (expressions.get index)
      (Triangle.Integral.boundary (expressions.get index)))
    (Triangle.Integral.boundary (expressions.get index) 0).cachedModel rfl ordered

/-- The original program answers every positive finite request with a later index and its actual smaller allowance. -/
example (index : Quadrant) (current : Nat) (target : Rational) (positive : 0 < target) :
    current ≤ (densityPrograms.get index).approximation.refineIndex current target positive ∧
      (densityPrograms.get index).approximation.radiusSq
        ((densityPrograms.get index).approximation.refineIndex current target positive) < target :=
  ⟨(densityPrograms.get index).approximation.refineIndex_ge current target positive,
    (densityPrograms.get index).approximation.refineIndex_accurate current target positive⟩

/-- The actual density program's domain preserves each original rational triangle point and its computed preimage. -/
example (index : Quadrant) (original : Point Rational) (inside : Triangle.Contains index original) :
    Box.unit.Contains
        ⟨(Triangle.Radial.coordinates index original).x, (Triangle.Radial.coordinates index original).y⟩ ∧
      (maps.get index).eval (Triangle.Radial.coordinates index original) = original :=
  Triangle.Integral.covers (maps_readback index) original inside

/-- The same stored original expression bank reads its actual original scale as determinant. -/
private theorem determinant (index : Quadrant) (point : Point Rational) :
    (expressions.get index).determinant.eval (Point.environment point) = point.x := by
  have adopt (original : RationalMap) (same : original = Triangle.Radial.Map.ofQuadrant index)
      (bank : RationalMap.Expressions original) : bank.determinant.eval (Point.environment point) = point.x := by
    cases same
    exact Triangle.Radial.Map.determinant_eval index bank point
  exact adopt (maps.get index) (maps_readback index) (expressions.get index)

/-- The original same stored map is admitted whenever its actual scale is positive. -/
private theorem admitted (index : Quadrant) (point : Point Rational) (positive : 0 < point.x) :
    (expressions.get index).Admitted point := by
  refine ⟨?_, ?_⟩
  · rewrite [maps_readback]
    exact Triangle.Radial.Map.defined index point
  · rewrite [determinant]
    exact positive.ne'

/-- Cache the actual original image/Jacobian/inverse from the same stored expression bank and original source point. -/
private def differential (index : Quadrant) (point : Point Rational) (positive : 0 < point.x) :=
  RationalMap.Differential.ofPoint (expressions.get index) point (admitted index point positive)

/-- The same numeric differential retains the actual original scale determinant. -/
example (index : Quadrant) (point : Point Rational) (positive : 0 < point.x) :
    (differential index point positive).factor = point.x := by
  rewrite [(differential index point positive).factor_original]
  exact determinant index point

/-- The same actual numeric differential reads its original triangle contraction image. -/
example (index : Quadrant) (point : Point Rational) (positive : 0 < point.x) :
    (differential index point positive).image = Triangle.Radial.parameterize index point.x point.y := by
  rewrite [(differential index point positive).image_eq, maps_readback, Triangle.Radial.Map.eval]
  rfl

/-- The original stored map retains coverage at every same original rational triangle point. -/
example (index : Quadrant) (original : Point Rational) (inside : Triangle.Contains index original) :
    (maps.get index).eval (Triangle.Radial.coordinates index original) = original := by
  rewrite [maps_readback]
  exact Triangle.Radial.Map.covers index original inside

/-- The same actual polynomial map has determinant zero at its collapsed center-scale edge. -/
example (index : Quadrant) (time : Rational) :
    (expressions.get index).determinant.eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 :=
  determinant index ⟨0, time⟩

/-- The same unit-scale chord endpoint is nonsingular even at original time zero. -/
example (index : Quadrant) : (expressions.get index).Admitted (⟨1, 0⟩ : Point Rational) :=
  admitted index ⟨1, 0⟩ (by decide)

/-- Actual original map parameters are recovered through their original computed nonzero-scale inverse. -/
example (index : Quadrant) (point : Point Rational) (nonzero : point.x ≠ 0) :
    Triangle.Radial.coordinates index ((maps.get index).eval point) = point := by
  rewrite [maps_readback]
  exact Triangle.Radial.Map.coordinates_eval index point nonzero

/-- Retain the same original stored map before reading its actual polynomial numerator coordinate caches. -/
private def originalCoordinates (index : Quadrant) : Fin 2 → Sparse Rational 2 :=
  let original := maps.get index
  fun component => (Point.environment original component).numerator

/-- Each actual stored numerator reads the same original map-image coordinate through its original unit denominator. -/
private theorem originalCoordinates_eval (index : Quadrant) (point : Point Rational) (component : Fin 2) :
    (originalCoordinates index component).eval (Point.environment point) =
      Point.environment ((maps.get index).eval point) component := by
  have adopt (original : RationalMap) (same : original = Triangle.Radial.Map.ofQuadrant index)
      (component : Fin 2) :
      (Point.environment original component).numerator.eval (Point.environment point) =
        Point.environment (original.eval point) component := by
    cases same
    have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
    rcases positions component with rfl | rfl
    · exact (RationalFunction.eval_ofPolynomial (Point.environment point)
        (Triangle.Radial.Map.polynomials index).x).symm
    · exact (RationalFunction.eval_ofPolynomial (Point.environment point)
        (Triangle.Radial.Map.polynomials index).y).symm
  exact adopt (maps.get index) (maps_readback index) component

/-- Compose a supplied original polynomial through those same retained actual map numerator caches. -/
private def pullPolynomial (index : Quadrant) (input : Sparse Rational 2) : Sparse Rational 2 :=
  input.compose (originalCoordinates index)

/-- The same original coordinate cache reads the original triangle contraction at every actual finite component. -/
private theorem originalCoordinates_image (index : Quadrant) (point : Point Rational) (component : Fin 2) :
    (originalCoordinates index component).eval (Point.environment point) =
      Point.environment (Triangle.Radial.parameterize index point.x point.y) component := by
  have image : (maps.get index).eval point = Triangle.Radial.parameterize index point.x point.y := by
    rewrite [maps_readback, Triangle.Radial.Map.eval]
    rfl
  exact (originalCoordinates_eval index point component).trans
    (congrArg (fun original => Point.environment original component) image)

/-- The actual original coefficient composition reads the original polynomial at its same retained triangle image. -/
private theorem pullPolynomial_eval (index : Quadrant) (input : Sparse Rational 2) (point : Point Rational) :
    (pullPolynomial index input).eval (Point.environment point) =
      input.eval (Point.environment (Triangle.Radial.parameterize index point.x point.y)) := by
  change (input.compose (originalCoordinates index)).eval (Point.environment point) = _
  rewrite [Sparse.eval_compose]
  exact Sparse.eval_congr input _ _ (originalCoordinates_image index point)

/-- Retain the original finite sphere-primitive coefficient bank before its exterior or composition is constructed. -/
private def sourceCoefficients (depth : Nat) := Primitive.Polynomial.coefficients depth

/-- The original finite sphere-density model composes through the same retained original triangle numerator tables. -/
example (depth : Nat) (index : Quadrant) (point : Point Rational) :
    (pullPolynomial index (PolynomialForm.exterior (sourceCoefficients depth))).eval (Point.environment point) =
      (PolynomialForm.exterior (sourceCoefficients depth)).eval
        (Point.environment (Triangle.Radial.parameterize index point.x point.y)) :=
  pullPolynomial_eval index (PolynomialForm.exterior (sourceCoefficients depth)) point

/-- Genuine differentiation of the actual composed coefficients uses the same original coordinate partials. -/
example (index : Quadrant) (input : Sparse Rational 2) (point : Point Rational) (direction : Fin 2) :
    (Sparse.derivative direction (pullPolynomial index input)).eval (Point.environment point) =
      (Sparse.derivative 0 input).eval
          (Point.environment (Triangle.Radial.parameterize index point.x point.y)) *
        (Sparse.derivative direction (originalCoordinates index 0)).eval (Point.environment point) +
      (Sparse.derivative 1 input).eval
          (Point.environment (Triangle.Radial.parameterize index point.x point.y)) *
        (Sparse.derivative direction (originalCoordinates index 1)).eval (Point.environment point) := by
  have chain := Sparse.eval_partial_compose input (originalCoordinates index) (Point.environment point) direction
  have first := Sparse.eval_congr (Sparse.derivative 0 input) _ _ (originalCoordinates_image index point)
  have second := Sparse.eval_congr (Sparse.derivative 1 input) _ _ (originalCoordinates_image index point)
  rewrite [first, second] at chain
  exact chain

/-- The same stored original maps retain their actual literal unit-denominator certificates. -/
private theorem maps_unit (index : Quadrant) : (maps.get index).UnitDenominators := by
  rewrite [maps_readback]
  exact Triangle.Radial.Map.unit_denominators index

/-- Pull the supplied same original polynomial bank through the actual stored original map derivative bank. -/
private def pulled (index : Quadrant) (original : VectorData (Sparse Rational 2) 2) :=
  PolynomialForm.Pullback.coefficients (expressions.get index) original

/-- The same original four-side Green owner adopts the actual pulled coefficient bank once. -/
private def boundary (box : Box) (index : Quadrant) (original : VectorData (Sparse Rational 2) 2) :=
  let coefficients := pulled index original
  Primitive.Polynomial.boundary box coefficients

/-- The actual retained boundary integral is the original finite polynomial curl moment on that same box. -/
example (box : Box) (index : Quadrant) (original : VectorData (Sparse Rational 2) 2) :
    (boundary box index original).integral =
      (⟨Sparse.rectangleIntegral box (PolynomialForm.exterior (pulled index original)), 0⟩ : Canonical) :=
  (boundary box index original).green

/-- Original finite partition stages consume those same actual cached boundary side polynomials and curl moment. -/
example (box : Box) (index : Quadrant) (original : VectorData (Sparse Rational 2) 2) (stage : Nat) :
    ((boundary box index original).program (.uniform 0 1)).approximation.sample stage =
      (⟨Sparse.rectangleIntegral box (PolynomialForm.exterior (pulled index original)), 0⟩ : Canonical) :=
  (boundary box index original).program_green (.uniform 0 1) stage

/-- Each upper-source parameter reads its same pulled coefficient at the actual descending side point. -/
example (box : Box) (index : Quadrant) (original : VectorData (Sparse Rational 2) 2) (parameter : Rational) :
    Ascending.Gaussian.Evaluation.eval
        (boundary box index original).topSource.polynomial ⟨parameter, 0⟩ =
      (⟨(pulled index original 0).eval (fun component =>
        if component.val = 0 then box.xUpper + parameter * (box.xLower - box.xUpper)
        else box.yUpper), 0⟩ : Canonical) :=
  (boundary box index original).topSource_eval parameter

/-- The genuine original iterated interior coefficient integral equals that same retained boundary integral. -/
example (box : Box) (index : Quadrant) (original : VectorData (Sparse Rational 2) 2) :
    Ascending.Rational.Integral.definiteIntegral
        (Sparse.integrateHorizontal box.xLower box.xUpper
          (PolynomialForm.exterior (pulled index original))) ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩ =
      (boundary box index original).integral :=
  (Sparse.integrateHorizontal_integral box (PolynomialForm.exterior (pulled index original))).trans
    (boundary box index original).green.symm

/-- Whole-box coefficient admission pays the same actual source-stage sample with its original squared box area. -/
example (box : Box) (index : Quadrant) (original : VectorData (Sparse Rational 2) 2) (bound : Rational)
    (uniform : ∀ abscissa ordinate : Rational,
      box.xLower ≤ abscissa → abscissa ≤ box.xUpper → box.yLower ≤ ordinate → ordinate ≤ box.yUpper →
      ((PolynomialForm.exterior (pulled index original)).eval
        (fun component => if component.val = 0 then abscissa else ordinate)) ^ 2 ≤ bound) (stage : Nat) :
    (((boundary box index original).program (.uniform 0 1)).approximation.sample stage).re ^ 2 ≤
      4 * bound * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 := by
  have actual := congrArg Canonical.re ((boundary box index original).program_green (.uniform 0 1) stage)
  rewrite [actual]
  exact Sparse.rectangleIntegral_sq_le_four box (PolynomialForm.exterior (pulled index original)) bound uniform

/-- The actual integrand of that same finite Green model is its true original source exterior times scale. -/
example (index : Quadrant) (original : VectorData (Sparse Rational 2) 2) (point : Point Rational) :
    (PolynomialForm.exterior (pulled index original)).eval (Point.environment point) =
      point.x * (PolynomialForm.exterior original).eval
        (Point.environment (Triangle.Radial.parameterize index point.x point.y)) := by
  have exterior := PolynomialForm.Pullback.exterior_eval (maps_unit index) (expressions.get index) original point
  have image : (maps.get index).eval point = Triangle.Radial.parameterize index point.x point.y := by
    rewrite [maps_readback, Triangle.Radial.Map.eval]
    rfl
  rewrite [determinant, image] at exterior
  exact exterior

/-- The original unit square proves the actual original image-disk condition for the same retained map. -/
private theorem image_disk (index : Quadrant) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    InDisk ((maps.get index).eval point) := by
  have inside : Triangle.Contains index ((maps.get index).eval point) := by
    rewrite [maps_readback]
    exact Triangle.Radial.Map.contains index point scaleLower scaleUpper timeLower timeUpper
  exact inside.1.1

/-- Every original unit-square point pays the actual pulled sphere-density error with its true scale-squared factor. -/
example (stage : Nat) (index : Quadrant) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    (density.eval (Point.environment ((maps.get index).eval point)) * point.x -
      (PolynomialForm.exterior (pulled index (Primitive.Polynomial.coefficients (2 * stage)))).eval
        (Point.environment point)) ^ 2 ≤ (8 * ((1 / 2 : Rational) ^ stage)) ^ 2 * point.x ^ 2 := by
  have paid := Primitive.Polynomial.Pullback.density_error_rate (maps_unit index) (expressions.get index)
    stage point (image_disk index point scaleLower scaleUpper timeLower timeUpper)
  rewrite [determinant] at paid
  exact paid

end TestPurelib.Geometry.SphereTriangleMap
namespace TestPurelib.Geometry.SphereTriangleMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere
open Stereographic
open Stereographic.Sector
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

/-- The original radial collapse stays a source-region collapse while the same chart determinant remains positive. -/
private theorem preimage_collapsed (index : Quadrant)
    (forward : RationalMap.Expressions (Triangle.toSector index))
    (inverse : RationalMap.Expressions (Triangle.fromSector index))
    {targetRegion sourceRegion : RationalMap}
    (targetExpressions : RationalMap.Expressions targetRegion)
    (sourceExpressions : RationalMap.Expressions sourceRegion)
    (targetOriginal : targetRegion = Triangle.Radial.Map.ofQuadrant index)
    (sourceOriginal : sourceRegion = (Triangle.fromSector index).compose targetRegion)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    {chartAdmitted : forward.Admitted (sourceRegion.eval ⟨0, time⟩)}
    (chartData : RationalMap.Differential forward (sourceRegion.eval ⟨0, time⟩) chartAdmitted) :
    sourceExpressions.determinant.eval (Point.environment ⟨0, time⟩) = 0 ∧ 0 < chartData.factor := by
  have targetDefined : targetRegion.Defined ⟨0, time⟩ := by
    cases targetOriginal
    exact Triangle.Radial.Map.defined index _
  have targetInside : Sector.Contains index (targetRegion.eval ⟨0, time⟩) := by
    cases targetOriginal
    exact (Triangle.Radial.Map.contains index ⟨0, time⟩ (by decide : (0 : Rational) ≤ 0)
      (by decide : (0 : Rational) ≤ 1) lower upper).1
  have geometry := Triangle.preimage_geometry index forward inverse targetExpressions sourceExpressions
    sourceOriginal ⟨0, time⟩ targetDefined targetInside chartData
  have targetZero : targetExpressions.determinant.eval (Point.environment ⟨0, time⟩) = 0 := by
    cases targetOriginal
    exact Triangle.Radial.Map.determinant_eval index targetExpressions ⟨0, time⟩
  have regionDeterminant : sourceExpressions.determinant.eval (Point.environment ⟨0, time⟩) =
      inverse.determinant.eval (Point.environment (targetRegion.eval ⟨0, time⟩)) *
        targetExpressions.determinant.eval (Point.environment ⟨0, time⟩) := by
    cases sourceOriginal
    exact RationalMap.Expressions.determinant_compose inverse targetExpressions sourceExpressions
      ⟨0, time⟩ targetDefined (Triangle.fromSector_defined index _ targetInside)
  rewrite [targetZero, Fraction.Field.mul_zero_direct] at regionDeterminant
  exact ⟨regionDeterminant, (Triangle.toSector_determinant_positive index forward _ geometry.2.1).trans_eq
    chartData.factor_original.symm⟩

section Curvature

variable {index : Quadrant} {forward : RationalMap.Expressions (Triangle.toSector index)}
variable (pullback : Field.Pullback Stereographic.metric forward)
variable (sourceDensity : RationalFunction 2)
variable (sourceDensityOriginal : sourceDensity = RationalFunction.mul forward.determinant pullback.composed.xx)
variable {sourcePartials : Field.Expressions pullback.source}
variable {sourceConnection : Connection.Expressions pullback.source sourcePartials}
variable {sourceCurvature : Curvature.Expressions sourceConnection}
variable (sourceScaled : Connection.Scaled sourceCurvature
  (Triangle.density_on index forward pullback sourceDensity sourceDensityOriginal).factorization)
variable {targetPartials : Field.Expressions Stereographic.metric}
variable {targetConnection : Connection.Expressions Stereographic.metric targetPartials}
variable {targetCurvature : Curvature.Expressions targetConnection}
variable (targetScaled : Connection.Scaled targetCurvature Stereographic.densityFactor.factorization)
variable (third : RationalMap.ThirdDerivatives forward)

/-- Original local curvature chains identify the same spherical area integrand above the retained inverse region. -/
private theorem curvature_preimage
    (inverse : RationalMap.Expressions (Triangle.fromSector index))
    {targetRegion sourceRegion : RationalMap}
    (targetExpressions : RationalMap.Expressions targetRegion)
    (sourceExpressions : RationalMap.Expressions sourceRegion)
    (sourceOriginal : sourceRegion = (Triangle.fromSector index).compose targetRegion)
    (parameter : Point Rational) (targetDefined : targetRegion.Defined parameter)
    (targetInside : Sector.Contains index (targetRegion.eval parameter))
    {chartAdmitted : forward.Admitted (sourceRegion.eval parameter)}
    (chartData : RationalMap.Differential forward (sourceRegion.eval parameter) chartAdmitted)
    (thirdValues : third.Values chartData)
    (targetValues : Curvature.Values targetConnection chartData.image
      (Stereographic.metric_admitted chartData.image))
    (sourceValues : Curvature.Values sourceConnection (sourceRegion.eval parameter)
      (pullback.source_admitted chartData (Stereographic.metric_admitted chartData.image))) :
    sourceScaled.pulledCurvature sourceRegion sourceExpressions parameter =
      targetScaled.pulledCurvature targetRegion targetExpressions parameter := by
  have geometry := Triangle.preimage_geometry index forward inverse targetExpressions sourceExpressions
    sourceOriginal parameter targetDefined targetInside chartData
  have sourceFactor := Triangle.density_on index forward pullback sourceDensity sourceDensityOriginal
  have positive : 0 < (1 : Rational) * chartData.factor := by
    rewrite [Fraction.one_mul]
    exact (Triangle.toSector_determinant_positive index forward (sourceRegion.eval parameter)
      geometry.2.1).trans_eq chartData.factor_original.symm
  have transported := Connection.Scaled.pulledCurvature_of_chart chartData pullback third thirdValues
    targetValues.differential sourceValues.differential targetScaled sourceScaled
    (Stereographic.density_defined chartData.image)
    (sourceFactor.density_defined _
      (pullback.source_admitted chartData (Stereographic.metric_admitted chartData.image)) geometry.2.1)
    (Stereographic.density_positive chartData.image)
    (sourceFactor.density_positive _
      (pullback.source_admitted chartData (Stereographic.metric_admitted chartData.image)) geometry.2.1)
    targetValues.curvature sourceValues.curvature 1 (by decide) positive
    sourceExpressions targetExpressions parameter rfl geometry.1 targetDefined geometry.2.2.1 geometry.2.2.2
  exact transported.trans (Fraction.one_mul _)

include targetScaled in
/-- The same saved spherical triangle programme pays the pulled metric curvature on its true inverse-chart region.

The original target map, boundary model family, programme and factory
equation supply its existing spherical curvature meaning. Only the
coefficient is transported through the genuine chart/region geometry;
all original samples, scales and programme request operations are retained.
-/
private theorem triangle_program_preimage
    (inverse : RationalMap.Expressions (Triangle.fromSector index))
    {targetRegion sourceRegion : RationalMap}
    (targetExpressions : RationalMap.Expressions targetRegion)
    (sourceExpressions : RationalMap.Expressions sourceRegion)
    (targetOriginal : targetRegion = Triangle.Radial.Map.ofQuadrant index)
    (sourceOriginal : sourceRegion = (Triangle.fromSector index).compose targetRegion)
    (family : Triangle.Integral.ModelFamily targetExpressions) (program : CachedProgram)
    (programOriginal : program = Triangle.Integral.programOfFamily targetOriginal targetExpressions family)
    (targetValues : ∀ point : Point Rational, Curvature.Values targetConnection point
      (Stereographic.metric_admitted point))
    (chartAdmitted : ∀ (point : Canonical), Box.unit.Contains point →
      forward.Admitted (sourceRegion.eval ⟨point.re, point.im⟩))
    (chartData : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      RationalMap.Differential forward (sourceRegion.eval ⟨point.re, point.im⟩) (chartAdmitted point inside))
    (thirdValues : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      third.Values (chartData point inside))
    (sourceValues : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      Curvature.Values sourceConnection (sourceRegion.eval ⟨point.re, point.im⟩)
        (pullback.source_admitted (chartData point inside)
          (Stereographic.metric_admitted (chartData point inside).image))) :
    PolynomialBoundary.Family.Integrates family
      (fun point => sourceScaled.pulledCurvature sourceRegion sourceExpressions ⟨point.re, point.im⟩)
      64 program := by
  have original := Triangle.Integral.curvature_integrates targetScaled targetValues
    targetOriginal targetExpressions family program programOriginal
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have targetDefined : targetRegion.Defined ⟨point.re, point.im⟩ := by
    cases targetOriginal
    exact Triangle.Radial.Map.defined index _
  have targetInside := (Triangle.Integral.contains targetOriginal ⟨point.re, point.im⟩ inside).1
  have geometry := Triangle.preimage_geometry index forward inverse targetExpressions sourceExpressions
    sourceOriginal ⟨point.re, point.im⟩ targetDefined targetInside (chartData point inside)
  let retainedTarget : Curvature.Values targetConnection (chartData point inside).image
      (Stereographic.metric_admitted (chartData point inside).image) :=
    (targetValues (targetRegion.eval ⟨point.re, point.im⟩)).cast geometry.2.2.1
  have coefficient := curvature_preimage pullback sourceDensity sourceDensityOriginal sourceScaled
    targetScaled third inverse targetExpressions sourceExpressions sourceOriginal
    ⟨point.re, point.im⟩ targetDefined targetInside (chartData point inside) (thirdValues point inside)
    retainedTarget (sourceValues point inside)
  rewrite [coefficient]
  exact original.residual stage point inside

include targetScaled in
/-- The original cap programme keeps its genuine source-metric curvature meaning on the inverse-chart region.

The supplied original arc preparation, map/derivative bank, boundary
family and programme retain their exact factory relation. The actual
curvature chains and the same target point cache, transported whole to
the chart image, preserve its samples and scale-sixty-four payment.
-/
private theorem cap_program_preimage {boundaries : Boundaries}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (inverse : RationalMap.Expressions (Triangle.fromSector index))
    {targetRegion sourceRegion : RationalMap}
    (targetExpressions : RationalMap.Expressions targetRegion)
    (sourceExpressions : RationalMap.Expressions sourceRegion)
    (targetOriginal : targetRegion = Cap.Map.ofPrepared prepared)
    (sourceOriginal : sourceRegion = (Triangle.fromSector index).compose targetRegion)
    (family : Cap.Integral.ModelFamily) (program : CachedProgram)
    (programOriginal : program = Cap.Integral.programOfFamily prepared targetOriginal targetExpressions family)
    (targetValues : ∀ point : Point Rational, Curvature.Values targetConnection point
      (Stereographic.metric_admitted point))
    (chartAdmitted : ∀ (point : Canonical), Box.unit.Contains point →
      forward.Admitted (sourceRegion.eval ⟨point.re, point.im⟩))
    (chartData : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      RationalMap.Differential forward (sourceRegion.eval ⟨point.re, point.im⟩) (chartAdmitted point inside))
    (thirdValues : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      third.Values (chartData point inside))
    (sourceValues : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      Curvature.Values sourceConnection (sourceRegion.eval ⟨point.re, point.im⟩)
        (pullback.source_admitted (chartData point inside)
          (Stereographic.metric_admitted (chartData point inside).image))) :
    PolynomialBoundary.Family.Integrates family
      (fun point => sourceScaled.pulledCurvature sourceRegion sourceExpressions ⟨point.re, point.im⟩)
      64 program := by
  have original := Cap.Integral.curvature_integrates targetScaled targetValues prepared
    targetOriginal targetExpressions family program programOriginal
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have targetDefined : targetRegion.Defined ⟨point.re, point.im⟩ := by
    cases targetOriginal
    exact Cap.Map.defined prepared _
  have targetInside := (Cap.Integral.contains prepared targetOriginal ⟨point.re, point.im⟩ inside).1
  have geometry := Triangle.preimage_geometry index forward inverse targetExpressions sourceExpressions
    sourceOriginal ⟨point.re, point.im⟩ targetDefined targetInside (chartData point inside)
  let retainedTarget : Curvature.Values targetConnection (chartData point inside).image
      (Stereographic.metric_admitted (chartData point inside).image) :=
    (targetValues (targetRegion.eval ⟨point.re, point.im⟩)).cast geometry.2.2.1
  have coefficient := curvature_preimage pullback sourceDensity sourceDensityOriginal sourceScaled
    targetScaled third inverse targetExpressions sourceExpressions sourceOriginal
    ⟨point.re, point.im⟩ targetDefined targetInside (chartData point inside) (thirdValues point inside)
    retainedTarget (sourceValues point inside)
  rewrite [coefficient]
  exact original.residual stage point inside

include targetScaled in
/-- The original public triangle programme and complete cached family retain their actual preimage curvature meaning. -/
example (inverse : RationalMap.Expressions (Triangle.fromSector index))
    {sourceRegion : RationalMap} (sourceExpressions : RationalMap.Expressions sourceRegion)
    (sourceOriginal : sourceRegion = (Triangle.fromSector index).compose (Cells.Integral.triangleMaps.get index))
    (targetValues : ∀ point : Point Rational, Curvature.Values targetConnection point
      (Stereographic.metric_admitted point))
    (chartAdmitted : ∀ (point : Canonical), Box.unit.Contains point →
      forward.Admitted (sourceRegion.eval ⟨point.re, point.im⟩))
    (chartData : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      RationalMap.Differential forward (sourceRegion.eval ⟨point.re, point.im⟩) (chartAdmitted point inside))
    (thirdValues : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      third.Values (chartData point inside))
    (sourceValues : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      Curvature.Values sourceConnection (sourceRegion.eval ⟨point.re, point.im⟩)
        (pullback.source_admitted (chartData point inside)
          (Stereographic.metric_admitted (chartData point inside).image))) :
    PolynomialBoundary.Family.Integrates (Cells.Integral.triangleFamilies.get index)
      (fun point => sourceScaled.pulledCurvature sourceRegion sourceExpressions ⟨point.re, point.im⟩)
      64 (Cells.Integral.trianglePrograms.get index) :=
  triangle_program_preimage pullback sourceDensity sourceDensityOriginal sourceScaled targetScaled third
    inverse (Cells.Integral.triangleExpressions.get index) sourceExpressions
    (Cells.Integral.triangleMaps_get index) sourceOriginal (Cells.Integral.triangleFamilies.get index)
    (Cells.Integral.trianglePrograms.get index) (Cells.Integral.trianglePrograms_get index)
    targetValues chartAdmitted chartData thirdValues sourceValues

include targetScaled in
/-- The original public cap programme and complete cached family retain their actual preimage curvature meaning. -/
example (inverse : RationalMap.Expressions (Triangle.fromSector index))
    {sourceRegion : RationalMap} (sourceExpressions : RationalMap.Expressions sourceRegion)
    (sourceOriginal : sourceRegion = (Triangle.fromSector index).compose (Cells.Integral.capMaps.get index))
    (targetValues : ∀ point : Point Rational, Curvature.Values targetConnection point
      (Stereographic.metric_admitted point))
    (chartAdmitted : ∀ (point : Canonical), Box.unit.Contains point →
      forward.Admitted (sourceRegion.eval ⟨point.re, point.im⟩))
    (chartData : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      RationalMap.Differential forward (sourceRegion.eval ⟨point.re, point.im⟩) (chartAdmitted point inside))
    (thirdValues : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      third.Values (chartData point inside))
    (sourceValues : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      Curvature.Values sourceConnection (sourceRegion.eval ⟨point.re, point.im⟩)
        (pullback.source_admitted (chartData point inside)
          (Stereographic.metric_admitted (chartData point inside).image))) :
    PolynomialBoundary.Family.Integrates (Cells.Integral.capFamily)
      (fun point => sourceScaled.pulledCurvature sourceRegion sourceExpressions ⟨point.re, point.im⟩)
      64 (Cells.Integral.capPrograms.get index) :=
  cap_program_preimage pullback sourceDensity sourceDensityOriginal sourceScaled targetScaled third
    (Cells.Integral.preparations.get index) inverse (Cells.Integral.capExpressions.get index) sourceExpressions
    (Cells.Integral.capMaps_get index) sourceOriginal (Cells.Integral.capFamily)
    (Cells.Integral.capPrograms.get index) (Cells.Integral.capPrograms_get index)
    targetValues chartAdmitted chartData thirdValues sourceValues

include targetScaled in
/-- The original retained triangle programme and family keep their source-metric curvature meaning on the preimage.

The same original quadrant map and expression vector, stored boundary
family and complete stored programme are selected directly. The existing
factory readback supplies its provenance; no model, programme, observation
or request is recomputed by this proof.
-/
example (inverse : RationalMap.Expressions (Triangle.fromSector index))
    {sourceRegion : RationalMap} (sourceExpressions : RationalMap.Expressions sourceRegion)
    (sourceOriginal : sourceRegion = (Triangle.fromSector index).compose (maps.get index))
    (targetValues : ∀ point : Point Rational, Curvature.Values targetConnection point
      (Stereographic.metric_admitted point))
    (chartAdmitted : ∀ (point : Canonical), Box.unit.Contains point →
      forward.Admitted (sourceRegion.eval ⟨point.re, point.im⟩))
    (chartData : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      RationalMap.Differential forward (sourceRegion.eval ⟨point.re, point.im⟩) (chartAdmitted point inside))
    (thirdValues : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      third.Values (chartData point inside))
    (sourceValues : ∀ (point : Canonical) (inside : Box.unit.Contains point),
      Curvature.Values sourceConnection (sourceRegion.eval ⟨point.re, point.im⟩)
        (pullback.source_admitted (chartData point inside)
          (Stereographic.metric_admitted (chartData point inside).image))) :
    PolynomialBoundary.Family.Integrates (retainedBoundaries index)
      (fun point => sourceScaled.pulledCurvature sourceRegion sourceExpressions ⟨point.re, point.im⟩)
      64 (retainedPrograms.get index) :=
  triangle_program_preimage pullback sourceDensity sourceDensityOriginal sourceScaled targetScaled third
    inverse (expressions.get index) sourceExpressions (maps_readback index) sourceOriginal
    (retainedBoundaries index) (retainedPrograms.get index) (retainedPrograms_get index)
    targetValues chartAdmitted chartData thirdValues sourceValues

end Curvature

/-- The original dissection factory assigns a true preimage branch and bounded parameter to every native point. -/
example (index : Quadrant) {sourceTriangle sourceCap : RationalMap}
    (sourceTriangleOriginal : sourceTriangle =
      (Triangle.fromSector index).compose (Cells.Integral.triangleMaps.get index))
    (sourceCapOriginal : sourceCap = (Triangle.fromSector index).compose (Cells.Integral.capMaps.get index))
    (point : Point Rational) (inside : Triangle.Contains index point) :
    let parameters := Dissection.Parameters.ofPoint Cells.Integral.boundaries index
      ((Triangle.toSector index).eval point) (Triangle.toSector_contains index point inside)
    Box.unit.Contains ⟨parameters.point.x, parameters.point.y⟩ ∧
      parameters.mapPoint sourceTriangle sourceCap = point := by
  let parameters := Dissection.Parameters.ofPoint Cells.Integral.boundaries index
    ((Triangle.toSector index).eval point) (Triangle.toSector_contains index point inside)
  exact Dissection.Parameters.preimage_eq index Cells.Integral.boundaries (Cells.Integral.preparations.get index)
    (Cells.Integral.triangleMaps_get index) (Cells.Integral.capMaps_get index)
    sourceTriangleOriginal sourceCapOriginal point inside parameters

end TestPurelib.Geometry.SphereTriangleMap

namespace TestPurelib.Geometry.SphereTriangleMap.BoundarySources

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

section FirstQuadrant

open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Polynomial.Multivariate (Sparse)

/-- Formal first-column identities retain the original values and true Jacobian derivatives. -/
private theorem firstColumn_eta (expressions : RationalMap.Expressions (Triangle.toSector 0))
    (point velocity : Point Rational) (lower : 0 ≤ point.y) :
    let jacobian := Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian
    let variation := Matrix.add
      (Matrix.scalarScale velocity.x (Matrix.RationalFunctions.eval (Point.environment point)
        (expressions.jacobianDerivatives.get 0)))
      (Matrix.scalarScale velocity.y (Matrix.RationalFunctions.eval (Point.environment point)
        (expressions.jacobianDerivatives.get 1)))
    Turn.Differential.eta (⟨jacobian.a, jacobian.c⟩ : Pair Rational 1) ⟨variation.a, variation.c⟩ =
      velocity.y / (1 + point.y * point.y) := by
  have actual := Triangle.firstColumn_coefficient 0 expressions point.x point.y velocity lower
  have original : Triangle.parameterize 0 point.x point.y = point := by
    rewrite [Triangle.parameterize_readback, Quadrant.rotate_zero]
    rfl
  dsimp only at actual
  rewrite [original, Quadrant.rotate_zero,
    ite_eq_left (show (0 : Quadrant).val = 0 ∨ (0 : Quadrant).val = 2 from Or.inl rfl)] at actual
  exact actual

section DiagonalAdmission

open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {coefficient : RationalFunction 2} {partials : Field.Expressions (Field.conformal coefficient)}
variable {connectionExpressions : Expressions (Field.conformal coefficient) partials}
variable {curvature : Curvature.Expressions connectionExpressions}
variable {factor : Field.DeterminantFactor (Field.conformal coefficient) 1 coefficient}
variable {scaled : Scaled curvature factor.factorization}
variable {expressions : RationalMap.Expressions (Triangle.toSector 0)}
variable {pullback : Field.Pullback (Field.conformal coefficient) expressions}

/-- The same supplied half-kernel programme admits the genuine nonzero diagonal frame correction.

Original source position and tangent readbacks identify the native diagonal.
The retained first-column identities and true Jacobian partials derive its
coefficient; the original circle programme is only scaled, never rebuilt.
-/
private theorem diagonal_correction_admitted (change : Scaled.FrameChange scaled pullback)
    {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (points : ∀ time, prepared.chartPoint time = (⟨1 - time, time⟩ : Point Rational))
    (tangents : ∀ time, prepared.chartTangent time = (⟨-1, 1⟩ : Point Rational))
    (mapDomains : ∀ time, 0 ≤ time → time ≤ 1 → expressions.Admitted (prepared.chartPoint time))
    (mapData : ∀ time lower upper, RationalMap.Differential expressions _ (mapDomains time lower upper))
    {targetDomains : ∀ time lower upper,
      (Field.conformal coefficient).Admitted (mapData time lower upper).image}
    {targetData : ∀ time lower upper,
      Field.Differential (Field.conformal coefficient) _ (targetDomains time lower upper)}
    (frames : ∀ time lower upper, Gram.Frame (targetData time lower upper).form
      (factor.parameterMap (targetData time lower upper)) (⟨1, 0⟩ : Point Rational))
    (program : RefinementProgram)
    (programOriginal : program = Circle.Source.program.scale (⟨1 / 2, 0⟩ : Canonical)) :
    program.Admits (fun time => (⟨change.alongCurve prepared time, 0⟩ : Canonical)) := by
  have admitted := Circle.Source.admitted.scale (⟨1 / 2, 0⟩ : Canonical)
  rewrite [← programOriginal] at admitted
  apply admitted.congr
  intro time lower upper
  have nonnegative : 0 ≤ (prepared.chartPoint time).y := by rewrite [points]; exact lower
  have actual := (change.along_conformal_column (mapData time lower upper) (frames time lower upper)
    (prepared.chartTangent time)).trans
      (firstColumn_eta expressions (prepared.chartPoint time) (prepared.chartTangent time) nonnegative)
  change change.alongCurve prepared time = _ at actual
  have value : change.alongCurve prepared time = 1 / (1 + time * time) := by
    exact actual.trans (by rewrite [points, tangents]; rfl)
  rewrite [Circle.kernel_eval, value, show time ^ 2 = time * time by ring1]
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate]
  · simp only [Fraction.Field.div_eq_mul_inv_direct]
    have half : (2 : Rational)⁻¹ * 2 = 1 := by decide
    calc
      _ = ((2 : Rational)⁻¹ * 2) * (1 + time * time)⁻¹ := by ring1
      _ = _ := by rewrite [half]; ring1
  · ring1

end DiagonalAdmission

end FirstQuadrant

section IntrinsicAdmission

open Purelib.Geometry.Space.Sphere
open Stereographic.Sector
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- A retained old target programme admits the native pullback's actual intrinsic boundary coefficient.

The original local determinant product, source and target Differential
parents, real acceleration caches and true chart product-rule jets derive
coefficient transport. The same programme is retained; no observation is
constructed and no source integral, winding or global balance is supplied.
-/
private theorem intrinsic_admitted (index : Quadrant)
    (expressions : RationalMap.Expressions (Triangle.toSector index))
    (pullback : Field.Pullback Stereographic.metric expressions)
    (sourceDensity : RationalFunction 2)
    (sourceOriginal : sourceDensity = RationalFunction.mul expressions.determinant pullback.composed.xx)
    {targetPartials : Field.Expressions Stereographic.metric}
    {sourcePartials : Field.Expressions pullback.source}
    (targetExpressions : Expressions Stereographic.metric targetPartials)
    (sourceExpressions : Expressions pullback.source sourcePartials)
    {sourceCurve targetCurve sourceTangentCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) (targetDifferential : targetCurve.Differential)
    (sourceTangent : sourceTangentCurve.Differential)
    (sourceTangentOriginal : sourceTangentCurve = sourceDifferential.tangentCurve)
    (targetTangent : Prepared targetDifferential.tangentCurve 0 1)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → Triangle.Contains index
      (⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩ : Point Rational))
    (mapDomains : ∀ time, 0 ≤ time → time ≤ 1 → expressions.Admitted
      (⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩ : Point Rational))
    (mapData : ∀ time lower upper, RationalMap.Differential expressions _ (mapDomains time lower upper))
    (targetDomains : ∀ time lower upper, Stereographic.metric.Admitted (mapData time lower upper).image)
    (sourceDomains : ∀ time, 0 ≤ time → time ≤ 1 → pullback.source.Admitted
      (⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩ : Point Rational))
    (targetData : ∀ time lower upper,
      Field.Differential Stereographic.metric _ (targetDomains time lower upper))
    (sourceData : ∀ time lower upper,
      Field.Differential pullback.source _ (sourceDomains time lower upper))
    (targetRetained : ∀ time lower upper, (targetData time lower upper).expressions = targetPartials)
    (sourceRetained : ∀ time lower upper, (sourceData time lower upper).expressions = sourcePartials)
    (targets : ∀ time lower upper, Connection (targetData time lower upper))
    (sources : ∀ time lower upper, Connection (sourceData time lower upper))
    (targetPoint : ∀ time lower upper,
      (⟨(targetCurve.point time).re, (targetCurve.point time).im⟩ : Point Rational) =
        (mapData time lower upper).image)
    (velocity : ∀ time lower upper,
      (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational) =
        Point.Vector.transform (mapData time lower upper).jacobian
          ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩)
    (acceleration : ∀ time lower upper,
      (⟨(targetTangent.differential.tangent time).re,
        (targetTangent.differential.tangent time).im⟩ : Point Rational) =
      (mapData time lower upper).pushforwardDerivative
        ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
        ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
        ⟨(sourceTangent.tangent time).re, (sourceTangent.tangent time).im⟩)
    (program : RefinementProgram)
    (admitted : program.Admits
      (Geodesic.curveCoefficient Stereographic.densityFactor targetExpressions
        targetDifferential targetTangent rfl)) :
    program.Admits (fun time => (⟨Geodesic.expressionValue
      (Triangle.density_on index expressions pullback sourceDensity sourceOriginal).factorization
      sourceExpressions
      ⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩
      ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
      ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
      ⟨(sourceTangent.tangent time).re, (sourceTangent.tangent time).im⟩, 0⟩ : Canonical)) := by
  let sourceFactor := Triangle.density_on index expressions pullback sourceDensity sourceOriginal
  apply admitted.congr
  intro time lower upper
  have positive : 0 < (1 : Rational) * (mapData time lower upper).factor := by
    exact ((Triangle.toSector_determinant_positive index expressions _ (inside time lower upper)).trans_eq
      (mapData time lower upper).factor_original.symm).trans_eq (by ring1)
  have actual := Geodesic.curveCoefficient_pullback pullback (mapData time lower upper)
    (targets time lower upper) (sources time lower upper) 1 (by decide) positive
    targetExpressions sourceExpressions (targetRetained time lower upper) (sourceRetained time lower upper)
    Stereographic.densityFactor.factorization sourceFactor.factorization
    (Stereographic.density_defined _) (sourceFactor.density_defined _
      (sourceDomains time lower upper) (inside time lower upper))
    (Stereographic.density_positive _) (sourceFactor.density_positive _
      (sourceDomains time lower upper) (inside time lower upper))
    sourceDifferential targetDifferential sourceTangent targetTangent.differential sourceTangentOriginal rfl
    time rfl (targetPoint time lower upper) (velocity time lower upper) (acceleration time lower upper)
  exact actual.trans (by
    apply Gaussian.Basic.ext <;>
      dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1)

end IntrinsicAdmission

section LocalConnectionSource

open Purelib.Geometry.Space.Sphere
open Stereographic.Sector
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Actual local phi geometry assigns the original sum programme and pays its three saved observations.

The regional source factorization stays local. True map and curve first
jets derive the physical connection coefficient before admission is
transported through the original sum factory. The comparison consumes the
three complete supplied observations and their original controllers.
-/
private def connection_observed (index : Quadrant)
    (expressions : RationalMap.Expressions (Triangle.toSector index))
    (pullback : Field.Pullback Stereographic.metric expressions)
    (sourceDensity : RationalFunction 2)
    (sourceOriginal : sourceDensity = RationalFunction.mul expressions.determinant pullback.composed.xx)
    {targetPartials : Field.Expressions Stereographic.metric}
    {sourcePartials : Field.Expressions pullback.source}
    {targetExpressions : Expressions Stereographic.metric targetPartials}
    {sourceExpressions : Expressions pullback.source sourcePartials}
    {targetCurvature : Curvature.Expressions targetExpressions}
    {sourceCurvature : Curvature.Expressions sourceExpressions}
    (targetScaled : Scaled targetCurvature Stereographic.densityFactor.factorization)
    (sourceScaled : Scaled sourceCurvature
      (Triangle.density_on index expressions pullback sourceDensity sourceOriginal).factorization)
    (change : Scaled.FrameChange targetScaled pullback)
    {curve targetCurve : RationalCurve} (prepared : Prepared curve 0 1)
    (targetDifferential : targetCurve.Differential)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → Triangle.Contains index (prepared.chartPoint time))
    (mapDomains : ∀ time, 0 ≤ time → time ≤ 1 → expressions.Admitted (prepared.chartPoint time))
    (mapData : ∀ time lower upper, RationalMap.Differential expressions _ (mapDomains time lower upper))
    (targetDomains : ∀ time lower upper, Stereographic.metric.Admitted (mapData time lower upper).image)
    (sourceDomains : ∀ time, 0 ≤ time → time ≤ 1 → pullback.source.Admitted (prepared.chartPoint time))
    (targets : ∀ time lower upper, Values targetExpressions _ (targetDomains time lower upper))
    (sources : ∀ time lower upper, Values sourceExpressions _ (sourceDomains time lower upper))
    (frames : ∀ time lower upper, Gram.Frame (targets time lower upper).data.form
      (Stereographic.densityFactor.parameterMap (targets time lower upper).data) (⟨1, 0⟩ : Point Rational))
    (targetPoint : ∀ time lower upper, (mapData time lower upper).image =
      (⟨(targetCurve.point time).re, (targetCurve.point time).im⟩ : Point Rational))
    (targetVelocity : ∀ time lower upper,
      Point.Vector.transform (mapData time lower upper).jacobian (prepared.chartTangent time) =
        (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational))
    (target correction source : RefinementProgram)
    (targetAdmission : target.Admits (RationalForm.coefficient targetScaled.forms targetCurve targetDifferential))
    (correctionAdmission : correction.Admits
      (fun time => (⟨change.alongCurve prepared time, 0⟩ : Canonical)))
    (targetCells correctionCells : Nat → CellModel)
    (targetModel : ∀ stage, (target.model stage).cells = [targetCells stage])
    (correctionModel : ∀ stage, (correction.model stage).cells = [correctionCells stage])
    (models : RefinementProgram.SumModels target correction)
    (modelsOriginal : models = RefinementProgram.SumModels.ofCells target correction
      targetCells correctionCells targetModel correctionModel)
    (programOriginal : source = RefinementProgram.add target correction models)
    (sourceObservation : source.Observation) (targetObservation : target.Observation)
    (correctionObservation : correction.Observation) :
    { _compared : Equivalence.NamedEquivalent sourceObservation.output.name
      (CoherentNamed.add targetObservation.output correctionObservation.output).name //
        source.Admits (RationalForm.coefficient sourceScaled.forms curve prepared.differential) } := by
  let sourceFactor := Triangle.density_on index expressions pullback sourceDensity sourceOriginal
  have coefficients (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      RationalForm.coefficient sourceScaled.forms curve prepared.differential time =
        RationalForm.coefficient targetScaled.forms targetCurve targetDifferential time +
          (⟨change.alongCurve prepared time, 0⟩ : Canonical) := by
    have positive : 0 < (1 : Rational) * (mapData time lower upper).factor :=
      ((Triangle.toSector_determinant_positive index expressions _ (inside time lower upper)).trans_eq
        (mapData time lower upper).factor_original.symm).trans_eq (by ring1)
    have actual := Scaled.FrameChange.forms_pullback_value_of_maps
      (mapData := mapData time lower upper) (pullback := pullback)
      (targetDifferential := (targets time lower upper).differential)
      (sourceDifferential := (sources time lower upper).differential)
      (parameterMap := Stereographic.densityFactor.parameterMap (targets time lower upper).data)
      (mapFactor := rfl) (frame := frames time lower upper)
      (targetScaled := targetScaled) (sourceScaled := sourceScaled) (change := change)
      (targetDefined := Stereographic.density_defined _)
      (sourceDefined := sourceFactor.density_defined _ (sourceDomains time lower upper) (inside time lower upper))
      (targetPositive := Stereographic.density_positive _)
      (sourcePositive := sourceFactor.density_positive _ (sourceDomains time lower upper) (inside time lower upper))
      1 (by decide) positive (prepared.chartTangent time)
    rewrite [targetPoint time lower upper, targetVelocity time lower upper] at actual
    apply Gaussian.Basic.ext
    · change _ = _ + change.alongCurve prepared time
      apply actual.trans
      dsimp only [Scaled.FrameChange.alongCurve, Scaled.FrameChange.along,
        RationalForm.value, RationalForm.coefficient]
      ring1
    · change (0 : Rational) = 0 + 0
      decide
  have sumAdmission := targetAdmission.add correctionAdmission targetCells correctionCells targetModel correctionModel
  have admission : source.Admits (RationalForm.coefficient sourceScaled.forms curve prepared.differential) := by
    rewrite [programOriginal, modelsOriginal]
    exact sumAdmission.congr (fun time lower upper => (coefficients time lower upper).symm)
  exact ⟨admission.add_output_equivalent_ofObservations targetAdmission correctionAdmission coefficients
    sourceObservation targetObservation correctionObservation, admission⟩

end LocalConnectionSource

end TestPurelib.Geometry.SphereTriangleMap.BoundarySources

namespace TestPurelib.Geometry.SphereTriangleMap.BoundarySources

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Space.Sphere
open Stereographic.Sector
open Purelib.Geometry.Rational.Plane

open Stereographic.Sector.Triangle

/-- The ordinary client adopts all original caches through the public native-side admission. -/
private theorem native_intrinsic_assignment (boundaries : Boundaries) (index : Quadrant) (side : Fin 3)
    (expressions : RationalMap.Expressions (toSector index))
    (pullback : Field.Pullback Stereographic.metric expressions) (sourceDensity : RationalFunction 2)
    (densityOriginal : sourceDensity = RationalFunction.mul expressions.determinant pullback.composed.xx)
    {targetPartials : Field.Expressions Stereographic.metric}
    {sourcePartials : Field.Expressions pullback.source}
    (targetExpressions : Connection.Expressions Stereographic.metric targetPartials)
    (sourceExpressions : Connection.Expressions pullback.source sourcePartials)
    {targetCurvature : Curvature.Expressions targetExpressions}
    (targetScaled : Connection.Scaled targetCurvature Stereographic.densityFactor.factorization)
    {curve : RationalCurve}
    (original : curve = if side.val = 1 then Line.segment (base index) (base (Quadrant.next index))
      else boundaries.curve index side)
    (source : RationalCurve.Differential curve)
    (sourceAcceleration : RationalCurve.Differential source.tangentCurve)
    (target : Prepared (boundaries.curve index side) 0 1)
    (targetAcceleration : RationalCurve.Differential target.differential.tangentCurve)
    (mapDomains : ∀ time, 0 ≤ time → time ≤ 1 → expressions.Admitted
      (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational))
    (mapData : ∀ time lower upper, RationalMap.Differential expressions _ (mapDomains time lower upper))
    (targetDomains : ∀ time lower upper, Stereographic.metric.Admitted (mapData time lower upper).image)
    (sourceDomains : ∀ time, 0 ≤ time → time ≤ 1 → pullback.source.Admitted
      (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational))
    (targets : ∀ time lower upper, Values targetExpressions _ (targetDomains time lower upper))
    (sources : ∀ time lower upper, Values sourceExpressions _ (sourceDomains time lower upper))
    (program : RefinementProgram)
    (zeroAdmission : program.Admits (fun _ => (0 : Canonical))) :
    program.Admits (fun time => (⟨Geodesic.expressionValue
      (density_on index expressions pullback sourceDensity densityOriginal).factorization
      sourceExpressions ⟨(curve.point time).re, (curve.point time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩, 0⟩ : Canonical)) :=
  Triangle.native_intrinsic_admitted boundaries index side expressions pullback sourceDensity densityOriginal
    targetExpressions sourceExpressions targetScaled original source sourceAcceleration target targetAcceleration
    mapDomains mapData targetDomains sourceDomains targets sources program zeroAdmission

end TestPurelib.Geometry.SphereTriangleMap.BoundarySources
