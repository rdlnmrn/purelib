module

import Purelib.Approximation.Rational.Request.Square
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Incidence
import Purelib.Geometry.Rational.Polygon.Vertical.Period
import Purelib.Geometry.Rational.Polygon.Vertical.Period.Reader
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Period
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary.Seam
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Prepare
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Topology.Surface.Triangulation.Euler
meta import Purelib.Approximation.Rational.Request.Square
meta import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Incidence
meta import Purelib.Geometry.Rational.Polygon.Vertical.Period
meta import Purelib.Geometry.Rational.Polygon.Vertical.Period.Reader
meta import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary.Seam
meta import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Period
meta import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Prepare
meta import Purelib.Geometry.Plane.Metric.Field.Constant
meta import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
meta import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period
meta import Purelib.Topology.Surface.Triangulation.Euler

/-! # Affine polygon preparation from oriented boundary descriptions -/

namespace TestPurelib.Geometry.VerticalPolygon

open Purelib.Approximation.Rational.Request
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (opposite)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Geometry.Rational.Polygon.Vertical

/-- An outer rectangle with a clockwise hole bounded by sloped segments. -/
private def annulus : List (List (Point Rational)) :=
  [[⟨0, 0⟩, ⟨8, 0⟩, ⟨8, 8⟩, ⟨0, 8⟩],
   [⟨2, 4⟩, ⟨4, 6⟩, ⟨6, 4⟩, ⟨4, 2⟩]]

/-- A sloped region whose extreme vertical fibres are both single points. -/
private def triangleChart : Stellar.Triangle :=
  ⟨⟨0, 2⟩, ⟨3, 0⟩, ⟨5, 4⟩, by decide +kernel⟩

/-- The original polygon vertices in their positively oriented chart order. -/
private def triangle : List (Point Rational) := [triangleChart.first, triangleChart.second, triangleChart.third]

/-- Query the actual generated mesh for an original bounded face with barycentric coordinates. -/
private def covered {loops} (region : Region loops) (point : Point Rational) : Bool :=
  match region.triangles.locate point with
  | .hit index weights =>
      let location := region.surface.squareCoverage index point weights.contains
      let parameters := location.2.val
      decide ((region.surface.squareMap location.1).eval parameters = point)
  | .outside .. => false

/-- The generated annulus retains the hole, both boundary cycles and Euler characteristic zero. -/
private def checkAnnulus : Bool :=
  match Region.prepare annulus with
  | .ready region =>
      decide (region.surface.boundary.decomposition.components.length = 2 ∧
        region.triangles.mesh.triangulation.eulerCharacteristic = 0) &&
      covered region ⟨3, 2⟩ && !covered region ⟨3, 4⟩ && covered region ⟨2, 4⟩ &&
      decide (signedWinding region.sweep.edges ⟨3, 2⟩ = 1 ∧ signedWinding region.sweep.edges ⟨3, 4⟩ = 0)
  | _ => false

/-- The sloped triangle retains both extreme vertices and one exterior cycle with Euler characteristic one. -/
private def checkTriangle : Bool :=
  match Region.prepare [triangle] with
  | .ready region =>
      decide (region.surface.boundary.decomposition.components.length = 1 ∧
        region.triangles.mesh.triangulation.eulerCharacteristic = 1) &&
      covered region ⟨0, 2⟩ && covered region ⟨5, 4⟩ && covered region ⟨3, 2⟩ && !covered region ⟨3, 4⟩
  | _ => false

/-- A reversed outer component fails the original chamber orientation condition. -/
private def checkOrientationFailure : Bool :=
  match Region.prepare [triangle.reverse] with
  | .sweep (.chamber _ _ _ _ _ (.orientation ..) _) _ => true
  | _ => false

/-- Read the original symbolic Jacobian at both extremes of its certified square floor. -/
private def checkJacobian : Bool :=
  let expressions := RationalMap.Expressions.ofMap BarycentricSquare.map
  decide (expressions.determinant.eval (environment (⟨0, 0⟩ : Point Rational)) = 1 ∧
    expressions.determinant.eval (environment (⟨1, 1⟩ : Point Rational)) = 1 / 27)

/-- Check one original paired square side at a nonsymmetric exact rational clock. -/
private def checkPair {loops} (region : Region loops) (sideCode : Fin 4) : Bool :=
  let surface := region.surface
  let sides := Triangles.Surface.squareSides region.triangles
  match sides.find? (fun side => decide (side.2 = sideCode) && (surface.squareMate side).isSome) with
  | none => false
  | some first =>
    match surface.squareMate first with
    | none => false
    | some last =>
      let firstChart := RationalMap.Expressions.ofMap (surface.squareMap first.1)
      let lastChart := RationalMap.Expressions.ofMap (surface.squareMap last.1)
      decide (surface.squareMate last = some first ∧
        last.point surface (1 / 3) = first.point surface (2 / 3) ∧
        last.velocity lastChart (1 / 3) = opposite (first.velocity firstChart (2 / 3)))

/-- All original boundary holes and both kinds of square seam remain in the exact generated side inventory. -/
private def checkSquareSeams : Bool :=
  match Region.prepare annulus with
  | .ready region =>
    let exterior := region.surface.squareExterior
    decide (exterior.length = 2 ∧ exterior.flatten.length = 2 * region.triangles.mesh.triangulation.boundary.length) &&
      checkPair region 0 && checkPair region 1
  | _ => false

/-- Every generated square admits and reads the original nonsquare diagonal metric. -/
private def checkNonsquareMetric : Bool :=
  match Region.prepare [triangle] with
  | .ready region =>
    let surface := region.surface
    let metric := Field.constant (Gram.ofCoefficients 1 0 2)
    match surface.prepareSquareMetric metric 0 with
    | ⟨_, .certified _⟩ =>
      let original := Curvature.Expressions.ofConnection (Connection.Expressions.ofPartials (.ofMetric metric))
      let clock := QuarterPeriod.Quadrature.build 0
      let area := surface.readSquareCurvature original clock clock
      let exterior := surface.readSquareExteriorConnection original clock clock
      let seam := surface.readSquareSeamCorrection original clock
      decide (area = (0 : Rational) ∧ exterior = 0 ∧ seam = 0)
    | _ => false
  | _ => false

/-- The original sloped triangle and determinant-two metric pay a full signed finite Euler request. -/
private def checkPeriodRequest : Bool :=
  let request : Purelib.Approximation.Gaussian.Observation.Request := ⟨1 / 4, by decide +kernel⟩
  let metric := Field.constant (Gram.ofCoefficients 1 0 2)
  match Region.readLoops [triangle] metric request 0 5 4 with
  | .observed region (.paid _ observed target _ _ _) =>
    decide (region.triangles.mesh.triangulation.eulerCharacteristic = 1 ∧
      observed.totals.area = 0 ∧ observed.totals.smooth = 0 ∧ observed.totals.connection = 0 ∧
      0 < observed.totals.corners ∧ observed.windingResidual ≤ target ∧
      Square.pairTarget 4 1 (1 / 32) < observed.windingResidual)
  | _ => false

/-- The generated diamond-hole region pays the original signed request in the same nonsquare metric. -/
private def checkAnnulusPeriod : Bool :=
  let request : Purelib.Approximation.Gaussian.Observation.Request := ⟨1 / 4, by decide +kernel⟩
  let metric := Field.constant (Gram.ofCoefficients 1 0 2)
  match Region.readLoops annulus metric request 0 3 3 with
  | .observed region (.paid _ observed target _ _ _) =>
    decide (region.surface.boundary.decomposition.components.length = 2 ∧
      region.triangles.mesh.triangulation.eulerCharacteristic = 0 ∧
      observed.totals.area = 0 ∧ observed.totals.smooth = 0 ∧ observed.totals.connection = 0 ∧
      observed.windingResidual ≤ target)
  | _ => false

/-- Select an accuracy-driven reading through the original public polygon entry point. -/
private def checkRequestedPeriod : Bool :=
  let request : Purelib.Approximation.Gaussian.Observation.Request := ⟨1 / 4, by decide +kernel⟩
  let metric := Field.constant (Gram.ofCoefficients 1 0 2)
  match triangleChart.readPeriod metric request 0 with
  | .paid region _ result =>
    let observed := result.observation
    decide (result.periodDepth = 5 ∧ result.clockDepth = 4 ∧
      region.triangles.mesh.triangulation.eulerCharacteristic = 1 ∧
      observed.totals.area = 0 ∧ observed.totals.smooth = 0 ∧ observed.totals.connection = 0 ∧
      0 < observed.totals.corners ∧ (observed.total - 1) ^ 2 < request.targetSq)
  | _ => false

/-- The same original samples pay the tighter request after refining the auxiliary grid. -/
private def checkRefinedPeriod : Bool :=
  let request : Purelib.Approximation.Gaussian.Observation.Request := ⟨1 / 32, by decide +kernel⟩
  let metric := Field.constant (Gram.ofCoefficients 1 0 2)
  match triangleChart.readPeriod metric request 0 with
  | .paid region _ result =>
    let observed := result.observation
    let radius := Square.pairTarget 4 1 request.targetSq
    decide (result.periodDepth = 6 ∧ result.clockDepth = 4 ∧
      region.triangles.mesh.triangulation.eulerCharacteristic = 1 ∧
      observed.totals.area = 0 ∧ observed.totals.smooth = 0 ∧ observed.totals.connection = 0 ∧
      0 < observed.totals.corners ∧ observed.greenResidual ≤ radius ∧ observed.windingResidual ≤ radius ∧
      Square.pairTarget 4 1 (1 / 512) < observed.windingResidual ∧
      (observed.total - 1) ^ 2 < request.targetSq)
  | _ => false

/-- The original triangle pays the tighter accuracy after refining both original grids. -/
private def checkTightPeriod : Bool :=
  let request : Purelib.Approximation.Gaussian.Observation.Request := ⟨1 / 512, by decide +kernel⟩
  let metric := Field.constant (Gram.ofCoefficients 1 0 2)
  match triangleChart.readPeriod metric request 0 with
  | .paid region _ result =>
    let observed := result.observation
    let radius := Square.pairTarget 4 1 request.targetSq
    decide (result.periodDepth = 9 ∧ result.clockDepth = 7 ∧
      region.triangles.mesh.triangulation.eulerCharacteristic = 1 ∧
      observed.totals.area = 0 ∧ observed.totals.smooth = 0 ∧ observed.totals.connection = 0 ∧
      0 < observed.totals.corners ∧ observed.greenResidual ≤ radius ∧ observed.windingResidual ≤ radius ∧
      (observed.total - 1) ^ 2 < request.targetSq)
  | _ => false

/-- The lower original chart has its directed seam from (1,0) to (0,1). -/
private def lowerChart : Stellar.Triangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, by decide +kernel⟩

/-- The upper original chart has the opposed directed seam. -/
private def upperChart : Stellar.Triangle := ⟨⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, by decide +kernel⟩

/-- Check the two original smooth terms and the varying connection on separately prepared triangle charts. -/
private def checkChartSeam : Bool :=
  let metric : Field := ⟨.constant 1, .constant 0, .add (.constant 2) (.mul (.constant (1 / 16)) (.coordinate 0))⟩
  match Region.prepare lowerChart.boundaryLoop, Region.prepare upperChart.boundaryLoop with
  | .ready first, .ready last =>
    let firstSlots := List.ofFn fun index : Fin first.triangles.mesh.triangulation.boundary.length => index
    let lastSlots := List.ofFn fun index : Fin last.triangles.mesh.triangulation.boundary.length => index
    let firstPoint (vertex : Fin first.triangles.mesh.vertices.length) :=
      Chain.point (first.triangles.mesh.coordinate vertex)
    let lastPoint (vertex : Fin last.triangles.mesh.vertices.length) :=
      Chain.point (last.triangles.mesh.coordinate vertex)
    match firstSlots.find? (fun slot => decide (firstPoint (first.surface.exteriorCorner slot).vertex = ⟨1, 0⟩ ∧
        firstPoint (first.surface.exteriorCorner slot).next.vertex = ⟨0, 1⟩)),
        lastSlots.find? (fun slot => decide (lastPoint (last.surface.exteriorCorner slot).vertex = ⟨0, 1⟩ ∧
          lastPoint (last.surface.exteriorCorner slot).next.vertex = ⟨1, 0⟩)) with
    | some before, some after =>
      if start : lastPoint (last.surface.exteriorCorner after).vertex =
          firstPoint (first.surface.exteriorCorner before).next.vertex then
        if finish : lastPoint (last.surface.exteriorCorner after).next.vertex =
            firstPoint (first.surface.exteriorCorner before).vertex then
          let grid := QuarterPeriod.Quadrature.build 1
          let clock := QuarterPeriod.Quadrature.build 2
          let f := Triangles.Surface.SquareBoundaryJets.ofSurface first.surface
          let g := Triangles.Surface.SquareBoundaryJets.ofSurface last.surface
          let connection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric metric)
          let left := f.smoothAt connection grid clock before
          let right := g.smoothAt connection grid clock after
          let initial := f.smoothCoefficient connection grid before false
          let terminal := f.smoothCoefficient connection grid before true
          let expected := (1 / 2 : Rational) ^ clock.depth * ((initial 0 + terminal 0) - (initial 1 + terminal 1))
          have exactCorrection : left + right = expected :=
            f.smoothAt_add_reverse_eq g connection connection grid clock before after start finish
          let paid : {observed : Rational // observed = expected} := ⟨left + right, exactCorrection⟩
          decide (left ≠ 0 ∧ right ≠ 0 ∧ paid.val ≠ 0 ∧ paid.val = expected ∧
            f.readConnection connection grid clock ≠ 0)
        else false
      else false
    | _, _ => false
  | _, _ => false

/-- Each prepared chart keeps its actual directed local terms on one common period and native clock. -/
private def readbackChart (chart : Stellar.Triangle) (grid clock : QuarterPeriod.Quadrature) : Bool :=
  let metric := Field.constant (Gram.ofCoefficients 1 0 2)
  match Region.prepare chart.boundaryLoop with
  | .ready region =>
    match region.preparePeriod metric 0 with
    | .ready sources =>
      let observed := Region.PeriodObservation.observeFrom sources grid clock grid.depth clock.depth rfl rfl
      let slots := Triangles.Surface.SquareBoundaryJets.slots region.surface
      let sideTerms := slots.map observed.smoothAtInTurns
      let cornerTerms := slots.map observed.cornerAtInTurns
      decide (slots.length = 3 ∧ observed.areaInTurns = 0 ∧ sideTerms.sum = observed.totals.smooth / observed.period ∧
        cornerTerms.sum = observed.totals.corners / observed.period ∧ cornerTerms.sum = observed.total) &&
        sideTerms.all (fun value => decide (value = 0)) && cornerTerms.all (fun value => decide (0 < value))
    | _ => false
  | _ => false

/-- Both charts read their original slot and vertex contributions in the shared observation units. -/
private def checkChartReadbacks : Bool :=
  let grid := QuarterPeriod.Quadrature.build 1
  let clock := QuarterPeriod.Quadrature.build 2
  readbackChart lowerChart grid clock && readbackChart upperChart grid clock

#guard checkChartSeam
#guard checkChartReadbacks
#guard checkJacobian
#guard checkAnnulus
#guard checkTriangle
#guard checkOrientationFailure
#guard checkSquareSeams
#guard checkNonsquareMetric
#guard checkPeriodRequest
#guard checkAnnulusPeriod
#guard checkRequestedPeriod
#guard checkRefinedPeriod
#guard checkTightPeriod

end TestPurelib.Geometry.VerticalPolygon
