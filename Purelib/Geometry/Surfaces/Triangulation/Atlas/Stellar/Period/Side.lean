module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Reading
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Edge.Geodesic
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period.Boundary.Clock
import Purelib.Data.Rat.Fraction.Field

/-! # Reading the original atlas side in its own affine chart clock -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodSources)
open Purelib.Geometry.Rational.Polygon
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The exact original polygon-edge reference reads the same coefficient as the triangle's affine side. -/
private theorem edgeTurningCoefficient_eq (triangle : Triangle) {region : Vertical.Region triangle.boundaryLoop}
    {metric : Field} {depth : Nat} (sources : PeriodSources region metric depth) (grid : Quadrature)
    (position : Fin 3) (time : Rational) :
    sources.edgeTurningCoefficient grid (triangle.boundaryEdge position) time =
      triangle.edgeGeodesicCoefficient sources.connection grid position time := by
  unfold PeriodSources.edgeTurningCoefficient edgeGeodesicCoefficient
  rw [triangle.boundaryEdge_point]
  rfl

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation.Reading

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodObservation)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {prepared : mesh.FacePeriodPreparation depth} {ready : ∀ face, prepared.ReadyAt face}
  {grid clock : Quadrature}

/-- The exact retained face observation uses the two common grid values. -/
public theorem observation_grids (reading : Reading prepared ready grid clock) (face : Fin faces) :
    (reading.observations.get face).grid = grid ∧ (reading.observations.get face).clock = clock := by
  rw [reading.observationsOriginal, prepared.observe_original]
  exact ⟨rfl, rfl⟩

/-- Compare one exact original signed atlas side before normalization with its affine reference.

The same original metric, side, shared period grid and native width
remain in both readings. Removing the shared positive denominator recovers
the stored original side, so the affine tag estimate applies unchanged.
-/
public theorem geodesicReference_error (reading : Reading prepared ready grid clock) (corner : Corner mesh.owner)
    (bounds : (mesh.triangles corner.face).EdgeGeodesicBounds
      (prepared.sources corner.face (ready corner.face)).2.connection corner.position) :
    let triangle := mesh.triangles corner.face
    let sources := (prepared.sources corner.face (ready corner.face)).2
    let coefficient := triangle.edgeGeodesicCoefficient sources.connection grid corner.position
    Fraction.abs (reading.samples.geodesic corner * grid.fullTurnDenominator -
      Cell.taggedReading clock.cells coefficient) ≤
      2 * (1 / 2 : Rational) ^ clock.depth * (bounds.weighted.value + bounds.weighted.slope) := by
  let triangle := mesh.triangles corner.face
  let sources := (prepared.sources corner.face (ready corner.face)).2
  let observed := reading.observations.get corner.face
  have grids := reading.observation_grids corner.face
  have firstGrid : observed.grid = grid := grids.1
  have lastGrid : observed.clock = clock := grids.2
  have originalPeriod : observed.period = grid.fullTurnDenominator :=
    observed.period_eq.trans (congrArg Quadrature.fullTurnDenominator firstGrid)
  have periodPositive : (0 : Rational) < grid.fullTurnDenominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  have exactSide : reading.samples.geodesic corner * grid.fullTurnDenominator =
      Triangle.nativeSideReading (triangle := triangle) observed corner.position := by
    change (reading.boundary.get corner.face).side corner.position * grid.fullTurnDenominator = _
    rw [reading.boundaryOriginal, Triangle.readBoundary_side_raw, originalPeriod]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ periodPositive.ne'
  have magnitude (time : Rational) (lo : 0 ≤ time) (hi : time ≤ 1) :
      Fraction.abs (sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge corner.position) time) ≤
        bounds.weighted.value := by
    rw [triangle.edgeTurningCoefficient_eq]
    exact bounds.magnitude observed.grid time lo hi
  have slope (first last : Rational) (firstLower : 0 ≤ first) (firstUpper : first ≤ 1)
      (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) :
      Fraction.abs (sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge corner.position) first -
        sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge corner.position) last) ≤
        bounds.weighted.slope * Fraction.abs (first - last) := by
    rw [triangle.edgeTurningCoefficient_eq, triangle.edgeTurningCoefficient_eq]
    exact bounds.secant observed.grid first last firstLower firstUpper lastLower lastUpper
  have estimate := Triangle.nativeSideReading_affine_error (triangle := triangle) observed corner.position
    bounds.weighted.value bounds.weighted.slope bounds.slopeNonnegative magnitude slope
  have coefficient (time : Rational) :
      sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge corner.position) time =
        triangle.edgeGeodesicCoefficient sources.connection grid corner.position time := by
    rw [triangle.edgeTurningCoefficient_eq, firstGrid]
  have exactReference : Cell.taggedReading observed.clock.cells
      (sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge corner.position)) =
      Cell.taggedReading observed.clock.cells
        (triangle.edgeGeodesicCoefficient sources.connection grid corner.position) :=
    Cell.taggedReading_congr observed.clock.cells (fun cell _ => coefficient cell.start)
  rw [exactReference, lastGrid] at estimate
  dsimp only
  rw [exactSide]
  exact estimate

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation.Reading
