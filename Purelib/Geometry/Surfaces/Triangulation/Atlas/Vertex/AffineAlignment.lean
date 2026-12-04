module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.AffinePeriod
public import Purelib.Geometry.Triangles.Metric.Sector.Fan.Alignment
public import Purelib.Topology.Surface.Triangulation.Link.Predecessor

/-! # Checked affine fan geometry on the original closed atlas vertex link -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Column

open Purelib.Data.Fin.Cyclic.Predecessor (cyclicPredecessor)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Triangles
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing Incidence LinkOrder VertexLink)
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence

universe u

variable {Ambient : Type u} {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount}
  {points : Occurrence owner → Point Rational}
  {vertices : Fin vertexCount → Ambient}
  {commonPoints : Purelib.Data.Vector (Point Rational) vertexCount}
  {commonPosition : Fin vertexCount → Point Rational → Ambient}
  {maps : Occurrence owner → RationalMap} {expressions : ∀ corner, RationalMap.Expressions (maps corner)}
  {mapAdmitted : ∀ corner : Occurrence owner, (expressions corner).Admitted
    (points corner)}
  {mapData : ∀ corner : Occurrence owner, RationalMap.Differential (expressions corner)
    (points corner) (mapAdmitted corner)}
  {metrics : Fin vertexCount → Field} {nativeMetrics : Occurrence owner → Field}
  {sourceAdmitted : ∀ corner : Occurrence owner, (nativeMetrics corner).Admitted
    (points corner)}
  {sourceData : ∀ corner : Occurrence owner, Field.Differential (nativeMetrics corner)
    (points corner) (sourceAdmitted corner)}
  {commonAdmitted : ∀ vertex, (metrics vertex).Admitted (commonPoints vertex)}
  {commonData : ∀ vertex, Field.Differential (metrics vertex) (commonPoints vertex) (commonAdmitted vertex)}
  {native : ∀ corner : Occurrence owner, Metric.Sector (sourceData corner).form}
  (column : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
    (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
    (commonData := commonData) (native := native))

variable {gluing : Gluing owner} {checked : Incidence gluing}
  {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- Exact join and cut predicates at the original bounded indices of this atlas link. -/
abbrev AffineLinkRayChecks (link : VertexLink checked vertex order) :=
  Metric.Sector.FanRayChecks (column.linkSector link) (cyclicPredecessor link.length_pos) ⟨0, link.length_pos⟩

/-- Check the existing transported sectors in their original cyclic predecessor order.

The tested cut is the original first sector's left ray. The successful
result keeps every original occurrence, and a rejected row names its
original index and exactly which geometric requirement it violates.
-/
def checkAffineLinkRays (link : VertexLink checked vertex order) :
    Metric.Sector.FanRayCheck (column.linkSector link) (cyclicPredecessor link.length_pos) ⟨0, link.length_pos⟩ :=
  Metric.Sector.checkFanRays (column.linkSector link) (cyclicPredecessor link.length_pos) ⟨0, link.length_pos⟩

/-- Pay a closed link's original affine readings using the checked exact ray geometry.

The positive factors and unique cut come from the same retained common
sectors. The original gluing determines the chronological predecessor
before the existing shared period and clock cutoff is applied.
-/
@[noinline] def affineLinkClockCutoffOfChecks (link : VertexLink checked vertex order)
    (closed : order.closed = true) (rays : ∀ index, column.AffineLinkRayChecks link index)
    (canonical : Source 1) (domain : Interval.Bounds) (domainPositive : 0 < domain.lower)
    (unit : domain.Contains 1) (covered : domain.Contains (commonData vertex).form.determinant)
    (radius : Rational) (radiusPositive : 0 < radius) (grid : Quadrature)
    (finerGrid : column.affineLinkPeriodDepth link canonical domain radius ≤ grid.depth) :
    {depth : Nat // ∀ (clock : Quadrature), depth ≤ clock.depth →
      Fraction.abs ((List.ofFn fun index => (column.linkSector link index).affineReading grid clock).sum - 1) ≤
        radius} :=
  let sectors := column.linkSector link
  let next := cyclicPredecessor link.length_pos
  let first : Fin order.corners.length := ⟨0, link.length_pos⟩
  let shape := Metric.Sector.fanRays_of_checks sectors next first rays
  affineLinkClockCutoff column link closed next (link.predecessor_at closed)
    (fun index => (sectors index).joinFactor (sectors (next index))) shape.1 shape.2.1
    (sectors first).corner.left shape.2.2.1 first shape.2.2.2.1 shape.2.2.2.2
    canonical domain domainPositive unit covered radius radiusPositive grid finerGrid

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Column
