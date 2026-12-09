module

public import Purelib.Topology.Surface.DiskClosure.Periods
public import Purelib.Topology.Surface.DiskClosure.NativePaths.Refinement.Sources

/-! # The original named A/B periods of the retained chart source families -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open NativePath (ChartSourceFamily)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)

variable {vertices finiteVertices sourceCount capCount diskCount size : Nat}
  {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
  {selected remaining : List (List (OrientedEdge vertices))}
  {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
  (finite : FamilyPreparation surface embed selected remaining capCount triangles)
  {words : Fin diskCount → List (OrientedEdge finiteVertices)}
  (closed : DiskClosure finite.attachment.indexed.triangulation words)
  (ordinary : Fin size → ChartSourceFamily sourceCount)
  (branch : Fin size → (row : Fin capCount) → ChartSourceFamily (triangles row).length)
  (disks : Fin size → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length)

/-- The original attached corner table of each basis at the same saved chart stage. -/
public abbrev chartBasisCornerValues (stage : Nat) (basis : Fin size) :
    Fin closed.2.val.attachment.triangles.length → PrimitiveValues 3 :=
  closed.2.val.cornerValues (finite.cornerValues ((ordinary basis).1 stage) (fun row => (branch basis row).1 stage))
    (fun row => (disks basis row).1 stage)

variable {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  (polygon : SewingConnected.SewingForest.SinglePolygon forest)
  (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
    polygon.patch.cut.anchor)

/-- The retained original named periods specialized to the supplied exact chart families. -/
public abbrev ChartSourceNamedPeriods (dimension : cycles.2.1.2.pivots.length = size) :=
  ChartNamedPeriods finite closed polygon cycles
    (fun basis edge => ((ordinary basis).2 edge).val)
    (fun basis row edge => ((branch basis row).2 edge).val)
    (fun basis row edge => ((disks basis row).2 edge).val)
    (fun basis edge stage => (((ordinary basis).2 edge).property stage).1)
    (fun basis row edge stage => (((branch basis row).2 edge).property stage).1)
    (fun basis row edge stage => (((disks basis row).2 edge).property stage).1)
    dimension

/-- Build both original signed named matrices once from the exact chart families of a saved cut. -/
public def prepareChartSourceNamedPeriods (dimension : cycles.2.1.2.pivots.length = size) :
    ChartSourceNamedPeriods finite closed ordinary branch disks polygon cycles dimension :=
  prepareChartNamedPeriods finite closed polygon cycles
    (fun basis edge => ((ordinary basis).2 edge).val)
    (fun basis row edge => ((branch basis row).2 edge).val)
    (fun basis row edge => ((disks basis row).2 edge).val)
    (fun basis edge stage => (((ordinary basis).2 edge).property stage).1)
    (fun basis row edge stage => (((branch basis row).2 edge).property stage).1)
    (fun basis row edge stage => (((disks basis row).2 edge).property stage).1)
    dimension

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
