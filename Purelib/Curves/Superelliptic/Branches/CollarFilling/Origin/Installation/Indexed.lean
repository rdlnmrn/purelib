module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin.Installation.Family
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Indexed.Reindexing
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition

/-! # The placed cap as an indexed block of the original attachment -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {cycle : lifted.Cycle base} {start : Nat}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {requested : Fraction.Rational} {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

namespace PreparedCapAt

variable {blockSize_eq : collar.count = blockSizes block.val}

set_option cleanup.letToHave false in
/-- The original placed mesh and its indexed realization in the attachment's vertex dimension. -/
@[expose] public def IndexedOriginInsertion
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {family : Fin familyCount} (placed : cap.PlacedOriginInsertion family) : Type :=
  BoundaryCaps.Indexed.Reindexed (Nat.add_assoc fineVertices.count blockTotal familyCount) placed.2.2.val

set_option cleanup.letToHave false in
/-- Retain the cap's existing face vector and incidence under the common dimension transport.

The equality only reassociates the old ordinary prefix, original shared
cap labels, and appended origin labels.
-/
public def indexOriginInsertion
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {family : Fin familyCount} (placed : cap.PlacedOriginInsertion family) :
    cap.IndexedOriginInsertion placed :=
  BoundaryCaps.Indexed.reindex (Nat.add_assoc fineVertices.count blockTotal familyCount)
    placed.2.1 placed.2.2.val placed.2.2.property.2.2.2

set_option cleanup.letToHave false in
/-- The indexed cap keeps the original ordered exterior under the common prefix injection. -/
public theorem indexedOrigin_boundary
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {family : Fin familyCount} (placed : cap.PlacedOriginInsertion family)
    (indexed : cap.IndexedOriginInsertion placed) :
    let liftOld := fun vertex : Fin (fineVertices.count + blockTotal) =>
      Fin.cast (Nat.add_assoc fineVertices.count blockTotal familyCount) (Fin.castAdd familyCount vertex)
    indexed.val.2.triangulation.boundary =
      cap.indexed.triangulation.boundary.map (VertexSewing.OrientedEdge.map liftOld) := by
  intro liftOld
  let cast := Fin.cast (Nat.add_assoc fineVertices.count blockTotal familyCount)
  let edgeCast := VertexSewing.OrientedEdge.map cast
  let oldEdge := VertexSewing.OrientedEdge.map
    (Fin.castAdd familyCount : Fin (fineVertices.count + blockTotal) → _)
  exact indexed.property.1.trans
    ((congrArg (List.map edgeCast) placed.2.2.property.1).trans
      (Map.map_map edgeCast oldEdge cap.indexed.triangulation.boundary))

set_option cleanup.letToHave false in
/-- Transport every old ordered annular face into the indexed cap without moving its local rank. -/
public theorem indexedOrigin_annularFace
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {family : Fin familyCount} (placed : cap.PlacedOriginInsertion family)
    (indexed : cap.IndexedOriginInsertion placed) :
    let annularCount := Fin.Family.total collar.count (fun _ => cap.interior + 2)
    let innerCount := collar.count - 3 + 3
    let liftOld := fun vertex : Fin (fineVertices.count + blockTotal) =>
      Fin.cast (Nat.add_assoc fineVertices.count blockTotal familyCount) (Fin.castAdd familyCount vertex)
    ∃ size : annularCount + innerCount = indexed.val.1.length,
      ∀ (row : Fin collar.count) (face : Fin (cap.interior + 2)),
        indexed.val.2.triangulation.faces
          (Fin.cast size (Fin.castAdd innerCount
            (Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨row, face⟩))) =
          VertexSewing.OrientedTriangle.map liftOld (cap.indexed.triangulation.faces (cap.annularIndex row face)) := by
  intro annularCount innerCount liftOld
  obtain ⟨size, read⟩ := indexed.property.2.2
  refine ⟨size, ?_⟩
  intro row face
  let index := Fin.castAdd innerCount (Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨row, face⟩)
  exact (read index).trans (congrArg (VertexSewing.OrientedTriangle.map
    (Fin.cast (Nat.add_assoc fineVertices.count blockTotal familyCount))) (placed.2.2.property.2.1 row face))

set_option cleanup.letToHave false in
/-- The indexed cap still closes the complete opposite of its same actual fine hole word.

The shared label dimension only changes the finite bounds. Each
occurrence uses the exact ordinary inclusion of the family attachment.
-/
public theorem indexedOrigin_boundary_reordering
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    {family : Fin familyCount} (placed : cap.PlacedOriginInsertion family)
    (indexed : cap.IndexedOriginInsertion placed) :
    Stokes.EdgeReordering indexed.val.2.triangulation.boundary
      (((Exteriors.HoleBoundary.indexedEdges fineBoundary fineIdentified).map
        (VertexSewing.OrientedEdge.map (Fin.castAdd (blockTotal + familyCount)))).reverse.map
          Stokes.OrientedEdge.reverse) := by
  let same := Nat.add_assoc fineVertices.count blockTotal familyCount
  let liftOld := fun vertex : Fin (fineVertices.count + blockTotal) =>
    Fin.cast same (Fin.castAdd familyCount vertex)
  let edges := Exteriors.HoleBoundary.indexedEdges fineBoundary fineIdentified
  let oldEdge := VertexSewing.OrientedEdge.map (Fin.castAdd (n := fineVertices.count) blockTotal)
  let liftEdge := VertexSewing.OrientedEdge.map liftOld
  let targetEdge := VertexSewing.OrientedEdge.map (Fin.castAdd (n := fineVertices.count) (blockTotal + familyCount))
  let opposite := fun word : List (Stokes.OrientedEdge (fineVertices.count + (blockTotal + familyCount))) =>
    word.reverse.map Stokes.OrientedEdge.reverse
  let oldWord := edges.map oldEdge
  have wordRead : oldWord.map liftEdge = edges.map targetEdge :=
    (Map.map_map liftEdge oldEdge edges).trans
      (Map.map_congr_left (fun edge _ => congrArg₂ Stokes.OrientedEdge.mk (Fin.ext rfl) (Fin.ext rfl)))
  have mappedOpposite : (oldWord.reverse.map Stokes.OrientedEdge.reverse).map liftEdge =
      opposite (oldWord.map liftEdge) :=
    (Map.map_map liftEdge Stokes.OrientedEdge.reverse oldWord.reverse).trans
      ((Map.map_congr_left (fun edge _ => VertexSewing.OrientedEdge.map_reverse liftOld edge)).trans
        ((Map.map_map Stokes.OrientedEdge.reverse liftEdge oldWord.reverse).symm.trans
          (congrArg (List.map Stokes.OrientedEdge.reverse) (Reverse.map_reverse liftEdge oldWord))))
  let before := cap.indexed.triangulation.boundary.map liftEdge
  let after := opposite (edges.map targetEdge)
  have order := VertexSewing.EdgeReordering.map liftOld (cap.boundary_reordering fineBoundary)
  have right := mappedOpposite.trans (congrArg opposite wordRead)
  exact Eq.mpr (congrArg (fun value => Stokes.EdgeReordering value after)
      (indexedOrigin_boundary cap placed indexed))
    (Eq.mp (congrArg (Stokes.EdgeReordering before) right) order)

set_option cleanup.letToHave false in
/-- The indexed cap has its full opposite hole boundary and its exact placed mesh witness. -/
@[expose] public def IndexedOriginOnBoundary
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    {family : Fin familyCount} (placed : cap.PlacedOriginInsertion family) : Type :=
  let total := blockTotal + familyCount
  let count := fineVertices.count + total
  let word := Exteriors.HoleBoundary.indexedEdges fineBoundary fineIdentified
  {packed : (triangles : List (Stokes.OrientedTriangle count)) × BoundaryCaps.Indexed triangles //
    Stokes.EdgeReordering packed.2.triangulation.boundary
      ((word.map (VertexSewing.OrientedEdge.map (Fin.castAdd total))).reverse.map Stokes.OrientedEdge.reverse) ∧
    ∃ original : cap.IndexedOriginInsertion placed, packed = original.val}

set_option cleanup.letToHave false in
/-- Prepare the same indexed cap and retain its complete opposite original hole word. -/
public def indexOriginOnBoundary
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    {family : Fin familyCount} (placed : cap.PlacedOriginInsertion family) :
    cap.IndexedOriginOnBoundary fineBoundary placed :=
  let indexed := cap.indexOriginInsertion placed
  ⟨indexed.val, cap.indexedOrigin_boundary_reordering fineBoundary placed indexed, indexed, rfl⟩

end PreparedCapAt

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
