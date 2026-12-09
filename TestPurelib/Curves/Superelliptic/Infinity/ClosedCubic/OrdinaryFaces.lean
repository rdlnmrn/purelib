module

import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.Lifts
import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.Lifts.EdgeFibres
import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.Lifts.EdgeCells
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.Projection
import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open PuncturedFaces.CellMeshes.Refinement
open Purelib.Topology.Surface.Triangulation (Slot)

/-- The actual cubic's saved ordinary leaf coordinates. -/
private def liftCoordinates := refined.2.1.2.val.prepareCoordinates

/-- Each original cubic half has three distinct sheet faces in the same closed triangulation. -/
private theorem cubic_liftedFace_injective (cell : Fin ordinary.1.faces.regulars.length)
    (leaf : Fin (liftCoordinates.get cell).count) (half : Fin 2) :
    Function.Injective (compactLiftedFace (perimeter := perimeter) closed liftCoordinates cell leaf half) :=
  compactLiftedFace_injective closed liftCoordinates cell leaf half

/-- Every face in the actual cubic ordinary block reads a supplied original leaf half and sheet. -/
private theorem cubic_liftedFace_mem_iff (face : Fin closed.2.val.attachment.triangles.length) :
    (∃ (cell : Fin ordinary.1.faces.regulars.length) (leaf : Fin (liftCoordinates.get cell).count)
      (half : Fin 2) (sheet : Fin 3), compactLiftedFace closed liftCoordinates cell leaf half sheet = face) ↔
      face.val < capped.1.val.1.count :=
  compactLiftedFace_mem_iff closed liftCoordinates face

/-- The compact readback recovers the cubic cut's original ordinary anchor triangle. -/
private theorem cubic_anchorFace_readback :
    let index := capped.anchorFace
    ((compactClosure closed).faces (compactOrdinaryFace closed index)).map
        closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original =
      (((capped.1.val.1.triangulation.faces index).map (Fin.castAdd caps.counts.total)).map
        (Fin.castAdd perimeter.decomposition.components.length)) :=
  compactOrdinaryFace_project closed capped.anchorFace

/-- Each original cubic directed side has three distinct lifts in the same retained closure. -/
private theorem cubic_edgeFibre_count (cell : Fin ordinary.1.faces.regulars.length)
    (leaf : Fin (liftCoordinates.get cell).count) (half : Fin 2) (side : Fin 3) :
    let fibre := compactOrdinaryEdgeFibre closed liftCoordinates cell leaf half side
    fibre.Nodup ∧ fibre.length = 3 :=
  compactOrdinaryEdgeFibre_count closed liftCoordinates cell leaf half side

/-- Each original cubic sheet side reads its actual retained internal position and sign. -/
private theorem cubic_edgeCell_readback (cell : Fin ordinary.1.faces.regulars.length)
    (leaf : Fin (liftCoordinates.get cell).count) (half : Fin 2) (side : Fin 3) (sheet : Fin 3) :
    let position :=
      (compactLiftedEdgeCell closed (compactClosure closed) rfl liftCoordinates cell leaf half side sheet).val
    (Slot.interior position.1 position.2 : Slot (compactClosure closed)).edge =
      compactLiftedEdge closed liftCoordinates cell leaf half side sheet :=
  (compactLiftedEdgeCell closed (compactClosure closed) rfl liftCoordinates cell leaf half side sheet).property

end TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic
