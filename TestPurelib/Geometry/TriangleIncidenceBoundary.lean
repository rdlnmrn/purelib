module

import Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary

/-! # Original finite incidence endpoint client -/

namespace TestPurelib.Geometry.TriangleIncidenceBoundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Geometry.Polygons.SignedArea

/-- The actual two-cut bank exposes its retained boundary and internal occurrences. -/
example :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    let retained := work.originalIncidenceWork
    incidenceBank retained = boundaryBank retained ++
      IndexedSeamPair.sideBank retained.indexedSeams.1 retained.indexedSeams.2 :=
  incidenceBank_eq _

/-- The actual two-cut bank reorders every face-side occurrence and retains its loop. -/
example :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    let retained := work.originalIncidenceWork
    List.Perm (faceSides work.leaves) (incidenceBank retained) ∧
      ∃ index : Fin retained.indexedSeams.2.length,
        let loop := retained.indexedSeams.2[index.val]'index.isLt
        loop.side.val.source.val = 4 ∧ loop.side.val.first.val = 0 ∧
          loop.side ∈ incidenceBank retained := by
  constructor
  · exact faceSides_perm_incidenceBank _
  · obtain ⟨index, face, corner, _, _⟩ := LineSequence.endpointCut_indexedLoopObstruction
    exact ⟨index, face, corner, incidenceBank_complete _ _⟩

/-- The actual two-cut occurrences reorder as Stokes edges with constructed corner labels. -/
example :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences (indexedFace (cornerIndex (faces := work.leaves))))
      ((incidenceBank work.originalIncidenceWork).map (edge cornerIndex)) :=
  edge_reordering _ cornerIndex

/-- The original two-cut face fold cancels its actual seam and loop occurrences. -/
example :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    CoordinateFan.areaSum work.leaves =
      CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices work.leaves))
        ((boundaryBank work.originalIncidenceWork).map (edge cornerIndex)) :=
  areaSum_eq_boundary _

/-- An actual two-cut seam-bank position retains its reversed endpoint readings. -/
example {vertexCount : Nat}
    (vertices : Fin (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]).leaves.length → Fin 3 → Fin vertexCount)
    (coordinates : Fin vertexCount → Canonical)
    (readback : ∀ face corner, coordinates (vertices face corner) =
      coordinateCorner ((LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
        [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]).leaves[face.val]'face.isLt) corner)
    (index : Fin (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]).originalIncidenceWork.indexedSeams.1.length) :
    let pair := (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]).originalIncidenceWork.indexedSeams.1[index.val]'index.isLt
    coordinates (edge vertices pair.reverseSide).start = coordinates (edge vertices pair.forwardSide).finish ∧
      coordinates (edge vertices pair.reverseSide).finish = coordinates (edge vertices pair.forwardSide).start :=
  seam_coordinates vertices coordinates readback _

/-- The actual two-cut retained loop supplies a finite original-slot endpoint check. -/
example {vertexCount : Nat}
    (vertices : Fin (LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]).leaves.length → Fin 3 → Fin vertexCount)
    (coordinates : Fin vertexCount → Canonical)
    (readback : ∀ face corner, coordinates (vertices face corner) =
      coordinateCorner ((LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
        [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]).leaves[face.val]'face.isLt) corner) :
    let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
      [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]
    let retained := work.originalIncidenceWork
    ∃ index : Fin retained.indexedSeams.2.length,
      let loop := retained.indexedSeams.2[index.val]'index.isLt
      loop.side.val.source.val = 4 ∧ loop.side.val.first.val = 0 ∧
      coordinates (edge vertices loop.side).start = coordinates (edge vertices loop.side).finish := by
  obtain ⟨index, face, side, _, _⟩ := LineSequence.endpointCut_indexedLoopObstruction
  exact ⟨index, face, side, loop_coordinates vertices coordinates readback _⟩

end TestPurelib.Geometry.TriangleIncidenceBoundary
