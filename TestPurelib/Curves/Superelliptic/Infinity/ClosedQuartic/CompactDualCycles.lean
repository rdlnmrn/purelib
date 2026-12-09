module

import Purelib.Topology.Surface.DiskClosure.NativePaths.Relabeling.Dual
import Purelib.Curves.Superelliptic.Branches.Closure.Compact
import Purelib.Curves.Superelliptic.Branches.Closure.DirectedSides
import Purelib.LinearAlgebra.Alternating.NormalForm.Intersection
-- These retained fixture, cut, and cycle bodies reduce their original dependent owner identities.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Fixture
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Cut
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Cycles

/-! # Signed crossings with cycles on the original quartic compact dual edges -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open Purelib.Topology.Surface.Triangulation

set_option cleanup.letToHave false in
/-- Each original normalized quartic B row has a closed dual cycle meeting its A row once.

The original compact faces supply both incidence tables and the exact
dual endpoints. The test reads each signed native based chord using its
cached source sides and the original normalized row.
-/
private theorem quartic_compact_dual_intersection (index : Fin selectedCycles.2.1.2.pivots.length) :
    let bank := selectedCycles.2.2.1
    let normal := selectedCycles.2.1.2
    let pivot := normal.pivots[index.val]'index.isLt
    let first := normal.normal.firstWeights pivot
    let compact := compactClosure (perimeter := perimeter) closed
    ∃ incidence : {gluing : Gluing compact // Incidence gluing},
    ∃ weights : Fin compact.internalEdges.length → Canonical,
      (∀ face, incidence.property.dualBoundary weights face = 0) ∧
      WordCoordinates.combine first (fun position =>
        let chord := prepareNativeBasedChord closed closedCut.2 bank.val bank.property position
        chord.2.2.val.1.dualCrossing incidence.property weights) = 1 :=
  handle_dualIntersection (closed := closed) (polygon := closedCut.2) selectedCycles
    (compactClosure_boundary (perimeter := perimeter) closed)
    closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original
    (compactClosure_face (perimeter := perimeter) closed)
    (perimeter.closed_edgeOccurrences_nodup closed fineCoordinates) index

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic
