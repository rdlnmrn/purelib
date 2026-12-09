module

import Purelib.Curves.Superelliptic.Branches.Closure.Cut.WordSpanning.Contacts
import Purelib.Topology.Surface.DiskClosure.NativePaths.Relabeling.Spanning
import Purelib.Curves.Superelliptic.Branches.Closure.Compact.Sources
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Surface.Sewing.SewingProjection
-- These retained fixture, cut and cycle bodies reduce their original dependent owner identities.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Fixture
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Cut
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Cycles

/-! # Compact cochain spanning of the retained signed quartic chord -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Polygon.Stokes (OrientedEdge triangleEdgeOccurrences)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingRetraction (faceValue wordValue)

set_option cleanup.letToHave false in
/-- Each saved quartic chord has its original integral span directly on the compact face occurrences. -/
private theorem quartic_compact_chord_spanning (index : Fin selectedCycles.1.word.alphabet.count) :
    let bank := selectedCycles.2.2.1
    let chord := prepareNativeBasedChord closed closedCut.2 bank.val bank.property index
    let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
    let compact := compactClosure (perimeter := perimeter) closed
    let word := chord.2.2.val.1.wordOnFaces compact.faces
    ∃ span : ClosedCutWord.CyclePreparation.WalkSpan closedCut.2 selectedCycles
        (word.map (OrientedEdge.map active.original)),
      ClosedCutWord.CyclePreparation.ClosedWalkSpanning closedCut.2 selectedCycles
        (word.map (OrientedEdge.map active.original)) ∧
      ∀ (value : OrientedEdge active.labels.length → Canonical)
        (_anti : ∀ edge, value edge.reverse = -value edge),
        wordValue value word =
          WordCoordinates.combine span.span.coefficients (fun column =>
            let path := prepareNativeBasedChord closed closedCut.2 bank.val bank.property column
            wordValue value (path.2.2.val.1.wordOnFaces compact.faces)) +
          faceValue compact.faces value span.route.correction := by
  let bank := selectedCycles.2.2.1
  let chord := prepareNativeBasedChord closed closedCut.2 bank.val bank.property index
  let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  let compact := compactClosure (perimeter := perimeter) closed
  let word := chord.2.2.val.1.wordOnFaces compact.faces
  have faces := compactClosure_face (perimeter := perimeter) closed
  have joined := basedChord_wordOnActiveFaces (closed := closed) (polygon := closedCut.2)
    bank.val bank.property index compact.faces faces
  have supported := chord.2.2.val.1.wordOnFaces_supported active.original active.original_injective faces
  let original := word.map (OrientedEdge.map active.original)
  have originalSupport : CutPath.Supported
      (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces) original :=
    Eq.mp (congrArg (fun ambient => CutPath.Supported ambient original)
      (compactClosure_edgeOccurrences (perimeter := perimeter) closed))
      (CutPath.supported_map active.original supported)
  let span := perimeter.prepareClosedCutWalkSpanFromContacts closed fineCoordinates fineInternal fineContacts
    closedCut.2 selectedCycles original (SewingProjection.pathEndpoints_map active.original joined) originalSupport
  exact ⟨span, span.closedWalkSpanning, walkSpan_valueOnCompact active compact.faces faces word span⟩

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic
