module

import Purelib.Topology.Surface.DiskClosure.NativePaths.Relabeling.Intersection
import Purelib.Curves.Superelliptic.Branches.Closure.Compact
import Purelib.Curves.Superelliptic.Branches.Closure.DirectedSides
import Purelib.LinearAlgebra.Alternating.NormalForm.Intersection
import Purelib.Topology.Surface.Sewing.CutCycleChains
-- The saved fixture, cut, and cycle bodies reduce the original dependent owner identities.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Fixture
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Cut
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Cycles

/-! # The original signed quartic handles on their compact face incidence -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open Purelib.Topology.Surface.Sewing.CutCycleChains (CutCycleChain)
open Purelib.Topology.Surface.Sewing.SewingRetraction (wordValue)

set_option cleanup.letToHave false in
/-- Each saved quartic A/B handle has unit mixed intersection on the compact incidence.

The original signed handle row bank supplies the two coefficient vectors.
The closed compact cochain for the B row evaluates the actual A-weighted
based chords, including their original ordered source faces and corners.
-/
private theorem quartic_compact_handle_intersection
    (index : Fin selectedCycles.2.1.2.pivots.length) :
    let rows := selectedCycles.2.2
    let bank := rows.1
    let normal := selectedCycles.2.1.2
    let pivot := normal.pivots[index.val]'index.isLt
    let first := normal.normal.firstWeights pivot
    let last := normal.normal.lastWeights pivot
    let compact := compactClosure (perimeter := perimeter) closed
    rows.handle index =
      (⟨_, bank.val.cycles, first⟩, ⟨_, bank.val.cycles, last⟩) ∧
    ∃ value : OrientedEdge closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length →
        Canonical,
      (∀ face, wordValue value (compact.faces face).boundary = 0) ∧
      WordCoordinates.combine first (fun position =>
        let chord := prepareNativeBasedChord closed closedCut.2 bank.val bank.property position
        wordValue value (chord.2.2.val.1.wordOnFaces compact.faces)) = 1 := by
  let rows := selectedCycles.2.2
  let bank := rows.1
  let normal := selectedCycles.2.1.2
  let pivot := normal.pivots[index.val]'index.isLt
  let first := normal.normal.firstWeights pivot
  let last := normal.normal.lastWeights pivot
  let compact := compactClosure (perimeter := perimeter) closed
  refine ⟨?_, ?_⟩
  · have signed := rows.handle_eq index
    change rows.handle index = ((rows.row pivot.2).negate, rows.row pivot.1) at signed
    rw [signed, rows.row_eq pivot.2, rows.row_eq pivot.1, CutCycleChain.negate, rows.2.property]
    rfl
  · let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
    obtain ⟨value, _, faceZero, readings⟩ :=
      basedChords_intersection (closed := closed) (polygon := closedCut.2) (faces := compact.faces)
        selectedCycles active.original (compactClosure_face (perimeter := perimeter) closed)
        (perimeter.closed_edgeOccurrences_nodup closed fineCoordinates) last
    refine ⟨value, faceZero, (readings first).trans ?_⟩
    have member := List.getElem_mem index.isLt
    have signed := (bank.val.intersection_eq_pairing selectedCycles.2.1.1 first last).trans
      (normal.normal.first_last pivot pivot member member)
    exact congrArg (fun integer : Int => (integer : Canonical)) (signed.trans (ite_eq_left rfl))

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic
