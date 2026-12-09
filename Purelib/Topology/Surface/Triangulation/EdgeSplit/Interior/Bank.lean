module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Gluing
import Purelib.Data.Fin
import Purelib.Data.List.Membership

/-! # Ordered repeated subdivisions of one original interior bank -/

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.Insertion (oldVertex newVertex)

universe u

set_option genInjectivity false in
/-- One original interior edge and the checked incidence and vertex readings of its entire owner.

Every step keeps the exact edge slot and vertex observations at their
original indices, including distinct slots with coincident vertex readings.
-/
public structure Bank (Point : Type u) where
  /-- The actual vertex count. -/ vertexCount : Nat
  /-- The predecessor of the positive face count. -/ otherFaces : Nat
  /-- The current actual triangulation. -/ owner : Stokes.Triangulation vertexCount (otherFaces + 1)
  /-- Its actual slot and corner lookups. -/ gluing : Gluing owner
  /-- The correctness certificate for those lookups. -/ checked : Incidence gluing
  /-- The selected forward interior cell. -/ selected : Fin owner.internalEdges.length
  /-- The exact reading of every original vertex. -/ point : Fin vertexCount → Point

namespace Bank

variable {Point : Type u}

/-- Read both ordered vertex observations of the exact bounded internal cell. -/
@[expose] public def edgePoints (bank : Bank Point) (index : Fin bank.owner.internalEdges.length) : Point × Point :=
  let edge := bank.owner.internalEdges[index.val]'index.isLt
  (bank.point edge.start, bank.point edge.finish)

/-- Read the actual face parent of one oriented occurrence of an internal cell. -/
@[expose] public def cellFace (bank : Bank Point) (index : Fin bank.owner.internalEdges.length)
    (reversed : Bool) : Fin (bank.otherFaces + 1) :=
  (bank.checked.corner (.interior index reversed)).face

/-- Insert the supplied vertex on the selected interior edge and continue along its directed last half. -/
@[expose] public def split (bank : Bank Point) (sample : Point) : Bank Point where
  vertexCount := bank.vertexCount + 1
  otherFaces := bank.otherFaces + 2
  owner := ofEdge bank.checked bank.selected
  gluing := Interior.gluing bank.checked bank.selected
  checked := incidence bank.checked bank.selected
  selected := halfIndex bank.checked bank.selected 1
  point := Data.Fin.lastCases sample bank.point

/-- The same old vertex reads its original saved point after a split. -/
private theorem split_old_point (bank : Bank Point) (sample : Point) (index : Fin bank.vertexCount) :
    (bank.split sample).point (oldVertex index) = bank.point index :=
  Data.Fin.lastCases_castSucc sample bank.point index

/-- The appended vertex reads the exact same supplied sample. -/
private theorem split_new_point (bank : Bank Point) (sample : Point) :
    (bank.split sample).point (newVertex bank.vertexCount) = sample :=
  Data.Fin.lastCases_last sample bank.point

/-- Embed an original, unchanged internal slot into the exact next incidence. -/
@[expose] public def oldIndex (bank : Bank Point) (sample : Point)
    (index : Fin bank.owner.internalEdges.length) (different : index ≠ bank.selected) :
    Fin (bank.split sample).owner.internalEdges.length :=
  oldInternalIndex bank.checked bank.selected index different

/-- Read the first half before continuing through the last half selected by the next owner. -/
@[expose] public def firstIndex (bank : Bank Point) (sample : Point) :
    Fin (bank.split sample).owner.internalEdges.length :=
  halfIndex bank.checked bank.selected 0

/-- No unchanged original slot is the directed remaining half. -/
public theorem oldIndex_ne_last (bank : Bank Point) (sample : Point)
    (index : Fin bank.owner.internalEdges.length) (different : index ≠ bank.selected) :
    bank.oldIndex sample index different ≠ (bank.split sample).selected :=
  oldInternalIndex_ne_half bank.checked bank.selected index different 1

/-- The two halves of the same actual split occupy distinct slots. -/
public theorem firstIndex_ne_last (bank : Bank Point) (sample : Point) :
    bank.firstIndex sample ≠ (bank.split sample).selected :=
  fun same => (by decide +kernel : (0 : Fin 2) ≠ 1)
    (halfIndex_injective bank.checked bank.selected _ _ same)

/-- All unchanged old edges still read their same ordered vertex observations. -/
public theorem split_old_points (bank : Bank Point) (sample : Point)
    (index : Fin bank.owner.internalEdges.length) (different : index ≠ bank.selected) :
    (bank.split sample).edgePoints (bank.oldIndex sample index different) = bank.edgePoints index := by
  let read := fun edge : Stokes.OrientedEdge (bank.vertexCount + 1) =>
    ((bank.split sample).point edge.start, (bank.split sample).point edge.finish)
  calc
    _ = read ((bank.owner.internalEdges[index.val]'index.isLt).map oldVertex) :=
      congrArg read (oldInternal_readback bank.checked bank.selected index different)
    _ = _ := by
      change ((bank.split sample).point (oldVertex _), (bank.split sample).point (oldVertex _)) = _
      rw [split_old_point, split_old_point]
      rfl

/-- Both new selected halves read the two actual original endpoints and the same inserted sample. -/
public theorem split_half_points (bank : Bank Point) (sample : Point) :
    (bank.split sample).edgePoints (bank.firstIndex sample) = ((bank.edgePoints bank.selected).1, sample) ∧
    (bank.split sample).edgePoints (bank.split sample).selected = (sample, (bank.edgePoints bank.selected).2) := by
  let read := fun edge : Stokes.OrientedEdge (bank.vertexCount + 1) =>
    ((bank.split sample).point edge.start, (bank.split sample).point edge.finish)
  let corner := bank.checked.corner (.interior bank.selected false)
  have original := bank.checked.corner_edge (.interior bank.selected false)
  have start : corner.vertex = (bank.owner.internalEdges[bank.selected.val]'bank.selected.isLt).start :=
    congrArg Stokes.OrientedEdge.start original
  have finish : corner.next.vertex = (bank.owner.internalEdges[bank.selected.val]'bank.selected.isLt).finish :=
    congrArg Stokes.OrientedEdge.finish original
  constructor
  · calc
      _ = read ((EdgeSplit.boundaryHalves corner)[0]'(0 : Fin 2).isLt) :=
        congrArg read (half_readback bank.checked bank.selected 0)
      _ = (bank.point corner.vertex, sample) := by
        change ((bank.split sample).point (oldVertex corner.vertex),
          (bank.split sample).point (newVertex bank.vertexCount)) = _
        rw [split_old_point, split_new_point]
      _ = _ := congrArg (fun point => (bank.point point, sample)) start
  · calc
      _ = read ((EdgeSplit.boundaryHalves corner)[1]'(1 : Fin 2).isLt) :=
        congrArg read (half_readback bank.checked bank.selected 1)
      _ = (sample, bank.point corner.next.vertex) := by
        change ((bank.split sample).point (newVertex bank.vertexCount),
          (bank.split sample).point (oldVertex corner.next.vertex)) = _
        rw [split_new_point, split_old_point]
      _ = _ := congrArg (fun point => (sample, bank.point point)) finish

/-- Each oriented retained original slot has its same original face parent after the split. -/
private theorem split_old_parent (bank : Bank Point) (sample : Point)
    (index : Fin bank.owner.internalEdges.length) (different : index ≠ bank.selected) (reversed : Bool) :
    parentFace bank.checked bank.selected ((bank.split sample).cellFace (bank.oldIndex sample index different)
      reversed) = bank.cellFace index reversed := by
  change parentFace bank.checked bank.selected
    ((incidence bank.checked bank.selected).corner
      (.interior (oldInternalIndex bank.checked bank.selected index different) reversed)).face = _
  rw [incidence_oldInternal]
  exact parentFace_edgeCorner bank.checked bank.selected _

/-- Each new half occurrence has its corresponding original first or opposite face parent. -/
private theorem split_half_parent (bank : Bank Point) (sample : Point) (half : Fin 2) (reversed : Bool) :
    parentFace bank.checked bank.selected ((bank.split sample).cellFace
      (halfIndex bank.checked bank.selected half) reversed) = bank.cellFace bank.selected reversed := by
  change parentFace bank.checked bank.selected
    ((incidence bank.checked bank.selected).corner
      (.interior (halfIndex bank.checked bank.selected half) reversed)).face = _
  rw [incidence_half]
  cases reversed
  · exact parentFace_child bank.checked bank.selected false half
  · exact parentFace_child bank.checked bank.selected true (if half.val = 0 then 1 else 0)

/-- The actual one-edge subdivision preserves Euler by its independent vertex, face and edge counts. -/
public theorem split_euler (bank : Bank Point) (sample : Point) :
    (bank.split sample).owner.eulerCharacteristic = bank.owner.eulerCharacteristic :=
  euler_preserved bank.checked bank.selected

/-- Turn the supplied chronological inserted vertices into the ordered side endpoint pairs. -/
@[expose] public def pointPairs (start finish : Point) : List Point → List (Point × Point)
  | [] => [(start, finish)]
  | sample :: later => (start, sample) :: pointPairs sample finish later

set_option genInjectivity false in
/-- Distinctness, endpoint, ancestry and Euler preservation laws for `Refinement`. -/
public structure RefinementLaws (bank : Bank Point) (samples : List Point) (target : Bank Point)
    (pieces : List (Fin target.owner.internalEdges.length))
    (old : (index : Fin bank.owner.internalEdges.length) → index ≠ bank.selected →
      Fin target.owner.internalEdges.length)
    (faceParent : Fin (target.otherFaces + 1) → Fin (bank.otherFaces + 1)) : Prop where
  /-- All selected piece positions are distinct occurrences. -/
  pieces_distinct : pieces.Nodup
  /-- The actual ordered piece endpoint observations. -/
  pieces_points :
    pieces.map target.edgePoints =
      pointPairs (bank.edgePoints bank.selected).1 (bank.edgePoints bank.selected).2 samples
  /-- Distinct unchanged old slots remain distinct final occurrences. -/
  old_injective :
    ∀ first last firstDifferent lastDifferent, old first firstDifferent = old last lastDifferent → first = last
  /-- Every unchanged old slot is separate from every resulting piece of the selected edge. -/
  old_not_piece :
    ∀ index different, old index different ∉ pieces
  /-- Every retained old slot reads the same original ordered endpoint observations. -/
  old_points :
    ∀ index different, target.edgePoints (old index different) = bank.edgePoints index
  /-- The two orientations of every resulting piece keep the two exact original face parents. -/
  pieces_parent :
    ∀ piece ∈ pieces, ∀ reversed,
      faceParent (target.cellFace piece reversed) = bank.cellFace bank.selected reversed
  /-- The two orientations of each retained unsplit edge keep their exact original face parents. -/
  old_parent :
    ∀ index different reversed,
      faceParent (target.cellFace (old index different) reversed) = bank.cellFace index reversed
  /-- Exact Euler preservation of the actual repeated split. -/
  euler :
    target.owner.eulerCharacteristic = bank.owner.eulerCharacteristic

set_option genInjectivity false in
/-- A repeated split retains the actual resulting incidence and both ordered and unchanged edge observations.

The selected directed slot is replaced by one chronological row. Every
other original slot has a bounded target index. The finite incidence
construction derives the Euler equality and exact vertex observations.
-/
public structure Refinement (bank : Bank Point) (samples : List Point) where
  /-- The actual final triangulation and retained current slot. -/
  target : Bank Point
  /-- The resulting directed original edge pieces in chronological order. -/
  pieces : List (Fin target.owner.internalEdges.length)
  /-- The target occurrence of every unchanged original internal edge. -/
  old : (index : Fin bank.owner.internalEdges.length) → index ≠ bank.selected → Fin target.owner.internalEdges.length
  /-- The original source face of every final retained face. -/
  faceParent : Fin (target.otherFaces + 1) → Fin (bank.otherFaces + 1)
  /-- Distinctness, endpoint, ancestry and Euler preservation laws for the repeated split. -/
  laws : RefinementLaws bank samples target pieces old faceParent

namespace Refinement

/-- All selected piece positions are distinct occurrences. -/
public theorem pieces_distinct {bank : Bank Point} {samples : List Point}
    (refinement : Refinement bank samples) : refinement.pieces.Nodup :=
  refinement.laws.pieces_distinct

/-- The actual ordered piece endpoint observations. -/
public theorem pieces_points {bank : Bank Point} {samples : List Point}
    (refinement : Refinement bank samples) :
    refinement.pieces.map refinement.target.edgePoints =
      pointPairs (bank.edgePoints bank.selected).1 (bank.edgePoints bank.selected).2 samples :=
  refinement.laws.pieces_points

/-- Distinct unchanged old slots remain distinct final occurrences. -/
public theorem old_injective {bank : Bank Point} {samples : List Point}
    (refinement : Refinement bank samples) :
    ∀ first last firstDifferent lastDifferent,
      refinement.old first firstDifferent = refinement.old last lastDifferent → first = last :=
  refinement.laws.old_injective

/-- Every unchanged old slot is separate from every resulting piece of the selected edge. -/
public theorem old_not_piece {bank : Bank Point} {samples : List Point}
    (refinement : Refinement bank samples) :
    ∀ index different, refinement.old index different ∉ refinement.pieces :=
  refinement.laws.old_not_piece

/-- Every retained old slot reads the same original ordered endpoint observations. -/
public theorem old_points {bank : Bank Point} {samples : List Point}
    (refinement : Refinement bank samples) :
    ∀ index different, refinement.target.edgePoints (refinement.old index different) = bank.edgePoints index :=
  refinement.laws.old_points

/-- The two orientations of every resulting piece keep the two exact original face parents. -/
public theorem pieces_parent {bank : Bank Point} {samples : List Point}
    (refinement : Refinement bank samples) :
    ∀ piece ∈ refinement.pieces, ∀ reversed,
      refinement.faceParent (refinement.target.cellFace piece reversed) = bank.cellFace bank.selected reversed :=
  refinement.laws.pieces_parent

/-- The two orientations of each retained unsplit edge keep their exact original face parents. -/
public theorem old_parent {bank : Bank Point} {samples : List Point}
    (refinement : Refinement bank samples) :
    ∀ index different reversed,
      refinement.faceParent (refinement.target.cellFace (refinement.old index different) reversed) =
        bank.cellFace index reversed :=
  refinement.laws.old_parent

/-- Exact Euler preservation of the actual repeated split. -/
public theorem euler {bank : Bank Point} {samples : List Point}
    (refinement : Refinement bank samples) :
    refinement.target.owner.eulerCharacteristic = bank.owner.eulerCharacteristic :=
  refinement.laws.euler

end Refinement

/-- Perform the actual forward edge subdivisions in the supplied order.

Each step checks the next incidence by the existing interior edge-split
construction. The first half is retained as a completed piece and the
last half is the actual selected slot for the remaining recursion.
-/
public def refine (bank : Bank Point) : (samples : List Point) → Refinement bank samples
  | [] =>
    ⟨bank, [bank.selected], fun index _ => index, id,
      ⟨.cons (fun _ impossible => nomatch impossible) .nil, rfl,
        fun _ _ _ _ same => same,
        fun _ different present => different (Data.List.Membership.mem_singleton.mp present),
        fun _ _ => rfl,
        fun _ member reversed => congrArg (fun slot => bank.cellFace slot reversed)
          (Data.List.Membership.mem_singleton.mp member),
        fun _ _ _ => rfl, rfl⟩⟩
  | sample :: later => by
    let next := bank.split sample
    let tail := next.refine later
    let first := bank.firstIndex sample
    let firstDifferent := bank.firstIndex_ne_last sample
    let unchanged := fun index different =>
      tail.old (bank.oldIndex sample index different) (bank.oldIndex_ne_last sample index different)
    have halves := bank.split_half_points sample
    let parent := fun face => parentFace bank.checked bank.selected (tail.faceParent face)
    refine ⟨tail.target, tail.old first firstDifferent :: tail.pieces, unchanged, parent,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, tail.euler.trans (bank.split_euler sample)⟩⟩
    · exact .cons (fun slot member different => tail.old_not_piece first firstDifferent (different ▸ member))
        tail.pieces_distinct
    · change tail.target.edgePoints (tail.old first firstDifferent) :: tail.pieces.map tail.target.edgePoints = _
      have firstRead := (tail.old_points first firstDifferent).trans halves.1
      rw [firstRead, tail.pieces_points, halves.2]
      rfl
    · intro index other different otherDifferent same
      have retained := tail.old_injective _ _ _ _ same
      exact oldInternalIndex_injective bank.checked bank.selected index other different otherDifferent retained
    · intro index different member
      rcases Data.List.Membership.mem_cons.mp member with atFirst | laterPiece
      · exact oldInternalIndex_ne_half bank.checked bank.selected index different 0
          (tail.old_injective _ _ _ _ atFirst)
      · exact tail.old_not_piece _ _ laterPiece
    · intro index different
      exact (tail.old_points _ _).trans (bank.split_old_points sample index different)

    · intro piece member reversed
      rcases Data.List.Membership.mem_cons.mp member with atFirst | laterPiece
      · rw [atFirst]
        change parentFace bank.checked bank.selected (tail.faceParent _) = _
        rw [tail.old_parent first firstDifferent reversed]
        exact bank.split_half_parent sample 0 reversed
      · change parentFace bank.checked bank.selected (tail.faceParent _) = _
        rw [tail.pieces_parent piece laterPiece reversed]
        exact bank.split_half_parent sample 1 reversed
    · intro index different reversed
      change parentFace bank.checked bank.selected (tail.faceParent _) = _
      rw [tail.old_parent]
      exact bank.split_old_parent sample index different reversed

end Bank
end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
