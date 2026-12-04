module

public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Topology.Mesh.IndexedQuadrilaterals

public import Purelib.Topology.Surface.Triangulation.Incidence.Sum
public import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.Data.Fin.Bijection.Enumeration
public import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Data.List.OfFn.Blocks
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Topology.Polygon.Stokes.Relabeling

/-!
# The original incidence occurrence permutation

The retained original bijection reorders actual corner occurrences into
boundary slots followed by the two distinct orientations of each internal
cell. No endpoint identification removes or replaces an occurrence.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Stokes (OrientedEdge)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Data.List
open Purelib.Data.Fin (block)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

namespace Slot

/-- Enumerate the original boundary occurrences in their retained bank order. -/
@[expose] def boundaryOccurrences (owner : Stokes.Triangulation vertexCount faceCount) : List (Slot owner) :=
  List.ofFn (fun index => .boundary index)

/-- Enumerate the two separately retained orientations of each original internal cell. -/
@[expose] def internalPairs (owner : Stokes.Triangulation vertexCount faceCount) : List (Slot owner × Slot owner) :=
  List.ofFn (fun index => (.interior index false, .interior index true))

/-- Decoding the complete original slot table retains its boundary-first and consecutive internal-pair order. -/
theorem occurrences_eq (owner : Stokes.Triangulation vertexCount faceCount) :
    List.ofFn (ofCode owner) = boundaryOccurrences owner ++
      (internalPairs owner).flatMap (fun pair => [pair.1, pair.2]) := by
  have first : List.ofFn (fun index : Fin owner.boundary.length =>
      ofCode owner (index.castLE (Nat.le_add_right owner.boundary.length (owner.internalEdges.length * 2)))) =
      boundaryOccurrences owner := by
    apply OfFn.Basic.ofFn_congr
    intro index
    change ofCode owner (Fin.castAdd (owner.internalEdges.length * 2) index) = .boundary index
    dsimp only [ofCode]
    rewrite [Purelib.Data.Fin.addCases_left]
    rfl
  have rows := OfFn.Basic.ofFn_blocks (fun index : Fin (owner.internalEdges.length * 2) =>
    ofCode owner (Fin.natAdd owner.boundary.length index))
  have each : List.ofFn (fun row : Fin owner.internalEdges.length =>
      List.ofFn (fun column : Fin 2 => ofCode owner (Fin.natAdd owner.boundary.length (block row column)))) =
      List.ofFn (fun row : Fin owner.internalEdges.length => [.interior row false, .interior row true]) := by
    apply OfFn.Basic.ofFn_congr
    intro row
    rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.ofFn_zero,
      ofCode_block, ofCode_block]
    rfl
  have paired : (internalPairs owner).flatMap (fun pair => [pair.1, pair.2]) =
      (List.ofFn (fun row : Fin owner.internalEdges.length => [.interior row false, .interior row true])).flatten := by
    rewrite [Flatten.flatMap_eq, internalPairs, OfFn.Basic.map_ofFn]
    rfl
  exact (OfFn.Basic.ofFn_add (function := ofCode owner)).trans
    (congrArg₂ List.append first (rows.trans ((congrArg List.flatten each).trans paired.symm)))

/-- An enumerated internal pair has its original forward slot and the matching opposite slot of that same cell. -/
theorem internalPairs_shape (first second : Slot owner) (member : (first, second) ∈ internalPairs owner) :
    match first with
    | .boundary _ => False
    | .interior index false => second = .interior index true
    | .interior _ true => False := by
  obtain ⟨index, same⟩ := OfFn.Basic.mem_ofFn.mp member
  cases same
  rfl

end Slot

namespace Incidence

variable {gluing : Gluing owner}

/-- Enumerate every original face-edge occurrence through the same retained incidence table. -/
@[expose] def faceOccurrences (checked : Incidence gluing) : List (Slot owner) :=
  List.ofFn (fun index => checked.slot (Corner.ofCode owner index))

/-- Reading original corners from the same retained face slots recovers the complete ordered corner-code word.

Both operations use the original checked inverse tables. The equality
preserves each bounded face/position occurrence and multiplicity; no
boundary count, relabeling or reconstructed occurrence bank is supplied.
-/
theorem faceOccurrences_corners (checked : Incidence gluing) :
    checked.faceOccurrences.map checked.corner = List.ofFn (Corner.ofCode owner) := by
  have mapped := OfFn.Basic.map_ofFn
    (function := fun index => checked.slot (Corner.ofCode owner index)) (transform := checked.corner)
  have retained := OfFn.Basic.ofFn_congr
    (fun index => checked.corner_slot (Corner.ofCode owner index))
  exact mapped.trans retained

/-- The original checked inverse tables construct the complete face-to-boundary-and-pairs occurrence permutation. -/
theorem occurrence_permutation (checked : Incidence gluing) :
    List.Perm checked.faceOccurrences (Slot.boundaryOccurrences owner ++
      (Slot.internalPairs owner).flatMap (fun pair => [pair.1, pair.2])) := by
  have same : checked.faceOccurrences =
      List.ofFn (fun index => Slot.ofCode owner (checked.bijection.forward index)) := by
    apply OfFn.Basic.ofFn_congr
    intro index
    dsimp only [slot, OccurrenceIncidence.slot]
    rewrite [Corner.code_ofCode]
    rfl
  rewrite [same]
  exact (checked.bijection.ofFn_perm (Slot.ofCode owner)).trans
    ((Slot.occurrences_eq owner) ▸ Permutation.refl _)

/-- Refine original face incidence by retained per-face cell-side words.

The local partitions keep every original active and collapsed occurrence
and both sides of each local pair. The original incidence then supplies
its boundary blocks and both separate blocks of each internal cell.
No physical cancellation, source balance or period value is inferred.
-/
theorem refine_occurrences (checked : Incidence gluing) {Item : Type}
    (faceWord : Fin faceCount → List Item) (edgeWord : Corner owner → List Item)
    (collapsed : Fin faceCount → List Item) (localPairs : Fin faceCount → List (Item × Item))
    (localInventory : ∀ face,
      List.Perm (faceWord face)
        ((List.ofFn (fun position : Fin 3 => edgeWord ⟨face, position⟩)).flatten ++
          (collapsed face ++ (localPairs face).flatMap (fun pair => [pair.1, pair.2])))) :
    List.Perm
      ((List.ofFn (fun face : Fin faceCount => face)).flatMap faceWord)
      ((((Slot.boundaryOccurrences owner).flatMap (fun slot => edgeWord (checked.corner slot)) ++
          (List.ofFn (fun face : Fin faceCount => face)).flatMap collapsed) ++
        ((List.ofFn (fun face : Fin faceCount => face)).flatMap localPairs).flatMap
          (fun pair => [pair.1, pair.2])) ++
        (Slot.internalPairs owner).flatMap (fun pair =>
          edgeWord (checked.corner pair.1) ++ edgeWord (checked.corner pair.2))) := by
  let faces := List.ofFn (fun face : Fin faceCount => face)
  let edges (face : Fin faceCount) :=
    (List.ofFn (fun position : Fin 3 => edgeWord ⟨face, position⟩)).flatten
  let paired (face : Fin faceCount) := (localPairs face).flatMap (fun pair => [pair.1, pair.2])
  have separated (entries : List (Fin faceCount)) : List.Perm (entries.flatMap faceWord)
      ((entries.flatMap edges ++ entries.flatMap collapsed) ++ entries.flatMap paired) := by
    induction entries with
    | nil => exact Permutation.refl _
    | cons face remaining retained =>
      have first := Permutation.append_right (remaining.flatMap faceWord) (localInventory face)
      have tail := Permutation.append_left (edges face ++ (collapsed face ++ paired face)) retained
      have moveEdges := Permutation.append_left (edges face)
        (Permutation.append_swap (collapsed face ++ paired face) (remaining.flatMap edges)
          (remaining.flatMap collapsed ++ remaining.flatMap paired))
      have movePairs := Permutation.append_left
        (edges face ++ remaining.flatMap edges ++ collapsed face)
        (Permutation.append_swap (paired face) (remaining.flatMap collapsed) (remaining.flatMap paired))
      apply first.trans
      apply tail.trans
      apply (show List.Perm
        ((edges face ++ (collapsed face ++ paired face)) ++
          ((remaining.flatMap edges ++ remaining.flatMap collapsed) ++ remaining.flatMap paired))
        (edges face ++ remaining.flatMap edges ++
          (collapsed face ++ paired face) ++
            (remaining.flatMap collapsed ++ remaining.flatMap paired)) from by
          simpa only [Append.append_assoc] using moveEdges).trans
      simpa only [Flatten.flatMap_cons, Append.append_assoc] using movePairs
  have corners : List.ofFn (Corner.ofCode owner) =
      faces.flatMap (fun face => List.ofFn (fun position : Fin 3 => (⟨face, position⟩ : Corner owner))) := by
    have blocked := OfFn.Basic.ofFn_blocks (Corner.ofCode owner)
    apply blocked.trans
    rewrite [Flatten.flatMap_eq, OfFn.Basic.map_ofFn]
    apply congrArg List.flatten
    apply OfFn.Basic.ofFn_congr
    intro face
    apply OfFn.Basic.ofFn_congr
    intro position
    have code : (⟨face, position⟩ : Corner owner).code = block face position := by
      apply Fin.ext
      rfl
    rewrite [← code]
    exact Corner.ofCode_code _
  have readback : checked.faceOccurrences.flatMap (fun slot => edgeWord (checked.corner slot)) =
      faces.flatMap edges := by
    apply (Flatten.flatMap_map edgeWord checked.corner checked.faceOccurrences).symm.trans
    apply (congrArg (fun values => values.flatMap edgeWord) checked.faceOccurrences_corners).trans
    rewrite [corners, Flatten.flatMap_assoc_direct]
    apply Flatten.flatMap_congr_direct
    intro face _
    rewrite [Flatten.flatMap_eq, OfFn.Basic.map_ofFn]
    rfl
  have pairReadback : ((Slot.internalPairs owner).flatMap (fun pair => [pair.1, pair.2])).flatMap
      (fun slot => edgeWord (checked.corner slot)) =
        (Slot.internalPairs owner).flatMap (fun pair =>
          edgeWord (checked.corner pair.1) ++ edgeWord (checked.corner pair.2)) := by
    rewrite [Flatten.flatMap_assoc_direct]
    apply Flatten.flatMap_congr_direct
    intro pair _
    change edgeWord (checked.corner pair.1) ++ (edgeWord (checked.corner pair.2) ++ []) = _
    rewrite [Append.append_nil]
    rfl
  have active := Permutation.flatMap (fun slot => edgeWord (checked.corner slot)) checked.occurrence_permutation
  rewrite [readback, Flatten.flatMap_append, pairReadback] at active
  have moved := Permutation.append_right (faces.flatMap collapsed ++ faces.flatMap paired) active
  have final := Permutation.append_left
    ((Slot.boundaryOccurrences owner).flatMap (fun slot => edgeWord (checked.corner slot)))
    (Permutation.append_swap
      ((Slot.internalPairs owner).flatMap (fun pair =>
        edgeWord (checked.corner pair.1) ++ edgeWord (checked.corner pair.2)))
      (faces.flatMap collapsed ++ faces.flatMap paired) [])
  rewrite [Append.append_nil, Append.append_nil] at final
  have result := (separated faces).trans
    ((show List.Perm ((faces.flatMap edges ++ faces.flatMap collapsed) ++ faces.flatMap paired)
      (((Slot.boundaryOccurrences owner).flatMap (fun slot => edgeWord (checked.corner slot)) ++
        (Slot.internalPairs owner).flatMap (fun pair =>
          edgeWord (checked.corner pair.1) ++ edgeWord (checked.corner pair.2))) ++
        (faces.flatMap collapsed ++ faces.flatMap paired)) from by
        simpa only [Append.append_assoc] using moved).trans (by
          simpa only [Append.append_assoc] using final))
  have pairs := Flatten.flatMap_assoc_direct localPairs (fun pair => [pair.1, pair.2]) faces
  change (faces.flatMap localPairs).flatMap (fun pair => [pair.1, pair.2]) = faces.flatMap paired at pairs
  rewrite [← pairs] at result
  simpa only [Append.append_assoc] using result

end Incidence

namespace Gluing

/-- Materialize the actual original corner-edge occurrences in row-major order. -/
@[expose] def cornerEdges (owner : Stokes.Triangulation vertexCount faceCount) :
    List (Stokes.OrientedEdge vertexCount) :=
  List.ofFn (fun index : Fin (faceCount * 3) => (Corner.ofCode owner index).edge)

/-- Materialize the actual original boundary and paired internal edge slots in their retained code order. -/
@[expose] def slotEdges (owner : Stokes.Triangulation vertexCount faceCount) :
    List (Stokes.OrientedEdge vertexCount) :=
  List.ofFn (fun index : Fin (slotCount owner) => (Slot.ofCode owner index).edge)

/-- Row-major original corner decoding reads exactly the retained flattened triangle boundary occurrences. -/
private theorem cornerEdges_eq (owner : Stokes.Triangulation vertexCount faceCount) :
    cornerEdges owner = Stokes.triangleEdgeOccurrences owner.faces := by
  dsimp only [cornerEdges, Stokes.triangleEdgeOccurrences]
  rewrite [OfFn.Basic.ofFn_blocks, Flatten.flatMap_eq, OfFn.Basic.map_ofFn]
  apply congrArg List.flatten
  apply OfFn.Basic.ofFn_congr
  intro face
  have each (position : Fin 3) : Corner.ofCode owner (block face position) = ⟨face, position⟩ := by
    have code : (⟨face, position⟩ : Corner owner).code = block face position := by
      apply Fin.ext
      rfl
    rewrite [← code]
    exact Corner.ofCode_code _
  rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.ofFn_zero,
    each, each, each]
  rfl

/-- Mapping each original edge to its adjacent forward/reverse pair retains the same ordered paired occurrence list. -/
private theorem pairedEdges_eq : ∀ edges : List (Stokes.OrientedEdge vertexCount),
    (edges.map (fun edge => [edge, edge.reverse])).flatten = Stokes.pairedEdgeOccurrences edges
  | [] => rfl
  | edge :: edges => congrArg (fun tail => edge :: edge.reverse :: tail) (pairedEdges_eq edges)

/-- Decoding every original slot reads its actual boundary list followed by all retained opposite internal pairs. -/
private theorem slotEdges_eq (owner : Stokes.Triangulation vertexCount faceCount) :
    slotEdges owner = owner.boundary ++ Stokes.pairedEdgeOccurrences owner.internalEdges := by
  have boundary : (Slot.boundaryOccurrences owner).map Slot.edge = owner.boundary := by
    dsimp only [Slot.boundaryOccurrences]
    rewrite [OfFn.Basic.map_ofFn]
    exact OfFn.Basic.ofFn_getElem owner.boundary
  have internal : ((Slot.internalPairs owner).flatMap (fun pair => [pair.1, pair.2])).map Slot.edge =
      Stokes.pairedEdgeOccurrences owner.internalEdges := by
    rewrite [Flatten.flatMap_eq, Flatten.map_flatten, Map.map_map,
      Slot.internalPairs, OfFn.Basic.map_ofFn]
    have each : List.ofFn (fun index : Fin owner.internalEdges.length =>
        ([Slot.interior index false, Slot.interior index true] : List (Slot owner)).map Slot.edge) =
        (List.ofFn (fun index : Fin owner.internalEdges.length =>
          owner.internalEdges[index.val]'index.isLt)).map (fun edge => [edge, edge.reverse]) := by
      rewrite [OfFn.Basic.map_ofFn]
      apply OfFn.Basic.ofFn_congr
      intro index
      rfl
    change (List.ofFn (fun index : Fin owner.internalEdges.length =>
      ([Slot.interior index false, Slot.interior index true] : List (Slot owner)).map Slot.edge)).flatten = _
    rewrite [each, OfFn.Basic.ofFn_getElem]
    exact pairedEdges_eq owner.internalEdges
  have original := congrArg (List.map Slot.edge) (Slot.occurrences_eq owner)
  rewrite [OfFn.Basic.map_ofFn, Map.map_append, boundary, internal] at original
  exact original

/-- The supplied original triangulation incidence proves a permutation of its actual bounded corner and slot banks. -/
theorem edge_permutation (owner : Stokes.Triangulation vertexCount faceCount) :
    List.Perm (cornerEdges owner) (slotEdges owner) := by
  rewrite [cornerEdges_eq, slotEdges_eq]
  exact owner.incidence.permutation

/-- Construct and certify the original bounded occurrence tables of an actual triangulation.

Both original ordered edge lists are materialized once. Deterministic
occurrence-rank matching preserves repeated edges and supplies inverse
bounded maps; the original triangulation's incidence proves that every
occurrence is matched. Distinct original face vertices are retained as
separate genuine input evidence. No winding or boundary balance is used.
-/
@[expose] def ofTriangulation (owner : Stokes.Triangulation vertexCount faceCount)
    (distinct : Corner.DistinctFaces owner) :
    {gluing : Gluing owner // Incidence gluing} :=
  let source := cornerEdges owner
  let target := slotEdges owner
  have sourceCount : source.length = faceCount * 3 := OfFn.Basic.length_ofFn
  have targetCount : target.length = slotCount owner := OfFn.Basic.length_ofFn
  let matching := Permutation.bijection source target (edge_permutation owner)
  let sourceIndex (index : Fin (faceCount * 3)) : Fin source.length :=
    ⟨index.val, by rewrite [sourceCount]; exact index.isLt⟩
  let targetIndex (index : Fin (slotCount owner)) : Fin target.length :=
    ⟨index.val, by rewrite [targetCount]; exact index.isLt⟩
  let forward (index : Fin (faceCount * 3)) : Fin (slotCount owner) :=
    let selected := matching.forward (sourceIndex index)
    ⟨selected.val, by rewrite [← targetCount]; exact selected.isLt⟩
  let backward (index : Fin (slotCount owner)) : Fin (faceCount * 3) :=
    let selected := matching.backward (targetIndex index)
    ⟨selected.val, by rewrite [← sourceCount]; exact selected.isLt⟩
  let original := Gluing.ofMaps forward backward
  have cornerInverse (index : Fin (faceCount * 3)) : original.CornerInverse index := by
    change (Gluing.ofMaps forward backward).corners ((Gluing.ofMaps forward backward).slots index) = index
    rewrite [Gluing.ofMaps_slots, Gluing.ofMaps_corners]
    apply Fin.ext
    exact congrArg (fun selected : Fin source.length => selected.val)
      (matching.backward_forward (sourceIndex index))
  have slotInverse (index : Fin (slotCount owner)) : original.SlotInverse index := by
    change (Gluing.ofMaps forward backward).slots ((Gluing.ofMaps forward backward).corners index) = index
    rewrite [Gluing.ofMaps_corners, Gluing.ofMaps_slots]
    apply Fin.ext
    exact congrArg (fun selected : Fin target.length => selected.val)
      (matching.forward_backward (targetIndex index))
  have endpoints (index : Fin (faceCount * 3)) : original.CorrectEndpoints index := by
    have retained := Permutation.bijection_value source target (edge_permutation owner) (sourceIndex index)
    have sourceReading : source.get (sourceIndex index) = (Corner.ofCode owner index).edge :=
      OfFn.Basic.getElem_ofFn (fun code : Fin (faceCount * 3) => (Corner.ofCode owner code).edge)
        index (sourceIndex index).isLt
    have targetReading : target.get (matching.forward (sourceIndex index)) =
        (Slot.ofCode owner (forward index)).edge :=
      OfFn.Basic.getElem_ofFn (fun code : Fin (slotCount owner) => (Slot.ofCode owner code).edge)
        (forward index) (matching.forward (sourceIndex index)).isLt
    have actual := sourceReading.symm.trans (retained.symm.trans targetReading)
    change (Corner.ofCode owner index).edge.start =
        (Slot.ofCode owner ((Gluing.ofMaps forward backward).slots index)).edge.start ∧
      (Corner.ofCode owner index).edge.finish =
        (Slot.ofCode owner ((Gluing.ofMaps forward backward).slots index)).edge.finish
    rewrite [Gluing.ofMaps_slots]
    exact ⟨congrArg Stokes.OrientedEdge.start actual, congrArg Stokes.OrientedEdge.finish actual⟩
  ⟨original, Incidence.ofConditions distinct cornerInverse slotInverse endpoints⟩

end Gluing

variable {gluing : Gluing owner}

namespace Corner

/-- Embed the original triangle-edge occurrence into the first three sides of its same face's radial square. -/
@[expose] def radialSide (corner : Corner owner) : Fin faceCount × Fin 4 :=
  (corner.face, corner.position.castSucc)

/-- The original active side keeps both oriented vertex endpoints of the same triangle corner. -/
theorem radialSide_edge (corner : Corner owner) :
    (IndexedQuadrilateral.ofTriangle (owner.faces corner.face)).boundaryEdge corner.radialSide.2 =
      corner.edge := by
  have positions : corner.position = 0 ∨ corner.position = 1 ∨ corner.position = 2 :=
    (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) corner.position
  rcases corner with ⟨face, position⟩
  rcases positions with same | same | same <;> cases same <;> rfl

end Corner

namespace Incidence

/-- Read the active radial side at the original face-edge occurrence stored in this same checked slot. -/
@[expose] def radialSide (checked : Incidence gluing) (slot : Slot owner) : Fin faceCount × Fin 4 :=
  (checked.corner slot).radialSide

/-- The original checked boundary slots select their same active radial sides, without matching equal endpoints. -/
@[expose] def radialBoundary (checked : Incidence gluing) : List (Fin faceCount × Fin 4) :=
  (Slot.boundaryOccurrences owner).map checked.radialSide

/-- Each original internal cell retains both independently indexed radial-side occurrences in its checked order. -/
@[expose] def radialPairs (checked : Incidence gluing) :
    List ((Fin faceCount × Fin 4) × (Fin faceCount × Fin 4)) :=
  (Slot.internalPairs owner).map (fun pair => (checked.radialSide pair.1, checked.radialSide pair.2))

/-- Every original face contributes its separately retained fourth, collapsed radial-side occurrence. -/
@[expose] def radialCollapsed (_owner : Stokes.Triangulation vertexCount faceCount) : List (Fin faceCount × Fin 4) :=
  List.ofFn fun face => (face, 3)

/-- The same checked slot retains its original oriented edge through the radial triangle expansion. -/
theorem radialSide_edge (checked : Incidence gluing) (slot : Slot owner) :
    (IndexedQuadrilateral.ofTriangle (owner.faces (checked.radialSide slot).1)).boundaryEdge
      (checked.radialSide slot).2 = slot.edge :=
  (Corner.radialSide_edge (checked.corner slot)).trans (checked.corner_edge slot)

/-- Checked triangle incidence constructs the complete original four-side radial occurrence permutation.

All active edges are recovered through the original inverse occurrence
lookup, including repeated endpoint pairs. The separately retained fourth
side of every face remains visible; no collapsed frame correction is
assigned zero by this combinatorial reordering.
-/
theorem radial_occurrence_permutation (checked : Incidence gluing) :
    List.Perm
      ((List.ofFn fun face : Fin faceCount => face).flatMap
        (fun face => [(face, 0), (face, 1), (face, 2), (face, 3)]))
      ((checked.radialBoundary ++ radialCollapsed owner) ++
        checked.radialPairs.flatMap (fun pair => [pair.1, pair.2])) := by
  have singletons {Value : Type} (read : Value → Fin faceCount × Fin 4) : ∀ values : List Value,
      values.flatMap (fun value => [read value]) = values.map read := by
    intro values
    induction values with
    | nil => rfl
    | cons value values original => exact congrArg (List.cons (read value)) original
  have original := checked.refine_occurrences
    (fun face => [(face, 0), (face, 1), (face, 2), (face, 3)])
    (fun corner => [corner.radialSide]) (fun face => [(face, (3 : Fin 4))]) (fun _ => [])
    (fun face => by
      rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.ofFn_zero]
      exact Permutation.refl _)
  have pairs : (Slot.internalPairs owner).flatMap (fun pair =>
      [(checked.corner pair.1).radialSide] ++ [(checked.corner pair.2).radialSide]) =
        checked.radialPairs.flatMap (fun pair => [pair.1, pair.2]) := by
    dsimp only [radialPairs]
    rewrite [Flatten.flatMap_map]
    rfl
  have empty : ∀ values : List (Fin faceCount),
      values.flatMap (fun _ => ([] : List ((Fin faceCount × Fin 4) × (Fin faceCount × Fin 4)))) = [] := by
    intro values
    induction values with
    | nil => rfl
    | cons value values original => exact original
  rewrite [singletons, singletons, empty, pairs] at original
  have collapsed : (List.ofFn fun face : Fin faceCount => face).map
      (fun face => (face, (3 : Fin 4))) = radialCollapsed owner := by
    rewrite [OfFn.Basic.map_ofFn]
    rfl
  rewrite [collapsed] at original
  change List.Perm _ (((checked.radialBoundary ++ radialCollapsed owner) ++ []) ++ _ ) at original
  rewrite [Append.append_nil] at original
  exact original

/-- A directed step retains its original boundary-bank position and its two exact vertices. -/
abbrev BoundaryStep (owner : Stokes.Triangulation vertexCount faceCount) (first last : Fin vertexCount) :=
  {index : Fin owner.boundary.length //
    (owner.boundary.get index).start = first ∧ (owner.boundary.get index).finish = last}

/-- Read the original incident radial side at a typed boundary step. -/
def boundaryActive (checked : Incidence gluing) {first last : Fin vertexCount}
    (step : BoundaryStep owner first last) : Fin faceCount × Fin 4 :=
  checked.radialSide (.boundary step.val)

/-- The active side is the original inverse lookup of this very boundary occurrence. -/
theorem boundaryActive_radialSide (checked : Incidence gluing) {first last : Fin vertexCount}
    (step : BoundaryStep owner first last) :
    checked.boundaryActive step = checked.radialSide (.boundary step.val) := by rfl

/-- Materialize the original ordered boundary as a dependent path with explicit occurrence positions.

Each step carries its boundary-bank position even when other steps have the
same vertices. The endpoint certificate determines the dependent path without
an independent enumeration or an endpoint-based incidence search.
-/
def boundaryPath {first last : Fin vertexCount}
    (original : PathEndpoints OrientedEdge.start OrientedEdge.finish owner.boundary first last) :
    Path (BoundaryStep owner) (fun _ => True) first
      ((List.ofFn fun index : Fin owner.boundary.length => index).map
        fun index => (owner.boundary.get index).finish) :=
  original.indexed.toPath _ _ _

/-- The final vertex is the original certified end, including for an empty boundary word. -/
theorem boundaryPath_terminal {first last : Fin vertexCount}
    (original : PathEndpoints OrientedEdge.start OrientedEdge.finish owner.boundary first last) :
    (boundaryPath original).terminal = last :=
  original.indexed.toPath_terminal _ _ _

/-- The dependent path retains every distinct original boundary-bank index in order. -/
theorem boundaryPath_indices {first last : Fin vertexCount}
    (original : PathEndpoints OrientedEdge.start OrientedEdge.finish owner.boundary first last) :
    (boundaryPath original).readSteps (fun step => step.val) =
      List.ofFn (fun index : Fin owner.boundary.length => index) :=
  original.indexed.toPath_readSteps _ _ _

/-- The actual dependent path reads the original checked radial sides in boundary-bank order. -/
theorem boundaryPath_occurrences (checked : Incidence gluing) {first last : Fin vertexCount}
    (original : PathEndpoints OrientedEdge.start OrientedEdge.finish owner.boundary first last) :
    (boundaryPath original).readSteps checked.boundaryActive = checked.radialBoundary := by
  let read := fun index : Fin owner.boundary.length => checked.radialSide (.boundary index)
  change (boundaryPath original).readSteps (fun step => read step.val) = checked.radialBoundary
  refine (Path.map_readSteps (fun step => step.val) read (boundaryPath original)).symm.trans ?_
  rw [boundaryPath_indices, OfFn.Basic.map_ofFn, radialBoundary, Slot.boundaryOccurrences, OfFn.Basic.map_ofFn]
  rfl

/-- Checked incidence derives the full radial occurrence inventory from the actual dependent boundary path.

Every face contributes its four original radial occurrences. Boundary steps
occur in path order, and the actual interior pairs and collapsed sides retain
their distinct original positions.
-/
theorem boundaryPath_incidence (checked : Incidence gluing) {first last : Fin vertexCount}
    (original : PathEndpoints OrientedEdge.start OrientedEdge.finish owner.boundary first last) :
    List.Perm
      ((List.ofFn fun face : Fin faceCount => face).flatMap
        (fun face => [(face, 0), (face, 1), (face, 2), (face, 3)]))
      (((boundaryPath original).readSteps checked.boundaryActive ++ radialCollapsed owner) ++
        checked.radialPairs.flatMap (fun pair => [pair.1, pair.2])) := by
  rw [checked.boundaryPath_occurrences original]
  exact checked.radial_occurrence_permutation

/-- Every checked radial pair retains its two original corners and their opposite directed edges.

The witnesses come from the same original inverse occurrence table and
bounded internal slot. Equal endpoint labels do not select or identify
occurrences; the two retained orientations supply the reversal law.
-/
theorem radialPairs_corners (checked : Incidence gluing)
    (pair : (Fin faceCount × Fin 4) × (Fin faceCount × Fin 4)) (member : pair ∈ checked.radialPairs) :
    ∃ first last : Corner owner, pair.1 = first.radialSide ∧ pair.2 = last.radialSide ∧
      last.edge = first.edge.reverse := by
  obtain ⟨entry, retained, same⟩ := Map.mem_map.mp member
  cases same
  rcases entry with ⟨first, last⟩
  refine ⟨checked.corner first, checked.corner last, rfl, rfl, ?_⟩
  rewrite [checked.corner_edge, checked.corner_edge]
  have shape := Slot.internalPairs_shape first last retained
  cases first with
  | boundary index => exact shape.elim
  | interior index reversed =>
      cases reversed with
      | true => exact shape.elim
      | false =>
          cases shape
          exact Slot.opposite_edge index false

end Incidence

end Purelib.Topology.Surface.Triangulation

public section

namespace Purelib.Topology.Surface.Triangulation.Incidence

open Purelib.Topology.Polygon
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- Read the original corner occurrence of one bounded original boundary-bank slot. -/
@[expose] def boundaryCorner (checked : Incidence gluing) (index : Fin owner.boundary.length) : Corner owner :=
  checked.corner (.boundary index)

/-- Read both distinct original corner orientations of the same bounded internal cell. -/
@[expose] def internalCornerPair (checked : Incidence gluing) (index : Fin owner.internalEdges.length) :
    Corner owner × Corner owner :=
  (checked.corner (.interior index false), checked.corner (.interior index true))

/-- Enumerate actual boundary corners in the unchanged original boundary-bank order. -/
@[expose] def boundaryCorners (checked : Incidence gluing) : List (Corner owner) :=
  (Slot.boundaryOccurrences owner).map checked.corner

/-- Enumerate both separately indexed orientations of every original internal cell in bank order. -/
@[expose] def internalCornerPairs (checked : Incidence gluing) : List (Corner owner × Corner owner) :=
  (Slot.internalPairs owner).map (fun pair => (checked.corner pair.1, checked.corner pair.2))

/-- Boundary enumeration reads exactly the original bounded boundary-corner constructor. -/
theorem boundaryCorners_original (checked : Incidence gluing) :
    checked.boundaryCorners = List.ofFn checked.boundaryCorner :=
  OfFn.Basic.map_ofFn (function := fun index => Slot.boundary index) (transform := checked.corner)

/-- Internal enumeration retains the same bounded cell and its independently retained two orientations. -/
theorem internalCornerPairs_original (checked : Incidence gluing) :
    checked.internalCornerPairs = List.ofFn checked.internalCornerPair :=
  OfFn.Basic.map_ofFn (function := fun index => (Slot.interior index false, Slot.interior index true))
    (transform := fun pair => (checked.corner pair.1, checked.corner pair.2))

/-- The original forward incidence table recovers the same bounded boundary slot. -/
theorem boundaryCorner_slot (checked : Incidence gluing) (index : Fin owner.boundary.length) :
    checked.slot (checked.boundaryCorner index) = .boundary index := checked.slot_corner _

/-- Both original table readings recover their same bounded internal cell and distinct orientation bits. -/
theorem internalCornerPair_slots (checked : Incidence gluing) (index : Fin owner.internalEdges.length) :
    checked.slot (checked.internalCornerPair index).1 = .interior index false ∧
      checked.slot (checked.internalCornerPair index).2 = .interior index true :=
  ⟨checked.slot_corner _, checked.slot_corner _⟩

/-- The original boundary corner keeps the same oriented edge at the same raw boundary-bank index. -/
theorem boundaryCorner_edge (checked : Incidence gluing) (index : Fin owner.boundary.length) :
    (checked.boundaryCorner index).edge = owner.boundary[index.val]'index.isLt :=
  checked.corner_edge (.boundary index)

/-- The original slot cache classifies an actual retained internal corner pair without searching its word. -/
private theorem internalCornerPair_shape (checked : Incidence gluing) (pair : Corner owner × Corner owner)
    (member : pair ∈ checked.internalCornerPairs) :
    match checked.slot pair.1 with
    | .boundary _ => False
    | .interior index false => checked.internalCornerPair index = pair
    | .interior _ true => False := by
  rewrite [checked.internalCornerPairs_original] at member
  obtain ⟨index, same⟩ := OfFn.Basic.mem_ofFn.mp member
  cases same
  rewrite [(checked.internalCornerPair_slots index).1]
  rfl

/-- Adopt an actual internal pair's original bounded edge index from the same retained slot cache.

The pair remains an indexed occurrence of the original incidence word.
Its cached first slot determines the bounded internal edge directly;
the certificate retains both original corners in their false/true order.
No list search, edge relabelling or new incidence table is constructed.
-/
def internalCornerPairIndex (checked : Incidence gluing) (pair : Corner owner × Corner owner)
    (member : pair ∈ checked.internalCornerPairs) :
    { index : Fin owner.internalEdges.length // checked.internalCornerPair index = pair } :=
  match actual : checked.slot pair.1 with
  | .boundary _ => False.elim (by
      have shape := internalCornerPair_shape checked pair member
      rewrite [actual] at shape
      exact shape)
  | .interior index false => ⟨index, by
      have shape := internalCornerPair_shape checked pair member
      rewrite [actual] at shape
      exact shape⟩
  | .interior _ true => False.elim (by
      have shape := internalCornerPair_shape checked pair member
      rewrite [actual] at shape
      exact shape)

/-- Both internal corners keep the original internal edge and its reverse without merging equal endpoint labels. -/
theorem internalCornerPair_edges (checked : Incidence gluing) (index : Fin owner.internalEdges.length) :
    (checked.internalCornerPair index).1.edge = owner.internalEdges[index.val]'index.isLt ∧
      (checked.internalCornerPair index).2.edge = (owner.internalEdges[index.val]'index.isLt).reverse :=
  ⟨checked.corner_edge (.interior index false), checked.corner_edge (.interior index true)⟩

/-- The same two retained internal occurrences have genuinely opposite oriented edge readbacks. -/
theorem internalCornerPair_opposite (checked : Incidence gluing) (index : Fin owner.internalEdges.length) :
    (checked.internalCornerPair index).2.edge = (checked.internalCornerPair index).1.edge.reverse :=
  (checked.internalCornerPair_edges index).2.trans
    (congrArg Stokes.OrientedEdge.reverse (checked.internalCornerPair_edges index).1.symm)

/-- Opposite internal occurrences remain distinct corners even in the presence of parallel endpoint labels. -/
theorem internalCornerPair_distinct (checked : Incidence gluing) (index : Fin owner.internalEdges.length) :
    (checked.internalCornerPair index).1 ≠ (checked.internalCornerPair index).2 := by
  intro same
  have slots := (checked.internalCornerPair_slots index).1.symm.trans
    ((congrArg checked.slot same).trans (checked.internalCornerPair_slots index).2)
  cases slots

/-- The original face blocks permute into boundary corners followed by both original internal orientations.

Only the checked original forward/backward incidence tables determine the
occurrences. Raw boundary-bank order and each internal cell's false/true
order remain unchanged; equal endpoint labels do not identify corners.
-/
theorem corner_occurrence_permutation (checked : Incidence gluing) :
    List.Perm (Corner.faceBlocks owner)
      (checked.boundaryCorners ++ checked.internalCornerPairs.flatMap (fun pair => [pair.1, pair.2])) := by
  have pairs : ∀ entries : List (Slot owner × Slot owner),
      (entries.flatMap (fun pair => [pair.1, pair.2])).map checked.corner =
        (entries.map (fun pair => (checked.corner pair.1, checked.corner pair.2))).flatMap
          (fun pair => [pair.1, pair.2]) := by
    intro entries
    induction entries with
    | nil => rfl
    | cons pair remaining retained =>
        exact congrArg (List.cons (checked.corner pair.1))
          (congrArg (List.cons (checked.corner pair.2)) retained)
  have original := Permutation.map checked.corner checked.occurrence_permutation
  rewrite [checked.faceOccurrences_corners, Map.map_append, pairs] at original
  exact (Permutation.symm (Corner.enumeration_faceBlocks owner)).trans original

end Purelib.Topology.Surface.Triangulation.Incidence

end
