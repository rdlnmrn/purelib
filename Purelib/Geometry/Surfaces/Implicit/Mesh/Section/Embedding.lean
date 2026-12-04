module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Geometric separation of the original linear section vertices

Each indexed section vertex comes from the strict interior of a retained
ambient edge. At a shared point, the checked original tetrahedra agree
on all active barycentric weights and match their original vertices.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Fin (divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index vertices vertices_mkDivMod)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetrahedronFiber
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}

section Edge

variable {ambientCount : Nat} {values : Fin ambientCount → Rational}

/-- A strict signed edge key cannot use one ambient vertex twice. -/
private theorem start_ne_finish (key : EdgeRoot values) : key.val.start ≠ key.val.finish := by
  intro same
  have positive := key.property.2
  rw [← same] at positive
  exact key.property.1.2 positive.le

/-- Read a key's original clock in the local coordinates of its two endpoints. -/
private def edgePoint (key : EdgeRoot values) (first last : Fin 4) (distinct : first ≠ last) : Barycentric :=
  let labels : Fin 4 → Bool := fun index => decide (index = last)
  let edge := TetrahedronFiber.ofEdge (labels := labels) first last (decide_eq_false distinct) (decide_eq_true rfl)
  edge.atTime key.clock key.clock_inside.1.le key.clock_inside.2.le

/-- The local edge point has just the two original clock weights. -/
private theorem edgePoint_weight (key : EdgeRoot values) (first last : Fin 4) (distinct : first ≠ last)
    (slot : Fin 4) :
    (edgePoint key first last distinct).weight slot =
      (if slot = first then 1 - key.clock else 0) + (if slot = last then key.clock else 0) :=
  TetrahedronFiber.ofEdge_atTime_weight
    (labels := fun index => decide (index = last)) first last (decide_eq_false distinct) (decide_eq_true rfl)
    key.clock key.clock_inside.1.le key.clock_inside.2.le slot

/-- The first local endpoint has positive weight at the key's strict clock. -/
private theorem edgePoint_first (key : EdgeRoot values) (first last : Fin 4) (distinct : first ≠ last) :
    0 < (edgePoint key first last distinct).weight first := by
  rw [edgePoint_weight, ite_eq_left rfl, ite_eq_right distinct, add_zero]
  exact Arithmetic.sub_pos_direct key.clock_inside.2

/-- The last local endpoint has positive weight at the key's strict clock. -/
private theorem edgePoint_last (key : EdgeRoot values) (first last : Fin 4) (distinct : first ≠ last) :
    0 < (edgePoint key first last distinct).weight last := by
  rw [edgePoint_weight, ite_eq_right (Ne.symm distinct), ite_eq_left rfl, zero_add]
  exact key.clock_inside.1

/-- An active local weight identifies one of the original key endpoints. -/
private theorem edgePoint_active (key : EdgeRoot values) (first last : Fin 4) (distinct : first ≠ last)
    (slot : Fin 4) (active : (edgePoint key first last distinct).weight slot ≠ 0) :
    slot = first ∨ slot = last := by
  by_cases atFirst : slot = first
  · exact Or.inl atFirst
  by_cases atLast : slot = last
  · exact Or.inr atLast
  rw [edgePoint_weight, ite_eq_right atFirst, ite_eq_right atLast, add_zero] at active
  exact (active rfl).elim

/-- The local barycentric point realizes the key's original directed spatial segment. -/
private theorem edgePoint_position (key : EdgeRoot values) (first last : Fin 4) (distinct : first ≠ last)
    (corners : Fin 4 → Vector3 Rational) :
    (edgePoint key first last distinct).position corners =
      Vector3.add ((corners first).scale (1 - key.clock)) ((corners last).scale key.clock) := by
  let labels : Fin 4 → Bool := fun index => decide (index = last)
  have firstLabel : labels first = false := decide_eq_false distinct
  have lastLabel : labels last = true := decide_eq_true rfl
  let edge := TetrahedronFiber.ofEdge first last firstLabel lastLabel
  have read (projection : Vector3 Rational → Rational) :=
    TetrahedronFiber.ofEdge_affine first last firstLabel lastLabel (fun slot => projection (corners slot))
  have firstPosition : edge.first.position corners = corners first :=
    Vector3.ext (read Vector3.t).1 (read Vector3.r).1 (read Vector3.s).1
  have lastPosition : edge.last.position corners = corners last :=
    Vector3.ext (read Vector3.t).2 (read Vector3.r).2 (read Vector3.s).2
  have position := edge.atTime_position key.clock key.clock_inside.1.le key.clock_inside.2.le corners
  rw [firstPosition, lastPosition] at position
  exact position

end Edge

/-- Each original inventory key has its original start and finish in the same tetrahedron. -/
private theorem inventory_key_endpoints (prepared : Prepared input equation) (cell : Index input.partition) :
    ∀ (face : Fin (prepared.inventories.get cell).faceCount) (slot : Fin 3), ∃ first last : Fin 4,
      ((prepared.inventories.get cell).keys face slot).val.start = prepared.ambient.proposal.corner cell first ∧
        ((prepared.inventories.get cell).keys face slot).val.finish = prepared.ambient.proposal.corner cell last := by
  rw [prepared.inventories_eq]
  exact prepared.samples.sectionInventories_key_endpoints prepared.proper prepared.sections
    prepared.inspection.readings prepared.sectionsReady cell

/-- Every emitted global corner key comes from an actual edge in its original retained row. -/
public theorem sourceKey_endpoints (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (slot : Fin 3) :
    let cell := (prepared.flat.locate face).1
    let key := prepared.flat.source face slot
    ∃ first last : Fin 4,
      key.val.start = prepared.ambient.proposal.corner cell first ∧
        key.val.finish = prepared.ambient.proposal.corner cell last := by
  let located := prepared.flat.locate face
  let cell := located.1
  have key := congrFun located.2.property.1 slot
  change ∃ first last : Fin 4, (prepared.flat.source face slot).val.start =
    prepared.ambient.proposal.corner cell first ∧
    (prepared.flat.source face slot).val.finish = prepared.ambient.proposal.corner cell last
  rw [key]
  exact prepared.inventory_key_endpoints cell located.2.val slot

/-- The packed vertex family reads the original leaf and tetrahedron positions. -/
private theorem vertexBank (cell : Index input.partition) :
    vertices input.partition cell =
      (input.partition.leaves.get (divNat cell)).tetrahedronVertices (modNat cell) :=
  (congrArg (vertices input.partition) (mkDivMod_divNat_modNat cell)).symm.trans
    (vertices_mkDivMod input.partition (divNat cell) (modNat cell))

/-- A local edge-point readback in the same original geometry as its key. -/
private theorem originalPosition (prepared : Prepared input equation) (cell : Index input.partition)
    (key : EdgeRoot prepared.samples.values.get) (first last : Fin 4) (distinct : first ≠ last)
    (starts : key.val.start = prepared.ambient.proposal.corner cell first)
    (ends : key.val.finish = prepared.ambient.proposal.corner cell last) :
    (edgePoint key first last distinct).position (vertices input.partition cell) =
      key.position prepared.ambient.proposal.positions := by
  rw [edgePoint_position, EdgeRoot.position_eq, starts, ends,
    prepared.ambient.vertex_eq cell first, prepared.ambient.vertex_eq cell last]

/-- Coincident original barycentric points carry exactly the same weights in the checked matched order. -/
public theorem commonAmbientWeights (prepared : Prepared input equation)
    (first last : Index input.partition) {left right : Barycentric}
    (same : left.position (vertices input.partition first) = right.position (vertices input.partition last))
    (slot : Fin 4) :
    left.weight slot = right.weight ((prepared.checkedFaces first last).order.forward slot) := by
  let common := prepared.checkedFaces first last
  let child := input.partition.leaves.get (divNat first)
  let proper := input.partition.leaf_proper prepared.proper (List.getElem_mem (divNat first).isLt)
  let reindexed := common.reindexLast right
  have aligned := same.trans (common.reindexLast_position same).symm
  let statement := fun corners : Fin 4 → Vector3 Rational => left.position corners = reindexed.position corners
  have original := Eq.mp (congrArg statement (vertexBank first)) aligned
  exact (child.tetrahedron_weight_unique_of_position_eq proper (modNat first) original slot).trans
    (common.reindexLast_weight right slot)

/-- Each actual section corner has positive weight at exactly its two original sign-changing ambient endpoints. -/
public theorem originalCorner_support (prepared : Prepared input equation) (cell : Index input.partition)
    (face : Fin (prepared.inventories.get cell).faceCount) (slot : Fin 3) :
    let inventory := prepared.inventories.get cell
    let key := inventory.keys face slot
    let corner := inventory.originalCorner face slot
    ∃ first last : Fin 4,
      key.val.start = prepared.ambient.proposal.corner cell first ∧
      key.val.finish = prepared.ambient.proposal.corner cell last ∧
      0 < corner.weight first ∧ 0 < corner.weight last ∧
      (∀ index, corner.weight index ≠ 0 → index = first ∨ index = last) := by
  let inventory := prepared.inventories.get cell
  let key := inventory.keys face slot
  let corner := inventory.originalCorner face slot
  obtain ⟨first, last, starts, ends⟩ := prepared.inventory_key_endpoints cell face slot
  have distinct : first ≠ last := fun same => start_ne_finish key
    (starts.trans ((congrArg (prepared.ambient.proposal.corner cell) same).trans ends.symm))
  let reference := edgePoint key first last distinct
  let toward := fun index => prepared.ambient.proposal.positions (prepared.ambient.proposal.corner cell index)
  have reads (coordinate : Vector3 Rational → Rational) :
      corner.affine (fun index => coordinate (toward index)) =
        corner.affine (fun index => coordinate (vertices input.partition cell index)) :=
    sumFin_congr (fun index => congrArg (fun p => corner.weight index * coordinate p)
      (prepared.ambient.vertex_eq cell index))
  have spatial : corner.position toward = corner.position (vertices input.partition cell) :=
    Vector3.ext (reads Vector3.t) (reads Vector3.r) (reads Vector3.s)
  have same := spatial.symm.trans ((inventory.originalCorner_position face slot).trans
    (originalPosition prepared cell key first last distinct starts ends).symm)
  rw [vertexBank] at same
  let leaf := input.partition.leaves.get (divNat cell)
  let proper := input.partition.leaf_proper prepared.proper (List.getElem_mem (divNat cell).isLt)
  have weight (index : Fin 4) : corner.weight index = reference.weight index :=
    leaf.tetrahedron_weight_unique_of_position_eq proper (modNat cell) same index
  exact ⟨first, last, starts, ends,
    (edgePoint_first key first last distinct).trans_eq (weight first).symm,
    (edgePoint_last key first last distinct).trans_eq (weight last).symm,
    fun index active => edgePoint_active key first last distinct index (fun zero => active ((weight index).trans zero))⟩

/-- The original physical affine corner lies in the checked mesh's root box.

The retained global edge key is read in its own original tetrahedron.
Its exact clock gives actual nonnegative barycentric weights there.
-/
public theorem sourceKey_inside (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount)
    (slot : Fin 3) :
    box.Contains (spatialCoordinate
      ((prepared.flat.source face slot).position prepared.ambient.proposal.positions)) := by
  let cell := (prepared.flat.locate face).1
  let key := prepared.flat.source face slot
  obtain ⟨first, last, starts, ends⟩ := prepared.sourceKey_endpoints face slot
  have distinct : first ≠ last := fun same => start_ne_finish key
    (starts.trans ((congrArg (prepared.ambient.proposal.corner cell) same).trans ends.symm))
  let point := edgePoint key first last distinct
  let leaf := input.partition.leaves.get (divNat cell)
  have same := originalPosition prepared cell key first last distinct starts ends
  rw [vertexBank] at same
  apply (input.partition.leaf_refines (List.get_mem input.partition.leaves (divNat cell))).contains
  change leaf.Contains (spatialCoordinate (key.position prepared.ambient.proposal.positions))
  rw [← same, leaf.tetrahedron_position_eq]
  intro axis
  have reading := spatialCoordinate_assembled (fun direction => point.affine (leaf.tetrahedronCoordinate
    (modNat cell) direction)) axis
  exact reading.symm ▸ leaf.tetrahedron_contains (modNat cell) point axis

/-- Coincident emitted corner positions identify the same directed original edge key. -/
public theorem sourceKey_of_position_eq (prepared : Prepared input equation)
    (firstFace lastFace : Fin prepared.flat.faceCount) (firstSlot lastSlot : Fin 3)
    (same : (prepared.flat.source firstFace firstSlot).position prepared.ambient.proposal.positions =
      (prepared.flat.source lastFace lastSlot).position prepared.ambient.proposal.positions) :
    MeshProposal.SameKey (prepared.flat.source firstFace firstSlot) (prepared.flat.source lastFace lastSlot) := by
  let firstCell := (prepared.flat.locate firstFace).1
  let lastCell := (prepared.flat.locate lastFace).1
  let first := prepared.flat.source firstFace firstSlot
  let last := prepared.flat.source lastFace lastSlot
  obtain ⟨firstStart, firstEnd, firstStarts, firstEnds⟩ := prepared.sourceKey_endpoints firstFace firstSlot
  obtain ⟨lastStart, lastEnd, lastStarts, lastEnds⟩ := prepared.sourceKey_endpoints lastFace lastSlot
  have firstDistinct : firstStart ≠ firstEnd := by
    intro equal
    exact start_ne_finish first (firstStarts.trans
      ((congrArg (prepared.ambient.proposal.corner firstCell) equal).trans firstEnds.symm))
  have lastDistinct : lastStart ≠ lastEnd := by
    intro equal
    exact start_ne_finish last (lastStarts.trans
      ((congrArg (prepared.ambient.proposal.corner lastCell) equal).trans lastEnds.symm))
  let firstPoint := edgePoint first firstStart firstEnd firstDistinct
  let lastPoint := edgePoint last lastStart lastEnd lastDistinct
  let common := prepared.checkedFaces firstCell lastCell
  have coincides : firstPoint.position (vertices input.partition firstCell) =
      lastPoint.position (vertices input.partition lastCell) :=
    (originalPosition prepared firstCell first firstStart firstEnd firstDistinct firstStarts firstEnds).trans
      (same.trans (originalPosition prepared lastCell last lastStart lastEnd lastDistinct lastStarts lastEnds).symm)
  have weights := prepared.commonAmbientWeights firstCell lastCell coincides
  have active (slot : Fin 4) (nonzero : firstPoint.weight slot ≠ 0) :
      prepared.ambient.proposal.corner firstCell slot = last.val.start ∨
        prepared.ambient.proposal.corner firstCell slot = last.val.finish := by
    have matchPosition := common.active_vertex_eq coincides slot nonzero
    have matched := prepared.ambient.unique _ _
      ((prepared.ambient.vertex_eq firstCell slot).trans
        (matchPosition.trans (prepared.ambient.vertex_eq lastCell (common.order.forward slot)).symm))
    have rightActive : lastPoint.weight (common.order.forward slot) ≠ 0 :=
      fun zero => nonzero ((weights slot).trans zero)
    rcases edgePoint_active last lastStart lastEnd lastDistinct (common.order.forward slot) rightActive
      with start | stop
    · exact Or.inl (matched.trans ((congrArg (prepared.ambient.proposal.corner lastCell) start).trans lastStarts.symm))
    · exact Or.inr (matched.trans ((congrArg (prepared.ambient.proposal.corner lastCell) stop).trans lastEnds.symm))
  have start := active firstStart (edgePoint_first first firstStart firstEnd firstDistinct).ne'
  have finish := active firstEnd (edgePoint_last first firstStart firstEnd firstDistinct).ne'
  rw [← firstStarts] at start
  rw [← firstEnds] at finish
  refine ⟨start.resolve_right ?_, finish.resolve_left ?_⟩
  · intro incompatible
    have positive := last.property.2
    rw [← incompatible] at positive
    exact first.property.1.2 positive.le
  · intro incompatible
    have positive := first.property.2
    rw [incompatible] at positive
    exact last.property.1.2 positive.le

/-- Read the original physical linear position of an indexed vertex. -/
public def meshVertexPosition (prepared : Prepared input equation) (proposal : MeshProposal prepared.flat.source)
    (vertex : Fin proposal.vertexCount) : Vector3 Rational :=
  (proposal.keys vertex).position prepared.ambient.proposal.positions

/-- An indexed vertex position reads the actual retained directed edge key. -/
public theorem meshVertexPosition_eq (prepared : Prepared input equation) (proposal : MeshProposal prepared.flat.source)
    (vertex : Fin proposal.vertexCount) :
    prepared.meshVertexPosition proposal vertex =
      (proposal.keys vertex).position prepared.ambient.proposal.positions := (rfl)

/-- An original corner occurrence reads the same point as its indexed vertex. -/
public theorem meshVertexPosition_of_corner (prepared : Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal) (corner : Corner mesh.owner) :
    prepared.meshVertexPosition proposal corner.vertex =
      (prepared.flat.source corner.face corner.position).position prepared.ambient.proposal.positions :=
  mesh.corner_position prepared.ambient.proposal.positions corner

/-- Different vertices in an actual checked mesh have different exact physical positions.

Each vertex has a retained incident corner. Common tetrahedral support
identifies the directed original keys of coincident corners, and the
checked indexed mesh identifies those same vertex labels.
-/
public theorem meshVertexPosition_injective (prepared : Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal) :
    Function.Injective (prepared.meshVertexPosition proposal) := by
  intro first last same
  let a := mesh.locateKey first
  let b := mesh.locateKey last
  have exactA := MeshProposal.sameKey_eq a.property
  have exactB := MeshProposal.sameKey_eq b.property
  change (proposal.keys first).position prepared.ambient.proposal.positions =
    (proposal.keys last).position prepared.ambient.proposal.positions at same
  rw [exactA, exactB] at same
  have keys := prepared.sourceKey_of_position_eq a.val.face b.val.face a.val.position b.val.position same
  have exactKeys := exactA.trans ((MeshProposal.sameKey_eq keys).trans exactB.symm)
  exact mesh.separateKeys first last
    ⟨congrArg (fun key => key.val.start) exactKeys, congrArg (fun key => key.val.finish) exactKeys⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
