module
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding

import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Embedding.Support
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Intersection.Facet
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Geometry.Surfaces.Implicit.Mesh.Partition
import Purelib.Geometry.Surfaces.Implicit.Mesh.Matching.Mates

/-! # Uniqueness of original directed section edge occurrences -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.Transposition
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index exists_unshared facet_cell_eq vertices)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}

/-- Equal original mesh vertices read the same exact original root key. -/
private theorem sourceKey_eq_of_vertex_eq (mesh : SectionMesh proposal) (first last : Corner mesh.owner)
    (vertex : first.vertex = last.vertex) :
    prepared.flat.source first.face first.position = prepared.flat.source last.face last.position :=
  (MeshProposal.sameKey_eq (mesh.corner_key first)).symm.trans
    ((congrArg proposal.keys vertex).trans (MeshProposal.sameKey_eq (mesh.corner_key last)))

/-- Equal directed mesh edges read the same two actual original root keys. -/
private theorem sourceKeys_eq_of_directedEdge_eq (mesh : SectionMesh proposal)
    (first last : Corner mesh.owner) (same : first.edge = last.edge) :
    prepared.flat.source first.face first.position = prepared.flat.source last.face last.position ∧
    prepared.flat.source first.face (Corner.nextPosition first.position) =
      prepared.flat.source last.face (Corner.nextPosition last.position) :=
  ⟨sourceKey_eq_of_vertex_eq mesh first last (congrArg Stokes.OrientedEdge.start same),
    sourceKey_eq_of_vertex_eq mesh first.next last.next (congrArg Stokes.OrientedEdge.finish same)⟩

/-- Reversed mesh edges read the same two actual original root keys in reverse order. -/
private theorem sourceKeys_eq_of_reverse (mesh : SectionMesh proposal)
    (first last : Corner mesh.owner) (reverse : last.edge = first.edge.reverse) :
    prepared.flat.source first.face first.position =
      prepared.flat.source last.face (Corner.nextPosition last.position) ∧
    prepared.flat.source first.face (Corner.nextPosition first.position) =
      prepared.flat.source last.face last.position :=
  ⟨sourceKey_eq_of_vertex_eq mesh first last.next (congrArg Stokes.OrientedEdge.finish reverse).symm,
    sourceKey_eq_of_vertex_eq mesh first.next last (congrArg Stokes.OrientedEdge.start reverse).symm⟩

/-- Read a global occurrence in its certified original packed cell. -/
private def locatedIn (face : Fin prepared.flat.faceCount) (cell : Index input.partition)
    (same : (prepared.flat.locate face).1 = cell) :
    { localFace : Fin (prepared.inventories.get cell).faceCount //
      prepared.flat.source face = (prepared.inventories.get cell).keys localFace ∧
      face.val = (prepared.flat.blocks.take cell.val).flatten.length + localFace.val } :=
  same ▸ (prepared.flat.locate face).2

/-- Two equal directed edges of one packed tetrahedron use the same original mesh occurrence. -/
public theorem directedEdge_eq_of_same_cell (mesh : SectionMesh proposal) (first last : Corner mesh.owner)
    (same : first.edge = last.edge)
    (cell : (prepared.flat.locate first.face).1 = (prepared.flat.locate last.face).1) : first = last := by
  have keys := sourceKeys_eq_of_directedEdge_eq mesh first last same
  let firstCell := (prepared.flat.locate first.face).1
  let firstFace := (prepared.flat.locate first.face).2
  let lastFace := locatedIn last.face firstCell cell.symm
  have localKeys (a b : Fin 3) (equal : prepared.flat.source first.face a = prepared.flat.source last.face b) :
      (prepared.inventories.get firstCell).keys firstFace.val a =
        (prepared.inventories.get firstCell).keys lastFace.val b :=
    (congrFun firstFace.property.1 a).symm.trans (equal.trans (congrFun lastFace.property.1 b))
  have unique :
      ∀ (a b : Fin (prepared.inventories.get firstCell).faceCount) (i j : Fin 3),
        (prepared.inventories.get firstCell).keys a i = (prepared.inventories.get firstCell).keys b j →
        (prepared.inventories.get firstCell).keys a (Corner.nextPosition i) =
          (prepared.inventories.get firstCell).keys b (Corner.nextPosition j) → a = b ∧ i = j := by
    rw [prepared.inventories_eq]
    exact prepared.samples.sectionInventories_directedKeys_injective prepared.proper prepared.sections
      prepared.inspection.readings prepared.sectionsReady firstCell
  have occurrence := unique firstFace.val lastFace.val first.position last.position
    (localKeys _ _ keys.1) (localKeys _ _ keys.2)
  apply Corner.ext _ occurrence.2
  apply Fin.ext
  exact firstFace.property.2.trans ((congrArg
    (fun localFace => (prepared.flat.blocks.take firstCell.val).flatten.length + localFace.val)
      occurrence.1).trans lastFace.property.2.symm)

/-- A reversed occurrence in the same original tetrahedron forces four ambient endpoints. -/
public theorem four_ambient_of_reverse_in_same_cell (mesh : SectionMesh proposal)
    (first last : Corner mesh.owner) (reverse : last.edge = first.edge.reverse)
    (cell : (prepared.flat.locate first.face).1 = (prepared.flat.locate last.face).1) :
    (prepared.flat.source first.face first.position).val.start ≠
      (prepared.flat.source first.face (Corner.nextPosition first.position)).val.start ∧
    (prepared.flat.source first.face first.position).val.finish ≠
      (prepared.flat.source first.face (Corner.nextPosition first.position)).val.finish := by
  have keys := sourceKeys_eq_of_reverse mesh first last reverse
  let firstCell := (prepared.flat.locate first.face).1
  let firstFace := (prepared.flat.locate first.face).2
  let lastFace := locatedIn last.face firstCell cell.symm
  let inventory := prepared.inventories.get firstCell
  have readFirst := firstFace.property.1
  have readLast := lastFace.property.1
  have localKeys (a b : Fin 3) (equal : prepared.flat.source first.face a = prepared.flat.source last.face b) :
      inventory.keys firstFace.val a = inventory.keys lastFace.val b :=
    (congrFun readFirst a).symm.trans (equal.trans (congrFun readLast b))
  have reversed :
      ∀ (a b : Fin inventory.faceCount) (i j : Fin 3),
        inventory.keys a i = inventory.keys b (Corner.nextPosition j) →
        inventory.keys a (Corner.nextPosition i) = inventory.keys b j →
        (inventory.keys a i).val.start ≠ (inventory.keys a (Corner.nextPosition i)).val.start ∧
        (inventory.keys a i).val.finish ≠ (inventory.keys a (Corner.nextPosition i)).val.finish := by
    dsimp only [inventory]
    rw [prepared.inventories_eq]
    exact prepared.samples.sectionInventories_reversedKeys_four prepared.proper prepared.sections
      prepared.inspection.readings prepared.sectionsReady firstCell
  rw [congrFun readFirst first.position, congrFun readFirst (Corner.nextPosition first.position)]
  exact reversed firstFace.val lastFace.val first.position last.position (localKeys _ _ keys.1) (localKeys _ _ keys.2)

/-- The actual midpoint of a section edge, lifted in its original cached face occurrence. -/
private def edgeMiddle (mesh : SectionMesh proposal) (edge : Corner mesh.owner) :
    FaceLift prepared edge.face (edgeWeights edge.position (1 / 2)) :=
  prepared.liftFace edge.face (edgeWeights edge.position (1 / 2))
    (edgeWeights_nonnegative edge.position _ (by decide) (by decide)) (edgeWeights_total edge.position _)

/-- The midpoint retains the original packed tetrahedron of the selected section face. -/
private theorem edgeMiddle_cell (mesh : SectionMesh proposal) (edge : Corner mesh.owner) :
    (edgeMiddle mesh edge).cell = (prepared.flat.locate edge.face).1 :=
  prepared.liftFace_cell _ _ _ _

/-- Four distinct section root endpoints force every original ambient midpoint weight to be positive. -/
private theorem edgeMiddle_active (mesh : SectionMesh proposal) (edge : Corner mesh.owner)
    (distinctStarts : (prepared.flat.source edge.face edge.position).val.start ≠
      (prepared.flat.source edge.face (Corner.nextPosition edge.position)).val.start)
    (distinctEnds : (prepared.flat.source edge.face edge.position).val.finish ≠
      (prepared.flat.source edge.face (Corner.nextPosition edge.position)).val.finish)
    (slot : Fin 4) : 0 < (edgeMiddle mesh edge).point.weight slot := by
  let first := edge.position
  let last := Corner.nextPosition first
  let middle := edgeMiddle mesh edge
  let values := prepared.samples.values.get
  let ambient := prepared.ambient.proposal.corner middle.cell
  have positiveFirst : 0 < edgeWeights first (1 / 2) first := by
    rw [edgeWeights_apply, ite_eq_left rfl, ite_eq_right (Corner.next_position_ne first).symm, add_zero]
    decide +kernel
  have positiveLast : 0 < edgeWeights first (1 / 2) last := by
    rw [edgeWeights_apply, ite_eq_right (Corner.next_position_ne first), ite_eq_left rfl, zero_add]
    decide +kernel
  obtain ⟨a, b, firstStart, firstEnd, activeA, activeB⟩ := middle.activeKey_endpoints first positiveFirst
  obtain ⟨c, d, lastStart, lastEnd, activeC, activeD⟩ := middle.activeKey_endpoints last positiveLast
  have starts : a ≠ c := fun same => distinctStarts
    ((congrArg (fun key => key.val.start) (middle.sectionKey_eq first)).symm.trans
      (firstStart.trans ((congrArg ambient same).trans
        (lastStart.symm.trans (congrArg (fun key => key.val.start) (middle.sectionKey_eq last))))))
  have ends : b ≠ d := fun same => distinctEnds
    ((congrArg (fun key => key.val.finish) (middle.sectionKey_eq first)).symm.trans
      (firstEnd.trans ((congrArg ambient same).trans
        (lastEnd.symm.trans (congrArg (fun key => key.val.finish) (middle.sectionKey_eq last))))))
  have opposed {i j : Fin 3} {negative positive : Fin 4}
      (left : (middle.sectionKey i).val.start = ambient negative)
      (right : (middle.sectionKey j).val.finish = ambient positive) : negative ≠ positive := by
    intro equal
    have reads := left.trans ((congrArg ambient equal).trans right.symm)
    exact (middle.sectionKey i).property.1.2
      (Eq.mp (congrArg (fun index => 0 ≤ values index) reads.symm) (middle.sectionKey j).property.2.le)
  have all := (by decide +kernel : ∀ slot a b c d : Fin 4,
    a ≠ c → b ≠ d → a ≠ b → a ≠ d → c ≠ b → c ≠ d →
    slot = a ∨ slot = b ∨ slot = c ∨ slot = d) slot a b c d starts ends
    (opposed firstStart firstEnd) (opposed firstStart lastEnd)
    (opposed lastStart firstEnd) (opposed lastStart lastEnd)
  rcases all with rfl | rfl | rfl | rfl
  · exact activeA
  · exact activeB
  · exact activeC
  · exact activeD

/-- A directed section edge whose roots use four distinct ambient vertices has one original occurrence.

The coincident midpoint has positive weight at all four original
vertices. Its checked common ambient face therefore forces any matching
directed occurrence into the same packed tetrahedron. The original
inventory identifies its exact triangle and cyclic slot.
-/
public theorem directedEdge_eq_of_four_ambient (mesh : SectionMesh proposal)
    (first last : Corner mesh.owner) (same : first.edge = last.edge)
    (distinctStarts : (prepared.flat.source first.face first.position).val.start ≠
      (prepared.flat.source first.face (Corner.nextPosition first.position)).val.start)
    (distinctEnds : (prepared.flat.source first.face first.position).val.finish ≠
      (prepared.flat.source first.face (Corner.nextPosition first.position)).val.finish) : first = last := by
  let left := edgeMiddle mesh first
  let right := edgeMiddle mesh last
  have keys := sourceKeys_eq_of_directedEdge_eq mesh first last same
  have midpoints : prepared.linearPosition first.face (edgeWeights first.position (1 / 2)) =
      prepared.linearPosition last.face (edgeWeights last.position (1 / 2)) := by
    rw [prepared.linearPosition_edge, prepared.linearPosition_edge, keys.1, keys.2]
  apply directedEdge_eq_of_same_cell mesh first last same
  by_cases cells : left.cell = right.cell
  · exact (edgeMiddle_cell mesh first).symm.trans (cells.trans (edgeMiddle_cell mesh last))
  · let checked := prepared.checkedFaces left.cell right.cell
    obtain ⟨missing, outside⟩ := exists_unshared prepared.proper cells checked
    have coincident := left.packedPosition_eq.trans (midpoints.trans right.packedPosition_eq.symm)
    exact ((edgeMiddle_active mesh first distinctStarts distinctEnds missing).ne'
      (checked.firstWeight_eq_zero coincident missing outside)).elim

/-- The two original section roots of an actual directed mesh edge. -/
private abbrev edgeRoots (mesh : SectionMesh proposal) (edge : Corner mesh.owner) :=
    (prepared.flat.source edge.face edge.position,
      prepared.flat.source edge.face (Corner.nextPosition edge.position))

/-- An ambient index occurs in the endpoint bank of one actual section edge. -/
private abbrev IsEndpoint (mesh : SectionMesh proposal) (edge : Corner mesh.owner)
    (vertex : Fin prepared.ambient.proposal.count) : Prop :=
  vertex = (edgeRoots mesh edge).1.val.start ∨ vertex = (edgeRoots mesh edge).1.val.finish ∨
  vertex = (edgeRoots mesh edge).2.val.start ∨ vertex = (edgeRoots mesh edge).2.val.finish

/-- Place an original ambient vertex at one slot of a retained permutation. -/
private def place (order : Bijection 4 4) (slot vertex : Fin 4) : Bijection 4 4 :=
  Bijection.comp order (transposition slot (order.backward vertex))

/-- The chosen place reads the supplied original ambient vertex. -/
private theorem place_selected (order : Bijection 4 4) (slot vertex : Fin 4) :
    (place order slot vertex).forward slot = vertex := by
  unfold place
  rw [Bijection.comp_forward, transposition_forward, swapIndices_left, order.forward_backward]

/-- Other retained positions stay fixed when their selected values differ from the moved value. -/
private theorem place_other (order : Bijection 4 4) (slot vertex other : Fin 4)
    (different : other ≠ slot) (differentValue : order.forward other ≠ vertex) :
    (place order slot vertex).forward other = order.forward other := by
  have notSource : other ≠ order.backward vertex := fun same => differentValue
    ((congrArg order.forward same).trans (order.forward_backward vertex))
  unfold place
  rw [Bijection.comp_forward, transposition_forward, swapIndices_of_ne different notSource]

/-- Three distinct original local vertices can be put in the first three slots in the given order. -/
private theorem facet_order (a b c : Fin 4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ order : Bijection 4 4, order.forward 0 = a ∧ order.forward 1 = b ∧ order.forward 2 = c := by
  let first := place (Bijection.identity 4) 0 a
  let second := place first 1 b
  let third := place second 2 c
  have atFirst : first.forward 0 = a := place_selected _ _ _
  have atSecond : second.forward 1 = b := place_selected _ _ _
  have stableFirst : second.forward 0 = a :=
    (place_other first 1 b 0 (by decide) (fun equal => ab (atFirst.symm.trans equal))).trans atFirst
  exact ⟨third,
    (place_other second 2 c 0 (by decide) (fun equal => ac (stableFirst.symm.trans equal))).trans stableFirst,
    (place_other second 2 c 1 (by decide) (fun equal => bc (atSecond.symm.trans equal))).trans atSecond,
    place_selected _ _ _⟩

/-- Each label of an actual section edge reads an original local vertex of the edge's packed cell. -/
private theorem originalVertex_of_endpoint (mesh : SectionMesh proposal) (edge : Corner mesh.owner)
    (vertex : Fin prepared.ambient.proposal.count) (member : IsEndpoint mesh edge vertex) :
    ∃ slot, prepared.ambient.proposal.corner (prepared.flat.locate edge.face).1 slot = vertex := by
  obtain ⟨a, b, aStart, aEnd⟩ := prepared.sourceKey_endpoints edge.face edge.position
  obtain ⟨c, d, bStart, bEnd⟩ := prepared.sourceKey_endpoints edge.face (Corner.nextPosition edge.position)
  rcases member with first | last | nextFirst | nextLast
  · exact ⟨a, aStart.symm.trans first.symm⟩
  · exact ⟨b, aEnd.symm.trans last.symm⟩
  · exact ⟨c, bStart.symm.trans nextFirst.symm⟩
  · exact ⟨d, bEnd.symm.trans nextLast.symm⟩

/-- Three common labels identify the same ordered facet of this actual edge's packed tetrahedron. -/
private theorem originalFacet_of_endpoints (mesh : SectionMesh proposal) (edge : Corner mesh.owner)
    (a b c : Fin prepared.ambient.proposal.count) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (aOwn : IsEndpoint mesh edge a) (bOwn : IsEndpoint mesh edge b) (cOwn : IsEndpoint mesh edge c) :
    let cell := (prepared.flat.locate edge.face).1
    let position := prepared.ambient.proposal.positions
    ∃ order : Bijection 4 4,
      vertices input.partition cell (order.forward 0) = position a ∧
      vertices input.partition cell (order.forward 1) = position b ∧
      vertices input.partition cell (order.forward 2) = position c := by
  let cell := (prepared.flat.locate edge.face).1
  let position := prepared.ambient.proposal.positions
  let ambient := prepared.ambient.proposal.corner cell
  obtain ⟨i, ownA⟩ := originalVertex_of_endpoint mesh edge a aOwn
  obtain ⟨j, ownB⟩ := originalVertex_of_endpoint mesh edge b bOwn
  obtain ⟨k, ownC⟩ := originalVertex_of_endpoint mesh edge c cOwn
  have different {i j : Fin 4} {a b : Fin prepared.ambient.proposal.count}
      (first : ambient i = a) (last : ambient j = b) (distinct : a ≠ b) : i ≠ j := fun same =>
    distinct (first.symm.trans ((congrArg ambient same).trans last))
  obtain ⟨order, first, second, third⟩ := facet_order i j k
    (different ownA ownB ab) (different ownA ownC ac) (different ownB ownC bc)
  have physical {slot vertex : Fin 4} {label : Fin prepared.ambient.proposal.count}
      (selected : order.forward slot = vertex) (owned : ambient vertex = label) :
      vertices input.partition cell (order.forward slot) = position label :=
    (congrArg (vertices input.partition cell) selected).trans
      ((prepared.ambient.vertex_eq cell vertex).symm.trans (congrArg position owned))
  exact ⟨order, physical first ownA, physical second ownB, physical third ownC⟩

/-- A strict negative root endpoint never equals a strict positive root endpoint. -/
private theorem root_start_ne_finish {values : Fin prepared.ambient.proposal.count → Rational}
    (first last : EdgeRoot values) : first.val.start ≠ last.val.finish := by
  intro same
  exact first.property.1.2 ((congrArg values same).symm ▸ last.property.2.le)

/-- The actual section roots of a directed mesh edge differ because its original face has distinct vertices. -/
private theorem distinct_roots (mesh : SectionMesh proposal) (edge : Corner mesh.owner) :
    (edgeRoots mesh edge).1 ≠ (edgeRoots mesh edge).2 := by
  intro same
  exact Corner.edge_nonloop mesh.manifold.incidence.distinctFaces edge
    (mesh.vertex_of_equal_keys edge edge.next
      ⟨congrArg (fun key => key.val.start) same, congrArg (fun key => key.val.finish) same⟩)

/-- A section edge with a repeated sign endpoint has exactly three distinct original ambient endpoints. -/
private theorem three_labels (mesh : SectionMesh proposal) (edge : Corner mesh.owner)
    (repeated : (edgeRoots mesh edge).1.val.start = (edgeRoots mesh edge).2.val.start ∨
      (edgeRoots mesh edge).1.val.finish = (edgeRoots mesh edge).2.val.finish) :
    ∃ a b c : Fin prepared.ambient.proposal.count, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      IsEndpoint mesh edge a ∧ IsEndpoint mesh edge b ∧ IsEndpoint mesh edge c := by
  let roots := edgeRoots mesh edge
  rcases repeated with starts | finishes
  · have ends : roots.1.val.finish ≠ roots.2.val.finish := fun same =>
      distinct_roots mesh edge (MeshProposal.sameKey_eq ⟨starts, same⟩)
    exact ⟨roots.1.val.start, roots.1.val.finish, roots.2.val.finish,
      root_start_ne_finish roots.1 roots.1, root_start_ne_finish roots.1 roots.2, ends,
      .inl rfl, .inr (.inl rfl), .inr (.inr (.inr rfl))⟩
  · have starts : roots.1.val.start ≠ roots.2.val.start := fun same =>
      distinct_roots mesh edge (MeshProposal.sameKey_eq ⟨same, finishes⟩)
    exact ⟨roots.1.val.start, roots.1.val.finish, roots.2.val.start,
      root_start_ne_finish roots.1 roots.1, starts, fun same => root_start_ne_finish roots.2 roots.1 same.symm,
      .inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl))⟩

/-- Directed original mesh edges identify their original section occurrence.

A four-vertex diagonal belongs to one packed tetrahedron. At a
three-vertex perimeter edge, the actual mate occupies the opposite
cell, and the checked common facet has at most those two owners.
-/
public theorem directedEdge_injective (mesh : SectionMesh proposal) (first last : Corner mesh.owner)
    (same : first.edge = last.edge) : first = last := by
  let roots := edgeRoots mesh first
  by_cases repeated : roots.1.val.start = roots.2.val.start ∨ roots.1.val.finish = roots.2.val.finish
  · let firstCell := (prepared.flat.locate first.face).1
    let lastCell := (prepared.flat.locate last.face).1
    obtain ⟨mate, matched⟩ := mesh.closedMate first
    let mateCell := (prepared.flat.locate mate.face).1
    have reversed := mesh.manifold.incidence.mate_edge first mate matched
    have distinctMate : firstCell ≠ mateCell := fun cell =>
      let four := four_ambient_of_reverse_in_same_cell mesh first mate reversed cell
      repeated.elim four.1 four.2
    have equalKeys := sourceKeys_eq_of_directedEdge_eq mesh first last same
    have reverseKeys := sourceKeys_eq_of_reverse mesh first mate reversed
    have onLast (vertex : Fin prepared.ambient.proposal.count) (member : IsEndpoint mesh first vertex) :
        IsEndpoint mesh last vertex := by
      unfold IsEndpoint edgeRoots at member
      rw [equalKeys.1, equalKeys.2] at member
      exact member
    have onMate (vertex : Fin prepared.ambient.proposal.count) (member : IsEndpoint mesh first vertex) :
        IsEndpoint mesh mate vertex := by
      unfold IsEndpoint edgeRoots at member
      rw [reverseKeys.1, reverseKeys.2] at member
      rcases member with a | b | c | d
      · exact .inr (.inr (.inl a))
      · exact .inr (.inr (.inr b))
      · exact .inl c
      · exact .inr (.inl d)
    obtain ⟨a, b, c, ab, ac, bc, aOwn, bOwn, cOwn⟩ := three_labels mesh first repeated
    obtain ⟨firstOrder, firstA, firstB, firstC⟩ := originalFacet_of_endpoints mesh first a b c ab ac bc
      aOwn bOwn cOwn
    obtain ⟨mateOrder, mateA, mateB, mateC⟩ := originalFacet_of_endpoints mesh mate a b c ab ac bc
      (onMate a aOwn) (onMate b bOwn) (onMate c cOwn)
    obtain ⟨lastOrder, lastA, lastB, lastC⟩ := originalFacet_of_endpoints mesh last a b c ab ac bc
      (onLast a aOwn) (onLast b bOwn) (onLast c cOwn)
    have cases : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide +kernel
    have firstMate (slot : Fin 3) :
        vertices input.partition firstCell (firstOrder.forward slot.castSucc) =
          vertices input.partition mateCell (mateOrder.forward slot.castSucc) := by
      rcases cases slot with rfl | rfl | rfl
      · exact firstA.trans mateA.symm
      · exact firstB.trans mateB.symm
      · exact firstC.trans mateC.symm
    have firstLast (slot : Fin 3) :
        vertices input.partition firstCell (firstOrder.forward slot.castSucc) =
          vertices input.partition lastCell (lastOrder.forward slot.castSucc) := by
      rcases cases slot with rfl | rfl | rfl
      · exact firstA.trans lastA.symm
      · exact firstB.trans lastB.symm
      · exact firstC.trans lastC.symm
    rcases facet_cell_eq prepared.proper prepared.checkedFaces firstOrder mateOrder lastOrder
      firstMate firstLast distinctMate with sameFirst | sameMate
    · exact directedEdge_eq_of_same_cell mesh first last same sameFirst.symm
    · have reverseLast := reversed.trans (congrArg Stokes.OrientedEdge.reverse same)
      have four := four_ambient_of_reverse_in_same_cell mesh last mate reverseLast sameMate
      rw [← equalKeys.1, ← equalKeys.2] at four
      exact (repeated.elim four.1 four.2).elim
  · exact directedEdge_eq_of_four_ambient mesh first last same
      (fun starts => repeated (.inl starts)) (fun ends => repeated (.inr ends))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
