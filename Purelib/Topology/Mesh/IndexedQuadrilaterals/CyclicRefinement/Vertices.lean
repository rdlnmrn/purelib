module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Sewing
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Family
import Purelib.Tactic.QuotientFreeOmega

/-! Ordinary vertex-star routes in the same saved outer-refined cyclic
face bank. New outer vertices meet two adjacent fan faces; original outer
and inner vertices retain their original radial and diagonal joins. -/

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement

open Purelib.Data
open Purelib.Data.Fin.Cyclic
open Purelib.Data.List
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.DualWalks (DualWalk)
open Purelib.Topology.Mesh.CornerWalks

variable {count : Nat} {positive : 0 < count} {interior : Nat}

/-- A route in the supplied face bank whose seams retain one fixed vertex. -/
private abbrev VertexWalk {vertices faces : Nat} (table : Fin faces → Stokes.OrientedTriangle vertices)
    (vertex : Fin vertices) (first last : Fin faces) :=
  {path : DualWalk table first last // CornerWalks.DualWalk.AtVertex vertex path}

/-- The consecutive global index of one original row and local face. -/
private def position (index : Fin count) (face : Fin (interior + 2)) :=
  Fin.Family.encode count (fun _ => interior + 2) ⟨index, face⟩

/-- The same bounded front fan face in its original saved row. -/
private def front (index : Fin count) (face : Fin (interior + 1)) :=
  position index face.castSucc

/-- The unchanged second triangle at the end of one actual row. -/
private def back (index : Fin count) := position (interior := interior) index (Fin.last (interior + 1))

/-- The retained outer-chain corner at its original fan coordinate. -/
private def chainVertex (index : Fin count) (coordinate : Fin (interior + 2)) :
    Fin (refinedVertexCount count interior) :=
  if zero : coordinate.val = 0 then
    retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index))
  else if before : coordinate.val < interior + 1 then
    outerMiddle index ⟨interior - coordinate.val, by omega0⟩
  else retainVertex interior (outerIndex index)

/-- The first retained outer-chain corner is the next original outer vertex. -/
private theorem chainVertex_zero (index : Fin count) :
    chainVertex (positive := positive) index (0 : Fin (interior + 2)) =
      retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index)) := by
  unfold chainVertex
  exact dite_eq_left (Fin.val_zero (interior + 2))

/-- The final retained outer-chain corner is the current original outer vertex. -/
private theorem chainVertex_last (index : Fin count) :
    chainVertex (positive := positive) index (Fin.last (interior + 1)) =
      retainVertex interior (outerIndex index) := by
  have nonzero : (Fin.last (interior + 1)).val ≠ 0 := fun same =>
    Nat.succ_ne_zero interior ((Fin.val_last (interior + 1)).symm.trans same)
  have terminal : ¬(Fin.last (interior + 1)).val < interior + 1 := fun below =>
    Nat.lt_irrefl (interior + 1) ((Fin.val_last (interior + 1)).symm.trans_lt below)
  unfold chainVertex
  rewrite [dite_eq_right nonzero, dite_eq_right terminal]
  rfl

/-- A saved front face reads its two adjacent retained outer corners and unchanged inner corner. -/
private theorem front_read (retained : CyclicOuterRefinement positive interior)
    (index : Fin count) (face : Fin (interior + 1)) :
    retained.mesh.faces (front index face) =
      ⟨chainVertex (positive := positive) index face.castSucc,
        chainVertex (positive := positive) index face.succ, retainVertex interior (innerIndex index)⟩ := by
  apply (retained.mesh_encoded_face index face.castSucc).trans
    ((row_face_read (retained.row index) face.castSucc).trans ?_)
  dsimp only [Fin.val_castSucc]
  rewrite [dite_eq_left face.isLt]
  have firstRead :
      (if zero : face.val = 0 then
          retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index))
        else outerMiddle index ⟨interior - face.val, by omega0⟩) =
      chainVertex (positive := positive) index face.castSucc := by
    have coordinate := Fin.val_castSucc face
    unfold chainVertex
    by_cases zero : face.val = 0
    · rewrite [dite_eq_left zero, dite_eq_left (coordinate.trans zero)]
      rfl
    · have nonzero : face.castSucc.val ≠ 0 := fun same => zero (coordinate.symm.trans same)
      rewrite [dite_eq_right zero, dite_eq_right nonzero, dite_eq_left (coordinate.trans_lt face.isLt)]
      apply congrArg (outerMiddle index)
      apply Fin.ext
      exact (congrArg (fun value => interior - value) coordinate).symm
  have secondRead :
      (if before : face.val < interior then outerMiddle index ⟨interior - (face.val + 1), by omega0⟩
        else retainVertex interior (outerIndex index)) =
      chainVertex (positive := positive) index face.succ := by
    have coordinate := Fin.val_succ face
    have nonzero : face.succ.val ≠ 0 := fun same => Nat.succ_ne_zero face.val (coordinate.symm.trans same)
    unfold chainVertex
    rewrite [dite_eq_right nonzero]
    by_cases before : face.val < interior
    · have inside : face.succ.val < interior + 1 := coordinate.trans_lt (Nat.add_lt_add_right before 1)
      rewrite [dite_eq_left before, dite_eq_left inside]
      apply congrArg (outerMiddle index)
      apply Fin.ext
      exact (congrArg (fun value => interior - value) coordinate).symm
    · have outside : ¬face.succ.val < interior + 1 := by
        intro below
        have scalar := coordinate.symm.trans_lt below
        omega0
      rewrite [dite_eq_right before, dite_eq_right outside]
      rfl
  exact (congrArg (fun vertex =>
    (⟨vertex, if before : face.val < interior then
        outerMiddle index ⟨interior - (face.val + 1), by omega0⟩
      else retainVertex interior (outerIndex index), retainVertex interior (innerIndex index)⟩ :
        Stokes.OrientedTriangle _)) firstRead).trans
      (congrArg (fun vertex =>
        (⟨chainVertex (positive := positive) index face.castSucc, vertex,
          retainVertex interior (innerIndex index)⟩ : Stokes.OrientedTriangle _)) secondRead)

/-- The saved last row face retains both original inner corners and its original outer corner. -/
private theorem back_read (retained : CyclicOuterRefinement positive interior) (index : Fin count) :
    retained.mesh.faces (back (interior := interior) index) =
      ⟨retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index)),
        retainVertex interior (innerIndex index),
        retainVertex interior (innerIndex (Successor.cyclicSuccessor positive index))⟩ := by
  apply (retained.mesh_encoded_face index (Fin.last (interior + 1))).trans
    ((row_face_read (retained.row index) (Fin.last (interior + 1))).trans ?_)
  have terminal : ¬(Fin.last (interior + 1)).val < interior + 1 := fun below =>
    Nat.lt_irrefl (interior + 1) ((Fin.val_last (interior + 1)).symm.trans_lt below)
  rewrite [dite_eq_right terminal]
  rfl

/-- Adjacent saved fan faces cross their common radial side while preserving either endpoint. -/
private theorem fan_step (retained : CyclicOuterRefinement positive interior) (index : Fin count)
    (face : Fin interior) (vertex : Fin (refinedVertexCount count interior))
    (atVertex : vertex = chainVertex (positive := positive) index face.castSucc.succ ∨
      vertex = retainVertex interior (innerIndex index)) :
    Nonempty (VertexWalk retained.mesh.faces vertex (front index face.castSucc) (front index face.succ)) := by
  let edge : Stokes.OrientedEdge (refinedVertexCount count interior) :=
    ⟨chainVertex (positive := positive) index face.castSucc.succ, retainVertex interior (innerIndex index)⟩
  have firstMember : edge ∈ (retained.mesh.faces (front index face.castSucc)).boundary := by
    rewrite [front_read]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have lastMember : edge.reverse ∈ (retained.mesh.faces (front index face.succ)).boundary := by
    rewrite [front_read]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨⟨.cons edge firstMember lastMember (.nil _), ⟨atVertex, trivial⟩⟩⟩

/-- Every saved front fan face reaches the first fan face through the same original inner vertex. -/
private theorem fan_to_zero (retained : CyclicOuterRefinement positive interior) (index : Fin count)
    (face : Fin (interior + 1)) :
    Nonempty (VertexWalk retained.mesh.faces (retainVertex interior (innerIndex index))
      (front index face) (front index (0 : Fin (interior + 1)))) := by
  have go : ∀ coordinate (bounded : coordinate < interior + 1),
      Nonempty (VertexWalk retained.mesh.faces (retainVertex interior (innerIndex index))
        (front index ⟨coordinate, bounded⟩) (front index (0 : Fin (interior + 1)))) := by
    intro coordinate
    induction coordinate with
    | zero =>
        intro bounded
        exact ⟨⟨.nil _, trivial⟩⟩
    | succ coordinate ih =>
        intro bounded
        obtain ⟨before⟩ := ih (by omega0)
        obtain ⟨step⟩ := fan_step retained index ⟨coordinate, by omega0⟩
          (retainVertex interior (innerIndex index)) (Or.inr rfl)
        exact ⟨⟨step.val.reverse.append before.val, step.property.reverse.append before.property⟩⟩
  exact go face.val face.isLt

/-- The original diagonal joins the saved unchanged face to the first saved fan face. -/
private theorem diagonal_step (retained : CyclicOuterRefinement positive interior) (index : Fin count)
    (vertex : Fin (refinedVertexCount count interior))
    (atVertex : vertex = retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index)) ∨
      vertex = retainVertex interior (innerIndex index)) :
    Nonempty (VertexWalk retained.mesh.faces vertex (back (interior := interior) index)
      (front index (0 : Fin (interior + 1)))) := by
  let edge : Stokes.OrientedEdge (refinedVertexCount count interior) :=
    ⟨retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index)),
      retainVertex interior (innerIndex index)⟩
  have firstMember : edge ∈ (retained.mesh.faces (back (interior := interior) index)).boundary := by
    rewrite [back_read]
    exact List.mem_cons_self
  have lastMember : edge.reverse ∈ (retained.mesh.faces (front index (0 : Fin (interior + 1)))).boundary := by
    have coordinate : (0 : Fin (interior + 1)).castSucc = (0 : Fin (interior + 2)) :=
      Fin.ext ((Fin.val_castSucc (0 : Fin (interior + 1))).trans
        ((Fin.val_zero (interior + 1)).trans (Fin.val_zero (interior + 2)).symm))
    have corner := (congrArg (chainVertex (positive := positive) index) coordinate).trans
      (chainVertex_zero index)
    rewrite [front_read, corner]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨⟨.cons edge firstMember lastMember (.nil _), ⟨atVertex, trivial⟩⟩⟩

/-- The original inter-row radial side joins the last fan face to the preceding unchanged face. -/
private theorem radial_step (retained : CyclicOuterRefinement positive interior) (index : Fin count)
    (vertex : Fin (refinedVertexCount count interior))
    (atVertex : vertex = retainVertex interior (outerIndex index) ∨
      vertex = retainVertex interior (innerIndex index)) :
    Nonempty (VertexWalk retained.mesh.faces vertex (front index (Fin.last interior))
      (back (interior := interior) (Predecessor.cyclicPredecessor positive index))) := by
  let edge : Stokes.OrientedEdge (refinedVertexCount count interior) :=
    ⟨retainVertex interior (outerIndex index), retainVertex interior (innerIndex index)⟩
  have firstMember : edge ∈ (retained.mesh.faces (front index (Fin.last interior))).boundary := by
    have coordinate : (Fin.last interior).succ = Fin.last (interior + 1) :=
      Fin.ext ((Fin.val_succ (Fin.last interior)).trans
        ((congrArg (fun value => value + 1) (Fin.val_last interior)).trans (Fin.val_last (interior + 1)).symm))
    have corner := (congrArg (chainVertex (positive := positive) index) coordinate).trans
      (chainVertex_last index)
    rewrite [front_read, corner]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have lastMember : edge.reverse ∈ (retained.mesh.faces
      (back (interior := interior) (Predecessor.cyclicPredecessor positive index))).boundary := by
    rewrite [back_read, Successor.successor_predecessor]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨⟨.cons edge firstMember lastMember (.nil _), ⟨atVertex, trivial⟩⟩⟩

/-- Every face at an original outer vertex is one of the three actual retained star positions. -/
private theorem outer_faces (retained : CyclicOuterRefinement positive interior)
    (index row : Fin count) (face : Fin (interior + 2))
    (contains : OrientedTriangle.ContainsVertex (retained.mesh.faces (position row face))
      (retainVertex interior (outerIndex index))) :
    (Successor.cyclicSuccessor positive row = index ∧ (face.val = 0 ∨ face.val = interior + 1)) ∨
      (row = index ∧ face.val = interior) := by
  have faceBound := face.isLt
  have indexBound := index.isLt
  have rowBound := row.isLt
  have nextBound := (Successor.cyclicSuccessor positive row).isLt
  have displayed := Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle
    (retainVertex interior (outerIndex index)))
      ((retained.mesh_encoded_face row face).trans (row_face_read (retained.row row) face))) contains
  dsimp only [OrientedTriangle.ContainsVertex] at displayed
  repeat' split at displayed
  all_goals
    rcases displayed with same | same | same
    all_goals
      first
      | exact (outerMiddle_ne_retained _ _ _ same.symm).elim
      | have values := congrArg Fin.val same
        dsimp only [retainVertex, outerIndex, innerIndex] at values
        first
        | exact (by omega0 : False).elim
        | exact Or.inl ⟨Fin.ext (by omega0), Or.inl (by omega0)⟩
        | exact Or.inl ⟨Fin.ext (by omega0), Or.inr (by omega0)⟩
        | exact Or.inr ⟨Fin.ext (by omega0), by omega0⟩

/-- Every face at an original inner vertex belongs to its own fan row or the preceding unchanged face. -/
private theorem inner_faces (retained : CyclicOuterRefinement positive interior)
    (index row : Fin count) (face : Fin (interior + 2))
    (contains : OrientedTriangle.ContainsVertex (retained.mesh.faces (position row face))
      (retainVertex interior (innerIndex index))) :
    row = index ∨ (Successor.cyclicSuccessor positive row = index ∧ face.val = interior + 1) := by
  have faceBound := face.isLt
  have indexBound := index.isLt
  have rowBound := row.isLt
  have nextBound := (Successor.cyclicSuccessor positive row).isLt
  have displayed := Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle
    (retainVertex interior (innerIndex index)))
      ((retained.mesh_encoded_face row face).trans (row_face_read (retained.row row) face))) contains
  dsimp only [OrientedTriangle.ContainsVertex] at displayed
  repeat' split at displayed
  all_goals
    rcases displayed with same | same | same
    all_goals
      first
      | exact (outerMiddle_ne_retained _ _ _ same.symm).elim
      | have values := congrArg Fin.val same
        dsimp only [retainVertex, outerIndex, innerIndex] at values
        first
        | exact (by omega0 : False).elim
        | exact Or.inl (Fin.ext (by omega0))
        | exact Or.inr ⟨Fin.ext (by omega0), by omega0⟩

/-- A genuine new middle vertex occurs only in its two adjacent saved fan faces. -/
private theorem middle_faces (retained : CyclicOuterRefinement positive interior)
    (index : Fin count) (node : Fin interior) (row : Fin count) (face : Fin (interior + 2))
    (contains : OrientedTriangle.ContainsVertex (retained.mesh.faces (position row face))
      (outerMiddle index node)) :
    row = index ∧ (face.val = interior - node.val - 1 ∨ face.val = interior - node.val) := by
  have faceBound := face.isLt
  have nodeBound := node.isLt
  have displayed := Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle
    (outerMiddle index node))
      ((retained.mesh_encoded_face row face).trans (row_face_read (retained.row row) face))) contains
  dsimp only [OrientedTriangle.ContainsVertex] at displayed
  repeat' split at displayed
  all_goals
    rcases displayed with same | same | same
    all_goals
      first
      | exact (outerMiddle_ne_retained _ _ _ same).elim
      | have indices := middle_indices same
        have native := congrArg Fin.val indices.2
        dsimp only [Stokes.OrientedTriangle.first, Stokes.OrientedTriangle.second,
          Stokes.OrientedTriangle.third, Fin.val] at native
        first
        | exact ⟨indices.1.symm, Or.inl (by omega0)⟩
        | exact ⟨indices.1.symm, Or.inr (by omega0)⟩

/-- Canceling the original successor identifies the same predecessor row. -/
private theorem predecessor_of_next {row index : Fin count}
    (same : Successor.cyclicSuccessor positive row = index) :
    row = Predecessor.cyclicPredecessor positive index :=
  (Successor.predecessor_successor positive row).symm.trans
    (congrArg (Predecessor.cyclicPredecessor positive) same)

/-- Every incident face reaches the same preceding unchanged face at an original outer vertex. -/
private theorem outer_to_middle (retained : CyclicOuterRefinement positive interior)
    (index row : Fin count) (face : Fin (interior + 2))
    (contains : OrientedTriangle.ContainsVertex (retained.mesh.faces (position row face))
      (retainVertex interior (outerIndex index))) :
    Nonempty (VertexWalk retained.mesh.faces (retainVertex interior (outerIndex index))
      (position row face) (back (interior := interior) (Predecessor.cyclicPredecessor positive index))) := by
  rcases outer_faces retained index row face contains with ⟨next, atFirst | atLast⟩ | ⟨atRow, atFan⟩
  · have rowEq := predecessor_of_next next
    have faceEq : face = (0 : Fin (interior + 2)) := Fin.ext atFirst
    subst row
    subst face
    obtain ⟨step⟩ := diagonal_step retained (Predecessor.cyclicPredecessor positive index)
      (retainVertex interior (outerIndex index)) (Or.inl (by rewrite [Successor.successor_predecessor]; rfl))
    exact ⟨⟨step.val.reverse, step.property.reverse⟩⟩
  · have rowEq := predecessor_of_next next
    have faceEq : face = Fin.last (interior + 1) := Fin.ext atLast
    subst row
    subst face
    exact ⟨⟨.nil _, trivial⟩⟩
  · have faceEq : face = (Fin.last interior).castSucc := Fin.ext atFan
    subst row
    subst face
    exact radial_step retained index _ (Or.inl rfl)

/-- Every incident face reaches the first saved fan face at an original inner vertex. -/
private theorem inner_to_middle (retained : CyclicOuterRefinement positive interior)
    (index row : Fin count) (face : Fin (interior + 2))
    (contains : OrientedTriangle.ContainsVertex (retained.mesh.faces (position row face))
      (retainVertex interior (innerIndex index))) :
    Nonempty (VertexWalk retained.mesh.faces (retainVertex interior (innerIndex index))
      (position row face) (front index (0 : Fin (interior + 1)))) := by
  rcases inner_faces retained index row face contains with atRow | ⟨next, atLast⟩
  · subst row
    by_cases frontFace : face.val < interior + 1
    · have faceEq : face = (⟨face.val, frontFace⟩ : Fin (interior + 1)).castSucc := Fin.ext rfl
      exact Eq.mp (congrArg (fun first => Nonempty (VertexWalk retained.mesh.faces
        (retainVertex interior (innerIndex index)) first (front index (0 : Fin (interior + 1)))))
          (congrArg (position index) faceEq.symm)) (fan_to_zero retained index ⟨face.val, frontFace⟩)
    · have faceValue : face.val = interior + 1 := by have bound := face.isLt; omega0
      have faceEq : face = Fin.last (interior + 1) :=
        Fin.ext (faceValue.trans (Fin.val_last (interior + 1)).symm)
      exact Eq.mp (congrArg (fun first => Nonempty (VertexWalk retained.mesh.faces
        (retainVertex interior (innerIndex index)) first (front index (0 : Fin (interior + 1)))))
          (congrArg (position index) faceEq.symm)) (diagonal_step retained index _ (Or.inr rfl))
  · have rowEq := predecessor_of_next next
    have faceEq : face = Fin.last (interior + 1) := Fin.ext atLast
    subst row
    subst face
    obtain ⟨step⟩ := radial_step retained index _ (Or.inr rfl)
    obtain ⟨tail⟩ := fan_to_zero retained index (Fin.last interior)
    exact ⟨⟨step.val.reverse.append tail.val, step.property.reverse.append tail.property⟩⟩

/-- A genuine middle label reads the common corner of its same two adjacent fan faces. -/
private theorem middle_corner (index : Fin count) (node : Fin interior) :
    chainVertex (positive := positive) index
      (⟨interior - node.val, by have bound := node.isLt; omega0⟩ : Fin (interior + 2)) =
        outerMiddle index node := by
  have bound := node.isLt
  rewrite [chainVertex, dite_eq_right (by omega0 : interior - node.val ≠ 0),
    dite_eq_left (by omega0 : interior - node.val < interior + 1)]
  apply congrArg (outerMiddle index)
  apply Fin.ext
  change interior - (interior - node.val) = node.val
  omega0

/-- Either incident fan face reaches the earlier of the same two faces at its genuine middle corner. -/
private theorem middle_to_middle (retained : CyclicOuterRefinement positive interior)
    (index : Fin count) (node : Fin interior) (row : Fin count) (face : Fin (interior + 2))
    (contains : OrientedTriangle.ContainsVertex (retained.mesh.faces (position row face))
      (outerMiddle index node)) :
    Nonempty (VertexWalk retained.mesh.faces (outerMiddle index node) (position row face)
      (front index ⟨interior - node.val - 1, by have bound := node.isLt; omega0⟩)) := by
  let hub : Fin (interior + 1) := ⟨interior - node.val - 1, by have bound := node.isLt; omega0⟩
  rcases middle_faces retained index node row face contains with ⟨atRow, atFirst | atLast⟩
  · subst row
    have faceEq : face = hub.castSucc :=
      Fin.ext (atFirst.trans (Fin.val_castSucc hub).symm)
    exact Eq.mp (congrArg (fun first => Nonempty (VertexWalk retained.mesh.faces
      (outerMiddle index node) first (front index hub))) (congrArg (position index) faceEq.symm))
        ⟨⟨.nil _, trivial⟩⟩
  · subst row
    have bound := node.isLt
    let prior : Fin interior := ⟨interior - node.val - 1, by omega0⟩
    have priorValue : prior.val = interior - node.val - 1 := rfl
    have faceValue : face.val = prior.val + 1 := by
      rewrite [priorValue]
      omega0
    have faceEq : face = prior.succ.castSucc :=
      Fin.ext (faceValue.trans ((Fin.val_castSucc prior.succ).trans (Fin.val_succ prior)).symm)
    have coordinateValue : prior.castSucc.succ.val = interior - node.val :=
      ((Fin.val_succ prior.castSucc).trans
        (congrArg (fun value => value + 1) (Fin.val_castSucc prior))).trans (by
          rewrite [priorValue]
          omega0)
    have coordinate : prior.castSucc.succ =
        (⟨interior - node.val, by omega0⟩ : Fin (interior + 2)) := Fin.ext coordinateValue
    have cornerEq : chainVertex (positive := positive) index prior.castSucc.succ = outerMiddle index node :=
      (congrArg (chainVertex (positive := positive) index) coordinate).trans (middle_corner index node)
    obtain ⟨step⟩ := fan_step retained index prior (outerMiddle index node) (Or.inl cornerEq.symm)
    have firstEq : front index prior.succ = position index face :=
      congrArg (position index) faceEq.symm
    have lastEq : front index prior.castSucc = front index hub :=
      congrArg (front index) (Fin.ext ((Fin.val_castSucc prior).trans priorValue))
    exact Eq.mp (congrArg₂ (fun first last => Nonempty (VertexWalk retained.mesh.faces
      (outerMiddle index node) first last)) firstEq lastEq) ⟨⟨step.val.reverse, step.property.reverse⟩⟩

/-- A vertex-preserving route through a common retained middle face joins its two actual source faces. -/
private theorem through_middle {vertices faces : Nat} {table : Fin faces → Stokes.OrientedTriangle vertices}
    {vertex : Fin vertices} {first middle last : Fin faces}
    (left : Nonempty (VertexWalk table vertex first middle))
    (right : Nonempty (VertexWalk table vertex last middle)) : Nonempty (VertexWalk table vertex first last) := by
  obtain ⟨before⟩ := left
  obtain ⟨after⟩ := right
  exact ⟨⟨before.val.append after.val.reverse, before.property.append after.property.reverse⟩⟩

/-- Every pair of actual saved faces incident to one enlarged vertex admits a route through that same vertex.

The proof uses only scalar face readbacks and the original finite fan,
diagonal and radial seams. It produces no new row, mesh, cut or retained
runtime route bank.
-/
public theorem vertex_paths (retained : CyclicOuterRefinement positive interior)
    (vertex : Fin (refinedVertexCount count interior))
    (first last : Fin (Fin.Family.total count (fun _ => interior + 2)))
    (firstAt : OrientedTriangle.ContainsVertex (retained.mesh.faces first) vertex)
    (lastAt : OrientedTriangle.ContainsVertex (retained.mesh.faces last) vertex) :
    Nonempty {path : DualWalk retained.mesh.faces first last // CornerWalks.DualWalk.AtVertex vertex path} := by
  let firstPosition := Fin.Family.decode count (fun _ => interior + 2) first
  let lastPosition := Fin.Family.decode count (fun _ => interior + 2) last
  have firstEq : position firstPosition.1 firstPosition.2 = first :=
    Fin.Family.encode_decode count (fun _ => interior + 2) first
  have lastEq : position lastPosition.1 lastPosition.2 = last :=
    Fin.Family.encode_decode count (fun _ => interior + 2) last
  have localFirst : OrientedTriangle.ContainsVertex
      (retained.mesh.faces (position firstPosition.1 firstPosition.2)) vertex :=
    Eq.mpr (congrArg (fun face => OrientedTriangle.ContainsVertex (retained.mesh.faces face) vertex) firstEq) firstAt
  have localLast : OrientedTriangle.ContainsVertex
      (retained.mesh.faces (position lastPosition.1 lastPosition.2)) vertex :=
    Eq.mpr (congrArg (fun face => OrientedTriangle.ContainsVertex (retained.mesh.faces face) vertex) lastEq) lastAt
  have route : Nonempty (VertexWalk retained.mesh.faces vertex
      (position firstPosition.1 firstPosition.2) (position lastPosition.1 lastPosition.2)) := by
    have displayed := Eq.mp (congrArg (fun triangle => OrientedTriangle.ContainsVertex triangle vertex)
      ((retained.mesh_encoded_face firstPosition.1 firstPosition.2).trans
        (row_face_read (retained.row firstPosition.1) firstPosition.2))) localFirst
    dsimp only [OrientedTriangle.ContainsVertex] at displayed
    repeat' split at displayed
    all_goals
      rcases displayed with same | same | same
      all_goals
        subst vertex
        first
        | exact through_middle (outer_to_middle retained _ _ _ localFirst)
            (outer_to_middle retained _ _ _ localLast)
        | exact through_middle (inner_to_middle retained _ _ _ localFirst)
            (inner_to_middle retained _ _ _ localLast)
        | exact through_middle (middle_to_middle retained _ _ _ _ localFirst)
            (middle_to_middle retained _ _ _ _ localLast)
  exact Eq.mp (congrArg₂ (fun first last => Nonempty (VertexWalk retained.mesh.faces vertex first last))
    firstEq lastEq) route

end Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement
