module

public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.Faces
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Directed edge positions in the original retained fan disks -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk

open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

variable {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

/-- Read the original signed rim edge at the same bounded position as the saved fan face. -/
abbrev rimAt (disk : Disk component word) (face : Fin disk.1.length) : OrientedEdge original :=
  word.get (Fin.cast disk.word_length face)

/-- The first radial side goes from the disk center to the original rim target. -/
theorem first_radial (disk : Disk component word) (face : Fin disk.1.length) :
    (disk.2.val.triangulation.faces face).edge 0 =
      ⟨Fin.natAdd original component, Fin.castAdd count (disk.rimAt face).finish⟩ :=
  (congrArg (fun triangle => triangle.edge 0) (disk.face_eq face)).trans (OrientedTriangle.edge_zero _)

/-- The closing radial side goes from the original rim start to the disk center. -/
theorem closing_radial (disk : Disk component word) (face : Fin disk.1.length) :
    (disk.2.val.triangulation.faces face).edge 2 =
      ⟨Fin.castAdd count (disk.rimAt face).start, Fin.natAdd original component⟩ :=
  (congrArg (fun triangle => triangle.edge 2) (disk.face_eq face)).trans (OrientedTriangle.edge_two _)

/-- The first side alone starts in the appended center labels. -/
private theorem start_center (disk : Disk component word) (face : Fin disk.1.length) (side : Fin 3) :
    original ≤ ((disk.2.val.triangulation.faces face).edge side).start.val ↔ side = 0 := by
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  let start := fun edge : OrientedEdge (original + count) => original ≤ edge.start.val
  rcases cases side with rfl | rfl | rfl
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    exact Eq.mpr (congrArg start (disk.first_radial face)) (Nat.le_add_right _ _)
  · refine ⟨fun large => ?_, fun impossible => (show (1 : Fin 3) ≠ 0 by decide) impossible |>.elim⟩
    exact (Nat.not_le_of_gt (disk.rimAt face).finish.isLt
      (Eq.mp (congrArg start (disk.rim_side face)) large)).elim
  · refine ⟨fun large => ?_, fun impossible => (show (2 : Fin 3) ≠ 0 by decide) impossible |>.elim⟩
    exact (Nat.not_le_of_gt (disk.rimAt face).start.isLt
      (Eq.mp (congrArg start (disk.closing_radial face)) large)).elim

/-- The closing side alone finishes in the appended center labels. -/
private theorem finish_center (disk : Disk component word) (face : Fin disk.1.length) (side : Fin 3) :
    original ≤ ((disk.2.val.triangulation.faces face).edge side).finish.val ↔ side = 2 := by
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  let finish := fun edge : OrientedEdge (original + count) => original ≤ edge.finish.val
  rcases cases side with rfl | rfl | rfl
  · refine ⟨fun large => ?_, fun impossible => (show (0 : Fin 3) ≠ 2 by decide) impossible |>.elim⟩
    exact (Nat.not_le_of_gt (disk.rimAt face).finish.isLt
      (Eq.mp (congrArg finish (disk.first_radial face)) large)).elim
  · refine ⟨fun large => ?_, fun impossible => (show (1 : Fin 3) ≠ 2 by decide) impossible |>.elim⟩
    exact (Nat.not_le_of_gt (disk.rimAt face).start.isLt
      (Eq.mp (congrArg finish (disk.rim_side face)) large)).elim
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    exact Eq.mpr (congrArg finish (disk.closing_radial face)) (Nat.le_add_right _ _)

/-- A disk side with two original-prefix labels is its true opposite rim side. -/
theorem side_eq_rim (disk : Disk component word) (face : Fin disk.1.length) (side : Fin 3)
    (first : ((disk.2.val.triangulation.faces face).edge side).start.val < original)
    (last : ((disk.2.val.triangulation.faces face).edge side).finish.val < original) : side = 1 := by
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with zero | one | two
  · exact (Nat.not_le_of_gt first ((disk.start_center face side).mpr zero)).elim
  · exact one
  · exact (Nat.not_le_of_gt last ((disk.finish_center face side).mpr two)).elim

/-- Equal directed disk sides have the same original side and their corresponding native rim endpoint.

The appended center distinguishes the two radial directions from the
old rim. First radial edges read the native rim target. Closing radial
edges and opposite rim edges read the native rim start.
-/
theorem edge_owner {first last : Fin count} {left right : List (OrientedEdge original)}
    (firstDisk : Disk first left) (lastDisk : Disk last right)
    (firstFace : Fin firstDisk.1.length) (lastFace : Fin lastDisk.1.length) (firstSide lastSide : Fin 3)
    (same : (firstDisk.2.val.triangulation.faces firstFace).edge firstSide =
      (lastDisk.2.val.triangulation.faces lastFace).edge lastSide) :
    firstSide = lastSide ∧
      (if firstSide = 0 then (firstDisk.rimAt firstFace).finish = (lastDisk.rimAt lastFace).finish
        else (firstDisk.rimAt firstFace).start = (lastDisk.rimAt lastFace).start) := by
  let start := fun edge : OrientedEdge (original + count) => original ≤ edge.start.val
  let finish := fun edge : OrientedEdge (original + count) => original ≤ edge.finish.val
  have zeros := (firstDisk.start_center firstFace firstSide).symm.trans
    ((Iff.of_eq (congrArg start same)).trans (lastDisk.start_center lastFace lastSide))
  have twos := (firstDisk.finish_center firstFace firstSide).symm.trans
    ((Iff.of_eq (congrArg finish same)).trans (lastDisk.finish_center lastFace lastSide))
  have identify : ∀ a b : Fin 3, (a = 0 ↔ b = 0) → (a = 2 ↔ b = 2) → a = b := by decide
  have side := identify firstSide lastSide zeros twos
  refine ⟨side, ?_⟩
  cases side
  let firstRim := firstDisk.rimAt firstFace
  let lastRim := lastDisk.rimAt lastFace
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases firstSide with rfl | rfl | rfl
  · have radial := (firstDisk.first_radial firstFace).symm.trans (same.trans (lastDisk.first_radial lastFace))
    have scalar : firstRim.finish.val = lastRim.finish.val := congrArg (fun edge => edge.finish.val) radial
    exact Fin.ext scalar
  · have rim := (firstDisk.rim_side firstFace).symm.trans (same.trans (lastDisk.rim_side lastFace))
    have scalar : firstRim.start.val = lastRim.start.val := congrArg (fun edge => edge.finish.val) rim
    exact Fin.ext scalar
  · have radial := (firstDisk.closing_radial firstFace).symm.trans (same.trans (lastDisk.closing_radial lastFace))
    have scalar : firstRim.start.val = lastRim.start.val := congrArg (fun edge => edge.start.val) radial
    exact Fin.ext scalar

/-- Equal appended center labels identify their original disk components. -/
private theorem component_eq_of_center_eq {first last : Fin count}
    (same : Fin.natAdd original first = Fin.natAdd original last) : first = last :=
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val same))

/-- Opposite disk sides belong to the same original row unless both are rim sides.

The two radial directions are distinguished by which endpoint is the
appended center. Reversal exchanges those directions and preserves the
center label. The remaining sides have both endpoints in the original rim.
-/
theorem opposite_component_or_rim {first last : Fin count} {leftWord rightWord : List (OrientedEdge original)}
    (leftDisk : Disk first leftWord) (rightDisk : Disk last rightWord)
    (firstFace : Fin leftDisk.1.length) (lastFace : Fin rightDisk.1.length) (firstSide lastSide : Fin 3)
    (opposite : (rightDisk.2.val.triangulation.faces lastFace).edge lastSide =
      ((leftDisk.2.val.triangulation.faces firstFace).edge firstSide).reverse) :
    first = last ∨ (firstSide = 1 ∧ lastSide = 1) := by
  let left := (leftDisk.2.val.triangulation.faces firstFace).edge firstSide
  let right := (rightDisk.2.val.triangulation.faces lastFace).edge lastSide
  have start : right.start = left.finish := congrArg OrientedEdge.start opposite
  have finish : right.finish = left.start := congrArg OrientedEdge.finish opposite
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases firstSide with zero | rim | two
  · have source := (congrArg (leftDisk.2.val.triangulation.faces firstFace).edge zero).trans
      (leftDisk.first_radial firstFace)
    have firstCenter : right.finish = Fin.natAdd original first :=
      finish.trans (congrArg OrientedEdge.finish (congrArg OrientedEdge.reverse source))
    have closing := (rightDisk.finish_center lastFace lastSide).mp
      ((congrArg (fun label : Fin (original + count) => original ≤ label.val) firstCenter).symm ▸
        Nat.le_add_right original first.val)
    have lastCenter : right.finish = Fin.natAdd original last := congrArg OrientedEdge.finish
      ((congrArg (rightDisk.2.val.triangulation.faces lastFace).edge closing).trans
        (rightDisk.closing_radial lastFace))
    exact .inl (component_eq_of_center_eq (firstCenter.symm.trans lastCenter))
  · have source := (congrArg (leftDisk.2.val.triangulation.faces firstFace).edge rim).trans
      (leftDisk.rim_side firstFace)
    have leftStart : left.start.val < original :=
      (congrArg (fun edge => edge.start.val < original) source).symm ▸ (leftDisk.rimAt firstFace).finish.isLt
    have leftFinish : left.finish.val < original :=
      (congrArg (fun edge => edge.finish.val < original) source).symm ▸ (leftDisk.rimAt firstFace).start.isLt
    exact .inr ⟨rim, rightDisk.side_eq_rim lastFace lastSide
      ((congrArg (fun label : Fin (original + count) => label.val < original) start).symm ▸ leftFinish)
      ((congrArg (fun label : Fin (original + count) => label.val < original) finish).symm ▸ leftStart)⟩
  · have source := (congrArg (leftDisk.2.val.triangulation.faces firstFace).edge two).trans
      (leftDisk.closing_radial firstFace)
    have firstCenter : right.start = Fin.natAdd original first :=
      start.trans (congrArg OrientedEdge.start (congrArg OrientedEdge.reverse source))
    have opening := (rightDisk.start_center lastFace lastSide).mp
      ((congrArg (fun label : Fin (original + count) => original ≤ label.val) firstCenter).symm ▸
        Nat.le_add_right original first.val)
    have lastCenter : right.start = Fin.natAdd original last := congrArg OrientedEdge.start
      ((congrArg (rightDisk.2.val.triangulation.faces lastFace).edge opening).trans
        (rightDisk.first_radial lastFace))
    exact .inl (component_eq_of_center_eq (firstCenter.symm.trans lastCenter))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk

end
