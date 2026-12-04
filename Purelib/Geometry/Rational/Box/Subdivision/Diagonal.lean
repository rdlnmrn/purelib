module

public import Purelib.Geometry.Rational.Box.Subdivision.Triangulation
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Gluing
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Gluing
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring

/-! # A conforming coordinate cut through the original rectangle diagonal -/

namespace Purelib.Geometry.Rational.Box.CoordinateCut.Diagonal

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Geometry.Rational.Box.Gaussian.Corners (lowerLeft upperRight sideStart_inside)
open Purelib.Topology.Polygon.Stokes (Triangulation OrientedEdge)
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.EdgeSplit

variable {box : Box}

/-- The intersection parameter of the original lower-left to upper-right diagonal with the cut. -/
@[expose] public def time : CoordinateCut box → Rational
  | .vertical coordinate _ => (coordinate - box.xLower) / (box.xUpper - box.xLower)
  | .horizontal coordinate _ => (coordinate - box.yLower) / (box.yUpper - box.yLower)

/-- The actual native intersection point on the original diagonal. -/
@[expose] public def point (cut : CoordinateCut box) : Canonical :=
  line (lowerLeft box) (upperRight box - lowerLeft box) (time cut)

/-- The diagonal intersection lies on the exact original vertical or horizontal cut. -/
public theorem point_coordinate (cut : CoordinateCut box) (proper : box.Proper) :
    match cut with
    | .vertical coordinate _ => (point cut).re = coordinate
    | .horizontal coordinate _ => (point cut).im = coordinate := by
  cases cut with
  | vertical coordinate inside =>
    change box.xLower + (((coordinate - box.xLower) / (box.xUpper - box.xLower)) *
      (box.xUpper - box.xLower) - 0 * (box.yUpper - box.yLower)) = coordinate
    rw [Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _
      (Arithmetic.sub_pos_direct proper.1).ne']
    ring1
  | horizontal coordinate inside =>
    change box.yLower + (((coordinate - box.yLower) / (box.yUpper - box.yLower)) *
      (box.yUpper - box.yLower) + 0 * (box.xUpper - box.xLower)) = coordinate
    rw [Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _
      (Arithmetic.sub_pos_direct proper.2).ne']
    ring1

/-- The original diagonal intersection has a strictly interior clock for an interior cut. -/
public theorem time_inside (cut : CoordinateCut box) (proper : box.Proper) (interior : cut.Interior) :
    0 < time cut ∧ time cut < 1 := by
  have between {lower atCut upper : Rational} (length : lower < upper)
      (inside : lower < atCut ∧ atCut < upper) :
      0 < (atCut - lower) / (upper - lower) ∧ (atCut - lower) / (upper - lower) < 1 := by
    have width := Arithmetic.sub_pos_direct length
    constructor
    · apply (Field.lt_div_iff_pos width).mpr
      rw [Purelib.Data.Rat.Fraction.Field.zero_mul_direct]
      exact Arithmetic.sub_pos_direct inside.1
    · apply (Field.div_lt_iff_pos width).mpr
      rw [_root_.one_mul]
      exact Arithmetic.sub_lt_sub_right_direct inside.2 lower
  cases cut
  · exact between proper.1 interior
  · exact between proper.2 interior

/-- Read the intersection in the directed clock of the first original internal bank. -/
@[expose] public def bankTime (cut : CoordinateCut box) : Rational :=
  match cut with
  | .vertical .. => time cut
  | .horizontal .. => 1 - time cut

/-- A proper interior cut places the intersection strictly inside the directed original bank. -/
public theorem bankTime_inside (cut : CoordinateCut box) (proper : box.Proper) (interior : cut.Interior) :
    0 < bankTime cut ∧ bankTime cut < 1 := by
  have ordered := time_inside cut proper interior
  cases cut
  · exact ordered
  · refine ⟨Arithmetic.sub_pos_direct ordered.2, ?_⟩
    have top := Arithmetic.sub_lt_sub_left_direct ordered.1 (1 : Rational)
    rw [show (1 : Rational) - 0 = 1 by decide +kernel] at top
    exact top

/-- The diagonal intersection is the same point on the actual first directed child bank. -/
public theorem point_on_bank (cut : CoordinateCut box) (proper : box.Proper) :
    point cut = (cut.child 0).sidePoint (cut.bank 0) (bankTime cut) := by
  have onCut := point_coordinate cut proper
  cases cut with
  | vertical coordinate inside =>
    apply Purelib.Data.Gaussian.Basic.ext
    · change _ = coordinate + (time (.vertical coordinate inside) * (coordinate - coordinate) -
        0 * (box.yUpper - box.yLower))
      exact onCut.trans (by ring1)
    · change box.yLower + (time (.vertical coordinate inside) * (box.yUpper - box.yLower) +
        0 * (box.xUpper - box.xLower)) =
        box.yLower + (time (.vertical coordinate inside) * (box.yUpper - box.yLower) + 0 * (coordinate - coordinate))
      ring1
  | horizontal coordinate inside =>
    apply Purelib.Data.Gaussian.Basic.ext
    · change box.xLower + (time (.horizontal coordinate inside) * (box.xUpper - box.xLower) -
        0 * (box.yUpper - box.yLower)) =
        box.xUpper + ((1 - time (.horizontal coordinate inside)) * (box.xLower - box.xUpper) -
          0 * (coordinate - coordinate))
      ring1
    · change _ = coordinate + ((1 - time (.horizontal coordinate inside)) * (coordinate - coordinate) +
        0 * (box.xLower - box.xUpper))
      exact onCut.trans (by ring1)

/-- The original diagonal is the only interior edge of the unsplit rectangle owner. -/
private def diagonalIndex : Fin Quadrilateral.disk.internalEdges.length := ⟨0, by decide +kernel⟩

/-- Split the original internal diagonal to put the cut intersection in both original incident faces. -/
private def middle : Triangulation 5 4 := Interior.ofEdge Quadrilateral.surface.incidence diagonalIndex

/-- The original checked interior occurrence construction supplies the exact four-face middle incidence. -/
private def middleGluing : Gluing middle := Interior.gluing Quadrilateral.surface.incidence diagonalIndex

/-- Both original incident triangle banks remain checked after the diagonal split. -/
private theorem middleChecked : Incidence middleGluing :=
  Interior.incidence Quadrilateral.surface.incidence diagonalIndex

/-- The original first exterior slot is bottom for a vertical cut and right for a horizontal cut. -/
private def firstSide : CoordinateCut box → Fin Quadrilateral.disk.boundary.length
  | .vertical .. => ⟨2, by decide +kernel⟩
  | .horizontal .. => ⟨3, by decide +kernel⟩

/-- The original opposite exterior slot is top for a vertical cut and left for a horizontal cut. -/
private def lastSide : CoordinateCut box → Fin Quadrilateral.disk.boundary.length
  | .vertical .. => ⟨0, by decide +kernel⟩
  | .horizontal .. => ⟨1, by decide +kernel⟩

/-- The two original cut joints belong to distinct original exterior slots. -/
private theorem different (cut : CoordinateCut box) : lastSide cut ≠ firstSide cut := by
  cases cut
  · exact fun same => (by decide +kernel : (0 : Nat) ≠ 2) (congrArg Fin.val same)
  · exact fun same => (by decide +kernel : (1 : Nat) ≠ 3) (congrArg Fin.val same)

/-- The diagonal split keeps the original first exterior slot. -/
private def middleFirst (cut : CoordinateCut box) : Fin middle.boundary.length :=
  Interior.oldBoundaryIndex Quadrilateral.surface.incidence diagonalIndex (firstSide cut)

/-- The diagonal split keeps the original opposite exterior slot. -/
private def middleLast (cut : CoordinateCut box) : Fin middle.boundary.length :=
  Interior.oldBoundaryIndex Quadrilateral.surface.incidence diagonalIndex (lastSide cut)

/-- The retained exterior slots remain distinct after the diagonal split. -/
private theorem middleDifferent (cut : CoordinateCut box) : middleLast cut ≠ middleFirst cut :=
  fun same => different cut (Interior.oldBoundaryIndex_injective Quadrilateral.surface.incidence diagonalIndex
    (lastSide cut) (firstSide cut) same)

/-- Insert the first genuine exterior cut joint, creating its radial edge to the shared diagonal point. -/
private def first (cut : CoordinateCut box) : Triangulation 6 5 :=
  ofBoundary middleChecked (middleFirst cut)

/-- The first exterior split supplies the actual next corner and slot tables. -/
private def firstGluing (cut : CoordinateCut box) : Gluing (first cut) :=
  EdgeSplit.gluing middleChecked (middleFirst cut)

/-- The exact occurrence tables remain inverse and preserve the original ordered endpoints. -/
private theorem firstChecked (cut : CoordinateCut box) : Incidence (firstGluing cut) :=
  EdgeSplit.incidence middleChecked (middleFirst cut)

/-- The exact opposite exterior slot survives the first joint insertion at its original bounded occurrence. -/
private def finalSide (cut : CoordinateCut box) : Fin (first cut).boundary.length :=
  EdgeSplit.oldBoundaryIndex middleChecked (middleFirst cut) (middleLast cut) (middleDifferent cut)

/-- The actual six-face conforming subdivision of a rectangular parent.

Split its original diagonal at the native intersection before inserting
both exterior cut joints. Each joint's actual new radial edge then has
that same diagonal vertex as its other endpoint.
-/
public def triangulation (cut : CoordinateCut box) : Triangulation 7 6 :=
  ofBoundary (firstChecked cut) (finalSide cut)

/-- Its exact checked corner and edge occurrence tables. -/
public def gluing (cut : CoordinateCut box) : Gluing (triangulation cut) :=
  EdgeSplit.gluing (firstChecked cut) (finalSide cut)

/-- The actual diagonal and both exterior splits produce the final checked incidence. -/
public theorem incidence (cut : CoordinateCut box) : Incidence (gluing cut) :=
  EdgeSplit.incidence (firstChecked cut) (finalSide cut)

/-- The original triangulation count is preserved by three actual incidence moves. -/
public theorem euler_preserved (cut : CoordinateCut box) :
    (triangulation cut).eulerCharacteristic = Quadrilateral.disk.eulerCharacteristic :=
  (EdgeSplit.euler_preserved (firstChecked cut) (finalSide cut)).trans
    ((EdgeSplit.euler_preserved middleChecked (middleFirst cut)).trans
      (Interior.euler_preserved Quadrilateral.surface.incidence diagonalIndex))

/-- Read every actual original or inserted vertex in its native coordinates. -/
@[expose] public def vertex (cut : CoordinateCut box) (index : Fin 7) : Canonical :=
  if original : index.val < 4 then cut.vertex ⟨index.val, Nat.lt_trans original (by decide)⟩
  else if index.val = 4 then point cut
  else if index.val = 5 then cut.splitJoint 0
  else cut.splitJoint 1

/-- A fixed vertical representative of the same coordinate-independent incidence operations. -/
private def verticalShape : CoordinateCut Box.unit := .vertical 0 (by
  change (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1
  decide +kernel)

/-- A fixed horizontal representative of the same coordinate-independent incidence operations. -/
private def horizontalShape : CoordinateCut Box.unit := .horizontal 0 (by
  change (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1
  decide +kernel)

/-- The original slots keep their directed edges, followed by the two genuine new seam radials. -/
public theorem seam_slots (cut : CoordinateCut box) :
    (triangulation cut).internalEdges =
      [(⟨0, 4⟩ : OrientedEdge 7), ⟨4, 1⟩, ⟨4, 2⟩, ⟨4, 3⟩, ⟨5, 4⟩, ⟨6, 4⟩] := by
  cases cut
  · change (triangulation verticalShape).internalEdges = _
    decide +kernel
  · change (triangulation horizontalShape).internalEdges = _
    decide +kernel

/-- The two actual radial slots in the forward order of the first original internal bank. -/
@[expose] public def seam (cut : CoordinateCut box) (half : Fin 2) : Slot (triangulation cut) :=
  let length : (triangulation cut).internalEdges.length = 6 := congrArg List.length (seam_slots cut)
  Fin.cases (.interior ⟨4, length.symm ▸ (by decide : 4 < 6)⟩ false)
    (fun _ => .interior ⟨5, length.symm ▸ (by decide : 5 < 6)⟩ true) half

/-- The two actual radial occurrences join at the diagonal point between both original inserted joints. -/
public theorem seam_edges (cut : CoordinateCut box) :
    (seam cut 0).edge = (⟨5, 4⟩ : OrientedEdge 7) ∧ (seam cut 1).edge = ⟨4, 6⟩ := by
  cases cut
  · change (seam verticalShape 0).edge = _ ∧ (seam verticalShape 1).edge = _
    decide +kernel
  · change (seam horizontalShape 0).edge = _ ∧ (seam horizontalShape 1).edge = _
    decide +kernel

/-- The exact original chart sends the two new seam occurrences through the same original directed bank points. -/
public theorem seam_chart_points {Physical : Type u} (cut : CoordinateCut box) (proper : box.Proper)
    (chart : Canonical → Physical) :
    let read := fun half : Fin 2 =>
      let edge := (seam cut half).edge
      (chart (vertex cut edge.start), chart (vertex cut edge.finish))
    read 0 = (chart (cut.splitJoint 0), chart ((cut.child 0).sidePoint (cut.bank 0) (bankTime cut))) ∧
      read 1 = (chart ((cut.child 0).sidePoint (cut.bank 0) (bankTime cut)), chart (cut.splitJoint 1)) := by
  dsimp only
  have edges := seam_edges cut
  rw [edges.1, edges.2]
  change (chart (cut.splitJoint 0), chart (point cut)) = _ ∧
    (chart (point cut), chart (cut.splitJoint 1)) = _
  rw [point_on_bank cut proper]
  exact ⟨rfl, rfl⟩

/-- Assign each actual local target face to the original directed lower or upper child. -/
@[expose] public def faceChild (cut : CoordinateCut box) (face : Fin 6) : Fin 2 :=
  match cut with
  | .vertical .. => if face.val % 2 = 0 then 1 else 0
  | .horizontal .. => if face.val = 0 ∨ face.val = 2 ∨ face.val = 3 then 1 else 0

/-- Read the two original corners and the three inserted points available to a child. -/
@[expose] public def childLabels (cut : CoordinateCut box) (child : Fin 2) : List (Fin 7) :=
  let originals : List (Fin 7) := match cut with
    | .vertical .. => if child.val = 0 then [0, 2] else [1, 3]
    | .horizontal .. => if child.val = 0 then [0, 3] else [1, 2]
  originals ++ [4, 5, 6]

section

/-- Decide local face-label membership by exact finite index equality. -/
local instance (priority := 1002) (label : Fin 7) (labels : List (Fin 7)) : Decidable (label ∈ labels) :=
  @Membership.decideEq (Fin 7) (instDecidableEqFin 7) label labels

/-- Each actual local face uses only original corner or seam labels of its corresponding child. -/
public theorem face_labels (cut : CoordinateCut box) (face : Fin 6) :
    let triangle := (triangulation cut).faces face
    let permitted := childLabels cut (faceChild cut face)
    triangle.first ∈ permitted ∧ triangle.second ∈ permitted ∧ triangle.third ∈ permitted := by
  have check (shape : CoordinateCut Box.unit) (all : ∀ i : Fin 6,
      let triangle := (triangulation shape).faces i
      let permitted := childLabels shape (faceChild shape i)
      triangle.first ∈ permitted ∧ triangle.second ∈ permitted ∧ triangle.third ∈ permitted) :=
    all face
  cases cut
  · exact check verticalShape (by decide +kernel)
  · exact check horizontalShape (by decide +kernel)

end

/-- A native point in the original box on the cut belongs to both closed child boxes. -/
private theorem both_children (cut : CoordinateCut box) {p : Canonical} (held : box.Contains p)
    (same : match cut with
      | .vertical ordinate _ => p.re = ordinate
      | .horizontal ordinate _ => p.im = ordinate) :
    (cut.child 0).Contains p ∧ (cut.child 1).Contains p := by
  cases cut with
  | vertical coordinate _ =>
    have equal : p.re = coordinate := same
    have first : p.re ≤ coordinate := by rw [equal]
    have last : coordinate ≤ p.re := by rw [equal]
    exact ⟨⟨held.1, first, held.2.2⟩, ⟨last, held.2⟩⟩
  | horizontal coordinate _ =>
    have equal : p.im = coordinate := same
    have first : p.im ≤ coordinate := by rw [equal]
    have last : coordinate ≤ p.im := by rw [equal]
    exact ⟨⟨held.1, held.2.1, held.2.2.1, first⟩, ⟨held.1, held.2.1, last, held.2.2.2⟩⟩

/-- Each actual exterior joint uses the same native coordinate that defines the cut line. -/
private theorem joint_coordinate (cut : CoordinateCut box) (joint : Fin 2) :
    match cut with
    | .vertical coordinate _ => (cut.splitJoint joint).re = coordinate
    | .horizontal coordinate _ => (cut.splitJoint joint).im = coordinate := by
  cases cut <;> exact Fin.cases rfl (fun _ => rfl) joint

/-- Each shared seam vertex is admitted by both actual closed children. -/
private theorem seam_vertex_inside (cut : CoordinateCut box) (proper : box.Proper) (interior : cut.Interior)
    (index : Fin 2) :
    (cut.child index).Contains (vertex cut 4) ∧
      (cut.child index).Contains (vertex cut 5) ∧ (cut.child index).Contains (vertex cut 6) := by
  have inside := time_inside cut proper interior
  have parents : box.Contains (point cut) :=
    Box.contains_line (sideStart_inside box 0) (sideStart_inside box 2) ⟨inside.1.le, inside.2.le⟩
  have middle := both_children cut parents (point_coordinate cut proper)
  have first := both_children cut (cut.splitJoint_inside 0) (joint_coordinate cut 0)
  have last := both_children cut (cut.splitJoint_inside 1) (joint_coordinate cut 1)
  let goal := fun i => (cut.child i).Contains (vertex cut 4) ∧
    (cut.child i).Contains (vertex cut 5) ∧ (cut.child i).Contains (vertex cut 6)
  exact Fin.cases (motive := goal) ⟨middle.1, first.1, last.1⟩
    (Fin.cases (motive := fun i => goal i.succ) ⟨middle.2, first.2, last.2⟩
      (fun impossible => nomatch impossible)) index

/-- The two original child corners and the three shared points exhaust its finite permitted vertex bank. -/
private theorem permitted_inside (cut : CoordinateCut box) (proper : box.Proper) (interior : cut.Interior)
    (child : Fin 2) (index : Fin 7) (member : index ∈ childLabels cut child) :
    (cut.child child).Contains (vertex cut index) := by
  have check (localChild : Fin 2) (first last : Fin 7) (equal : childLabels cut localChild = [first, last, 4, 5, 6])
      (firstInside : (cut.child localChild).Contains (vertex cut first))
      (lastInside : (cut.child localChild).Contains (vertex cut last))
      (held : index ∈ childLabels cut localChild) : (cut.child localChild).Contains (vertex cut index) := by
    have shared := seam_vertex_inside cut proper interior localChild
    rw [equal] at held
    rcases Membership.mem_cons.mp held with rfl | retained
    · exact firstInside
    rcases Membership.mem_cons.mp retained with rfl | retained
    · exact lastInside
    rcases Membership.mem_cons.mp retained with rfl | retained
    · exact shared.1
    rcases Membership.mem_cons.mp retained with rfl | retained
    · exact shared.2.1
    have equal := Membership.mem_singleton.mp retained
    exact equal.symm ▸ shared.2.2
  revert member
  cases cut with
  | vertical coordinate inside =>
    exact Fin.cases
      (check 0 0 2 rfl (sideStart_inside _ 0) (sideStart_inside _ 3))
      (fun _ => check 1 1 3 rfl (sideStart_inside _ 2) (sideStart_inside _ 1)) child
  | horizontal coordinate inside =>
    exact Fin.cases
      (check 0 0 3 rfl (sideStart_inside _ 0) (sideStart_inside _ 1))
      (fun _ => check 1 1 2 rfl (sideStart_inside _ 2) (sideStart_inside _ 3)) child

/-- The exact actual native vertices of each face lie in its assigned original child box. -/
public theorem face_vertices_inside (cut : CoordinateCut box) (proper : box.Proper) (interior : cut.Interior)
    (face : Fin 6) :
    let child := cut.child (faceChild cut face)
    let triangle := (triangulation cut).faces face
    child.Contains (vertex cut triangle.first) ∧ child.Contains (vertex cut triangle.second) ∧
      child.Contains (vertex cut triangle.third) :=
  let labels := face_labels cut face
  ⟨permitted_inside cut proper interior _ _ labels.1,
    permitted_inside cut proper interior _ _ labels.2.1,
    permitted_inside cut proper interior _ _ labels.2.2⟩

end Purelib.Geometry.Rational.Box.CoordinateCut.Diagonal
