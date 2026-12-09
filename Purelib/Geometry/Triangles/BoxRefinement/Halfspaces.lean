module

public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Contact
import Purelib.Data.List.All
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Tactic.Ring

/-! # Closed rational halfspace intersections of original planar triangles -/

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {lines : List (Canonical × Canonical)} {original face : CoordinateTriangle}

/-- Test all original inward halfspaces at one exact leaf corner. -/
private def inwardCorner (lines : List (Canonical × Canonical)) (face : CoordinateTriangle) (slot : Fin 3) : Bool :=
  lines.all fun edge => decide (0 ≤ cornerLevel edge face slot)

/-- The Boolean test for one leaf corner agrees with every original directed halfspace. -/
private theorem inwardCorner_spec {slot : Fin 3} :
    inwardCorner lines face slot = true ↔ ∀ edge ∈ lines, 0 ≤ cornerLevel edge face slot := by
  constructor
  · intro accepts edge member
    exact of_decide_eq_true ((Purelib.Data.List.All.all_eq_true.mp accepts) edge member)
  · intro accepts
    exact Purelib.Data.List.All.all_eq_true.mpr fun edge member => decide_eq_true (accepts edge member)

/-- The cut's canonical determinant and the contact predicate use the same directed line level. -/
public theorem edgeSide_eq_level (edge : Canonical × Canonical) (vertex : Canonical) :
    edgeSide edge (point vertex) = AffineCut.level edge.1 edge.2 vertex := by
  rw [AffineCut.level_eq]
  unfold edgeSide positionDeterminant displacement point
  ring1

/-- Read one corner of a leaf's retained side in the original cyclic order. -/
private theorem inHalf_corner (edge : Canonical × Canonical) (face : CoordinateTriangle)
    (side : Bool) (inside : AffineCut.InHalf side edge.1 edge.2 face) (slot : Fin 3) :
    0 ≤ AffineCut.reading side edge.1 edge.2 (coordinateCorner face slot) := by
  rcases Corner.cyclic_positions 0 slot with first | second | third
  · exact first.symm ▸ inside.1
  · exact second.symm ▸ inside.2.1
  · exact third.symm ▸ inside.2.2

set_option genInjectivity false in
/-- A clipped leaf retains exactly the original leaf corners satisfying every inward halfspace.

The selected original slots can have zero through three points. Their
normalized convex rows cover the actual intersection with this leaf,
including isolated points and closed segments.
-/
public structure HalfspaceCell (lines : List (Canonical × Canonical)) (face : CoordinateTriangle) where
  /-- The three retained inclusion flags in original cyclic corner order. -/
  selected : VectorData Bool 3
  /-- Each flag checks every actual directed halfspace at that original corner. -/
  selected_spec : ∀ slot, selected slot = true ↔ ∀ edge ∈ lines, 0 ≤ cornerLevel edge face slot

namespace HalfspaceCell

/-- Select the actual original leaf corners which pass all its directed halfspace tests. -/
public def build (lines : List (Canonical × Canonical)) (face : CoordinateTriangle) :
    HalfspaceCell lines face :=
  ⟨vectorOfFn (inwardCorner lines face), fun slot => by
    rw [vectorOfFn_apply]
    exact inwardCorner_spec⟩

/-- Closed membership in the convex hull of the selected original slots. -/
@[expose] public def Contains (cell : HalfspaceCell lines face) (query : Point Rational) : Prop :=
  ∃ row : ContactRow face query, ∀ slot, cell.selected slot = false → row.weight slot = 0

/-- A clipped-cell member lies in the actual original leaf and all inward halfspaces. -/
public theorem contains_readback (cell : HalfspaceCell lines face) {query : Point Rational}
    (inside : cell.Contains query) :
    FaceContains face query ∧ ∀ edge ∈ lines, 0 ≤ edgeSide edge query := by
  obtain ⟨row, inactive⟩ := inside
  refine ⟨row.contains, fun edge member => row.nonnegative_side_of_support ?_⟩
  intro slot negative
  cases selected : cell.selected slot with
  | false => exact inactive slot selected
  | true =>
    exact False.elim (negative.not_ge ((cell.selected_spec slot).mp selected edge member))

/-- A whole leaf with one certified side per line has precisely the clipped selected-slot hull. -/
public theorem contains_of_sides (cell : HalfspaceCell lines face) {query : Point Rational}
    (sides : ∀ edge ∈ lines, ∃ side, AffineCut.InHalf side edge.1 edge.2 face) (inside : FaceContains face query)
    (inward : ∀ edge ∈ lines, 0 ≤ edgeSide edge query) : cell.Contains query := by
  obtain ⟨a, b, c, ha, hb, hc, normalized, readback⟩ := inside
  let row : ContactRow face query := ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, normalized, readback⟩
  refine ⟨row, fun slot inactive => ?_⟩
  if zero : row.weight slot = 0 then exact zero
  else
    have accepted : ∀ edge ∈ lines, 0 ≤ cornerLevel edge face slot := by
      intro edge member
      obtain ⟨side, chosen⟩ := sides edge member
      cases side with
      | false =>
        have nonpositive (index : Fin 3) : cornerLevel edge face index ≤ 0 := by
          have weak := inHalf_corner edge face false chosen index
          rw [AffineCut.reading_false, ← edgeSide_eq_level] at weak
          have flipped := Arithmetic.neg_le_neg_direct weak
          rwa [neg_neg, neg_zero] at flipped
        have onLine : cornerLevel edge face slot = 0 := by
          if onLine : cornerLevel edge face slot = 0 then exact onLine
          else exact (zero ((row.zero_support_of_nonpositive_side nonpositive (inward edge member)).2 slot onLine)).elim
        rw [onLine]
      | true =>
        have weak := inHalf_corner edge face true chosen slot
        rw [AffineCut.reading_true, ← edgeSide_eq_level] at weak
        exact weak
    have impossible := inactive.symm.trans ((cell.selected_spec slot).mpr accepted)
    cases impossible

end HalfspaceCell

set_option genInjectivity false in
/-- The exact closed clip of one original triangle by an ordered bank of directed lines.

The intermediate cut sequence stays local to this triangle. The clipped
cells retain their actual leaf indices and selected corner slots, including
lower-dimensional contacts.
-/
public structure HalfspaceClip (lines : List (Canonical × Canonical)) (original : CoordinateTriangle) where
  /-- The actual one-triangle refinement at the supplied inward lines. -/
  work : LineSequence lines [original]
  /-- The checked clipped cell at each actual ordered leaf of the refinement. -/
  cells : DependentVector (fun child : Fin work.leaves.length => HalfspaceCell lines (work.leaves.get child))

namespace HalfspaceClip

/-- Construct the actual local refinement once and clip its original leaf corner slots. -/
public def build (lines : List (Canonical × Canonical)) (original : CoordinateTriangle) :
    HalfspaceClip lines original := by
  let work := LineSequence.build lines [original]
  let leavesList := work.leavesFast
  have hleaves : leavesList = work.leaves := work.leavesFast_eq
  let leaves := leavesList.toArray
  let cells : DependentVector (fun child : Fin leavesList.length =>
      HalfspaceCell lines (leavesList.get child)) :=
    DependentVector.ofFn fun child => HalfspaceCell.build lines (leaves[child.val]'child.isLt)
  exact ⟨work, hleaves ▸ cells⟩

/-- The finite selected-slot cells cover exactly the original closed halfspace intersection. -/
public theorem cover (clip : HalfspaceClip lines original) (query : Point Rational) :
    (FaceContains original query ∧ ∀ edge ∈ lines, 0 ≤ edgeSide edge query) ↔
      ∃ child, (clip.cells.get child).Contains query := by
  have refinement : Refinement original clip.work.leaves := by
    have initial : Refinement original ([] ++ [original] ++ []) := .original
    simpa only [List.nil_append, List.append_nil] using clip.work.refine [] [] initial
  constructor
  · intro ⟨inside, inward⟩
    obtain ⟨face, member, faceInside⟩ := (refinement.cover query).mp inside
    obtain ⟨child, selected⟩ := List.mem_iff_get.mp member
    have actual := List.get_mem clip.work.leaves child
    exact ⟨child, (clip.cells.get child).contains_of_sides
      (fun edge input => clip.work.all_halves edge input _ actual) (selected.symm ▸ faceInside) inward⟩
  · intro ⟨child, childInside⟩
    obtain ⟨inside, inward⟩ := (clip.cells.get child).contains_readback childInside
    exact ⟨(refinement.cover query).mpr ⟨_, List.get_mem clip.work.leaves child, inside⟩, inward⟩

end HalfspaceClip
end Purelib.Geometry.Triangles.BoxRefinement
