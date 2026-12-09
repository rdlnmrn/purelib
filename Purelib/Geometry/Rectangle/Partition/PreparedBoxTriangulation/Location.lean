module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Triangles.Crossing.Chain
public import Purelib.Geometry.Triangles.Containment.Decision
public import Purelib.Data.List.Search
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle
import Purelib.Geometry.Rational.Box.Separation
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Data.List.Pairwise
import Purelib.Data.List.Permutation
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! # The first original triangle containing a point of a dyadic rectangle -/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_ite_eq sumFin_zero)
open Purelib.Data
open Purelib.Data.List
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Polygons.SignedArea.CoordinateFan (coordinate)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Geometry.Triangles
open Crossing.Chain (point)
open LiesOnTriangle (Weights)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open PreparedBoxPartitions (cells)

/-- Membership at the literal three vertices of a retained coordinate triangle. -/
local notation "inTriangle" query:max face:max =>
  LiesOnTriangle query (point (CoordinateTriangle.first face))
    (point (CoordinateTriangle.second face)) (point (CoordinateTriangle.third face))

/-- Both original triangle values of a retained leaf occur in the same triangle bank. -/
private theorem leaf_triangles_mem {leaves : List Box} {leaf : Box} (member : leaf ∈ leaves) :
    lowerTriangle leaf ∈ boxTriangles leaves ∧ upperTriangle leaf ∈ boxTriangles leaves := by
  induction member with
  | head tail =>
    exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
  | tail other member ih =>
    exact ⟨List.Mem.tail _ (List.Mem.tail _ ih.1), List.Mem.tail _ (List.Mem.tail _ ih.2)⟩

/-- A retained face is the lower or upper triangle of its original indexed leaf. -/
private theorem face_at_leaf (leaves : List Box) (index : Fin (boxTriangles leaves).length) :
    let leaf := leaves.get (boxIndex leaves index)
    let face := (boxTriangles leaves).get index
    (index.val % 2 = 0 → face = lowerTriangle leaf) ∧ (index.val % 2 ≠ 0 → face = upperTriangle leaf) := by
  dsimp only
  constructor
  · intro lower
    rw [boxTriangles_get, ite_eq_left lower]
  · intro upper
    rw [boxTriangles_get, ite_eq_right upper]

/-- A closed member of an original indexed triangle lies in that triangle's unchanged leaf. -/
theorem face_member_in_leaf (leaves : List Box) (index : Fin (boxTriangles leaves).length)
    (proper : (leaves.get (boxIndex leaves index)).Proper) (query : Point Rational)
    (inside : inTriangle query((boxTriangles leaves).get index)) :
    (leaves.get (boxIndex leaves index)).Contains (coordinate query) := by
  let leaf := leaves.get (boxIndex leaves index)
  have selected := face_at_leaf leaves index
  by_cases lower : index.val % 2 = 0
  · rw [selected.1 lower] at inside
    exact Rectangle.lower_inside leaf proper rfl query inside
  · rw [selected.2 lower] at inside
    exact Rectangle.upper_inside leaf proper rfl query inside

/-- The original boxes from a dyadic permutation are proper at every retained occurrence. -/
private theorem perm_leaf_proper (depth : Nat) {root : Box} (proper : root.Proper)
    {leaves : List Box} (perm : List.Perm leaves (cells depth root)) {leaf : Box} (member : leaf ∈ leaves) :
    leaf.Proper :=
  PreparedBoxPartitions.cells_proper depth proper ((Permutation.mem_iff perm leaf).mp member)

/-- A permutation of the original dyadic leaves covers the root by its actual closed triangle bank.

Closed side, diagonal and vertex incidences use the same retained faces.
The original dyadic box locator and diagonal split supply existence.
The permutation transfers box membership without choosing a new order.
-/
theorem boxTriangles_covers_of_perm (depth : Nat) (root : Box) (proper : root.Proper)
    (leaves : List Box) (perm : List.Perm leaves (cells depth root)) (query : Point Rational) :
    root.Contains (coordinate query) ↔ (∃ face ∈ boxTriangles leaves, inTriangle query face) := by
  constructor
  · intro inside
    let leaf := PreparedBoxPartitions.locate depth root (coordinate query)
    have canonical : leaf ∈ cells depth root := PreparedBoxPartitions.locate_mem _ _ _
    have member : leaf ∈ leaves := (Permutation.mem_iff perm leaf).mpr canonical
    have leafProper := PreparedBoxPartitions.cells_proper depth proper canonical
    have leafInside : leaf.Contains (coordinate query) := PreparedBoxPartitions.locate_contains depth inside
    rcases (Rectangle.coverage leaf leafProper rfl query).mp leafInside with upper | lower
    · exact ⟨upperTriangle leaf, (leaf_triangles_mem member).2, upper⟩
    · exact ⟨lowerTriangle leaf, (leaf_triangles_mem member).1, lower⟩
  · rintro ⟨face, member, inside⟩
    obtain ⟨value, bound, faceEq⟩ := List.Membership.getElem_of_mem member
    let index : Fin (boxTriangles leaves).length := ⟨value, bound⟩
    let leaf := leaves.get (boxIndex leaves index)
    have leafMember : leaf ∈ leaves := List.getElem_mem _
    have canonical : leaf ∈ cells depth root := (Permutation.mem_iff perm leaf).mp leafMember
    have readback : (boxTriangles leaves).get index = face := faceEq
    have leafInside := face_member_in_leaf leaves index
      (PreparedBoxPartitions.cells_proper depth proper canonical) query (readback.symm ▸ inside)
    exact (PreparedBoxPartitions.cells_refine depth root canonical).contains leafInside

/-- A first accepted occurrence retains its entry, bounded position and earlier exclusions in the supplied bank. -/
abbrev LocationOn (leaves : List Box) (query : Point Rational) :=
  List.Search.Occurrence (fun face => inTriangle query face) (boxTriangles leaves)

/-- Select the first original closed triangle in the supplied leaf order, including at split boundaries.

The existing finite first-occurrence search tests the original barycentric
predicate in the order of the supplied faces. The dyadic permutation
supplies coverage, and the result keeps the original position in that list.
-/
def locateInsideOn (depth : Nat) (root : Box) (proper : root.Proper)
    (leaves : List Box) (perm : List.Perm leaves (cells depth root)) (query : Point Rational)
    (inside : root.Contains (coordinate query)) : LocationOn leaves query :=
  (List.Search.firstAccepted (fun face => inTriangle query face)
    (fun face => match LiesOnTriangle.decideMembership query (point face.first) (point face.second)
        (point face.third) with
      | .inside weights => isTrue weights.contains
      | .outside outside => isFalse outside)
    (boxTriangles leaves) ((boxTriangles_covers_of_perm depth root proper leaves perm query).mp inside)).val

/-- Decide original root membership and keep the first triangle in the supplied leaf order on success. -/
def locateOn (depth : Nat) (root : Box) (proper : root.Proper)
    (leaves : List Box) (perm : List.Perm leaves (cells depth root)) (query : Point Rational) :
    PSum (LocationOn leaves query) (¬ root.Contains (coordinate query)) :=
  if inside : root.Contains (coordinate query) then
    .inl (locateInsideOn depth root proper leaves perm query inside)
  else
    .inr inside

/-- A query excluded by the root is absent at every retained index of the permuted dyadic bank. -/
theorem absent_of_outside_on (depth : Nat) (root : Box) (proper : root.Proper)
    (leaves : List Box) (perm : List.Perm leaves (cells depth root)) {query : Point Rational}
    (outside : ¬ root.Contains (coordinate query)) (index : Fin (boxTriangles leaves).length) :
    ¬ inTriangle query ((boxTriangles leaves).get index) := by
  intro inside
  exact outside ((boxTriangles_covers_of_perm depth root proper leaves perm query).mpr
    ⟨_, List.getElem_mem _, inside⟩)

/-- Normalize a coordinate with retained weights at the two actual endpoints. -/
private theorem normalized_coordinate {lower upper value lowWeight highWeight : Rational}
    (proper : lower < upper) (total : lowWeight + highWeight = 1)
    (readback : lowWeight * lower + highWeight * upper = value) :
    (value - lower) / (upper - lower) = highWeight := by
  have width := Arithmetic.sub_pos_direct proper
  apply Rat.Fraction.Field.mul_right_cancel_of_ne width.ne'
  calc
    ((value - lower) / (upper - lower)) * (upper - lower) = value - lower :=
      Rat.Fraction.Field.div_mul_cancel_of_ne _ _ width.ne'
    _ = lowWeight * lower + highWeight * upper - lower := by rw [readback]
    _ = highWeight * (upper - lower) + (lowWeight + highWeight - 1) * lower := by ring1
    _ = highWeight * (upper - lower) := by rw [total]; ring1

/-- A normalized strict unit-interval reading gives strict original endpoint inequalities. -/
private theorem strict_coordinate {lower upper value : Rational} (proper : lower < upper)
    (positive : 0 < (value - lower) / (upper - lower))
    (below : (value - lower) / (upper - lower) < 1) : lower < value ∧ value < upper := by
  have width := Arithmetic.sub_pos_direct proper
  have lowerBound := (Field.lt_div_iff_pos width).mp positive
  rw [zero_mul] at lowerBound
  have upperBound := (Field.div_lt_iff_pos width).mp below
  rw [one_mul] at upperBound
  exact ⟨Arithmetic.lt_of_sub_pos_direct lowerBound,
    Arithmetic.lt_of_sub_pos_direct ((Arithmetic.sub_pos_direct upperBound).trans_eq (by ring1))⟩

/-- Positive weights have strict partial sums below their normalized total. -/
private theorem strict_weights {a b c : Rational}
    (aPositive : 0 < a) (bPositive : 0 < b) (cPositive : 0 < c) (sum : a + b + c = 1) :
    b < b + c ∧ c < b + c ∧ b + c < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (show b = b + 0 by ring1).trans_lt (Arithmetic.add_lt_add_left_direct cPositive b)
  · exact (show c = 0 + c by ring1).trans_lt (Arithmetic.add_lt_add_right_direct bPositive c)
  · calc
      b + c = 0 + (b + c) := by ring1
      _ < a + (b + c) := Arithmetic.add_lt_add_right_direct aPositive _
      _ = 1 := (show a + (b + c) = a + b + c by ring1).trans sum

/-- Positive weights in the original lower triangle give strict box bounds and a strict diagonal side. -/
private theorem lower_strict (leaf : Box) (proper : leaf.Proper) (query : Point Rational)
    (weights : Weights query (point (lowerTriangle leaf).first) (point (lowerTriangle leaf).second)
      (point (lowerTriangle leaf).third))
    (aPositive : 0 < weights.firstWeight) (bPositive : 0 < weights.secondWeight)
    (cPositive : 0 < weights.thirdWeight) :
    leaf.StrictContains (coordinate query) ∧
      (Rectangle.normalize leaf query).y < (Rectangle.normalize leaf query).x := by
  let a := weights.firstWeight
  let b := weights.secondWeight
  let c := weights.thirdWeight
  have weightOrder := strict_weights aPositive bPositive cPositive weights.normalized
  have xRead := congrArg Point.x weights.readback
  have yRead := congrArg Point.y weights.readback
  change a * leaf.xLower + b * leaf.xUpper + c * leaf.xUpper = query.x at xRead
  change a * leaf.yLower + b * leaf.yLower + c * leaf.yUpper = query.y at yRead
  have x : (Rectangle.normalize leaf query).x = b + c := by
    apply normalized_coordinate proper.1 ((show a + (b + c) = a + b + c by ring1).trans weights.normalized)
    exact (show a * leaf.xLower + (b + c) * leaf.xUpper =
      a * leaf.xLower + b * leaf.xUpper + c * leaf.xUpper by ring1).trans xRead
  have y : (Rectangle.normalize leaf query).y = c := by
    apply normalized_coordinate proper.2 weights.normalized
    exact (show (a + b) * leaf.yLower + c * leaf.yUpper =
      a * leaf.yLower + b * leaf.yLower + c * leaf.yUpper by ring1).trans yRead
  have xPositive : 0 < (Rectangle.normalize leaf query).x :=
    (cPositive.trans weightOrder.2.1).trans_eq x.symm
  have xBelow : (Rectangle.normalize leaf query).x < 1 := x.trans_lt weightOrder.2.2
  have yPositive : 0 < (Rectangle.normalize leaf query).y := cPositive.trans_eq y.symm
  have yBelow : (Rectangle.normalize leaf query).y < 1 := y.trans_lt (weightOrder.2.1.trans weightOrder.2.2)
  have xBounds := strict_coordinate proper.1 xPositive xBelow
  have yBounds := strict_coordinate proper.2 yPositive yBelow
  exact ⟨⟨xBounds.1, xBounds.2, yBounds.1, yBounds.2⟩, y.trans_lt (weightOrder.2.1.trans_eq x.symm)⟩

/-- Positive weights in the original upper triangle give strict box bounds and a strict diagonal side. -/
private theorem upper_strict (leaf : Box) (proper : leaf.Proper) (query : Point Rational)
    (weights : Weights query (point (upperTriangle leaf).first) (point (upperTriangle leaf).second)
      (point (upperTriangle leaf).third))
    (aPositive : 0 < weights.firstWeight) (bPositive : 0 < weights.secondWeight)
    (cPositive : 0 < weights.thirdWeight) :
    leaf.StrictContains (coordinate query) ∧
      (Rectangle.normalize leaf query).x < (Rectangle.normalize leaf query).y := by
  let a := weights.firstWeight
  let b := weights.secondWeight
  let c := weights.thirdWeight
  have weightOrder := strict_weights aPositive bPositive cPositive weights.normalized
  have xRead := congrArg Point.x weights.readback
  have yRead := congrArg Point.y weights.readback
  change a * leaf.xLower + b * leaf.xUpper + c * leaf.xLower = query.x at xRead
  change a * leaf.yLower + b * leaf.yUpper + c * leaf.yUpper = query.y at yRead
  have x : (Rectangle.normalize leaf query).x = b := by
    apply normalized_coordinate proper.1
      ((show (a + c) + b = a + b + c by ring1).trans weights.normalized)
    exact (show (a + c) * leaf.xLower + b * leaf.xUpper =
      a * leaf.xLower + b * leaf.xUpper + c * leaf.xLower by ring1).trans xRead
  have y : (Rectangle.normalize leaf query).y = b + c := by
    apply normalized_coordinate proper.2 ((show a + (b + c) = a + b + c by ring1).trans weights.normalized)
    exact (show a * leaf.yLower + (b + c) * leaf.yUpper =
      a * leaf.yLower + b * leaf.yUpper + c * leaf.yUpper by ring1).trans yRead
  have xPositive : 0 < (Rectangle.normalize leaf query).x := bPositive.trans_eq x.symm
  have xBelow : (Rectangle.normalize leaf query).x < 1 := x.trans_lt (weightOrder.1.trans weightOrder.2.2)
  have yPositive : 0 < (Rectangle.normalize leaf query).y :=
    (bPositive.trans weightOrder.1).trans_eq y.symm
  have yBelow : (Rectangle.normalize leaf query).y < 1 := y.trans_lt weightOrder.2.2
  have xBounds := strict_coordinate proper.1 xPositive xBelow
  have yBounds := strict_coordinate proper.2 yPositive yBelow
  exact ⟨⟨xBounds.1, xBounds.2, yBounds.1, yBounds.2⟩, x.trans_lt (weightOrder.1.trans_eq y.symm)⟩

/-- A positive barycentric reading is strictly inside its original leaf box. -/
theorem boxTriangles_strict_of_positive (leaves : List Box) (index : Fin (boxTriangles leaves).length)
    (proper : (leaves.get (boxIndex leaves index)).Proper) (query : Point Rational)
    (weights : let face := (boxTriangles leaves).get index
      Weights query (point face.first) (point face.second) (point face.third))
    (positive : 0 < weights.firstWeight ∧ 0 < weights.secondWeight ∧ 0 < weights.thirdWeight) :
    (leaves.get (boxIndex leaves index)).StrictContains (coordinate query) := by
  let leaf := leaves.get (boxIndex leaves index)
  let positiveAt (face : CoordinateTriangle) :=
    ∃ w : Weights query (point face.first) (point face.second) (point face.third),
      0 < w.firstWeight ∧ 0 < w.secondWeight ∧ 0 < w.thirdWeight
  have original : positiveAt ((boxTriangles leaves).get index) := ⟨weights, positive⟩
  have face := face_at_leaf leaves index
  by_cases lower : index.val % 2 = 0
  · obtain ⟨w, h⟩ := Eq.mp (congrArg positiveAt (face.1 lower)) original
    exact (lower_strict leaf proper query w h.1 h.2.1 h.2.2).1
  · obtain ⟨w, h⟩ := Eq.mp (congrArg positiveAt (face.2 lower)) original
    exact (upper_strict leaf proper query w h.1 h.2.1 h.2.2).1

/-- A strict member of one leaf cannot be a closed member of an interior-separated leaf. -/
private theorem strictly_separated {first last : Box} {tag : Gaussian.Basic.Canonical}
    (separated : first.InteriorSeparated last) (strict : first.StrictContains tag)
    (inside : last.Contains tag) : False := by
  rcases separated with leftOf | rightOf | below | above
  · exact (not_lt_of_ge (leftOf.trans inside.1)) strict.2.1
  · exact (not_lt_of_ge (inside.2.1.trans rightOf)) strict.1
  · exact (not_lt_of_ge (below.trans inside.2.2.1)) strict.2.2.2
  · exact (not_lt_of_ge (inside.2.2.2.trans above)) strict.2.2.1

/-- A permutation preserves the pairwise symmetric separation of the original leaves. -/
private theorem separated_of_perm {before after : List Box}
    (perm : List.Perm before after) (separated : before.Pairwise Box.InteriorSeparated) :
    after.Pairwise Box.InteriorSeparated := by
  induction perm with
  | nil => exact .nil
  | cons head tail ih =>
    rcases List.pairwise_cons.mp separated with ⟨headSeparated, tailSeparated⟩
    exact List.pairwise_cons.mpr
      ⟨fun box member => headSeparated box ((Permutation.mem_iff tail box).mpr member), ih tailSeparated⟩
  | swap first second tail =>
    rcases List.pairwise_cons.mp separated with ⟨headSeparated, restSeparated⟩
    rcases List.pairwise_cons.mp restSeparated with ⟨nextSeparated, tailSeparated⟩
    apply List.pairwise_cons.mpr
    constructor
    · intro box member
      rcases Membership.mem_cons.mp member with same | inTail
      · cases same
        exact Box.interiorSeparated_symm (headSeparated first List.mem_cons_self)
      · exact nextSeparated box inTail
    · exact List.pairwise_cons.mpr
        ⟨fun box member => headSeparated box (List.mem_cons_of_mem first member), tailSeparated⟩
  | trans first second ihFirst ihSecond => exact ihSecond (ihFirst separated)

/-- A strict original triangle occurrence is the only closed occurrence containing the same tag.

Strict barycentric weights place the tag strictly inside the original leaf
and on its actual open diagonal side. Distinct original leaf indices are
interior-separated. For one leaf, the opposite closed half cannot contain
the tag, and the same half has exactly the same original face index.
-/
theorem strict_member_eq_closed_of_perm (depth : Nat) (root : Box) (proper : root.Proper)
    (leaves : List Box) (perm : List.Perm leaves (cells depth root)) (query : Point Rational)
    (first last : Fin (boxTriangles leaves).length)
    (weights : let face := (boxTriangles leaves).get first
      Weights query (point face.first) (point face.second) (point face.third))
    (positive : 0 < weights.firstWeight ∧ 0 < weights.secondWeight ∧ 0 < weights.thirdWeight)
    (closed : inTriangle query((boxTriangles leaves).get last)) : first = last := by
  let firstIndex := boxIndex leaves first
  let lastIndex := boxIndex leaves last
  let firstLeaf := leaves.get firstIndex
  let lastLeaf := leaves.get lastIndex
  have firstMember : firstLeaf ∈ leaves := List.getElem_mem _
  have lastMember : lastLeaf ∈ leaves := List.getElem_mem _
  have firstProper := perm_leaf_proper depth proper perm firstMember
  have lastProper := perm_leaf_proper depth proper perm lastMember
  have firstFace := face_at_leaf leaves first
  have lastFace := face_at_leaf leaves last
  let positiveAt (face : CoordinateTriangle) :=
    ∃ w : Weights query (point face.first) (point face.second) (point face.third),
      0 < w.firstWeight ∧ 0 < w.secondWeight ∧ 0 < w.thirdWeight
  have firstPositive : positiveAt ((boxTriangles leaves).get first) := ⟨weights, positive⟩
  have lower (below : first.val % 2 = 0) :
      firstLeaf.StrictContains (coordinate query) ∧
        (Rectangle.normalize firstLeaf query).y < (Rectangle.normalize firstLeaf query).x := by
    obtain ⟨w, h⟩ := Eq.mp (congrArg positiveAt (firstFace.1 below)) firstPositive
    exact lower_strict firstLeaf firstProper query w h.1 h.2.1 h.2.2
  have upper (above : first.val % 2 ≠ 0) :
      firstLeaf.StrictContains (coordinate query) ∧
        (Rectangle.normalize firstLeaf query).x < (Rectangle.normalize firstLeaf query).y := by
    obtain ⟨w, h⟩ := Eq.mp (congrArg positiveAt (firstFace.2 above)) firstPositive
    exact upper_strict firstLeaf firstProper query w h.1 h.2.1 h.2.2
  have firstInside : firstLeaf.StrictContains (coordinate query) := by
    by_cases below : first.val % 2 = 0
    · exact (lower below).1
    · exact (upper below).1
  have lastInside := face_member_in_leaf leaves last lastProper query closed
  have sameOwner : firstIndex = lastIndex := by
    apply Fin.ext
    have separated := separated_of_perm (Permutation.symm perm)
      (PreparedBoxPartitions.cells_interiorSeparated depth root)
    rcases Nat.lt_trichotomy firstIndex.val lastIndex.val with earlier | same | later
    · exact (strictly_separated (List.Pairwise.pairwise_get_of_val_lt separated firstIndex lastIndex earlier)
        firstInside lastInside).elim
    · exact same
    · exact (strictly_separated (Box.interiorSeparated_symm
        (List.Pairwise.pairwise_get_of_val_lt separated lastIndex firstIndex later)) firstInside lastInside).elim
  have sameLeaf : firstLeaf = lastLeaf := congrArg (fun index => leaves.get index) sameOwner
  have sameHalf : first.val / 2 = last.val / 2 := congrArg Fin.val sameOwner
  apply Fin.ext
  by_cases firstLower : first.val % 2 = 0
  · by_cases lastLower : last.val % 2 = 0
    · omega0
    · rw [lastFace.2 lastLower] at closed
      have side := ((Rectangle.upper_iff lastLeaf lastProper rfl query).mp closed).2.1
      rw [← sameLeaf] at side
      exact (not_lt_of_ge side (lower firstLower).2).elim
  · by_cases lastLower : last.val % 2 = 0
    · rw [lastFace.1 lastLower] at closed
      have side := ((Rectangle.lower_iff lastLeaf lastProper rfl query).mp closed).2.1
      rw [← sameLeaf] at side
      exact (not_lt_of_ge side (upper firstLower).2).elim
    · omega0

/-- The selected original index contains the tag in the unchanged triangle bank. -/
theorem LocationOn.contains {leaves : List Box} {query : Point Rational}
    (selected : LocationOn leaves query) :
    inTriangle query ((boxTriangles leaves).get selected.index) :=
  Eq.mp (congrArg (fun face => inTriangle query face) selected.entry_eq) selected.accepted

/-- A strict member is the same retained source occurrence as the first closed assignment. -/
theorem strict_member_eq_location_on {depth : Nat} {root : Box} (proper : root.Proper)
    {leaves : List Box} (perm : List.Perm leaves (cells depth root)) {query : Point Rational}
    (selected : LocationOn leaves query) (first : Fin (boxTriangles leaves).length)
    (weights : let face := (boxTriangles leaves).get first
      Weights query (point face.first) (point face.second) (point face.third))
    (positive : 0 < weights.firstWeight ∧ 0 < weights.secondWeight ∧ 0 < weights.thirdWeight) :
    first = selected.index :=
  strict_member_eq_closed_of_perm depth root proper leaves perm query first selected.index weights positive
    selected.contains

/-- Away from the actual selected face edges, the first closed occurrence has positive weights.

The edge condition checks every zero-weight witness on that exact face.
A retained nonnegative weight can then only be strictly positive.
-/
theorem LocationOn.strict_of_avoids {leaves : List Box} {query : Point Rational}
    (selected : LocationOn leaves query)
    (avoids : let face := (boxTriangles leaves).get selected.index
      ∀ edge : Weights query (point face.first) (point face.second) (point face.third),
        ¬ (edge.firstWeight = 0 ∨ edge.secondWeight = 0 ∨ edge.thirdWeight = 0)) :
    let face := (boxTriangles leaves).get selected.index
    ∃ weights : Weights query (point face.first) (point face.second) (point face.third),
      0 < weights.firstWeight ∧ 0 < weights.secondWeight ∧ 0 < weights.thirdWeight := by
  let face := (boxTriangles leaves).get selected.index
  obtain ⟨a, b, c, aNonnegative, bNonnegative, cNonnegative, sum, readback⟩ := selected.contains
  let w : Weights query (point face.first) (point face.second) (point face.third) :=
    ⟨⟨a, aNonnegative⟩, ⟨b, bNonnegative⟩, ⟨c, cNonnegative⟩, sum, readback⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · exact ⟨aNonnegative, fun contrary => avoids w (Or.inl (Basic.le_antisymm _ _ contrary aNonnegative))⟩
  · exact ⟨bNonnegative, fun contrary => avoids w (Or.inr (Or.inl (Basic.le_antisymm _ _ contrary bNonnegative)))⟩
  · exact ⟨cNonnegative, fun contrary => avoids w (Or.inr (Or.inr (Basic.le_antisymm _ _ contrary cNonnegative)))⟩

/-- Off the selected original edges, closed membership holds at exactly the assigned original index. -/
theorem LocationOn.member_iff_of_avoids {depth : Nat} {root : Box} (proper : root.Proper)
    {leaves : List Box} (perm : List.Perm leaves (cells depth root)) {query : Point Rational}
    (selected : LocationOn leaves query)
    (avoids : let face := (boxTriangles leaves).get selected.index
      ∀ edge : Weights query (point face.first) (point face.second) (point face.third),
        ¬ (edge.firstWeight = 0 ∨ edge.secondWeight = 0 ∨ edge.thirdWeight = 0))
    (index : Fin (boxTriangles leaves).length) :
    inTriangle query ((boxTriangles leaves).get index) ↔ index = selected.index := by
  constructor
  · intro inside
    obtain ⟨weights, positive⟩ := selected.strict_of_avoids avoids
    exact (strict_member_eq_closed_of_perm depth root proper leaves perm query
      selected.index index weights positive inside).symm
  · intro same
    cases same
    exact selected.contains

/-- Read a scalar only at the saved original source occurrence of the tag.

The saved selection is consumed directly. It is shared by all indexed
reads, including a boundary tag, and root exclusion gives zero everywhere.
-/
def assignedWeightOn {leaves : List Box} {root : Box} {query : Point Rational}
    (selected : PSum (LocationOn leaves query) (¬ root.Contains (coordinate query)))
    (weight : Fin (boxTriangles leaves).length → Rational)
    (index : Fin (boxTriangles leaves).length) : Rational :=
  match selected with
  | .inl owner => if index = owner.index then weight index else 0
  | .inr _ => 0

/-- The assigned source occurrence reads exactly its supplied scalar. -/
theorem assignedWeightOn_at {leaves : List Box} {root : Box} {query : Point Rational}
    (owner : LocationOn leaves query) (weight : Fin (boxTriangles leaves).length → Rational) :
    assignedWeightOn (root := root) (.inl owner) weight owner.index = weight owner.index := by
  change (if owner.index = owner.index then weight owner.index else 0) = weight owner.index
  exact ite_eq_left rfl

/-- Every other original occurrence is assigned zero. -/
theorem assignedWeightOn_ne {leaves : List Box} {root : Box} {query : Point Rational}
    (owner : LocationOn leaves query) (weight : Fin (boxTriangles leaves).length → Rational)
    (index : Fin (boxTriangles leaves).length) (other : index ≠ owner.index) :
    assignedWeightOn (root := root) (.inl owner) weight index = 0 := by
  change (if index = owner.index then weight index else 0) = 0
  exact ite_eq_right other

/-- An excluded query assigns zero to every original occurrence. -/
theorem assignedWeightOn_outside {leaves : List Box} {root : Box} {query : Point Rational}
    (outside : ¬ root.Contains (coordinate query)) (weight : Fin (boxTriangles leaves).length → Rational)
    (index : Fin (boxTriangles leaves).length) :
    assignedWeightOn (.inr outside) weight index = 0 := (rfl)

/-- The finite source-index sum reads the assigned scalar once, or zero after root exclusion. -/
theorem sum_assignedWeightOn {leaves : List Box} {root : Box} {query : Point Rational}
    (selected : PSum (LocationOn leaves query) (¬ root.Contains (coordinate query)))
    (weight : Fin (boxTriangles leaves).length → Rational) :
    sumFin (assignedWeightOn selected weight) =
      match selected with
      | .inl owner => weight owner.index
      | .inr _ => 0 := by
  cases selected with
  | inl owner => exact sumFin_ite_eq owner.index weight
  | inr _ => exact sumFin_zero

/-- Coverage for the partition's own dyadic order. -/
theorem boxTriangles_covers (depth : Nat) (root : Box) (proper : root.Proper) (query : Point Rational) :
    root.Contains (coordinate query) ↔ (∃ face ∈ boxTriangles (cells depth root), inTriangle query face) :=
  boxTriangles_covers_of_perm depth root proper _ (Permutation.refl _) query

/-- The original first-occurrence witness for the partition's own dyadic order. -/
abbrev Location (depth : Nat) (root : Box) (query : Point Rational) := LocationOn (cells depth root) query

/-- Select the first closed occurrence in the partition's own dyadic order. -/
def locateInside (depth : Nat) (root : Box) (proper : root.Proper)
    (query : Point Rational) (inside : root.Contains (coordinate query)) : Location depth root query :=
  locateInsideOn depth root proper _ (Permutation.refl _) query inside

/-- Classify a tag and retain the first closed occurrence in the partition's own dyadic order. -/
def locate (depth : Nat) (root : Box) (proper : root.Proper) (query : Point Rational) :
    PSum (Location depth root query) (¬ root.Contains (coordinate query)) :=
  locateOn depth root proper _ (Permutation.refl _) query

/-- An excluded query is absent at every index in the partition's own dyadic order. -/
theorem absent_of_outside (depth : Nat) (root : Box) (proper : root.Proper) {query : Point Rational}
    (outside : ¬ root.Contains (coordinate query)) (index : Fin (boxTriangles (cells depth root)).length) :
    ¬ inTriangle query ((boxTriangles (cells depth root)).get index) :=
  absent_of_outside_on depth root proper _ (Permutation.refl _) outside index

/-- Strict membership determines the unique closed occurrence in the partition's own dyadic order. -/
theorem strict_member_eq_closed (depth : Nat) (root : Box) (proper : root.Proper)
    (query : Point Rational) (first last : Fin (boxTriangles (cells depth root)).length)
    (weights : let face := (boxTriangles (cells depth root)).get first
      Weights query (point face.first) (point face.second) (point face.third))
    (positive : 0 < weights.firstWeight ∧ 0 < weights.secondWeight ∧ 0 < weights.thirdWeight)
    (closed : inTriangle query((boxTriangles (cells depth root)).get last)) : first = last :=
  strict_member_eq_closed_of_perm depth root proper _ (Permutation.refl _) query first last weights positive closed

/-- A strict member identifies the saved occurrence in the partition's own dyadic order. -/
theorem strict_member_eq_location {depth : Nat} {root : Box} (proper : root.Proper) {query : Point Rational}
    (selected : Location depth root query) (first : Fin (boxTriangles (cells depth root)).length)
    (weights : let face := (boxTriangles (cells depth root)).get first
      Weights query (point face.first) (point face.second) (point face.third))
    (positive : 0 < weights.firstWeight ∧ 0 < weights.secondWeight ∧ 0 < weights.thirdWeight) :
    first = selected.index :=
  strict_member_eq_location_on proper (Permutation.refl _) selected first weights positive

/-- The selected index in the dyadic order contains the tag. -/
theorem Location.contains {depth : Nat} {root : Box} {query : Point Rational}
    (selected : Location depth root query) :
    inTriangle query ((boxTriangles (cells depth root)).get selected.index) :=
  LocationOn.contains selected

/-- The selected dyadic index has positive weights when its own edges are avoided. -/
theorem Location.strict_of_avoids {depth : Nat} {root : Box} {query : Point Rational}
    (selected : Location depth root query)
    (avoids : let face := (boxTriangles (cells depth root)).get selected.index
      ∀ edge : Weights query (point face.first) (point face.second) (point face.third),
        ¬ (edge.firstWeight = 0 ∨ edge.secondWeight = 0 ∨ edge.thirdWeight = 0)) :
    let face := (boxTriangles (cells depth root)).get selected.index
    ∃ weights : Weights query (point face.first) (point face.second) (point face.third),
      0 < weights.firstWeight ∧ 0 < weights.secondWeight ∧ 0 < weights.thirdWeight :=
  LocationOn.strict_of_avoids selected avoids

/-- Away from its own edges the saved dyadic index is exactly the closed membership test. -/
theorem Location.member_iff_of_avoids {depth : Nat} {root : Box} (proper : root.Proper) {query : Point Rational}
    (selected : Location depth root query)
    (avoids : let face := (boxTriangles (cells depth root)).get selected.index
      ∀ edge : Weights query (point face.first) (point face.second) (point face.third),
        ¬ (edge.firstWeight = 0 ∨ edge.secondWeight = 0 ∨ edge.thirdWeight = 0))
    (index : Fin (boxTriangles (cells depth root)).length) :
    inTriangle query ((boxTriangles (cells depth root)).get index) ↔ index = selected.index :=
  LocationOn.member_iff_of_avoids proper (Permutation.refl _) selected avoids index

/-- Read the assigned weight in the partition's own dyadic order. -/
def assignedWeight {depth : Nat} {root : Box} {query : Point Rational}
    (selected : PSum (Location depth root query) (¬ root.Contains (coordinate query)))
    (weight : Fin (boxTriangles (cells depth root)).length → Rational)
    (index : Fin (boxTriangles (cells depth root)).length) : Rational :=
  assignedWeightOn selected weight index

/-- The selected dyadic occurrence reads its assigned scalar. -/
theorem assignedWeight_at {depth : Nat} {root : Box} {query : Point Rational}
    (owner : Location depth root query) (weight : Fin (boxTriangles (cells depth root)).length → Rational) :
    assignedWeight (.inl owner) weight owner.index = weight owner.index :=
  assignedWeightOn_at (root := root) owner weight

/-- Every other dyadic occurrence is assigned zero. -/
theorem assignedWeight_ne {depth : Nat} {root : Box} {query : Point Rational}
    (owner : Location depth root query) (weight : Fin (boxTriangles (cells depth root)).length → Rational)
    (index : Fin (boxTriangles (cells depth root)).length) (other : index ≠ owner.index) :
    assignedWeight (.inl owner) weight index = 0 :=
  assignedWeightOn_ne (root := root) owner weight index other

/-- A query outside the original root assigns zero at every dyadic occurrence. -/
theorem assignedWeight_outside {depth : Nat} {root : Box} {query : Point Rational}
    (outside : ¬ root.Contains (coordinate query)) (weight : Fin (boxTriangles (cells depth root)).length → Rational)
    (index : Fin (boxTriangles (cells depth root)).length) :
    assignedWeight (.inr outside) weight index = 0 :=
  assignedWeightOn_outside outside weight index

/-- The sum in the partition's own dyadic order reads the single assigned value, or zero. -/
theorem sum_assignedWeight {depth : Nat} {root : Box} {query : Point Rational}
    (selected : PSum (Location depth root query) (¬ root.Contains (coordinate query)))
    (weight : Fin (boxTriangles (cells depth root)).length → Rational) :
    sumFin (assignedWeight selected weight) =
      match selected with
      | .inl owner => weight owner.index
      | .inr _ => 0 := by
  cases selected with
  | inl owner => exact sum_assignedWeightOn (root := root) (.inl owner) weight
  | inr outside => exact sum_assignedWeightOn (root := root) (leaves := cells depth root) (.inr outside) weight

end Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
