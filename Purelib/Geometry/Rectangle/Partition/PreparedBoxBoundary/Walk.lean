module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Geometry.Rational.Box.Boundary
public import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
public import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Reverse
import Purelib.Data.List.Nodup
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Tactic.QuotientFreeOmega

/-! Ordered dyadic exterior walks retain every original coordinate subedge.
Their exact endpoints close at the original lower-left corner, and each
occurrence is a side of an actual computed leaf in one of its two orientations. -/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- An ordered pair of the original Gaussian rational endpoint coordinates. -/
abbrev Edge := Gaussian.Basic.Canonical × Gaussian.Basic.Canonical

/-- The ordered left-to-right dyadic subedges of the retained horizontal interval. -/
@[expose] def horizontalEdges : Nat → Fraction.Rational → Fraction.Rational → Fraction.Rational → List Edge
  | 0, lower, upper, height => [⟨⟨lower, height⟩, ⟨upper, height⟩⟩]
  | depth + 1, lower, upper, height =>
      horizontalEdges depth lower (PreparedBoxPartitions.midpoint lower upper) height ++
        horizontalEdges depth (PreparedBoxPartitions.midpoint lower upper) upper height

/-- The ordered bottom-to-top dyadic subedges of the retained vertical interval. -/
@[expose] def verticalEdges : Nat → Fraction.Rational → Fraction.Rational → Fraction.Rational → List Edge
  | 0, horizontal, lower, upper => [⟨⟨horizontal, lower⟩, ⟨horizontal, upper⟩⟩]
  | depth + 1, horizontal, lower, upper =>
      verticalEdges depth horizontal lower (PreparedBoxPartitions.midpoint lower upper) ++
        verticalEdges depth horizontal (PreparedBoxPartitions.midpoint lower upper) upper

/-- The retained horizontal walk has exactly one original subedge at every dyadic interval position. -/
theorem horizontalEdges_length (depth : Nat) (lower upper height : Fraction.Rational) :
    (horizontalEdges depth lower upper height).length = 2 ^ depth := by
  induction depth generalizing lower upper with
  | zero => rfl
  | succ depth ih =>
      rewrite [horizontalEdges, Append.length_append, ih, ih]
      change 2 ^ depth + 2 ^ depth = 2 ^ depth * 2
      exact (Nat.mul_two _).symm

/-- The retained vertical walk has exactly one original subedge at every dyadic interval position. -/
theorem verticalEdges_length (depth : Nat) (horizontal lower upper : Fraction.Rational) :
    (verticalEdges depth horizontal lower upper).length = 2 ^ depth := by
  induction depth generalizing lower upper with
  | zero => rfl
  | succ depth ih =>
      rewrite [verticalEdges, Append.length_append, ih, ih]
      change 2 ^ depth + 2 ^ depth = 2 ^ depth * 2
      exact (Nat.mul_two _).symm

/-- Reverse both the order and the orientation of the same retained coordinate edge occurrences. -/
@[expose] def reverseEdges (edges : List Edge) : List Edge := edges.reverse.map Prod.swap

/-- Reversing order and orientation retains the same number of original edge occurrences. -/
theorem reverseEdges_length (edges : List Edge) : (reverseEdges edges).length = edges.length :=
  (Map.length_map Prod.swap edges.reverse).trans (Reverse.length_reverse edges)

/-- Reversing the order and orientation twice recovers the same complete original edge word. -/
theorem reverseEdges_reverseEdges (edges : List Edge) : reverseEdges (reverseEdges edges) = edges := by
  have swapped : ∀ words : List Edge, (words.map Prod.swap).map Prod.swap = words := by
    intro words
    induction words with
    | nil => rfl
    | cons edge remaining previous => exact congrArg (List.cons edge) previous
  unfold reverseEdges
  rewrite [Reverse.map_reverse, swapped, Reverse.reverse_reverse]
  rfl

/-- Reversing a concatenation traverses its last word before its first word with both orientations reversed. -/
theorem reverseEdges_append (first last : List Edge) :
    reverseEdges (first ++ last) = reverseEdges last ++ reverseEdges first := by
  unfold reverseEdges
  rewrite [Reverse.reverse_append, Map.map_append]
  rfl

/-- An oppositely oriented edge occurs in the reversed word precisely when its original occurs in the source word. -/
theorem mem_reverseEdges (edges : List Edge) (edge : Edge) :
    edge.swap ∈ reverseEdges edges ↔ edge ∈ edges := by
  constructor
  · intro member
    rcases Map.mem_map.mp member with ⟨original, included, same⟩
    have restored : original = edge := congrArg Prod.swap same
    exact restored ▸ (Reverse.mem_reverse edges).mp included
  · intro member
    exact Map.mem_map.mpr ⟨edge, (Reverse.mem_reverse edges).mpr member, rfl⟩

/-- Reversal interchanges the exact endpoints of an original coordinate edge path. -/
private theorem reverseEdges_endpoints {edges : List Edge} {first last : Gaussian.Basic.Canonical}
    (path : PathEndpoints Prod.fst Prod.snd edges first last) :
    PathEndpoints Prod.fst Prod.snd (reverseEdges edges) last first := by
  induction path with
  | nil => exact .nil _
  | cons tail ih =>
      rewrite [reverseEdges, Reverse.reverse_cons, Map.map_append, List.map_singleton]
      exact PathEndpoints.append ih (.cons (.nil _))

/-- The actual horizontal subedge list starts and finishes at the original interval endpoints. -/
theorem horizontalEdges_endpoints (depth : Nat) (lower upper height : Fraction.Rational) :
    PathEndpoints Prod.fst Prod.snd (horizontalEdges depth lower upper height) ⟨lower, height⟩ ⟨upper, height⟩ := by
  induction depth generalizing lower upper with
  | zero => exact .cons (.nil _)
  | succ depth ih => exact PathEndpoints.append (ih _ _) (ih _ _)

/-- The actual vertical subedge list starts and finishes at the original interval endpoints. -/
theorem verticalEdges_endpoints (depth : Nat) (horizontal lower upper : Fraction.Rational) :
    PathEndpoints Prod.fst Prod.snd (verticalEdges depth horizontal lower upper)
      ⟨horizontal, lower⟩ ⟨horizontal, upper⟩ := by
  induction depth generalizing lower upper with
  | zero => exact .cons (.nil _)
  | succ depth ih => exact PathEndpoints.append (ih _ _) (ih _ _)

/-- The original rectangle exterior traverses bottom, right, reversed top and reversed left subedges in order. -/
@[expose] def boundaryEdges (depth : Nat) (box : Box) : List Edge :=
  horizontalEdges depth box.xLower box.xUpper box.yLower ++
    (verticalEdges depth box.xUpper box.yLower box.yUpper ++
      (reverseEdges (horizontalEdges depth box.xLower box.xUpper box.yUpper) ++
        reverseEdges (verticalEdges depth box.xLower box.yLower box.yUpper)))

/-- The complete exterior retains exactly four dyadic side walks, including every original subedge occurrence. -/
theorem boundaryEdges_length (depth : Nat) (box : Box) : (boundaryEdges depth box).length = 4 * 2 ^ depth := by
  unfold boundaryEdges reverseEdges
  rewrite [Append.length_append, Append.length_append, Append.length_append, Map.length_map, Map.length_map,
    Reverse.length_reverse, Reverse.length_reverse, horizontalEdges_length, horizontalEdges_length,
    verticalEdges_length, verticalEdges_length]
  omega0

/-- The complete computed exterior is an exact closed path at the same original lower-left corner. -/
theorem boundaryEdges_closed (depth : Nat) (box : Box) :
    PathEndpoints Prod.fst Prod.snd (boundaryEdges depth box) (Box.Gaussian.Corners.lowerLeft box)
      (Box.Gaussian.Corners.lowerLeft box) :=
  PathEndpoints.append (horizontalEdges_endpoints depth _ _ _)
    (PathEndpoints.append (verticalEdges_endpoints depth _ _ _)
      (PathEndpoints.append (reverseEdges_endpoints (horizontalEdges_endpoints depth _ _ _))
        (reverseEdges_endpoints (verticalEdges_endpoints depth _ _ _))))

/-- A retained coordinate edge is one of the rectangle's four counterclockwise sides. -/
@[expose] def Side (box : Box) (edge : Edge) : Prop :=
  edge = ⟨Box.Gaussian.Corners.lowerLeft box, Box.Gaussian.Corners.lowerRight box⟩ ∨
    edge = ⟨Box.Gaussian.Corners.lowerRight box, Box.Gaussian.Corners.upperRight box⟩ ∨
    edge = ⟨Box.Gaussian.Corners.upperRight box, Box.Gaussian.Corners.upperLeft box⟩ ∨
    edge = ⟨Box.Gaussian.Corners.upperLeft box, Box.Gaussian.Corners.lowerLeft box⟩

/-- Both endpoints of an original oriented rectangle side lie in that same closed rectangle. -/
private theorem side_contains {box : Box} {edge : Edge} (side : Side box edge) :
    box.Contains edge.1 ∧ box.Contains edge.2 := by
  rcases side with rfl | rfl | rfl | rfl
  · exact ⟨Box.Gaussian.Corners.lowerLeft_inside box, Box.Gaussian.Corners.lowerRight_inside box⟩
  · exact ⟨Box.Gaussian.Corners.lowerRight_inside box, Box.Gaussian.Corners.upperRight_inside box⟩
  · exact ⟨Box.Gaussian.Corners.upperRight_inside box, Box.Gaussian.Corners.upperLeft_inside box⟩
  · exact ⟨Box.Gaussian.Corners.upperLeft_inside box, Box.Gaussian.Corners.lowerLeft_inside box⟩

/-- Each original bottom or top subedge belongs to the corresponding horizontal side of a computed leaf. -/
theorem horizontalEdges_supported (depth : Nat) (box : Box) (top : Bool) {edge : Edge}
    (included : edge ∈ horizontalEdges depth box.xLower box.xUpper (if top then box.yUpper else box.yLower)) :
    ∃ leaf ∈ PreparedBoxPartitions.cells depth box,
      edge = ⟨Box.Gaussian.Corners.lowerLeft leaf, Box.Gaussian.Corners.lowerRight leaf⟩ ∨
        edge = ⟨Box.Gaussian.Corners.upperLeft leaf, Box.Gaussian.Corners.upperRight leaf⟩ := by
  induction depth generalizing box with
  | zero =>
      have same := Membership.mem_singleton.mp included
      refine ⟨box, List.mem_cons_self, ?_⟩
      cases top with
      | false => exact .inl same
      | true => exact .inr same
  | succ depth ih =>
      have split : horizontalEdges (depth + 1) box.xLower box.xUpper (if top then box.yUpper else box.yLower) =
          horizontalEdges depth (PreparedBoxPartitions.child box false top).xLower
            (PreparedBoxPartitions.child box false top).xUpper
            (if top then (PreparedBoxPartitions.child box false top).yUpper
              else (PreparedBoxPartitions.child box false top).yLower) ++
          horizontalEdges depth (PreparedBoxPartitions.child box true top).xLower
            (PreparedBoxPartitions.child box true top).xUpper
            (if top then (PreparedBoxPartitions.child box true top).yUpper
              else (PreparedBoxPartitions.child box true top).yLower) := by cases top <;> rfl
      rewrite [split] at included
      rcases Membership.mem_append.mp included with left | right
      · rcases ih (PreparedBoxPartitions.child box false top) left with ⟨leaf, member, side⟩
        exact ⟨leaf, PreparedBoxPartitions.mem_cells_succ.mpr ⟨false, top, member⟩, side⟩
      · rcases ih (PreparedBoxPartitions.child box true top) right with ⟨leaf, member, side⟩
        exact ⟨leaf, PreparedBoxPartitions.mem_cells_succ.mpr ⟨true, top, member⟩, side⟩

/-- Each original left or right subedge belongs to the corresponding vertical side of a computed leaf. -/
theorem verticalEdges_supported (depth : Nat) (box : Box) (right : Bool) {edge : Edge}
    (included : edge ∈ verticalEdges depth (if right then box.xUpper else box.xLower) box.yLower box.yUpper) :
    ∃ leaf ∈ PreparedBoxPartitions.cells depth box,
      edge = ⟨Box.Gaussian.Corners.lowerRight leaf, Box.Gaussian.Corners.upperRight leaf⟩ ∨
        edge = ⟨Box.Gaussian.Corners.lowerLeft leaf, Box.Gaussian.Corners.upperLeft leaf⟩ := by
  induction depth generalizing box with
  | zero =>
      have same := Membership.mem_singleton.mp included
      refine ⟨box, List.mem_cons_self, ?_⟩
      cases right with
      | false => exact .inr same
      | true => exact .inl same
  | succ depth ih =>
      have split : verticalEdges (depth + 1) (if right then box.xUpper else box.xLower) box.yLower box.yUpper =
          verticalEdges depth (if right then (PreparedBoxPartitions.child box right false).xUpper
              else (PreparedBoxPartitions.child box right false).xLower)
            (PreparedBoxPartitions.child box right false).yLower
            (PreparedBoxPartitions.child box right false).yUpper ++
          verticalEdges depth (if right then (PreparedBoxPartitions.child box right true).xUpper
              else (PreparedBoxPartitions.child box right true).xLower)
            (PreparedBoxPartitions.child box right true).yLower
            (PreparedBoxPartitions.child box right true).yUpper := by
        cases right <;> rfl
      rewrite [split] at included
      rcases Membership.mem_append.mp included with lower | upper
      · rcases ih (PreparedBoxPartitions.child box right false) lower with ⟨leaf, member, side⟩
        exact ⟨leaf, PreparedBoxPartitions.mem_cells_succ.mpr ⟨right, false, member⟩, side⟩
      · rcases ih (PreparedBoxPartitions.child box right true) upper with ⟨leaf, member, side⟩
        exact ⟨leaf, PreparedBoxPartitions.mem_cells_succ.mpr ⟨right, true, member⟩, side⟩

/-- Every horizontal subedge retains both original endpoint coordinates inside the subdivided rectangle. -/
theorem horizontalEdges_contains (depth : Nat) (box : Box) (top : Bool) {edge : Edge}
    (included : edge ∈ horizontalEdges depth box.xLower box.xUpper (if top then box.yUpper else box.yLower)) :
    box.Contains edge.1 ∧ box.Contains edge.2 := by
  rcases horizontalEdges_supported depth box top included with ⟨leaf, member, side⟩
  have refines := PreparedBoxPartitions.cells_refine depth box member
  rcases side with same | same
  · cases same
    exact ⟨refines.contains (Box.Gaussian.Corners.lowerLeft_inside leaf),
      refines.contains (Box.Gaussian.Corners.lowerRight_inside leaf)⟩
  · cases same
    exact ⟨refines.contains (Box.Gaussian.Corners.upperLeft_inside leaf),
      refines.contains (Box.Gaussian.Corners.upperRight_inside leaf)⟩

/-- Every vertical subedge retains both original endpoint coordinates inside the subdivided rectangle. -/
theorem verticalEdges_contains (depth : Nat) (box : Box) (right : Bool) {edge : Edge}
    (included : edge ∈ verticalEdges depth (if right then box.xUpper else box.xLower) box.yLower box.yUpper) :
    box.Contains edge.1 ∧ box.Contains edge.2 := by
  rcases verticalEdges_supported depth box right included with ⟨leaf, member, side⟩
  have refines := PreparedBoxPartitions.cells_refine depth box member
  rcases side with same | same
  · cases same
    exact ⟨refines.contains (Box.Gaussian.Corners.lowerRight_inside leaf),
      refines.contains (Box.Gaussian.Corners.upperRight_inside leaf)⟩
  · cases same
    exact ⟨refines.contains (Box.Gaussian.Corners.lowerLeft_inside leaf),
      refines.contains (Box.Gaussian.Corners.upperLeft_inside leaf)⟩

/-- Horizontal leaf subedges retain a genuine oriented original leaf side. -/
private theorem horizontal_side {leaf : Box} {edge : Edge}
    (side : edge = ⟨Box.Gaussian.Corners.lowerLeft leaf, Box.Gaussian.Corners.lowerRight leaf⟩ ∨
      edge = ⟨Box.Gaussian.Corners.upperLeft leaf, Box.Gaussian.Corners.upperRight leaf⟩) :
    Side leaf edge ∨ Side leaf edge.swap := by
  rcases side with same | same
  · exact .inl (.inl same)
  · rewrite [same]
    exact .inr (.inr (.inr (.inl rfl)))

/-- Vertical leaf subedges retain a genuine oriented original leaf side. -/
private theorem vertical_side {leaf : Box} {edge : Edge}
    (side : edge = ⟨Box.Gaussian.Corners.lowerRight leaf, Box.Gaussian.Corners.upperRight leaf⟩ ∨
      edge = ⟨Box.Gaussian.Corners.lowerLeft leaf, Box.Gaussian.Corners.upperLeft leaf⟩) :
    Side leaf edge ∨ Side leaf edge.swap := by
  rcases side with same | same
  · exact .inl (.inr (.inl same))
  · rewrite [same]
    exact .inr (.inr (.inr (.inr rfl)))

/-- Each complete exterior occurrence is an original computed leaf side in its retained or reversed orientation. -/
theorem boundaryEdges_supported (depth : Nat) (box : Box) {edge : Edge}
    (included : edge ∈ boundaryEdges depth box) :
    ∃ leaf ∈ PreparedBoxPartitions.cells depth box, Side leaf edge ∨ Side leaf edge.swap := by
  rcases Membership.mem_append.mp included with bottom | remaining
  · rcases horizontalEdges_supported depth box false bottom with ⟨leaf, member, side⟩
    exact ⟨leaf, member, horizontal_side side⟩
  · rcases Membership.mem_append.mp remaining with right | remaining
    · rcases verticalEdges_supported depth box true right with ⟨leaf, member, side⟩
      exact ⟨leaf, member, vertical_side side⟩
    · rcases Membership.mem_append.mp remaining with top | left
      · rcases Map.mem_map.mp top with ⟨original, inReverse, same⟩
        have inTop := (Reverse.mem_reverse _).mp inReverse
        rcases horizontalEdges_supported depth box true inTop with ⟨leaf, member, side⟩
        have signed := horizontal_side side
        subst edge
        exact ⟨leaf, member, signed.symm⟩
      · rcases Map.mem_map.mp left with ⟨original, inReverse, same⟩
        have inLeft := (Reverse.mem_reverse _).mp inReverse
        rcases verticalEdges_supported depth box false inLeft with ⟨leaf, member, side⟩
        have signed := vertical_side side
        subst edge
        exact ⟨leaf, member, signed.symm⟩

/-- Both endpoints of every actual dyadic boundary occurrence remain in the same original closed rectangle.

The occurrence is a side of an original computed leaf, possibly reversed.
That leaf refines the original rectangle, so both ordered endpoints retain
their original containment certificates in either orientation.
-/
theorem boundaryEdges_contains (depth : Nat) (box : Box) {edge : Edge}
    (member : edge ∈ boundaryEdges depth box) : box.Contains edge.1 ∧ box.Contains edge.2 := by
  obtain ⟨leaf, included, side⟩ := boundaryEdges_supported depth box member
  have refines := PreparedBoxPartitions.cells_refine depth box included
  rcases side with side | side
  · have contained := side_contains side
    exact ⟨refines.contains contained.1, refines.contains contained.2⟩
  · have contained := side_contains side
    exact ⟨refines.contains contained.2, refines.contains contained.1⟩

/-- Every retained positive horizontal subedge has strict endpoint order and the original common height. -/
theorem horizontalEdges_geometry (depth : Nat) (lower upper height : Fraction.Rational)
    (proper : lower < upper) {edge : Edge} (member : edge ∈ horizontalEdges depth lower upper height) :
    edge.1.re < edge.2.re ∧ edge.1.im = height ∧ edge.2.im = height := by
  induction depth generalizing lower upper with
  | zero =>
      have same := Membership.mem_singleton.mp member
      subst edge
      exact ⟨proper, rfl, rfl⟩
  | succ depth ih =>
      rcases Membership.mem_append.mp member with left | right
      · exact ih lower _ (PreparedBoxPartitions.half_proper proper false) left
      · exact ih _ upper (PreparedBoxPartitions.half_proper proper true) right

/-- Every retained positive vertical subedge has strict endpoint order and the original common horizontal coordinate. -/
theorem verticalEdges_geometry (depth : Nat) (horizontal lower upper : Fraction.Rational)
    (proper : lower < upper) {edge : Edge} (member : edge ∈ verticalEdges depth horizontal lower upper) :
    edge.1.im < edge.2.im ∧ edge.1.re = horizontal ∧ edge.2.re = horizontal := by
  induction depth generalizing lower upper with
  | zero =>
      have same := Membership.mem_singleton.mp member
      subst edge
      exact ⟨proper, rfl, rfl⟩
  | succ depth ih =>
      rcases Membership.mem_append.mp member with lowerHalf | upperHalf
      · exact ih lower _ (PreparedBoxPartitions.half_proper proper false) lowerHalf
      · exact ih _ upper (PreparedBoxPartitions.half_proper proper true) upperHalf

/-- Every horizontal subedge retains its original enclosing interval bounds. -/
theorem horizontalEdges_bounds (depth : Nat) (lower upper height : Fraction.Rational)
    (ordered : lower ≤ upper) {edge : Edge} (member : edge ∈ horizontalEdges depth lower upper height) :
    lower ≤ edge.1.re ∧ edge.2.re ≤ upper := by
  induction depth generalizing lower upper with
  | zero =>
      cases Membership.mem_singleton.mp member
      exact ⟨Basic.le_refl _, Basic.le_refl _⟩
  | succ depth ih =>
      have middle := PreparedBoxPartitions.midpoint_between ordered
      rcases Membership.mem_append.mp member with left | right
      · have bounds := ih lower _ middle.1 left
        exact ⟨bounds.1, Basic.le_trans _ _ _ bounds.2 middle.2⟩
      · have bounds := ih _ upper middle.2 right
        exact ⟨Basic.le_trans _ _ _ middle.1 bounds.1, bounds.2⟩

/-- Every vertical subedge retains its original enclosing interval bounds. -/
theorem verticalEdges_bounds (depth : Nat) (horizontal lower upper : Fraction.Rational)
    (ordered : lower ≤ upper) {edge : Edge} (member : edge ∈ verticalEdges depth horizontal lower upper) :
    lower ≤ edge.1.im ∧ edge.2.im ≤ upper := by
  induction depth generalizing lower upper with
  | zero =>
      cases Membership.mem_singleton.mp member
      exact ⟨Basic.le_refl _, Basic.le_refl _⟩
  | succ depth ih =>
      have middle := PreparedBoxPartitions.midpoint_between ordered
      rcases Membership.mem_append.mp member with lowerHalf | upperHalf
      · have bounds := ih lower _ middle.1 lowerHalf
        exact ⟨bounds.1, Basic.le_trans _ _ _ bounds.2 middle.2⟩
      · have bounds := ih _ upper middle.2 upperHalf
        exact ⟨Basic.le_trans _ _ _ middle.1 bounds.1, bounds.2⟩

/-- Two original horizontal dyadic hulls sharing a point are the same edge or meet at consecutive endpoints.

The two child words occupy opposite closed half-intervals. A common point
across those halves forces both adjacent endpoints to be their midpoint;
within either half the same classification follows by structural induction.
-/
private theorem horizontalEdges_hull_intersection (depth : Nat) (lower upper height : Fraction.Rational)
    (proper : lower < upper) {first last : Edge}
    (firstMember : first ∈ horizontalEdges depth lower upper height)
    (lastMember : last ∈ horizontalEdges depth lower upper height)
    {point : Gaussian.Basic.Canonical} (firstInside : (Box.segmentHull first.1 first.2).Contains point)
    (lastInside : (Box.segmentHull last.1 last.2).Contains point) :
    first = last ∨ first.2 = last.1 ∨ last.2 = first.1 := by
  induction depth generalizing lower upper with
  | zero =>
      exact Or.inl ((Membership.mem_singleton.mp firstMember).trans (Membership.mem_singleton.mp lastMember).symm)
  | succ depth ih =>
      have middle := PreparedBoxPartitions.midpoint_between proper.le
      have cross {left right : Edge}
          (leftMember : left ∈ horizontalEdges depth lower (PreparedBoxPartitions.midpoint lower upper) height)
          (rightMember : right ∈ horizontalEdges depth (PreparedBoxPartitions.midpoint lower upper) upper height)
          (leftInside : (Box.segmentHull left.1 left.2).Contains point)
          (rightInside : (Box.segmentHull right.1 right.2).Contains point) : left.2 = right.1 := by
        have leftGeometry := horizontalEdges_geometry depth lower _ height
          (PreparedBoxPartitions.half_proper proper false) leftMember
        have rightGeometry := horizontalEdges_geometry depth _ upper height
          (PreparedBoxPartitions.half_proper proper true) rightMember
        have leftBounds := horizontalEdges_bounds depth lower _ height middle.1 leftMember
        have rightBounds := horizontalEdges_bounds depth _ upper height middle.2 rightMember
        have atLeft := Box.segmentHull_horizontal_bounds
          (leftGeometry.2.1.trans leftGeometry.2.2.symm) leftGeometry.1.le leftInside
        have atRight := Box.segmentHull_horizontal_bounds
          (rightGeometry.2.1.trans rightGeometry.2.2.symm) rightGeometry.1.le rightInside
        have varyingEqual : left.2.re = right.1.re :=
          Basic.le_antisymm _ _ (leftBounds.2.trans rightBounds.1) (atRight.1.trans atLeft.2.1)
        have fixedEqual : left.2.im = right.1.im :=
          leftGeometry.2.2.trans rightGeometry.2.1.symm
        exact Gaussian.Basic.ext varyingEqual fixedEqual
      rcases Membership.mem_append.mp firstMember with firstLeft | firstRight
      · rcases Membership.mem_append.mp lastMember with lastLeft | lastRight
        · exact ih lower _ (PreparedBoxPartitions.half_proper proper false) firstLeft lastLeft
        · exact Or.inr (Or.inl (cross firstLeft lastRight firstInside lastInside))
      · rcases Membership.mem_append.mp lastMember with lastLeft | lastRight
        · exact Or.inr (Or.inr (cross lastLeft firstRight lastInside firstInside))
        · exact ih _ upper (PreparedBoxPartitions.half_proper proper true) firstRight lastRight

/-- Two original vertical dyadic hulls sharing a point are the same edge or meet at consecutive endpoints.

The two child words occupy opposite closed half-intervals. A common point
across those halves forces both adjacent endpoints to be their midpoint;
within either half the same classification follows by structural induction.
-/
private theorem verticalEdges_hull_intersection (depth : Nat) (horizontal lower upper : Fraction.Rational)
    (proper : lower < upper) {first last : Edge}
    (firstMember : first ∈ verticalEdges depth horizontal lower upper)
    (lastMember : last ∈ verticalEdges depth horizontal lower upper)
    {point : Gaussian.Basic.Canonical} (firstInside : (Box.segmentHull first.1 first.2).Contains point)
    (lastInside : (Box.segmentHull last.1 last.2).Contains point) :
    first = last ∨ first.2 = last.1 ∨ last.2 = first.1 := by
  induction depth generalizing lower upper with
  | zero =>
      exact Or.inl ((Membership.mem_singleton.mp firstMember).trans (Membership.mem_singleton.mp lastMember).symm)
  | succ depth ih =>
      have middle := PreparedBoxPartitions.midpoint_between proper.le
      have cross {left right : Edge}
          (leftMember : left ∈ verticalEdges depth horizontal lower (PreparedBoxPartitions.midpoint lower upper))
          (rightMember : right ∈ verticalEdges depth horizontal (PreparedBoxPartitions.midpoint lower upper) upper)
          (leftInside : (Box.segmentHull left.1 left.2).Contains point)
          (rightInside : (Box.segmentHull right.1 right.2).Contains point) : left.2 = right.1 := by
        have leftGeometry := verticalEdges_geometry depth horizontal lower _
          (PreparedBoxPartitions.half_proper proper false) leftMember
        have rightGeometry := verticalEdges_geometry depth horizontal _ upper
          (PreparedBoxPartitions.half_proper proper true) rightMember
        have leftBounds := verticalEdges_bounds depth horizontal lower _ middle.1 leftMember
        have rightBounds := verticalEdges_bounds depth horizontal _ upper middle.2 rightMember
        have atLeft := Box.segmentHull_vertical_bounds
          (leftGeometry.2.1.trans leftGeometry.2.2.symm) leftGeometry.1.le leftInside
        have atRight := Box.segmentHull_vertical_bounds
          (rightGeometry.2.1.trans rightGeometry.2.2.symm) rightGeometry.1.le rightInside
        have varyingEqual : left.2.im = right.1.im :=
          Basic.le_antisymm _ _ (leftBounds.2.trans rightBounds.1) (atRight.1.trans atLeft.2.1)
        have fixedEqual : left.2.re = right.1.re :=
          leftGeometry.2.2.trans rightGeometry.2.1.symm
        exact Gaussian.Basic.ext fixedEqual varyingEqual
      rcases Membership.mem_append.mp firstMember with firstLeft | firstRight
      · rcases Membership.mem_append.mp lastMember with lastLeft | lastRight
        · exact ih lower _ (PreparedBoxPartitions.half_proper proper false) firstLeft lastLeft
        · exact Or.inr (Or.inl (cross firstLeft lastRight firstInside lastInside))
      · rcases Membership.mem_append.mp lastMember with lastLeft | lastRight
        · exact Or.inr (Or.inr (cross lastLeft firstRight lastInside firstInside))
        · exact ih _ upper (PreparedBoxPartitions.half_proper proper true) firstRight lastRight

/-- Two original proper rectangle-edge hulls sharing a point coincide or share a directed endpoint.

Each side's original dyadic word has disjoint interval interiors. Opposite
sides have distinct constant coordinates, while neighboring sides can
share only their common rectangle corner. The resulting endpoint equality
retains the original counterclockwise orientations of both edge occurrences.
-/
private theorem boundaryEdges_hull_intersection (depth : Nat) (box : Box) (proper : box.Proper)
    {first last : Edge} (firstMember : first ∈ boundaryEdges depth box)
    (lastMember : last ∈ boundaryEdges depth box) {point : Gaussian.Basic.Canonical}
    (firstInside : (Box.segmentHull first.1 first.2).Contains point)
    (lastInside : (Box.segmentHull last.1 last.2).Contains point) :
    first = last ∨ first.2 = last.1 ∨ last.2 = first.1 := by
  let bottom := horizontalEdges depth box.xLower box.xUpper box.yLower
  let right := verticalEdges depth box.xUpper box.yLower box.yUpper
  let top := reverseEdges (horizontalEdges depth box.xLower box.xUpper box.yUpper)
  let left := reverseEdges (verticalEdges depth box.xLower box.yLower box.yUpper)
  have swapped {edge : Edge} (inside : (Box.segmentHull edge.1 edge.2).Contains point) :
      (Box.segmentHull edge.2 edge.1).Contains point := (Box.segmentHull_swap edge.1 edge.2).symm ▸ inside
  have exchange {first last : Edge} (relation : first = last ∨ first.2 = last.1 ∨ last.2 = first.1) :
      last = first ∨ last.2 = first.1 ∨ first.2 = last.1 := by
    rcases relation with same | forward | backward
    · exact Or.inl same.symm
    · exact Or.inr (Or.inr forward)
    · exact Or.inr (Or.inl backward)
  have unswap {first last : Edge}
      (relation : first.swap = last.swap ∨ first.1 = last.2 ∨ last.1 = first.2) :
      first = last ∨ first.2 = last.1 ∨ last.2 = first.1 := by
    rcases relation with same | backward | forward
    · exact Or.inl (congrArg Prod.swap same)
    · exact Or.inr (Or.inr backward.symm)
    · exact Or.inr (Or.inl forward.symm)
  have bottomGeometry (edge : Edge) (member : edge ∈ bottom) :=
    horizontalEdges_geometry depth _ _ _ proper.1 member
  have rightGeometry (edge : Edge) (member : edge ∈ right) :=
    verticalEdges_geometry depth _ _ _ proper.2 member
  have topGeometry (edge : Edge) (member : edge ∈ top) :
      edge.2.re < edge.1.re ∧ edge.1.im = box.yUpper ∧ edge.2.im = box.yUpper := by
    have original := (mem_reverseEdges _ edge.swap).mp member
    have geometry := horizontalEdges_geometry depth _ _ _ proper.1 original
    exact ⟨geometry.1, geometry.2.2, geometry.2.1⟩
  have leftGeometry (edge : Edge) (member : edge ∈ left) :
      edge.2.im < edge.1.im ∧ edge.1.re = box.xLower ∧ edge.2.re = box.xLower := by
    have original := (mem_reverseEdges _ edge.swap).mp member
    have geometry := verticalEdges_geometry depth _ _ _ proper.2 original
    exact ⟨geometry.1, geometry.2.2, geometry.2.1⟩
  have bottomPoint {edge : Edge} (member : edge ∈ bottom)
      (inside : (Box.segmentHull edge.1 edge.2).Contains point) :
      edge.1.re ≤ point.re ∧ point.re ≤ edge.2.re ∧ point.im = box.yLower := by
    have geometry := bottomGeometry edge member
    have bounded := Box.segmentHull_horizontal_bounds (geometry.2.1.trans geometry.2.2.symm) geometry.1.le inside
    exact ⟨bounded.1, bounded.2.1, bounded.2.2.trans geometry.2.1⟩
  have rightPoint {edge : Edge} (member : edge ∈ right)
      (inside : (Box.segmentHull edge.1 edge.2).Contains point) :
      edge.1.im ≤ point.im ∧ point.im ≤ edge.2.im ∧ point.re = box.xUpper := by
    have geometry := rightGeometry edge member
    have bounded := Box.segmentHull_vertical_bounds (geometry.2.1.trans geometry.2.2.symm) geometry.1.le inside
    exact ⟨bounded.1, bounded.2.1, bounded.2.2.trans geometry.2.1⟩
  have topPoint {edge : Edge} (member : edge ∈ top)
      (inside : (Box.segmentHull edge.1 edge.2).Contains point) :
      edge.2.re ≤ point.re ∧ point.re ≤ edge.1.re ∧ point.im = box.yUpper := by
    have geometry := topGeometry edge member
    have bounded := Box.segmentHull_horizontal_bounds (geometry.2.2.trans geometry.2.1.symm)
      geometry.1.le (swapped inside)
    exact ⟨bounded.1, bounded.2.1, bounded.2.2.trans geometry.2.2⟩
  have leftPoint {edge : Edge} (member : edge ∈ left)
      (inside : (Box.segmentHull edge.1 edge.2).Contains point) :
      edge.2.im ≤ point.im ∧ point.im ≤ edge.1.im ∧ point.re = box.xLower := by
    have geometry := leftGeometry edge member
    have bounded := Box.segmentHull_vertical_bounds (geometry.2.2.trans geometry.2.1.symm)
      geometry.1.le (swapped inside)
    exact ⟨bounded.1, bounded.2.1, bounded.2.2.trans geometry.2.2⟩
  have bottomRight {first last : Edge} (firstMember : first ∈ bottom) (lastMember : last ∈ right)
      (firstInside : (Box.segmentHull first.1 first.2).Contains point)
      (lastInside : (Box.segmentHull last.1 last.2).Contains point) : first.2 = last.1 := by
    have firstPoint := bottomPoint firstMember firstInside
    have lastPoint := rightPoint lastMember lastInside
    have firstBounds := horizontalEdges_bounds depth _ _ _ proper.1.le firstMember
    have lastBounds := verticalEdges_bounds depth _ _ _ proper.2.le lastMember
    have firstCorner : first.2.re = box.xUpper :=
      Basic.le_antisymm _ _ firstBounds.2 (lastPoint.2.2.symm.trans_le firstPoint.2.1)
    have lastCorner : last.1.im = box.yLower :=
      Basic.le_antisymm _ _ (lastPoint.1.trans_eq firstPoint.2.2) lastBounds.1
    exact Gaussian.Basic.ext (firstCorner.trans (rightGeometry last lastMember).2.1.symm)
      ((bottomGeometry first firstMember).2.2.trans lastCorner.symm)
  have bottomLeft {first last : Edge} (firstMember : first ∈ bottom) (lastMember : last ∈ left)
      (firstInside : (Box.segmentHull first.1 first.2).Contains point)
      (lastInside : (Box.segmentHull last.1 last.2).Contains point) : last.2 = first.1 := by
    have firstPoint := bottomPoint firstMember firstInside
    have lastPoint := leftPoint lastMember lastInside
    have firstBounds := horizontalEdges_bounds depth _ _ _ proper.1.le firstMember
    have lastBounds := verticalEdges_bounds depth _ _ _ proper.2.le ((mem_reverseEdges _ last.swap).mp lastMember)
    have firstCorner : first.1.re = box.xLower :=
      Basic.le_antisymm _ _ (firstPoint.1.trans_eq lastPoint.2.2) firstBounds.1
    have lastCorner : last.2.im = box.yLower :=
      Basic.le_antisymm _ _ (lastPoint.1.trans_eq firstPoint.2.2) lastBounds.1
    exact Gaussian.Basic.ext ((leftGeometry last lastMember).2.2.trans firstCorner.symm)
      (lastCorner.trans (bottomGeometry first firstMember).2.1.symm)
  have rightTop {first last : Edge} (firstMember : first ∈ right) (lastMember : last ∈ top)
      (firstInside : (Box.segmentHull first.1 first.2).Contains point)
      (lastInside : (Box.segmentHull last.1 last.2).Contains point) : first.2 = last.1 := by
    have firstPoint := rightPoint firstMember firstInside
    have lastPoint := topPoint lastMember lastInside
    have firstBounds := verticalEdges_bounds depth _ _ _ proper.2.le firstMember
    have lastBounds := horizontalEdges_bounds depth _ _ _ proper.1.le ((mem_reverseEdges _ last.swap).mp lastMember)
    have firstCorner : first.2.im = box.yUpper :=
      Basic.le_antisymm _ _ firstBounds.2 (lastPoint.2.2.symm.trans_le firstPoint.2.1)
    have lastCorner : last.1.re = box.xUpper :=
      Basic.le_antisymm _ _ lastBounds.2 (firstPoint.2.2.symm.trans_le lastPoint.2.1)
    exact Gaussian.Basic.ext ((rightGeometry first firstMember).2.2.trans lastCorner.symm)
      (firstCorner.trans (topGeometry last lastMember).2.1.symm)
  have topLeft {first last : Edge} (firstMember : first ∈ top) (lastMember : last ∈ left)
      (firstInside : (Box.segmentHull first.1 first.2).Contains point)
      (lastInside : (Box.segmentHull last.1 last.2).Contains point) : first.2 = last.1 := by
    have firstPoint := topPoint firstMember firstInside
    have lastPoint := leftPoint lastMember lastInside
    have firstBounds := horizontalEdges_bounds depth _ _ _ proper.1.le ((mem_reverseEdges _ first.swap).mp firstMember)
    have lastBounds := verticalEdges_bounds depth _ _ _ proper.2.le ((mem_reverseEdges _ last.swap).mp lastMember)
    have firstCorner : first.2.re = box.xLower :=
      Basic.le_antisymm _ _ (firstPoint.1.trans_eq lastPoint.2.2) firstBounds.1
    have lastCorner : last.1.im = box.yUpper :=
      Basic.le_antisymm _ _ lastBounds.2 (firstPoint.2.2.symm.trans_le lastPoint.2.1)
    exact Gaussian.Basic.ext (firstCorner.trans (leftGeometry last lastMember).2.1.symm)
      ((topGeometry first firstMember).2.2.trans lastCorner.symm)
  have bottomTop {first last : Edge} (firstMember : first ∈ bottom) (lastMember : last ∈ top)
      (firstInside : (Box.segmentHull first.1 first.2).Contains point)
      (lastInside : (Box.segmentHull last.1 last.2).Contains point) : False :=
    proper.2.ne ((bottomPoint firstMember firstInside).2.2.symm.trans (topPoint lastMember lastInside).2.2)
  have rightLeft {first last : Edge} (firstMember : first ∈ right) (lastMember : last ∈ left)
      (firstInside : (Box.segmentHull first.1 first.2).Contains point)
      (lastInside : (Box.segmentHull last.1 last.2).Contains point) : False :=
    proper.1.ne ((leftPoint lastMember lastInside).2.2.symm.trans (rightPoint firstMember firstInside).2.2)
  rcases Membership.mem_append.mp firstMember with firstBottom | firstRest
  · rcases Membership.mem_append.mp lastMember with lastBottom | lastRest
    · exact horizontalEdges_hull_intersection depth _ _ _ proper.1 firstBottom lastBottom firstInside lastInside
    · rcases Membership.mem_append.mp lastRest with lastRight | lastRest
      · exact Or.inr (Or.inl (bottomRight firstBottom lastRight firstInside lastInside))
      · rcases Membership.mem_append.mp lastRest with lastTop | lastLeft
        · exact False.elim (bottomTop firstBottom lastTop firstInside lastInside)
        · exact Or.inr (Or.inr (bottomLeft firstBottom lastLeft firstInside lastInside))
  · rcases Membership.mem_append.mp firstRest with firstRight | firstRest
    · rcases Membership.mem_append.mp lastMember with lastBottom | lastRest
      · exact exchange (Or.inr (Or.inl (bottomRight lastBottom firstRight lastInside firstInside)))
      · rcases Membership.mem_append.mp lastRest with lastRight | lastRest
        · exact verticalEdges_hull_intersection depth _ _ _ proper.2 firstRight lastRight firstInside lastInside
        · rcases Membership.mem_append.mp lastRest with lastTop | lastLeft
          · exact Or.inr (Or.inl (rightTop firstRight lastTop firstInside lastInside))
          · exact False.elim (rightLeft firstRight lastLeft firstInside lastInside)
    · rcases Membership.mem_append.mp firstRest with firstTop | firstLeft
      · rcases Membership.mem_append.mp lastMember with lastBottom | lastRest
        · exact False.elim (bottomTop lastBottom firstTop lastInside firstInside)
        · rcases Membership.mem_append.mp lastRest with lastRight | lastRest
          · exact exchange (Or.inr (Or.inl (rightTop lastRight firstTop lastInside firstInside)))
          · rcases Membership.mem_append.mp lastRest with lastTop | lastLeft
            · exact unswap (horizontalEdges_hull_intersection depth _ _ _ proper.1
                ((mem_reverseEdges _ first.swap).mp firstTop) ((mem_reverseEdges _ last.swap).mp lastTop)
                (swapped firstInside) (swapped lastInside))
            · exact Or.inr (Or.inl (topLeft firstTop lastLeft firstInside lastInside))
      · rcases Membership.mem_append.mp lastMember with lastBottom | lastRest
        · exact exchange (Or.inr (Or.inr (bottomLeft lastBottom firstLeft lastInside firstInside)))
        · rcases Membership.mem_append.mp lastRest with lastRight | lastRest
          · exact False.elim (rightLeft lastRight firstLeft lastInside firstInside)
          · rcases Membership.mem_append.mp lastRest with lastTop | lastLeft
            · exact exchange (Or.inr (Or.inl (topLeft lastTop firstLeft lastInside firstInside)))
            · exact unswap (verticalEdges_hull_intersection depth _ _ _ proper.2
                ((mem_reverseEdges _ first.swap).mp firstLeft) ((mem_reverseEdges _ last.swap).mp lastLeft)
                (swapped firstInside) (swapped lastInside))

/-- Failure of a strict hull gap classifies the original edges as equal or joined at a directed endpoint.

The coordinatewise maximum of the two lower hull bounds is an explicit
common rational point. The original rectangle-word intersection theorem
then supplies its edge or endpoint identity without an additional witness.
-/
theorem boundaryEdges_of_not_separated (depth : Nat) (box : Box) (proper : box.Proper)
    {first last : Edge} (firstMember : first ∈ boundaryEdges depth box)
    (lastMember : last ∈ boundaryEdges depth box)
    (notSeparated : ¬(Box.segmentHull first.1 first.2).Separated (Box.segmentHull last.1 last.2)) :
    first = last ∨ first.2 = last.1 ∨ last.2 = first.1 := by
  have inside := Box.contains_overlapPoint_of_not_separated notSeparated
  exact boundaryEdges_hull_intersection depth box proper firstMember lastMember inside.1 inside.2

/-- A proper original horizontal dyadic walk has no repeated directed subedge. -/
theorem horizontalEdges_nodup (depth : Nat) (lower upper height : Fraction.Rational)
    (proper : lower < upper) : (horizontalEdges depth lower upper height).Nodup := by
  induction depth generalizing lower upper with
  | zero => exact Nodup.nodup_singleton _
  | succ depth ih =>
      have middle := PreparedBoxPartitions.midpoint_between proper.1
      apply Nodup.nodup_append
        (ih lower _ (PreparedBoxPartitions.half_proper proper false))
        (ih _ upper (PreparedBoxPartitions.half_proper proper true))
      intro first firstMember last lastMember same
      have direction := horizontalEdges_geometry depth lower _ height
        (PreparedBoxPartitions.half_proper proper false) firstMember
      have left := horizontalEdges_bounds depth lower _ height middle.1 firstMember
      have right := horizontalEdges_bounds depth _ upper height middle.2 lastMember
      rewrite [← same] at right
      exact direction.1.2 (Basic.le_trans _ _ _ left.2 right.1)

/-- A proper original vertical dyadic walk has no repeated directed subedge. -/
theorem verticalEdges_nodup (depth : Nat) (horizontal lower upper : Fraction.Rational)
    (proper : lower < upper) : (verticalEdges depth horizontal lower upper).Nodup := by
  induction depth generalizing lower upper with
  | zero => exact Nodup.nodup_singleton _
  | succ depth ih =>
      have middle := PreparedBoxPartitions.midpoint_between proper.1
      apply Nodup.nodup_append
        (ih lower _ (PreparedBoxPartitions.half_proper proper false))
        (ih _ upper (PreparedBoxPartitions.half_proper proper true))
      intro first firstMember last lastMember same
      have direction := verticalEdges_geometry depth horizontal lower _
        (PreparedBoxPartitions.half_proper proper false) firstMember
      have lowerBound := verticalEdges_bounds depth horizontal lower _ middle.1 firstMember
      have upperBound := verticalEdges_bounds depth horizontal _ upper middle.2 lastMember
      rewrite [← same] at upperBound
      exact direction.1.2 (Basic.le_trans _ _ _ lowerBound.2 upperBound.1)

/-- Reversing order and orientation preserves the absence of repeated original coordinate edges. -/
theorem reverseEdges_nodup {edges : List Edge} (unique : edges.Nodup) : (reverseEdges edges).Nodup :=
  Nodup.nodup_map_of_injective (function := fun edge : Edge => edge.swap)
    (fun _ _ equal => congrArg Prod.swap equal) (Nodup.reverse unique)

/-- A horizontal edge with distinct real endpoints differs from every edge with constant real coordinate. -/
private theorem axis_ne {first last : Edge}
    (strict : first.1.re < first.2.re ∨ first.2.re < first.1.re)
    (constant : last.1.re = last.2.re) : first ≠ last := by
  intro same
  cases same
  rcases strict with forward | backward
  · rewrite [constant] at forward
    exact forward.2 (Basic.le_refl _)
  · rewrite [constant] at backward
    exact backward.2 (Basic.le_refl _)

/-- The complete original proper rectangle exterior has no repeated directed coordinate occurrence.

Each positive interval word is distinct and reversal preserves that property.
Strict horizontal and vertical directions separate transverse sides; the
proper rectangle's distinct frame coordinates separate parallel sides.
-/
theorem boundaryEdges_nodup (depth : Nat) (box : Box) (proper : box.Proper) :
    (boundaryEdges depth box).Nodup := by
  let bottom := horizontalEdges depth box.xLower box.xUpper box.yLower
  let right := verticalEdges depth box.xUpper box.yLower box.yUpper
  let top := reverseEdges (horizontalEdges depth box.xLower box.xUpper box.yUpper)
  let left := reverseEdges (verticalEdges depth box.xLower box.yLower box.yUpper)
  have bottomGeometry (edge : Edge) (member : edge ∈ bottom) :=
    horizontalEdges_geometry depth _ _ _ proper.1 member
  have rightGeometry (edge : Edge) (member : edge ∈ right) :=
    verticalEdges_geometry depth _ _ _ proper.2 member
  have topGeometry (edge : Edge) (member : edge ∈ top) :
      edge.2.re < edge.1.re ∧ edge.1.im = box.yUpper ∧ edge.2.im = box.yUpper := by
    have original := (mem_reverseEdges _ edge.swap).mp member
    have geometry := horizontalEdges_geometry depth _ _ _ proper.1 original
    exact ⟨geometry.1, geometry.2.2, geometry.2.1⟩
  have leftGeometry (edge : Edge) (member : edge ∈ left) :
      edge.2.im < edge.1.im ∧ edge.1.re = box.xLower ∧ edge.2.re = box.xLower := by
    have original := (mem_reverseEdges _ edge.swap).mp member
    have geometry := verticalEdges_geometry depth _ _ _ proper.2 original
    exact ⟨geometry.1, geometry.2.2, geometry.2.1⟩
  have bottomRight : ∀ first ∈ bottom, ∀ last ∈ right, first ≠ last := by
    intro first firstMember last lastMember
    exact axis_ne (.inl (bottomGeometry first firstMember).1)
      ((rightGeometry last lastMember).2.1.trans (rightGeometry last lastMember).2.2.symm)
  have bottomTop : ∀ first ∈ bottom, ∀ last ∈ top, first ≠ last := by
    intro first firstMember last lastMember same
    have height := (bottomGeometry first firstMember).2.1.symm.trans
      ((congrArg (fun edge : Edge => edge.1.im) same).trans (topGeometry last lastMember).2.1)
    exact proper.2.2 (height ▸ Basic.le_refl box.yLower)
  have bottomLeft : ∀ first ∈ bottom, ∀ last ∈ left, first ≠ last := by
    intro first firstMember last lastMember
    exact axis_ne (.inl (bottomGeometry first firstMember).1)
      ((leftGeometry last lastMember).2.1.trans (leftGeometry last lastMember).2.2.symm)
  have rightTop : ∀ first ∈ right, ∀ last ∈ top, first ≠ last := by
    intro first firstMember last lastMember
    exact Ne.symm (axis_ne (.inr (topGeometry last lastMember).1)
      ((rightGeometry first firstMember).2.1.trans (rightGeometry first firstMember).2.2.symm))
  have rightLeft : ∀ first ∈ right, ∀ last ∈ left, first ≠ last := by
    intro first firstMember last lastMember same
    have horizontal := (rightGeometry first firstMember).2.1.symm.trans
      ((congrArg (fun edge : Edge => edge.1.re) same).trans (leftGeometry last lastMember).2.1)
    exact proper.1.2 (horizontal.symm ▸ Basic.le_refl box.xUpper)
  have topLeft : ∀ first ∈ top, ∀ last ∈ left, first ≠ last := by
    intro first firstMember last lastMember
    exact axis_ne (.inr (topGeometry first firstMember).1)
      ((leftGeometry last lastMember).2.1.trans (leftGeometry last lastMember).2.2.symm)
  have topLeftUnique := Nodup.nodup_append
    (reverseEdges_nodup (horizontalEdges_nodup depth _ _ _ proper.1))
    (reverseEdges_nodup (verticalEdges_nodup depth _ _ _ proper.2)) topLeft
  have rightUnique : (right ++ (top ++ left)).Nodup := by
    apply Nodup.nodup_append (verticalEdges_nodup depth _ _ _ proper.2) topLeftUnique
    intro first firstMember last lastMember
    rcases Membership.mem_append.mp lastMember with topMember | leftMember
    · exact rightTop first firstMember last topMember
    · exact rightLeft first firstMember last leftMember
  apply Nodup.nodup_append (horizontalEdges_nodup depth _ _ _ proper.1) rightUnique
  intro first firstMember last lastMember
  rcases Membership.mem_append.mp lastMember with rightMember | remaining
  · exact bottomRight first firstMember last rightMember
  · rcases Membership.mem_append.mp remaining with topMember | leftMember
    · exact bottomTop first firstMember last topMember
    · exact bottomLeft first firstMember last leftMember

/-- A coordinate subedge has one of the proper rectangle exterior's four strict oriented side directions. -/
private def Direction (box : Box) (edge : Edge) : Prop :=
  (edge.1.re < edge.2.re ∧ edge.1.im = box.yLower ∧ edge.2.im = box.yLower) ∨
    (edge.1.im < edge.2.im ∧ edge.1.re = box.xUpper ∧ edge.2.re = box.xUpper) ∨
    (edge.2.re < edge.1.re ∧ edge.1.im = box.yUpper ∧ edge.2.im = box.yUpper) ∨
    (edge.2.im < edge.1.im ∧ edge.1.re = box.xLower ∧ edge.2.re = box.xLower)

/-- Every actual exterior occurrence has its original strict counterclockwise side direction. -/
private theorem boundaryEdges_direction (depth : Nat) (box : Box) (proper : box.Proper)
    {edge : Edge} (member : edge ∈ boundaryEdges depth box) : Direction box edge := by
  rcases Membership.mem_append.mp member with bottom | remaining
  · exact .inl (horizontalEdges_geometry depth _ _ _ proper.1 bottom)
  · rcases Membership.mem_append.mp remaining with right | remaining
    · exact .inr (.inl (verticalEdges_geometry depth _ _ _ proper.2 right))
    · rcases Membership.mem_append.mp remaining with top | left
      · rcases Map.mem_map.mp top with ⟨original, included, same⟩
        have geometry := horizontalEdges_geometry depth _ _ _ proper.1 ((Reverse.mem_reverse _).mp included)
        subst edge
        exact .inr (.inr (.inl ⟨geometry.1, geometry.2.2, geometry.2.1⟩))
      · rcases Map.mem_map.mp left with ⟨original, included, same⟩
        have geometry := verticalEdges_geometry depth _ _ _ proper.2 ((Reverse.mem_reverse _).mp included)
        subst edge
        exact .inr (.inr (.inr ⟨geometry.1, geometry.2.2, geometry.2.1⟩))

/-- An actual exterior subedge cannot reverse the positive side of a proper contained rectangle.

The directed exterior side gives both its strict tangent direction and
its normal coordinate. A reversed inner side either points in the wrong
direction or places the proper inner interval beyond that outer bound.
-/
theorem boundaryEdges_not_reverse_side (depth : Nat) (outer : Box) (outerProper : outer.Proper)
    {inner : Box} (innerProper : inner.Proper) (contained : inner.Refines outer) {edge : Edge}
    (member : edge ∈ boundaryEdges depth outer) : ¬ Side inner edge.swap := by
  intro side
  have direction := boundaryEdges_direction depth outer outerProper member
  have restored : edge.swap.swap = edge := by cases edge; rfl
  rcases side with bottom | right | top | left
  · have swapped : edge = ⟨Box.Gaussian.Corners.lowerRight inner, Box.Gaussian.Corners.lowerLeft inner⟩ :=
      restored.symm.trans (congrArg Prod.swap bottom)
    rewrite [swapped] at direction
    rcases direction with outBottom | outRight | outTop | outLeft
    · exact innerProper.1.2 outBottom.1.1
    · exact outRight.1.2 (Basic.le_refl _)
    · exact innerProper.2.2 (contained.2.2.2.trans_eq outTop.2.1.symm)
    · exact outLeft.1.2 (Basic.le_refl _)
  · have swapped : edge = ⟨Box.Gaussian.Corners.upperRight inner, Box.Gaussian.Corners.lowerRight inner⟩ :=
      restored.symm.trans (congrArg Prod.swap right)
    rewrite [swapped] at direction
    rcases direction with outBottom | outRight | outTop | outLeft
    · exact outBottom.1.2 (Basic.le_refl _)
    · exact innerProper.2.2 outRight.1.1
    · exact outTop.1.2 (Basic.le_refl _)
    · exact innerProper.1.2 (outLeft.2.1.trans_le contained.1)
  · have swapped : edge = ⟨Box.Gaussian.Corners.upperLeft inner, Box.Gaussian.Corners.upperRight inner⟩ :=
      restored.symm.trans (congrArg Prod.swap top)
    rewrite [swapped] at direction
    rcases direction with outBottom | outRight | outTop | outLeft
    · exact innerProper.2.2 (outBottom.2.1.trans_le contained.2.2.1)
    · exact outRight.1.2 (Basic.le_refl _)
    · exact innerProper.1.2 outTop.1.1
    · exact outLeft.1.2 (Basic.le_refl _)
  · have swapped : edge = ⟨Box.Gaussian.Corners.lowerLeft inner, Box.Gaussian.Corners.upperLeft inner⟩ :=
      restored.symm.trans (congrArg Prod.swap left)
    rewrite [swapped] at direction
    rcases direction with outBottom | outRight | outTop | outLeft
    · exact outBottom.1.2 (Basic.le_refl _)
    · exact innerProper.1.2 (contained.2.1.trans_eq outRight.2.1.symm)
    · exact outTop.1.2 (Basic.le_refl _)
    · exact innerProper.2.2 outLeft.1.1

/-- Every unit parameter of an actual dyadic perimeter subedge lies on the same original rectangle boundary.

Endpoint containment gives closed-box convexity. The original strict side
direction identifies the unchanged real or imaginary boundary coordinate,
including both retained subedge endpoints.
-/
theorem boundaryEdges_onBoundary (depth : Nat) (box : Box) (proper : box.Proper)
    {edge : Edge} (member : edge ∈ boundaryEdges depth box) {time : Fraction.Rational}
    (inside : 0 ≤ time ∧ time ≤ 1) :
    Box.Boundary.OnBoxBoundary box (Affine.line edge.1 (edge.2 - edge.1) time) := by
  have endpoints := boundaryEdges_contains depth box member
  refine ⟨Box.contains_line endpoints.1 endpoints.2 inside, ?_⟩
  rcases boundaryEdges_direction depth box proper member with bottom | right | top | left
  · exact Or.inr (Or.inr (Or.inl ((Affine.Segment.line_im_of_eq edge.1 edge.2
      (bottom.2.1.trans bottom.2.2.symm) time).trans bottom.2.1)))
  · exact Or.inr (Or.inl ((Affine.Segment.line_re_of_eq edge.1 edge.2
      (right.2.1.trans right.2.2.symm) time).trans right.2.1))
  · exact Or.inr (Or.inr (Or.inr ((Affine.Segment.line_im_of_eq edge.1 edge.2
      (top.2.1.trans top.2.2.symm) time).trans top.2.1)))
  · exact Or.inl ((Affine.Segment.line_re_of_eq edge.1 edge.2
      (left.2.1.trans left.2.2.symm) time).trans left.2.1)

/-- Reversing an original perimeter subedge preserves whole-segment membership in the same rectangle boundary. -/
theorem reverse_boundaryEdges_onBoundary (depth : Nat) (box : Box) (proper : box.Proper)
    {edge : Edge} (member : edge.swap ∈ boundaryEdges depth box) {time : Fraction.Rational}
    (inside : 0 ≤ time ∧ time ≤ 1) :
    Box.Boundary.OnBoxBoundary box (Affine.line edge.1 (edge.2 - edge.1) time) := by
  have complement : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct inside.2,
      (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by decide)⟩
  exact Eq.mp (congrArg (fun point => Box.Boundary.OnBoxBoundary box point)
    (Affine.Segment.line_reverse edge.1 edge.2 time)) (boundaryEdges_onBoundary depth box proper member complement)

/-- Strict rational endpoint order excludes equality of those same endpoints. -/
private theorem strict_ne {first last : Fraction.Rational} (ordered : first < last) : first ≠ last := by
  intro same
  subst last
  exact ordered.2 (Basic.le_refl first)

/-- A proper rectangle cannot contain both directions of the same strict exterior subedge. -/
private theorem direction_opposite_false {box : Box} (proper : box.Proper) {edge : Edge}
    (forward : Direction box edge) (backward : Direction box edge.swap) : False := by
  rcases forward with bottom | right | top | left
  · rcases backward with bottomReverse | rightReverse | topReverse | leftReverse
    · exact bottom.1.2 bottomReverse.1.1
    · exact strict_ne bottom.1 (rightReverse.2.2.trans rightReverse.2.1.symm)
    · exact strict_ne proper.2 (bottom.2.1.symm.trans topReverse.2.2)
    · exact strict_ne bottom.1 (leftReverse.2.2.trans leftReverse.2.1.symm)
  · rcases backward with bottomReverse | rightReverse | topReverse | leftReverse
    · exact strict_ne right.1 (bottomReverse.2.2.trans bottomReverse.2.1.symm)
    · exact right.1.2 rightReverse.1.1
    · exact strict_ne right.1 (topReverse.2.2.trans topReverse.2.1.symm)
    · exact strict_ne proper.1 (leftReverse.2.2.symm.trans right.2.1)
  · rcases backward with bottomReverse | rightReverse | topReverse | leftReverse
    · exact strict_ne proper.2 (bottomReverse.2.2.symm.trans top.2.1)
    · exact strict_ne top.1 (rightReverse.2.1.trans rightReverse.2.2.symm)
    · exact top.1.2 topReverse.1.1
    · exact strict_ne top.1 (leftReverse.2.1.trans leftReverse.2.2.symm)
  · rcases backward with bottomReverse | rightReverse | topReverse | leftReverse
    · exact strict_ne left.1 (bottomReverse.2.1.trans bottomReverse.2.2.symm)
    · exact strict_ne proper.1 (left.2.1.symm.trans rightReverse.2.2)
    · exact strict_ne left.1 (topReverse.2.1.trans topReverse.2.2.symm)
    · exact left.1.2 leftReverse.1.1

/-- Every original computed exterior edge of a proper rectangle has distinct coordinate endpoints. -/
theorem boundaryEdges_nonloop (depth : Nat) (box : Box) (proper : box.Proper)
    {edge : Edge} (member : edge ∈ boundaryEdges depth box) : edge.1 ≠ edge.2 := by
  intro same
  rcases boundaryEdges_direction depth box proper member with bottom | right | top | left
  · exact strict_ne bottom.1 (congrArg (fun point : Gaussian.Basic.Canonical => point.re) same)
  · exact strict_ne right.1 (congrArg (fun point : Gaussian.Basic.Canonical => point.im) same)
  · exact strict_ne top.1 (congrArg (fun point : Gaussian.Basic.Canonical => point.re) same.symm)
  · exact strict_ne left.1 (congrArg (fun point : Gaussian.Basic.Canonical => point.im) same.symm)

/-- No two original computed exterior occurrences of a proper rectangle carry opposite coordinate directions. -/
theorem boundaryEdges_noOpposite (depth : Nat) (box : Box) (proper : box.Proper)
    {first last : Edge} (firstMember : first ∈ boundaryEdges depth box)
    (lastMember : last ∈ boundaryEdges depth box) : first ≠ last.swap := by
  intro same
  subst first
  exact direction_opposite_false proper (boundaryEdges_direction depth box proper lastMember)
    (boundaryEdges_direction depth box proper firstMember)

/-- Original rectangle edge directions meeting at a displayed affine point have nonnegative dot product.

Each full edge retains its original side orientation. Opposite side lines
cannot share that displayed point in a proper rectangle; equal and
perpendicular orientations give the nonnegative coordinate products.
-/
theorem boundaryEdges_dot_nonneg_at_point (depth : Nat) (box : Box) (proper : box.Proper)
    {first last : Edge} (firstMember : first ∈ boundaryEdges depth box)
    (lastMember : last ∈ boundaryEdges depth box) (firstTime lastTime : Fraction.Rational)
    (joined : Affine.line first.1 (first.2 - first.1) firstTime =
      Affine.line last.1 (last.2 - last.1) lastTime) :
    0 ≤ (first.2 - first.1).re * (last.2 - last.1).re +
      (first.2 - first.1).im * (last.2 - last.1).im := by
  have horizontalAt (edge : Edge) (level : Fraction.Rational)
      (first : edge.1.im = level) (last : edge.2.im = level) (time : Fraction.Rational) :
      (Affine.line edge.1 (edge.2 - edge.1) time).im = level :=
    (Affine.Segment.line_im_of_eq edge.1 edge.2 (first.trans last.symm) time).trans first
  have verticalAt (edge : Edge) (level : Fraction.Rational)
      (first : edge.1.re = level) (last : edge.2.re = level) (time : Fraction.Rational) :
      (Affine.line edge.1 (edge.2 - edge.1) time).re = level :=
    (Affine.Segment.line_re_of_eq edge.1 edge.2 (first.trans last.symm) time).trans first
  have differenceZero (value : Fraction.Rational) : value - value = 0 := by ring1
  have horizontal (left right : Edge) (leftFlat : left.1.im = left.2.im)
      (product : 0 ≤ (left.2.re - left.1.re) * (right.2.re - right.1.re)) :
      0 ≤ (left.2 - left.1).re * (right.2 - right.1).re +
        (left.2 - left.1).im * (right.2 - right.1).im := by
    change 0 ≤ (left.2.re - left.1.re) * (right.2.re - right.1.re) +
      (left.2.im - left.1.im) * (right.2.im - right.1.im)
    rewrite [leftFlat, differenceZero, Fraction.Field.zero_mul_direct]
    exact product.trans_eq (by ring1)
  have vertical (left right : Edge) (leftFlat : left.1.re = left.2.re)
      (product : 0 ≤ (left.2.im - left.1.im) * (right.2.im - right.1.im)) :
      0 ≤ (left.2 - left.1).re * (right.2 - right.1).re +
        (left.2 - left.1).im * (right.2 - right.1).im := by
    change 0 ≤ (left.2.re - left.1.re) * (right.2.re - right.1.re) +
      (left.2.im - left.1.im) * (right.2.im - right.1.im)
    rewrite [leftFlat, differenceZero, Fraction.Field.zero_mul_direct]
    exact product.trans_eq (Fraction.Field.zero_add _).symm
  have perpendicular (left right : Edge) (leftFlat : left.1.im = left.2.im)
      (rightFlat : right.1.re = right.2.re) :
      0 ≤ (left.2 - left.1).re * (right.2 - right.1).re +
        (left.2 - left.1).im * (right.2 - right.1).im := by
    change 0 ≤ (left.2.re - left.1.re) * (right.2.re - right.1.re) +
      (left.2.im - left.1.im) * (right.2.im - right.1.im)
    rewrite [leftFlat, rightFlat, differenceZero, differenceZero,
      Fraction.Field.zero_mul_direct, Fraction.Field.mul_zero_direct, Fraction.Field.zero_add]
    exact Basic.le_refl _
  have negativeProduct {a b c d : Fraction.Rational} (first : a < b) (last : c < d) :
      0 ≤ (a - b) * (c - d) :=
    (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct first.le)
      (Arithmetic.sub_nonneg_direct last.le)).trans_eq (by ring1)
  rcases boundaryEdges_direction depth box proper firstMember with firstSide | firstSide | firstSide | firstSide <;>
    rcases boundaryEdges_direction depth box proper lastMember with lastSide | lastSide | lastSide | lastSide
  · exact horizontal first last (firstSide.2.1.trans firstSide.2.2.symm)
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct firstSide.1.le)
        (Arithmetic.sub_nonneg_direct lastSide.1.le))
  · exact perpendicular first last (firstSide.2.1.trans firstSide.2.2.symm)
      (lastSide.2.1.trans lastSide.2.2.symm)
  · have firstCoordinate := horizontalAt first box.yLower firstSide.2.1 firstSide.2.2 firstTime
    have lastCoordinate := horizontalAt last box.yUpper lastSide.2.1 lastSide.2.2 lastTime
    have impossible : box.yLower = box.yUpper := firstCoordinate.symm.trans
      ((congrArg (fun point : Gaussian.Basic.Canonical => point.im) joined).trans lastCoordinate)
    exact False.elim (proper.2.2 ((Basic.le_refl _).trans_eq impossible.symm))
  · exact perpendicular first last (firstSide.2.1.trans firstSide.2.2.symm)
      (lastSide.2.1.trans lastSide.2.2.symm)
  · exact (perpendicular last first (lastSide.2.1.trans lastSide.2.2.symm)
      (firstSide.2.1.trans firstSide.2.2.symm)).trans_eq (by ring1)
  · exact vertical first last (firstSide.2.1.trans firstSide.2.2.symm)
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct firstSide.1.le)
        (Arithmetic.sub_nonneg_direct lastSide.1.le))
  · exact (perpendicular last first (lastSide.2.1.trans lastSide.2.2.symm)
      (firstSide.2.1.trans firstSide.2.2.symm)).trans_eq (by ring1)
  · have firstCoordinate := verticalAt first box.xUpper firstSide.2.1 firstSide.2.2 firstTime
    have lastCoordinate := verticalAt last box.xLower lastSide.2.1 lastSide.2.2 lastTime
    have impossible : box.xUpper = box.xLower := firstCoordinate.symm.trans
      ((congrArg (fun point : Gaussian.Basic.Canonical => point.re) joined).trans lastCoordinate)
    exact False.elim (proper.1.2 ((Basic.le_refl _).trans_eq impossible))
  · have firstCoordinate := horizontalAt first box.yUpper firstSide.2.1 firstSide.2.2 firstTime
    have lastCoordinate := horizontalAt last box.yLower lastSide.2.1 lastSide.2.2 lastTime
    have impossible : box.yUpper = box.yLower := firstCoordinate.symm.trans
      ((congrArg (fun point : Gaussian.Basic.Canonical => point.im) joined).trans lastCoordinate)
    exact False.elim (proper.2.2 ((Basic.le_refl _).trans_eq impossible))
  · exact perpendicular first last (firstSide.2.1.trans firstSide.2.2.symm)
      (lastSide.2.1.trans lastSide.2.2.symm)
  · exact horizontal first last (firstSide.2.1.trans firstSide.2.2.symm) (negativeProduct firstSide.1 lastSide.1)
  · exact perpendicular first last (firstSide.2.1.trans firstSide.2.2.symm)
      (lastSide.2.1.trans lastSide.2.2.symm)
  · exact (perpendicular last first (lastSide.2.1.trans lastSide.2.2.symm)
      (firstSide.2.1.trans firstSide.2.2.symm)).trans_eq (by ring1)
  · have firstCoordinate := verticalAt first box.xLower firstSide.2.1 firstSide.2.2 firstTime
    have lastCoordinate := verticalAt last box.xUpper lastSide.2.1 lastSide.2.2 lastTime
    have impossible : box.xLower = box.xUpper := firstCoordinate.symm.trans
      ((congrArg (fun point : Gaussian.Basic.Canonical => point.re) joined).trans lastCoordinate)
    exact False.elim (proper.1.2 ((Basic.le_refl _).trans_eq impossible.symm))
  · exact (perpendicular last first (lastSide.2.1.trans lastSide.2.2.symm)
      (firstSide.2.1.trans firstSide.2.2.symm)).trans_eq (by ring1)
  · exact vertical first last (firstSide.2.1.trans firstSide.2.2.symm) (negativeProduct firstSide.1 lastSide.1)

/-- Consecutive exterior subedges of a proper rectangle have nonnegative forward dot product.

The retained side directions are either parallel with the same orientation
or perpendicular. Opposite sides cannot share the displayed join because
the corresponding rectangle interval is proper.
-/
theorem boundaryEdges_dot_nonneg (depth : Nat) (box : Box) (proper : box.Proper)
    {first last : Edge} (firstMember : first ∈ boundaryEdges depth box)
    (lastMember : last ∈ boundaryEdges depth box) (joined : first.2 = last.1) :
    0 ≤ (first.2 - first.1).re * (last.2 - last.1).re +
      (first.2 - first.1).im * (last.2 - last.1).im := by
  apply boundaryEdges_dot_nonneg_at_point depth box proper firstMember lastMember 1 0
  rewrite [Affine.Segment.line_segment_one, Affine.Segment.line_segment_zero, joined]
  rfl

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
