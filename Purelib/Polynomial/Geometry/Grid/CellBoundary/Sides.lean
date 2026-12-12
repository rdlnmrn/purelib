module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
public import Purelib.Geometry.Rectangle.Partition.GridSide
import Purelib.Data.List.Membership
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction

open Purelib.Data.Gaussian

/-! The original grid sides select the four retained dyadic exterior words.
Strict coordinate direction identifies each actual occurrence without
rebuilding those words. Matching cells retain exactly reversed side words.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition

/-- A proper contained neighbor cannot lie beyond an original ambient side.

The original side equality identifies the wrong endpoint of the neighbor
with the ambient extremum. Its positive width contradicts its same retained
ambient refinement, independent of the transverse matching coordinates.
-/
theorem exterior_not_matching (side : GridSide) {source target ambient : Box}
    (exterior : side.Exterior source ambient) (proper : target.Proper) (inside : target.Refines ambient) :
    ¬side.Matches source target := by
  cases side with
  | bottom =>
      intro matching
      apply proper.2.2
      rewrite [← matching.2.2, exterior]
      exact inside.2.2.1
  | right =>
      intro matching
      apply proper.1.2
      rewrite [← matching.2.2, exterior]
      exact inside.2.1
  | top =>
      intro matching
      apply proper.2.2
      rewrite [← matching.2.2, exterior]
      exact inside.2.2.2
  | left =>
      intro matching
      apply proper.1.2
      rewrite [← matching.2.2, exterior]
      exact inside.1

/-- A proper rectangle cannot match one of its own sides as an adjacent rectangle. -/
theorem matches_not_self (side : GridSide) {box : Box} (proper : box.Proper) : ¬side.Matches box box := by
  cases side with
  | bottom =>
      intro matching
      apply proper.2.2
      rewrite [matching.2.2]
      exact Basic.le_refl _
  | right =>
      intro matching
      apply proper.1.2
      rewrite [matching.2.2]
      exact Basic.le_refl _
  | top =>
      intro matching
      apply proper.2.2
      rewrite [matching.2.2]
      exact Basic.le_refl _
  | left =>
      intro matching
      apply proper.1.2
      rewrite [matching.2.2]
      exact Basic.le_refl _

/-- Rectangles meeting along the same retained side cannot have a positive coordinate gap.

The original directed side start belongs to both closed rectangles. Their
shared endpoint therefore contradicts any strict separation certificate,
including when either rectangle has a degenerate coordinate interval.
-/
theorem matches_not_separated (side : GridSide) {first last : Box} (matching : side.Matches first last) :
    ¬first.Separated last := by
  intro separated
  have firstInside : first.Contains (side.start first) := by
    cases side with
    | bottom => exact ⟨Basic.le_refl _, first.x_valid, Basic.le_refl _, first.y_valid⟩
    | right => exact ⟨first.x_valid, Basic.le_refl _, Basic.le_refl _, first.y_valid⟩
    | top => exact ⟨first.x_valid, Basic.le_refl _, first.y_valid, Basic.le_refl _⟩
    | left => exact ⟨Basic.le_refl _, first.x_valid, first.y_valid, Basic.le_refl _⟩
  have lastInside : last.Contains (side.start first) := by
    cases side with
    | bottom =>
        change last.Contains ⟨first.xLower, first.yLower⟩
        rewrite [matching.1, matching.2.2]
        exact ⟨Basic.le_refl _, last.x_valid, last.y_valid, Basic.le_refl _⟩
    | right =>
        change last.Contains ⟨first.xUpper, first.yLower⟩
        rewrite [matching.2.2, matching.1]
        exact ⟨Basic.le_refl _, last.x_valid, Basic.le_refl _, last.y_valid⟩
    | top =>
        change last.Contains ⟨first.xUpper, first.yUpper⟩
        rewrite [matching.2.1, matching.2.2]
        exact ⟨last.x_valid, Basic.le_refl _, Basic.le_refl _, last.y_valid⟩
    | left =>
        change last.Contains ⟨first.xLower, first.yUpper⟩
        rewrite [matching.2.2, matching.2.1]
        exact ⟨last.x_valid, Basic.le_refl _, last.y_valid, Basic.le_refl _⟩
  exact separated.points_ne firstInside lastInside rfl

/-- Every side of a strictly interior rectangle differs from the corresponding ambient side. -/
theorem strictInterior_not_exterior (side : GridSide) {box ambient : Box} (inside : box.StrictInterior ambient) :
    ¬side.Exterior box ambient := by
  cases side with
  | bottom =>
      intro equal
      apply inside.bottom.2
      rewrite [equal]
      exact Basic.le_refl _
  | right =>
      intro equal
      apply inside.right.2
      rewrite [equal]
      exact Basic.le_refl _
  | top =>
      intro equal
      apply inside.top.2
      rewrite [equal]
      exact Basic.le_refl _
  | left =>
      intro equal
      apply inside.left.2
      rewrite [equal]
      exact Basic.le_refl _

/-- Read the same original dyadic word on one counterclockwise rectangle side.

Bottom and right use the original positive subedge words. Top and left
reverse both order and orientation, preserving every original occurrence.
-/
@[expose] def edges (side : GridSide) (depth : Nat) (box : Box) : List PreparedBoxBoundary.Edge :=
  match side with
  | .bottom => PreparedBoxBoundary.horizontalEdges depth box.xLower box.xUpper box.yLower
  | .right => PreparedBoxBoundary.verticalEdges depth box.xUpper box.yLower box.yUpper
  | .top => PreparedBoxBoundary.reverseEdges
      (PreparedBoxBoundary.horizontalEdges depth box.xLower box.xUpper box.yUpper)
  | .left => PreparedBoxBoundary.reverseEdges
      (PreparedBoxBoundary.verticalEdges depth box.xLower box.yLower box.yUpper)

/-- Every retained side has exactly one original subedge per dyadic interval, in its actual orientation. -/
theorem edges_length (side : GridSide) (depth : Nat) (box : Box) : (side.edges depth box).length = 2 ^ depth := by
  cases side with
  | bottom => exact PreparedBoxBoundary.horizontalEdges_length depth _ _ _
  | right => exact PreparedBoxBoundary.verticalEdges_length depth _ _ _
  | top =>
      exact (PreparedBoxBoundary.reverseEdges_length _).trans (PreparedBoxBoundary.horizontalEdges_length depth _ _ _)
  | left =>
      exact (PreparedBoxBoundary.reverseEdges_length _).trans (PreparedBoxBoundary.verticalEdges_length depth _ _ _)

/-- Select a rectangle-side direction using only the displayed ordered endpoint coordinates.

The three strict tests select bottom, right and top in order; the remaining
direction is left. Proper dyadic side occurrences have their exact original
side by `edgeSide_eq`, and `classify` retains its membership certificate.
-/
@[expose] def edgeSide (edge : PreparedBoxBoundary.Edge) : GridSide :=
  if edge.1.re < edge.2.re then .bottom
  else if edge.1.im < edge.2.im then .right
  else if edge.2.re < edge.1.re then .top
  else .left

/-- Every occurrence in a proper original dyadic side word selects that same side. -/
theorem edgeSide_eq (side : GridSide) (depth : Nat) (box : Box) (proper : box.Proper)
    {edge : PreparedBoxBoundary.Edge} (member : edge ∈ side.edges depth box) : edgeSide edge = side := by
  cases side with
  | bottom =>
      have geometry := PreparedBoxBoundary.horizontalEdges_geometry depth _ _ _ proper.1 member
      unfold edgeSide
      rewrite [ite_eq_left geometry.1]
      rfl
  | right =>
      have geometry := PreparedBoxBoundary.verticalEdges_geometry depth _ _ _ proper.2 member
      have noHorizontal : ¬ edge.1.re < edge.2.re := by
        rewrite [geometry.2.1, geometry.2.2]
        exact fun strict => strict.2 (Basic.le_refl _)
      unfold edgeSide
      rewrite [ite_eq_right noHorizontal, ite_eq_left geometry.1]
      rfl
  | top =>
      rcases Map.mem_map.mp member with ⟨original, included, same⟩
      have geometry := PreparedBoxBoundary.horizontalEdges_geometry depth _ _ _ proper.1
        ((Reverse.mem_reverse _).mp included)
      subst edge
      have noHorizontal : ¬ original.2.re < original.1.re := fun reversed => geometry.1.2 reversed.1
      have noVertical : ¬ original.2.im < original.1.im := by
        rewrite [geometry.2.1, geometry.2.2]
        exact fun strict => strict.2 (Basic.le_refl _)
      unfold edgeSide
      dsimp only [Prod.swap]
      rewrite [ite_eq_right noHorizontal, ite_eq_right noVertical, ite_eq_left geometry.1]
      rfl
  | left =>
      rcases Map.mem_map.mp member with ⟨original, included, same⟩
      have geometry := PreparedBoxBoundary.verticalEdges_geometry depth _ _ _ proper.2
        ((Reverse.mem_reverse _).mp included)
      subst edge
      have noHorizontal : ¬ original.2.re < original.1.re := by
        rewrite [geometry.2.1, geometry.2.2]
        exact fun strict => strict.2 (Basic.le_refl _)
      have noVertical : ¬ original.2.im < original.1.im := fun reversed => geometry.1.2 reversed.1
      have noReverseHorizontal : ¬ original.1.re < original.2.re := by
        rewrite [geometry.2.1, geometry.2.2]
        exact fun strict => strict.2 (Basic.le_refl _)
      unfold edgeSide
      dsimp only [Prod.swap]
      rewrite [ite_eq_right noHorizontal, ite_eq_right noVertical, ite_eq_right noReverseHorizontal]
      rfl

/-- Reversing an actual proper side occurrence selects the opposite original side direction. -/
theorem edgeSide_reverse_eq (side : GridSide) (depth : Nat) (box : Box) (proper : box.Proper)
    {edge : PreparedBoxBoundary.Edge} (member : edge ∈ side.edges depth box) :
    edgeSide edge.swap = side.opposite := by
  cases side with
  | bottom =>
      have geometry := PreparedBoxBoundary.horizontalEdges_geometry depth _ _ _ proper.1 member
      have noHorizontal : ¬ edge.2.re < edge.1.re := fun reversed => geometry.1.2 reversed.1
      have noVertical : ¬ edge.2.im < edge.1.im := by
        rewrite [geometry.2.1, geometry.2.2]
        exact fun strict => strict.2 (Basic.le_refl _)
      unfold edgeSide
      dsimp only [Prod.swap]
      rewrite [ite_eq_right noHorizontal, ite_eq_right noVertical, ite_eq_left geometry.1]
      rfl
  | right =>
      have geometry := PreparedBoxBoundary.verticalEdges_geometry depth _ _ _ proper.2 member
      have noHorizontal : ¬ edge.2.re < edge.1.re := by
        rewrite [geometry.2.1, geometry.2.2]
        exact fun strict => strict.2 (Basic.le_refl _)
      have noVertical : ¬ edge.2.im < edge.1.im := fun reversed => geometry.1.2 reversed.1
      have noReverseHorizontal : ¬ edge.1.re < edge.2.re := by
        rewrite [geometry.2.1, geometry.2.2]
        exact fun strict => strict.2 (Basic.le_refl _)
      unfold edgeSide
      dsimp only [Prod.swap]
      rewrite [ite_eq_right noHorizontal, ite_eq_right noVertical, ite_eq_right noReverseHorizontal]
      rfl
  | top =>
      have original := (PreparedBoxBoundary.mem_reverseEdges _ edge.swap).mp member
      have geometry := PreparedBoxBoundary.horizontalEdges_geometry depth _ _ _ proper.1 original
      unfold edgeSide
      rewrite [ite_eq_left geometry.1]
      rfl
  | left =>
      have original := (PreparedBoxBoundary.mem_reverseEdges _ edge.swap).mp member
      have geometry := PreparedBoxBoundary.verticalEdges_geometry depth _ _ _ proper.2 original
      have noHorizontal : ¬ edge.swap.1.re < edge.swap.2.re := by
        rewrite [geometry.2.1, geometry.2.2]
        exact fun strict => strict.2 (Basic.le_refl _)
      unfold edgeSide
      rewrite [ite_eq_right noHorizontal, ite_eq_left geometry.1]
      rfl

/-- Each original dyadic side occurrence belongs to the same complete original rectangle exterior. -/
theorem edges_mem_boundary (side : GridSide) (depth : Nat) (box : Box)
    {edge : PreparedBoxBoundary.Edge} (member : edge ∈ side.edges depth box) :
    edge ∈ PreparedBoxBoundary.boundaryEdges depth box := by
  cases side with
  | bottom => exact Membership.mem_append.mpr (.inl member)
  | right => exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl member)))
  | top =>
      exact Membership.mem_append.mpr
        (.inr (Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl member)))))
  | left =>
      exact Membership.mem_append.mpr
        (.inr (Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr member)))))

/-- Selecting a fixed geometric side retains all and only the same original side word. -/
private theorem filter_fixed_side (side selected : GridSide) (depth : Nat) (box : Box) (proper : box.Proper) :
    (side.edges depth box).filter (fun edge => decide (edgeSide edge = selected)) =
      if side = selected then side.edges depth box else [] := by
  generalize same : side.edges depth box = entries
  have fixed : ∀ edge ∈ entries, edgeSide edge = side := by
    intro edge member
    exact edgeSide_eq side depth box proper (same.symm ▸ member)
  clear same
  by_cases equal : side = selected
  · rewrite [ite_eq_left equal]
    revert fixed
    induction entries with
    | nil => intro fixed; rfl
    | cons head tail ih =>
        intro fixed
        have accepted := decide_eq_true ((fixed head List.mem_cons_self).trans equal)
        rewrite [Filter.filter_cons_of_pos
          (predicate := fun edge : PreparedBoxBoundary.Edge => decide (edgeSide edge = selected))
          (head := head) (tail := tail) accepted]
        exact congrArg (List.cons head) (ih (fun edge member => fixed edge (List.mem_cons_of_mem _ member)))
  · rewrite [ite_eq_right equal]
    revert fixed
    induction entries with
    | nil => intro fixed; rfl
    | cons head tail ih =>
        intro fixed
        have rejected : ¬decide (edgeSide head = selected) = true := by
          intro accepted
          exact equal ((fixed head List.mem_cons_self).symm.trans (of_decide_eq_true accepted))
        rewrite [Filter.filter_cons_of_neg
          (predicate := fun edge : PreparedBoxBoundary.Edge => decide (edgeSide edge = selected))
          (head := head) (tail := tail) rejected]
        exact ih (fun edge member => fixed edge (List.mem_cons_of_mem _ member))

/-- Filtering the original full dyadic exterior by direction gives its literal native side word.

Every signed occurrence remains in its original position inside the selected
side. The four original side blocks and their exact direction readbacks
prove equality of ordered lists, not only a membership equivalence.
-/
theorem filter_boundaryEdges (side : GridSide) (depth : Nat) (box : Box) (proper : box.Proper) :
    (PreparedBoxBoundary.boundaryEdges depth box).filter (fun edge => decide (edgeSide edge = side)) =
      side.edges depth box := by
  change ((GridSide.bottom.edges depth box) ++ ((GridSide.right.edges depth box) ++
    ((GridSide.top.edges depth box) ++ GridSide.left.edges depth box))).filter
      (fun edge => decide (edgeSide edge = side)) = side.edges depth box
  rewrite [Filter.filter_append, Filter.filter_append, Filter.filter_append,
    filter_fixed_side .bottom side depth box proper, filter_fixed_side .right side depth box proper,
    filter_fixed_side .top side depth box proper, filter_fixed_side .left side depth box proper]
  cases side with
  | bottom =>
      rewrite [ite_eq_left rfl, ite_eq_right (by intro same; cases same), ite_eq_right (by intro same; cases same),
        ite_eq_right (by intro same; cases same), List.nil_append, List.nil_append, List.append_nil]
      rfl
  | right =>
      rewrite [ite_eq_right (by intro same; cases same), ite_eq_left rfl, ite_eq_right (by intro same; cases same),
        ite_eq_right (by intro same; cases same), List.nil_append, List.nil_append, List.append_nil]
      rfl
  | top =>
      rewrite [ite_eq_right (by intro same; cases same), ite_eq_right (by intro same; cases same), ite_eq_left rfl,
        ite_eq_right (by intro same; cases same), List.nil_append, List.nil_append, List.append_nil]
      rfl
  | left =>
      rewrite [ite_eq_right (by intro same; cases same), ite_eq_right (by intro same; cases same),
        ite_eq_right (by intro same; cases same), ite_eq_left rfl, List.nil_append, List.nil_append, List.nil_append]
      rfl

/-- The scalar-selected side retains the actual same original boundary occurrence at its original depth. -/
theorem edgeSide_mem (depth : Nat) (box : Box) (proper : box.Proper) {edge : PreparedBoxBoundary.Edge}
    (member : edge ∈ PreparedBoxBoundary.boundaryEdges depth box) : edge ∈ (edgeSide edge).edges depth box := by
  rcases Membership.mem_append.mp member with bottom | remaining
  · exact Eq.ndrec (motive := fun side => edge ∈ side.edges depth box) bottom
      (edgeSide_eq .bottom depth box proper bottom).symm
  · rcases Membership.mem_append.mp remaining with right | remaining
    · exact Eq.ndrec (motive := fun side => edge ∈ side.edges depth box) right
        (edgeSide_eq .right depth box proper right).symm
    · rcases Membership.mem_append.mp remaining with top | left
      · exact Eq.ndrec (motive := fun side => edge ∈ side.edges depth box) top
          (edgeSide_eq .top depth box proper top).symm
      · exact Eq.ndrec (motive := fun side => edge ∈ side.edges depth box) left
          (edgeSide_eq .left depth box proper left).symm

/-- Classify an actual proper dyadic exterior occurrence and retain its exact original side-word membership. -/
@[expose] def classify (depth : Nat) (box : Box) (proper : box.Proper) (edge : PreparedBoxBoundary.Edge)
    (member : edge ∈ PreparedBoxBoundary.boundaryEdges depth box) :
    {side : GridSide // edge ∈ side.edges depth box} :=
  ⟨edgeSide edge, edgeSide_mem depth box proper member⟩

/-- Certified classification uses the same scalar coordinate selector without constructing an exterior word. -/
theorem classify_val (depth : Nat) (box : Box) (proper : box.Proper) (edge : PreparedBoxBoundary.Edge)
    (member : edge ∈ PreparedBoxBoundary.boundaryEdges depth box) :
    (classify depth box proper edge member).val = edgeSide edge := rfl

/-- A strict interval segment inside two enclosing intervals excludes a weak gap in either direction. -/
private theorem no_interval_gap {start finish lower upper otherLower otherUpper : Fraction.Rational}
    (strict : start < finish) (first : lower ≤ start ∧ finish ≤ upper)
    (last : otherLower ≤ start ∧ finish ≤ otherUpper) : ¬ upper ≤ otherLower ∧ ¬ otherUpper ≤ lower := by
  constructor
  · intro gap
    exact strict.2 (Basic.le_trans _ _ _ first.2
      (Basic.le_trans _ _ _ gap last.1))
  · intro gap
    exact strict.2 (Basic.le_trans _ _ _ last.2
      (Basic.le_trans _ _ _ gap first.1))

/-- The same oriented dyadic side cannot occur in two interior-separated proper rectangles at any two depths.

Both occurrences retain their original transverse frame coordinate and a
strict segment inside their tangential intervals. These exclude all four
possible separating gaps, without requiring equal refinement depths.
-/
theorem edges_disjoint (side : GridSide) (firstDepth lastDepth : Nat) {first last : Box}
    (firstProper : first.Proper) (lastProper : last.Proper) (separated : first.InteriorSeparated last)
    {edge : PreparedBoxBoundary.Edge} (firstMember : edge ∈ side.edges firstDepth first)
    (lastMember : edge ∈ side.edges lastDepth last) : False := by
  cases side with
  | bottom =>
      have geometry := PreparedBoxBoundary.horizontalEdges_geometry firstDepth _ _ _ firstProper.1 firstMember
      have other := PreparedBoxBoundary.horizontalEdges_geometry lastDepth _ _ _ lastProper.1 lastMember
      have gaps := no_interval_gap geometry.1
        (PreparedBoxBoundary.horizontalEdges_bounds firstDepth _ _ _ first.x_valid firstMember)
        (PreparedBoxBoundary.horizontalEdges_bounds lastDepth _ _ _ last.x_valid lastMember)
      have height := geometry.2.1.symm.trans other.2.1
      rcases separated with before | after | below | above
      · exact gaps.1 before
      · exact gaps.2 after
      · rewrite [← height] at below
        exact firstProper.2.2 below
      · rewrite [height] at above
        exact lastProper.2.2 above
  | right =>
      have geometry := PreparedBoxBoundary.verticalEdges_geometry firstDepth _ _ _ firstProper.2 firstMember
      have other := PreparedBoxBoundary.verticalEdges_geometry lastDepth _ _ _ lastProper.2 lastMember
      have gaps := no_interval_gap geometry.1
        (PreparedBoxBoundary.verticalEdges_bounds firstDepth _ _ _ first.y_valid firstMember)
        (PreparedBoxBoundary.verticalEdges_bounds lastDepth _ _ _ last.y_valid lastMember)
      have horizontal := geometry.2.1.symm.trans other.2.1
      rcases separated with before | after | below | above
      · rewrite [horizontal] at before
        exact lastProper.1.2 before
      · rewrite [← horizontal] at after
        exact firstProper.1.2 after
      · exact gaps.1 below
      · exact gaps.2 above
  | top =>
      have firstOriginal := (PreparedBoxBoundary.mem_reverseEdges _ edge.swap).mp firstMember
      have lastOriginal := (PreparedBoxBoundary.mem_reverseEdges _ edge.swap).mp lastMember
      have geometry := PreparedBoxBoundary.horizontalEdges_geometry firstDepth _ _ _ firstProper.1 firstOriginal
      have other := PreparedBoxBoundary.horizontalEdges_geometry lastDepth _ _ _ lastProper.1 lastOriginal
      have gaps := no_interval_gap geometry.1
        (PreparedBoxBoundary.horizontalEdges_bounds firstDepth _ _ _ first.x_valid firstOriginal)
        (PreparedBoxBoundary.horizontalEdges_bounds lastDepth _ _ _ last.x_valid lastOriginal)
      have height := geometry.2.1.symm.trans other.2.1
      rcases separated with before | after | below | above
      · exact gaps.1 before
      · exact gaps.2 after
      · rewrite [height] at below
        exact lastProper.2.2 below
      · rewrite [← height] at above
        exact firstProper.2.2 above
  | left =>
      have firstOriginal := (PreparedBoxBoundary.mem_reverseEdges _ edge.swap).mp firstMember
      have lastOriginal := (PreparedBoxBoundary.mem_reverseEdges _ edge.swap).mp lastMember
      have geometry := PreparedBoxBoundary.verticalEdges_geometry firstDepth _ _ _ firstProper.2 firstOriginal
      have other := PreparedBoxBoundary.verticalEdges_geometry lastDepth _ _ _ lastProper.2 lastOriginal
      have gaps := no_interval_gap geometry.1
        (PreparedBoxBoundary.verticalEdges_bounds firstDepth _ _ _ first.y_valid firstOriginal)
        (PreparedBoxBoundary.verticalEdges_bounds lastDepth _ _ _ last.y_valid lastOriginal)
      have horizontal := geometry.2.1.symm.trans other.2.1
      rcases separated with before | after | below | above
      · rewrite [← horizontal] at before
        exact firstProper.1.2 before
      · rewrite [horizontal] at after
        exact lastProper.1.2 after
      · exact gaps.1 below
      · exact gaps.2 above

/-- The complete dyadic exteriors of interior-separated proper rectangles have no common directed occurrence. -/
theorem boundaryEdges_disjoint (firstDepth lastDepth : Nat) {first last : Box}
    (firstProper : first.Proper) (lastProper : last.Proper) (separated : first.InteriorSeparated last)
    {edge : PreparedBoxBoundary.Edge} (firstMember : edge ∈ PreparedBoxBoundary.boundaryEdges firstDepth first)
    (lastMember : edge ∈ PreparedBoxBoundary.boundaryEdges lastDepth last) : False :=
  (edgeSide edge).edges_disjoint firstDepth lastDepth firstProper lastProper separated
    (edgeSide_mem firstDepth first firstProper firstMember) (edgeSide_mem lastDepth last lastProper lastMember)

/-- Both displayed edge endpoints lie on the selected original ambient frame coordinate. -/
@[expose] def FrameEdge (side : GridSide) (ambient : Box) (edge : PreparedBoxBoundary.Edge) : Prop :=
  match side with
  | .bottom => edge.1.im = ambient.yLower ∧ edge.2.im = ambient.yLower
  | .right => edge.1.re = ambient.xUpper ∧ edge.2.re = ambient.xUpper
  | .top => edge.1.im = ambient.yUpper ∧ edge.2.im = ambient.yUpper
  | .left => edge.1.re = ambient.xLower ∧ edge.2.re = ambient.xLower

/-- Every unit segment point between contained endpoints on one actual frame side stays on that boundary.

The same selected side fixes the real or imaginary coordinate at both
endpoints. Closed-box convexity supplies the transverse bounds, so the
claim retains the actual side even for reversed or stationary segments.
-/
theorem FrameEdge.line_onBoundary {side : GridSide} {ambient : Box} {edge : PreparedBoxBoundary.Edge}
    (frame : side.FrameEdge ambient edge) (first : ambient.Contains edge.1) (last : ambient.Contains edge.2)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Box.Boundary.OnBoxBoundary ambient (Affine.line edge.1 (edge.2 - edge.1) time) := by
  refine ⟨Box.contains_line first last unit, ?_⟩
  cases side with
  | bottom =>
      exact .inr (.inr (.inl ((Affine.Segment.line_im_of_eq edge.1 edge.2
        (frame.1.trans frame.2.symm) time).trans frame.1)))
  | right =>
      exact .inr (.inl ((Affine.Segment.line_re_of_eq edge.1 edge.2
        (frame.1.trans frame.2.symm) time).trans frame.1))
  | top =>
      exact .inr (.inr (.inr ((Affine.Segment.line_im_of_eq edge.1 edge.2
        (frame.1.trans frame.2.symm) time).trans frame.1)))
  | left =>
      exact .inl ((Affine.Segment.line_re_of_eq edge.1 edge.2
        (frame.1.trans frame.2.symm) time).trans frame.1)

/-- A displayed point lies on the selected rectangle side's supporting coordinate line. -/
@[expose] def OnLine (side : GridSide) (box : Box) (point : Basic.Canonical) : Prop :=
  match side with
  | .bottom => point.im = box.yLower
  | .right => point.re = box.xUpper
  | .top => point.im = box.yUpper
  | .left => point.re = box.xLower

/-- Select the adjacent rectangle's corner at the intersection with a second original side line.

The normal selector faces the original rectangle, and the transverse
selector faces the second side. Distinct side lines meeting on a proper
rectangle determine this corner by `matching_corner`.
-/
@[expose] def neighborCorner : GridSide → GridSide → Bool × Bool
  | .bottom, .right => (true, true)
  | .bottom, _ => (false, true)
  | .right, .top => (false, true)
  | .right, _ => (false, false)
  | .top, .right => (true, false)
  | .top, _ => (false, false)
  | .left, .top => (true, true)
  | .left, _ => (true, false)

/-- Distinct side lines of a proper rectangle meet at the corresponding original adjacent rectangle corner.

Opposite lines cannot meet. For the two transverse directions, the retained
three-coordinate side matching identifies both exact corner coordinates
of the adjacent rectangle.
-/
theorem matching_corner (side other : GridSide) {box adjacent : Box} (proper : box.Proper)
    (different : side ≠ other) (matching : side.Matches box adjacent) {point : Basic.Canonical}
    (firstLine : side.OnLine box point) (lastLine : other.OnLine box point) :
    point = ⟨if (side.neighborCorner other).1 then adjacent.xUpper else adjacent.xLower,
      if (side.neighborCorner other).2 then adjacent.yUpper else adjacent.yLower⟩ := by
  cases side with
  | bottom =>
      cases other with
      | bottom => exact (different rfl).elim
      | right =>
          exact congrArg₂ Basic.Canonical.mk
            (lastLine.trans matching.2.1) (firstLine.trans matching.2.2)
      | top =>
          have plane := firstLine.symm.trans lastLine
          exfalso
          apply proper.2.2
          rewrite [plane]
          exact Basic.le_refl _
      | left =>
          exact congrArg₂ Basic.Canonical.mk
            (lastLine.trans matching.1) (firstLine.trans matching.2.2)
  | right =>
      cases other with
      | bottom =>
          exact congrArg₂ Basic.Canonical.mk
            (firstLine.trans matching.2.2) (lastLine.trans matching.1)
      | right => exact (different rfl).elim
      | top =>
          exact congrArg₂ Basic.Canonical.mk
            (firstLine.trans matching.2.2) (lastLine.trans matching.2.1)
      | left =>
          have plane := firstLine.symm.trans lastLine
          exfalso
          apply proper.1.2
          rewrite [plane]
          exact Basic.le_refl _
  | top =>
      cases other with
      | bottom =>
          have plane := firstLine.symm.trans lastLine
          exfalso
          apply proper.2.2
          rewrite [plane]
          exact Basic.le_refl _
      | right =>
          exact congrArg₂ Basic.Canonical.mk
            (lastLine.trans matching.2.1) (firstLine.trans matching.2.2)
      | top => exact (different rfl).elim
      | left =>
          exact congrArg₂ Basic.Canonical.mk
            (lastLine.trans matching.1) (firstLine.trans matching.2.2)
  | left =>
      cases other with
      | bottom =>
          exact congrArg₂ Basic.Canonical.mk
            (firstLine.trans matching.2.2) (lastLine.trans matching.1)
      | right =>
          have plane := firstLine.symm.trans lastLine
          exfalso
          apply proper.1.2
          rewrite [plane]
          exact Basic.le_refl _
      | top =>
          exact congrArg₂ Basic.Canonical.mk
            (firstLine.trans matching.2.2) (lastLine.trans matching.2.1)
      | left => exact (different rfl).elim

/-- A dyadic occurrence on an actual exterior side retains both original ambient endpoint equalities. -/
theorem edges_on_frame (side : GridSide) (depth : Nat) {box ambient : Box} (proper : box.Proper)
    {edge : PreparedBoxBoundary.Edge} (member : edge ∈ side.edges depth box)
    (exterior : side.Exterior box ambient) : side.FrameEdge ambient edge := by
  cases side with
  | bottom =>
      have geometry := PreparedBoxBoundary.horizontalEdges_geometry depth _ _ _ proper.1 member
      exact ⟨geometry.2.1.trans exterior, geometry.2.2.trans exterior⟩
  | right =>
      have geometry := PreparedBoxBoundary.verticalEdges_geometry depth _ _ _ proper.2 member
      exact ⟨geometry.2.1.trans exterior, geometry.2.2.trans exterior⟩
  | top =>
      rcases Map.mem_map.mp member with ⟨original, included, same⟩
      have geometry := PreparedBoxBoundary.horizontalEdges_geometry depth _ _ _ proper.1
        ((Reverse.mem_reverse _).mp included)
      subst edge
      exact ⟨geometry.2.2.trans exterior, geometry.2.1.trans exterior⟩
  | left =>
      rcases Map.mem_map.mp member with ⟨original, included, same⟩
      have geometry := PreparedBoxBoundary.verticalEdges_geometry depth _ _ _ proper.2
        ((Reverse.mem_reverse _).mp included)
      subst edge
      exact ⟨geometry.2.2.trans exterior, geometry.2.1.trans exterior⟩

/-- Both endpoints of an original dyadic side occurrence lie on that same rectangle's supporting side line. -/
theorem edges_on_line (side : GridSide) (depth : Nat) {box : Box} (proper : box.Proper)
    {edge : PreparedBoxBoundary.Edge} (member : edge ∈ side.edges depth box) :
    side.OnLine box edge.1 ∧ side.OnLine box edge.2 := by
  have frame := side.edges_on_frame depth proper member (by cases side <;> rfl)
  cases side <;> exact frame

/-- An original dyadic occurrence on the ambient frame identifies its source side as exterior. -/
theorem exterior_of_frameEdge (side : GridSide) (depth : Nat) {box ambient : Box} (proper : box.Proper)
    {edge : PreparedBoxBoundary.Edge} (member : edge ∈ side.edges depth box)
    (frame : side.FrameEdge ambient edge) : side.Exterior box ambient := by
  have line := (side.edges_on_line depth proper member).1
  cases side <;> exact line.symm.trans frame.1

/-- Every native side word has distinct original directed occurrences. -/
theorem edges_nodup (side : GridSide) (depth : Nat) (box : Box) (proper : box.Proper) :
    (side.edges depth box).Nodup := by
  have unique := Filter.pairwise_filter (fun edge => decide (edgeSide edge = side))
    (PreparedBoxBoundary.boundaryEdges_nodup depth box proper)
  exact (congrArg (fun word : List PreparedBoxBoundary.Edge => word.Nodup)
    (filter_boundaryEdges side depth box proper)).mp unique

/-- A proper contained rectangle cannot have an exterior occurrence opposite an actual ambient-frame occurrence.

The reversed occurrence would select the opposite side direction. Its
corresponding rectangle endpoint would then coincide with the ambient
frame on the wrong side of that rectangle's strictly positive width.
-/
theorem frame_reverse_absent (side : GridSide) (firstDepth lastDepth : Nat) {first last ambient : Box}
    (firstProper : first.Proper) (lastProper : last.Proper) (inside : last.Refines ambient)
    {edge : PreparedBoxBoundary.Edge} (member : edge ∈ side.edges firstDepth first)
    (frame : side.FrameEdge ambient edge) : edge.swap ∉ PreparedBoxBoundary.boundaryEdges lastDepth last := by
  intro reversed
  have selected := edgeSide_mem lastDepth last lastProper reversed
  have opposite : edge.swap ∈ side.opposite.edges lastDepth last :=
    Eq.ndrec (motive := fun direction => edge.swap ∈ direction.edges lastDepth last)
      selected (side.edgeSide_reverse_eq firstDepth first firstProper member)
  have sameFrame := side.opposite.edges_on_frame lastDepth lastProper opposite (by cases side <;> rfl)
  cases side with
  | bottom =>
      have plane : last.yUpper = ambient.yLower := sameFrame.1.symm.trans frame.2
      apply lastProper.2.2
      rewrite [plane]
      exact inside.2.2.1
  | right =>
      have plane : last.xLower = ambient.xUpper := sameFrame.1.symm.trans frame.2
      apply lastProper.1.2
      rewrite [plane]
      exact inside.2.1
  | top =>
      have plane : last.yLower = ambient.yUpper := sameFrame.1.symm.trans frame.2
      apply lastProper.2.2
      rewrite [plane]
      exact inside.2.2.2
  | left =>
      have plane : last.xUpper = ambient.xLower := sameFrame.1.symm.trans frame.2
      apply lastProper.1.2
      rewrite [plane]
      exact inside.1

/-- Matching original cells have exactly reversed dyadic words on their opposite sides at the same depth.

The shared transverse bounds and meeting coordinate identify the same
positive subedge program. The original top and left reversals then give
the exact opposite word, preserving its order and every occurrence.
-/
theorem edges_opposite (side : GridSide) (depth : Nat) {first last : Box} (matching : side.Matches first last) :
    side.opposite.edges depth last = PreparedBoxBoundary.reverseEdges (side.edges depth first) := by
  cases side with
  | bottom =>
      change PreparedBoxBoundary.reverseEdges
        (PreparedBoxBoundary.horizontalEdges depth last.xLower last.xUpper last.yUpper) =
          PreparedBoxBoundary.reverseEdges
            (PreparedBoxBoundary.horizontalEdges depth first.xLower first.xUpper first.yLower)
      rewrite [← matching.1, ← matching.2.1, ← matching.2.2]
      rfl
  | right =>
      change PreparedBoxBoundary.reverseEdges
        (PreparedBoxBoundary.verticalEdges depth last.xLower last.yLower last.yUpper) =
          PreparedBoxBoundary.reverseEdges
            (PreparedBoxBoundary.verticalEdges depth first.xUpper first.yLower first.yUpper)
      rewrite [← matching.1, ← matching.2.1, ← matching.2.2]
      rfl
  | top =>
      change PreparedBoxBoundary.horizontalEdges depth last.xLower last.xUpper last.yLower =
        PreparedBoxBoundary.reverseEdges (PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.horizontalEdges depth first.xLower first.xUpper first.yUpper))
      rewrite [PreparedBoxBoundary.reverseEdges_reverseEdges, ← matching.1, ← matching.2.1, ← matching.2.2]
      rfl
  | left =>
      change PreparedBoxBoundary.verticalEdges depth last.xUpper last.yLower last.yUpper =
        PreparedBoxBoundary.reverseEdges (PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.verticalEdges depth first.xLower first.yLower first.yUpper))
      rewrite [PreparedBoxBoundary.reverseEdges_reverseEdges, ← matching.1, ← matching.2.1, ← matching.2.2]
      rfl

/-- Every retained side occurrence has its original opposite occurrence in the adjacent cell's complete boundary. -/
theorem opposite_mem_boundary (side : GridSide) (depth : Nat) {first last : Box}
    (matching : side.Matches first last) {edge : PreparedBoxBoundary.Edge} (member : edge ∈ side.edges depth first) :
    edge.swap ∈ PreparedBoxBoundary.boundaryEdges depth last :=
  side.opposite.edges_mem_boundary depth last
    (Eq.ndrec (motive := fun word => edge.swap ∈ word)
      ((PreparedBoxBoundary.mem_reverseEdges _ edge).mpr member) (side.edges_opposite depth matching).symm)

end Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide
