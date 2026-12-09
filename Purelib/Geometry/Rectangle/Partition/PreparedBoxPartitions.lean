module
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.List.Zip
import Purelib.Data.List.Permutation
import Purelib.Data.List.Flatten
public import Purelib.Data.List.OfFn.Blocks
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
public import Purelib.Data.Vector.Basic
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Rational.Box.Content
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Data.Rat.Interval.Partition.Chain
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Subdivision
public import Purelib.Geometry.Rational.Box.Separation

import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction.Order

/-!
# Constructive dyadic partitions of checked surface boxes

Repeated quartering produces a finite covering list of proper rectangles with
disjoint interiors.  Exact area is preserved and squared diameters decay by
four at each level.  The partition retains the actual observation
box endpoints at every refinement level.
-/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib
open Purelib.Algebra
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Fin (block)
open Purelib.Geometry
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Integration.Partition renaming Interval → EndpointInterval

/-- Rational coordinates for the dyadic box partition. -/
public abbrev Coordinate := Fraction.Rational
/-- Gaussian rational points in the box. -/
public abbrev Gaussian := Data.Gaussian.Basic.Canonical
/-- An axis-aligned rational box with ordered endpoints. -/
public abbrev Box := Rational.Box

/-- Two equal rational halves sum to the original value.

The denominator is the nonzero rational two. Multiplication by that denominator
recovers the supplied scalar exactly. -/
private theorem half_add_half (value : Coordinate) : value / 2 + value / 2 = value := by
  calc
    _ = value / 2 * 2 := by ring1
    _ = value := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)

/-- Midpoint written using the interval width, avoiding an unrelated origin. -/
@[expose] public def midpoint (lower upper : Coordinate) : Coordinate
  := lower + (upper - lower) / 2

/-- The retained width-based midpoint is the exact average of its two endpoints.

No endpoint ordering is required. Multiplication by the nonzero rational two
identifies the width-based and average formulas exactly. -/
public theorem midpoint_eq_average (lower upper : Coordinate) :
    midpoint lower upper = (lower + upper) / 2 := by
  apply Eq.symm
  unfold midpoint
  apply Fraction.Field.mul_right_cancel_of_ne (c := 2) (by decide)
  calc
    _ = lower + upper := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
    _ = lower * 2 + ((upper - lower) / 2) * 2 := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]; ring1
    _ = _ := by ring1

/-- The midpoint lies between ordered endpoints.

The interval endpoints are weakly ordered. The nonnegative half-width places
the retained midpoint inside those same endpoints. -/
public theorem midpoint_between {lower upper : Coordinate} (ordered : lower <= upper) :
    lower <= midpoint lower upper ∧ midpoint lower upper <= upper := by
  have halfNonnegative := Field.div_nonneg_direct
    (Arithmetic.sub_nonneg_direct ordered) (by decide : (0 : Coordinate) <= 2)
  refine ⟨le_add_of_nonneg_right halfNonnegative, ?_⟩
  calc
    midpoint lower upper <= midpoint lower upper + (upper - lower) / 2 :=
      le_add_of_nonneg_right halfNonnegative
    _ = lower + ((upper - lower) / 2 + (upper - lower) / 2) := by unfold midpoint; ring1
    _ = upper := by rw [half_add_half]; ring1

/-- The lower endpoint of the selected half interval. -/
@[expose] public def halfLower (lower upper : Coordinate) (high :
  Bool) : Coordinate :=
  if high then midpoint lower upper else lower

/-- The upper endpoint of the selected half interval. -/
@[expose] public def halfUpper (lower upper : Coordinate) (high :
  Bool) : Coordinate :=
  if high then upper else midpoint lower upper

/-- Each selected half has half the original interval width.

Either Boolean branch selects one of the two original midpoint halves. Both
branches retain exactly half the original endpoint difference. -/
public theorem half_width (lower upper : Coordinate) (high : Bool) :
    halfUpper lower upper high - halfLower lower upper high = (upper - lower) / 2 := by
  cases high with
  | false =>
      change (lower + (upper - lower) / 2) - lower = (upper - lower) / 2
      ring1
  | true =>
      change upper - (lower + (upper - lower) / 2) = (upper - lower) / 2
      calc
        _ = (upper - lower) - (upper - lower) / 2 := by ring1
        _ = ((upper - lower) / 2 + (upper - lower) / 2) - (upper - lower) / 2 := by
          rw [half_add_half]
        _ = _ := by ring1

/-- Halving preserves weakly ordered endpoints.

The original endpoint inequality makes the half-width nonnegative. Recovering
endpoint order from that difference certifies the selected half. -/
public theorem half_ordered {lower upper : Coordinate} (ordered : lower <= upper) (high : Bool) :
    halfLower lower upper high <= halfUpper lower upper high := by
  apply Arithmetic.le_of_sub_nonneg_direct
  rw [half_width]
  exact Field.div_nonneg_direct
    (Arithmetic.sub_nonneg_direct ordered) (by decide)

/-- Each half lies inside the original interval.

Each Boolean branch keeps one original endpoint and the same midpoint. The
retained endpoint inequalities therefore hold for either selection. -/
public theorem half_refines {lower upper : Coordinate} (ordered : lower <= upper) (high : Bool) :
    lower <= halfLower lower upper high ∧ halfUpper lower upper high <= upper := by
  cases high
  · exact ⟨le_rfl, (midpoint_between ordered).2⟩
  · exact ⟨(midpoint_between ordered).1, le_rfl⟩

/-- Halving a proper interval preserves strict endpoint order.

Strict endpoint order makes the half-width positive. Both selected halves
consequently retain strict endpoint order. -/
public theorem half_proper {lower upper : Coordinate} (ordered : lower < upper) (high : Bool) :
    halfLower lower upper high < halfUpper lower upper high := by
  apply Arithmetic.lt_of_sub_pos_direct
  rw [half_width]
  exact Field.div_pos_direct
    (Arithmetic.sub_pos_direct ordered) (by decide)

/-- Select a half by one rational comparison, including boundary points. -/
@[expose] public def highHalf (lower upper point : Coordinate) : Bool
  := decide (midpoint lower upper < point)

/-- The comparison-selected half contains the bounded query point.

The comparison selects the upper half exactly when the query lies strictly
above the midpoint. Equality at the midpoint remains in the lower half. -/
public theorem highHalf_contains {lower upper point : Coordinate}
    (inside : lower <= point ∧ point <= upper) :
    halfLower lower upper (highHalf lower upper point) <= point ∧
      point <= halfUpper lower upper (highHalf lower upper point) := by
  unfold highHalf
  by_cases high : midpoint lower upper < point
  · have selected : decide (midpoint lower upper < point) = true := decide_eq_true high
    rewrite [selected]
    change midpoint lower upper ≤ point ∧ point ≤ upper
    exact ⟨high.le, inside.2⟩
  · have selected : decide (midpoint lower upper < point) = false := decide_eq_false high
    rewrite [selected]
    change lower ≤ point ∧ point ≤ midpoint lower upper
    exact ⟨inside.1, le_of_not_gt high⟩

/-- A quadrant, with two executable bits selecting its horizontal/vertical half.

The two Boolean selections retain the four half endpoints. Their order
certificates come from the original box endpoints. -/
@[expose] public def child (box : Box) (xHigh yHigh : Bool) :
  Box where
  xLower := halfLower box.xLower box.xUpper xHigh
  xUpper := halfUpper box.xLower box.xUpper xHigh
  yLower := halfLower box.yLower box.yUpper yHigh
  yUpper := halfUpper box.yLower box.yUpper yHigh
  x_valid := half_ordered box.x_valid xHigh
  y_valid := half_ordered box.y_valid yHigh

/-- Each quadrant box refines its parent box.

The selected horizontal and vertical halves retain their parent endpoint
bounds. These four bounds give refinement of the same stored box. -/
public theorem child_refines (box : Box) (xHigh yHigh : Bool) : (child box xHigh yHigh).Refines box :=
  ⟨(half_refines box.x_valid xHigh).1, (half_refines box.x_valid xHigh).2,
    (half_refines box.y_valid yHigh).1, (half_refines box.y_valid yHigh).2⟩

/-- Each quadrant of a proper box is proper.

Both original coordinate intervals are proper. Strict order survives each
chosen half independently. -/
public theorem child_proper {box : Box} (proper : box.Proper) (xHigh yHigh : Bool) :
    (child box xHigh yHigh).Proper :=
  ⟨half_proper proper.1 xHigh, half_proper proper.2 yHigh⟩

/-- The quadrant selected by the two midpoint comparisons contains the point.

The original point lies between both pairs of box endpoints. Each midpoint
comparison selects a half containing that same coordinate. -/
public theorem child_contains {box : Box} {point : Gaussian} (inside : box.Contains point) :
    (child box (highHalf box.xLower box.xUpper point.re)
      (highHalf box.yLower box.yUpper point.im)).Contains point :=
  let horizontal := highHalf_contains ⟨inside.1, inside.2.1⟩
  let vertical := highHalf_contains inside.2.2
  ⟨horizontal.1, horizontal.2, vertical.1, vertical.2⟩

/-- Each quadrant has half the parent's horizontal width.

The horizontal selection has half the original horizontal width. The vertical
selection leaves that equality unchanged. -/
public theorem child_widthX (box : Box) (xHigh yHigh : Bool) :
    (child box xHigh yHigh).widthX = box.widthX / 2 := half_width _ _ _

/-- Each quadrant has half the parent's vertical width.

The vertical selection has half the original vertical width. The horizontal
selection leaves that equality unchanged. -/
public theorem child_widthY (box : Box) (xHigh yHigh : Bool) :
    (child box xHigh yHigh).widthY = box.widthY / 2 := half_width _ _ _

/-- Each quadrant has one quarter of the parent's area.

Both retained widths are halved. Multiplying them divides the original rational
area by four. -/
public theorem child_content (box : Box) (xHigh yHigh : Bool) :
    Content.boxContent (child box xHigh yHigh) = Content.boxContent box / 4 := by
  unfold Content.boxContent
  rw [child_widthX, child_widthY]
  calc
    box.widthX / 2 * (box.widthY / 2) = (box.widthX * box.widthY) * ((2 : Coordinate)⁻¹) ^ 2 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rw [show ((2 : Coordinate)⁻¹) ^ 2 = (4 : Coordinate)⁻¹ by decide]; rfl

/-- Each quadrant has one quarter of the parent's squared diagonal.

Each retained width is halved before squaring. Their squared sum is therefore
one quarter of the original squared diagonal. -/
public theorem child_diagonalSq (box : Box) (xHigh yHigh : Bool) :
    (child box xHigh yHigh).diagonalSq = box.diagonalSq / 4 := by
  rewrite [diagonalSq_eq_original, diagonalSq_eq_original]
  change (child box xHigh yHigh).widthX ^ 2 + (child box xHigh yHigh).widthY ^ 2 = _
  rw [child_widthX, child_widthY]
  calc
    (box.widthX / 2) ^ 2 + (box.widthY / 2) ^ 2 =
        (box.widthX ^ 2 + box.widthY ^ 2) * ((2 : Coordinate)⁻¹) ^ 2 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rw [show ((2 : Coordinate)⁻¹) ^ 2 = (4 : Coordinate)⁻¹ by decide]; rfl

/-- Left and right quadrants have separated interiors.

The left child ends at the same midpoint where the right child begins. The
independent vertical selections do not affect that horizontal separation. -/
public theorem child_horizontal_separated (box : Box) (leftY rightY : Bool) :
    (child box false leftY).InteriorSeparated (child box true rightY) := Or.inl le_rfl

/-- Lower and upper quadrants have separated interiors.

The lower child ends at the same midpoint where the upper child begins. The
independent horizontal selections do not affect that vertical separation. -/
public theorem child_vertical_separated (box : Box) (lowerX upperX : Bool) :
    (child box lowerX false).InteriorSeparated (child box upperX true) := Or.inr (Or.inr (Or.inl le_rfl))

/-- A complete finite dyadic cover in a fixed quadrant traversal order.

The recursion concatenates the four original quadrants in bottom-left, bottom-
right, top-left and top-right order. Every level retains that same finite
traversal. -/
@[expose] public def cells : Nat -> Box -> List
  Box
  | 0, box => [box]
  | depth + 1, box =>
      PreparedBoxPartitions.cells depth
        (child box false false) ++
        PreparedBoxPartitions.cells depth
        (child box true false) ++
        PreparedBoxPartitions.cells depth
          (child box false true) ++
          PreparedBoxPartitions.cells depth
          (child box true true)

/-- Two actual finite dyadic covers compose in the same original quadrant order.

The second depth is applied to each retained first-depth leaf occurrence.
Structural recursion preserves both original traversals and their repeated
entries; no permutation, new enumeration or geometric covering premise is
needed for this exact list equation.
-/
public theorem cells_add (first last : Nat) (box : Box) :
    cells (first + last) box = (cells first box).flatMap (cells last) := by
  induction first generalizing box with
  | zero =>
      rewrite [Nat.zero_add]
      change cells last box = cells last box ++ []
      exact (Append.append_nil _).symm
  | succ first hypothesis =>
      rewrite [Nat.succ_add]
      dsimp only [cells]
      rewrite [Flatten.flatMap_append, Flatten.flatMap_append, Flatten.flatMap_append]
      rewrite [hypothesis, hypothesis, hypothesis, hypothesis]
      rfl

/-- Depth n produces exactly four to the power n leaf boxes.

Each recursive step concatenates four depth-matched child lists. Their lengths
therefore multiply the original leaf count by four. -/
public theorem cells_length (depth : Nat) (box : Box) : (cells depth box).length = 4 ^ depth := by
  induction depth generalizing box with
  | zero => rfl
  | succ depth inductionHypothesis =>
      simp only [cells, Append.length_append, inductionHypothesis, pow_succ]
      omega

/-- Select the next actual quadrant along one counterclockwise parent side. -/
@[expose] public def boundaryQuadrant (side : Fin 4) (following : Bool) : Fin 4 :=
  if side.val = 0 then if following then 1 else 0
  else if side.val = 1 then if following then 3 else 1
  else if side.val = 2 then if following then 2 else 3
  else if following then 0 else 2

/-- Join the two actual child-side code banks in their original counterclockwise parent order.

The supplied lower list and block width are retained once. Both maps use
the original row-major embedding, and the first child word precedes the
following child word without changing either ordered tail.
-/
@[expose] public def joinBoundaryCodes (width : Nat) (side : Fin 4) (lower : List (Fin width)) :
    List (Fin (4 * width)) :=
  let first := lower.map (block (boundaryQuadrant side false))
  let following := lower.map (block (boundaryQuadrant side true))
  first ++ following

/-- Transporting a bounded code word preserves its actual length. -/
private theorem codeCast_length {first last : Nat} (same : first = last) (values : List (Fin first)) :
    (same ▸ values : List (Fin last)).length = values.length := by
  cases same
  rfl

/-- Reading a transported code word reads each same original bounded code. -/
public theorem codeCast_map {first last : Nat} {α : Type} (same : first = last)
    (values : List (Fin first)) (reading : Fin last → α) :
    (same ▸ values : List (Fin last)).map reading = values.map (fun code => reading (Fin.cast same code)) := by
  cases same
  rfl

/-- Build the original child-block codes in counterclockwise side order, retaining each lower-depth list once. -/
@[expose] public def boundaryCodes : (depth : Nat) → Fin 4 → List (Fin (4 ^ depth))
  | 0, _ => [0]
  | depth + 1, side =>
      let lower := boundaryCodes depth side
      let width := 4 ^ depth
      (show 4 * width = 4 ^ (depth + 1) from
        by rewrite [pow_succ]; exact Nat.mul_comm 4 width) ▸ joinBoundaryCodes width side lower

/-- Every original parent side retains exactly two to the depth actual ordered leaf occurrences. -/
private theorem boundaryCodes_length (depth : Nat) (side : Fin 4) :
    (boundaryCodes depth side).length = 2 ^ depth := by
  induction depth with
  | zero => rfl
  | succ depth retained =>
      dsimp only [boundaryCodes]
      rewrite [codeCast_length]
      dsimp only [joinBoundaryCodes]
      rewrite [Append.length_append, Map.length_map, Map.length_map, retained, pow_succ]
      omega0

/-- A retained leaf code and one of its original counterclockwise sides. -/
public abbrev SideOccurrence (width : Nat) := Fin width × Fin 4

/-- Two bounded original leaf sides have genuinely reversed physical Gaussian endpoints.

The original dyadic depth and both parent boxes determine their actual
cell banks. Only the retained code-width equality transports the two
bounds; the two side occurrences and their orientations stay distinct.
-/
public abbrev SideOpposite (depth : Nat) (firstBox secondBox : Box) {width : Nat}
    (size : width = 4 ^ depth) (pair : SideOccurrence width × SideOccurrence width) : Prop :=
  let first := (cells depth firstBox)[pair.1.1.val]'(by rewrite [cells_length, ← size]; exact pair.1.1.isLt)
  let second := (cells depth secondBox)[pair.2.1.val]'(by rewrite [cells_length, ← size]; exact pair.2.1.isLt)
  Corners.sideStart first pair.1.2 = Corners.sideFinish second pair.2.2 ∧
    Corners.sideFinish first pair.1.2 = Corners.sideStart second pair.2.2

/-- Enumerate the four original counterclockwise sides of every bounded leaf code.

The finite row-major order keeps each leaf's bottom, right, top and left
occurrences consecutive. Repeated projected geometric edges remain
separate occurrences of the original bounded codes.
-/
public def sideOccurrences (width : Nat) : List (SideOccurrence width) :=
  (List.ofFn (fun code : Fin width =>
    [(code, (0 : Fin 4)), (code, (1 : Fin 4)), (code, (2 : Fin 4)), (code, (3 : Fin 4))])).flatten

set_option genInjectivity false in
/-- The exact width, four ordered outer words and paired side occurrences at one dyadic depth.

The width belongs to the original four-child cardinality. Every entry keeps
its actual bounded leaf code and side; the structure introduces no replacement
cell, mesh, incidence or path owner.
-/
public structure SideDecomposition (depth : Nat) where
  /-- The retained leaf count at this dyadic depth. -/
  width : Nat
  /-- The retained width equals the original four-child cardinality. -/
  width_eq : width = 4 ^ depth
  /-- The four ordered outer leaf-code words (bottom, right, top, left). -/
  sides : Data.Vector (List (Fin width)) 4
  /-- The ordered internal paired side occurrences. -/
  pairs : List (SideOccurrence width × SideOccurrence width)

/-- Embed the same leaf-side occurrence into its original row-major child block. -/
@[expose] public def blockSide (width : Nat) (quadrant : Fin 4) (entry : SideOccurrence width) :
    SideOccurrence (4 * width) := ⟨block quadrant entry.1, entry.2⟩

/-- Join the four retained child side banks and their actual internal pair banks.

Each lower side and pair word is retained once. The four outer words use
the original shared boundary branch. Two cached reversed side words and
their cached zips supply all four sibling interfaces, in addition to the
four original embedded child pair words.
-/
@[expose] public def joinSideBanks (width : Nat) (sides : Data.Vector (List (Fin width)) 4)
    (pairs : List (SideOccurrence width × SideOccurrence width)) :
    Data.Vector (List (Fin (4 * width))) 4 ×
      List (SideOccurrence (4 * width) × SideOccurrence (4 * width)) :=
  let bottom := sides 0
  let right := sides 1
  let top := sides 2
  let left := sides 3
  let outer : Data.Vector (List (Fin (4 * width))) 4 :=
    .cons (joinBoundaryCodes width 0 bottom)
      (.cons (joinBoundaryCodes width 1 right)
        (.cons (joinBoundaryCodes width 2 top) (.cons (joinBoundaryCodes width 3 left) .nil)))
  let child0 := pairs.map (fun pair => (blockSide width 0 pair.1, blockSide width 0 pair.2))
  let child1 := pairs.map (fun pair => (blockSide width 1 pair.1, blockSide width 1 pair.2))
  let child2 := pairs.map (fun pair => (blockSide width 2 pair.1, blockSide width 2 pair.2))
  let child3 := pairs.map (fun pair => (blockSide width 3 pair.1, blockSide width 3 pair.2))
  let reversedLeft := left.reverse
  let reversedBottom := bottom.reverse
  let vertical := right.zip reversedLeft
  let horizontal := top.zip reversedBottom
  let verticalLower := vertical.map (fun pair => ((block (0 : Fin 4) pair.1, (1 : Fin 4)),
    (block (1 : Fin 4) pair.2, (3 : Fin 4))))
  let verticalUpper := vertical.map (fun pair => ((block (2 : Fin 4) pair.1, (1 : Fin 4)),
    (block (3 : Fin 4) pair.2, (3 : Fin 4))))
  let horizontalLeft := horizontal.map (fun pair => ((block (0 : Fin 4) pair.1, (2 : Fin 4)),
    (block (2 : Fin 4) pair.2, (0 : Fin 4))))
  let horizontalRight := horizontal.map (fun pair => ((block (1 : Fin 4) pair.1, (2 : Fin 4)),
    (block (3 : Fin 4) pair.2, (0 : Fin 4))))
  ⟨outer, child0 ++ child1 ++ child2 ++ child3 ++
    verticalLower ++ verticalUpper ++ horizontalLeft ++ horizontalRight⟩

/-- Construct the actual ordered outer side banks and internal side pairs by original quadrant recursion.

The complete lower tuple, its width and all four side words are retained
once. Successors multiply the retained width by four; neither a cell bank
nor a path, scan or mesh producer is replayed for an occurrence.
-/
@[expose] public def decomposeSides : (depth : Nat) → SideDecomposition depth
  | 0 =>
      let initial : List (Fin 1) := [0]
      ⟨1, rfl, .cons initial (.cons initial (.cons initial (.cons initial .nil))), []⟩
  | depth + 1 =>
      let lower := decomposeSides depth
      let width := lower.width
      let joined := joinSideBanks width lower.sides lower.pairs
      ⟨4 * width, (congrArg (fun count => 4 * count) lower.width_eq).trans
        (by rewrite [pow_succ]; exact Nat.mul_comm 4 (4 ^ depth)), joined.1, joined.2⟩

/-- Reading one joined outer word selects the same retained lower side bank. -/
private theorem joinSideBanks_side (width : Nat) (sides : Data.Vector (List (Fin width)) 4)
    (pairs : List (SideOccurrence width × SideOccurrence width)) (side : Fin 4) :
    (joinSideBanks width sides pairs).1 side = joinBoundaryCodes width side (sides side) := by
  by_cases bottom : side.val = 0
  · have selected : side = 0 := Fin.ext bottom
    cases selected
    rfl
  · by_cases right : side.val = 1
    · have selected : side = 1 := Fin.ext right
      cases selected
      rfl
    · by_cases top : side.val = 2
      · have selected : side = 2 := Fin.ext top
        cases selected
        rfl
      · have bounded := side.isLt
        have selected : side = 3 := Fin.ext (by omega0)
        cases selected
        rfl

/-- Joining the actual lower side bank transports its original boundary-code readback. -/
private theorem joinSideBanks_codes (depth : Nat) (lower : SideDecomposition depth) (side : Fin 4)
    (retained : (lower.width_eq ▸ lower.sides side : List (Fin (4 ^ depth))) = boundaryCodes depth side) :
    (((congrArg (fun count => 4 * count) lower.width_eq).trans
      (show 4 * 4 ^ depth = 4 ^ (depth + 1) from
        by rewrite [pow_succ]; exact Nat.mul_comm 4 (4 ^ depth))) ▸
      (joinSideBanks lower.width lower.sides lower.pairs).1 side : List (Fin (4 ^ (depth + 1)))) =
        boundaryCodes (depth + 1) side := by
  rcases lower with ⟨width, same, sides, pairs⟩
  cases same
  change sides side = boundaryCodes depth side at retained
  rewrite [joinSideBanks_side, retained]
  rfl

/-- Read the retained outer side words in original counterclockwise side order. -/
private abbrev outerWord {width : Nat} (sides : Data.Vector (List (Fin width)) 4) :
    List (SideOccurrence width) :=
  (sides 0).map (fun code => (code, (0 : Fin 4))) ++
    (sides 1).map (fun code => (code, (1 : Fin 4))) ++
    (sides 2).map (fun code => (code, (2 : Fin 4))) ++
    (sides 3).map (fun code => (code, (3 : Fin 4)))

/-- Read both actual side occurrences of every retained internal pair in their stored order. -/
private abbrev pairWord {width : Nat} (pairs : List (SideOccurrence width × SideOccurrence width)) :
    List (SideOccurrence width) := pairs.flatMap (fun pair => [pair.1, pair.2])

/-- Reading appended pair banks retains both complete occurrence words. -/
private theorem pairWord_append {width : Nat}
    (first second : List (SideOccurrence width × SideOccurrence width)) :
    pairWord (first ++ second) = pairWord first ++ pairWord second :=
  Flatten.flatMap_append (fun pair => [pair.1, pair.2]) first second

/-- Reading a mapped pair bank retains both original mapped entries of each source occurrence. -/
private theorem pairWord_map {Value : Type} {width : Nat}
    (first second : Value → SideOccurrence width) (values : List Value) :
    pairWord (values.map (fun value => (first value, second value))) =
      values.flatMap (fun value => [first value, second value]) :=
  Flatten.flatMap_map (fun pair => [pair.1, pair.2]) (fun value => (first value, second value)) values

/-- Embedding a retained pair bank reads both same original occurrences in its child block. -/
private theorem pairWord_block (width : Nat) (quadrant : Fin 4)
    (pairs : List (SideOccurrence width × SideOccurrence width)) :
    pairWord (pairs.map (fun pair => (blockSide width quadrant pair.1, blockSide width quadrant pair.2))) =
      (pairWord pairs).map (blockSide width quadrant) := by
  induction pairs with
  | nil => rfl
  | cons pair tail retained =>
      change blockSide width quadrant pair.1 :: blockSide width quadrant pair.2 :: _ =
        blockSide width quadrant pair.1 :: blockSide width quadrant pair.2 :: _
      exact congrArg (List.cons _) (congrArg (List.cons _) retained)

/-- The four actual child decompositions reorder into the four outer words and sibling interface blocks. -/
private theorem reorderSideBlocks {Value : Type}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : List Value) :
    List.Perm [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19].flatten
      [a0, a5, a6, a16, a17, a12, a13, a3, a4, a9, a14, a19, a1, a8, a11, a18, a2, a10, a7, a15].flatten := by
  let blocks : Data.Vector (List Value) 20 :=
    .cons a0 (.cons a1 (.cons a2 (.cons a3 (
    .cons a4 (.cons a5 (.cons a6 (.cons a7 (
    .cons a8 (.cons a9 (.cons a10 (.cons a11 (
    .cons a12 (.cons a13 (.cons a14 (.cons a15 (
    .cons a16 (.cons a17 (.cons a18 (.cons a19 (
    .nil))))))))))))))))))))
  let original : List (Fin 20) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  let reordered : List (Fin 20) := [0, 5, 6, 16, 17, 12, 13, 3, 4, 9, 14, 19, 1, 8, 11, 18, 2, 10, 7, 15]
  let checked := @Permutation.certify (Fin 20) (instDecidableEqFin 20) original reordered
  have success : checked.isOk = true := by decide +kernel
  have order : List.Perm original reordered := by
    cases outcome : checked with
    | ok certificate => exact certificate.permutation
    | error _ =>
        rewrite [outcome] at success
        cases success
  have mapped := Permutation.flatMap (fun index : Fin 20 => blocks index) order
  exact mapped

/-- The original side-code enumeration splits into the same four row-major child blocks. -/
private theorem sideOccurrences_blocks (width : Nat) :
    sideOccurrences (4 * width) =
      (sideOccurrences width).map (blockSide width 0) ++
        (sideOccurrences width).map (blockSide width 1) ++
        (sideOccurrences width).map (blockSide width 2) ++
        (sideOccurrences width).map (blockSide width 3) := by
  let childCodes (quadrant : Fin 4) :=
    (List.ofFn (fun code : Fin width =>
      [((block quadrant code, (0 : Fin 4)) : SideOccurrence (4 * width)),
        (block quadrant code, (1 : Fin 4)), (block quadrant code, (2 : Fin 4)),
        (block quadrant code, (3 : Fin 4))])).flatten
  have childRead (quadrant : Fin 4) :
      (sideOccurrences width).map (blockSide width quadrant) = childCodes quadrant := by
    dsimp only [sideOccurrences]
    rewrite [Flatten.map_flatten, OfFn.Basic.map_ofFn]
    rfl
  have blocks := congrArg List.flatten
    (OfFn.Basic.ofFn_blocks (rows := 4) (width := width)
      (fun code : Fin (4 * width) =>
        [(code, (0 : Fin 4)), (code, (1 : Fin 4)), (code, (2 : Fin 4)), (code, (3 : Fin 4))]))
  rewrite [Flatten.flatten_flatten, OfFn.Basic.map_ofFn] at blocks
  rewrite [OfFn.Basic.flatten_four] at blocks
  change sideOccurrences (4 * width) = childCodes 0 ++ childCodes 1 ++ childCodes 2 ++ childCodes 3 at blocks
  rewrite [← childRead 0, ← childRead 1, ← childRead 2, ← childRead 3] at blocks
  exact blocks

/-- Joining four actual child decompositions preserves every occurrence through the outer words and sibling pairs.

The two length equalities concern the actual retained opposite side
banks. A fixed finite block permutation and the original reversed zips
account for every child occurrence, including all inherited pair words.
-/
private theorem joinSideBanks_permutation (width : Nat) (sides : Data.Vector (List (Fin width)) 4)
    (pairs : List (SideOccurrence width × SideOccurrence width))
    (verticalSize : (sides 1).length = (sides 3).length)
    (horizontalSize : (sides 2).length = (sides 0).length) :
    List.Perm
      ((outerWord sides ++ pairWord pairs).map (blockSide width 0) ++
        (outerWord sides ++ pairWord pairs).map (blockSide width 1) ++
        (outerWord sides ++ pairWord pairs).map (blockSide width 2) ++
        (outerWord sides ++ pairWord pairs).map (blockSide width 3))
      (outerWord (joinSideBanks width sides pairs).1 ++ pairWord (joinSideBanks width sides pairs).2) := by
  let childSide (quadrant side : Fin 4) := (sides side).map
    (fun code => ((block quadrant code, side) : SideOccurrence (4 * width)))
  let childPair (quadrant : Fin 4) := (pairWord pairs).map (blockSide width quadrant)
  let verticalLower := ((sides 1).zip (sides 3).reverse).flatMap
    (fun pair => [((block (0 : Fin 4) pair.1, (1 : Fin 4)) : SideOccurrence (4 * width)),
      (block (1 : Fin 4) pair.2, (3 : Fin 4))])
  let verticalUpper := ((sides 1).zip (sides 3).reverse).flatMap
    (fun pair => [((block (2 : Fin 4) pair.1, (1 : Fin 4)) : SideOccurrence (4 * width)),
      (block (3 : Fin 4) pair.2, (3 : Fin 4))])
  let horizontalLeft := ((sides 2).zip (sides 0).reverse).flatMap
    (fun pair => [((block (0 : Fin 4) pair.1, (2 : Fin 4)) : SideOccurrence (4 * width)),
      (block (2 : Fin 4) pair.2, (0 : Fin 4))])
  let horizontalRight := ((sides 2).zip (sides 0).reverse).flatMap
    (fun pair => [((block (1 : Fin 4) pair.1, (2 : Fin 4)) : SideOccurrence (4 * width)),
      (block (3 : Fin 4) pair.2, (0 : Fin 4))])
  have sideRead (quadrant side : Fin 4) :
      ((sides side).map (fun code => (code, side))).map (blockSide width quadrant) = childSide quadrant side := by
    rewrite [Map.map_map]
    rfl
  have inputRead :
      (outerWord sides ++ pairWord pairs).map (blockSide width 0) ++
        (outerWord sides ++ pairWord pairs).map (blockSide width 1) ++
        (outerWord sides ++ pairWord pairs).map (blockSide width 2) ++
        (outerWord sides ++ pairWord pairs).map (blockSide width 3) =
      [childSide 0 0, childSide 0 1, childSide 0 2, childSide 0 3, childPair 0,
        childSide 1 0, childSide 1 1, childSide 1 2, childSide 1 3, childPair 1,
        childSide 2 0, childSide 2 1, childSide 2 2, childSide 2 3, childPair 2,
        childSide 3 0, childSide 3 1, childSide 3 2, childSide 3 3, childPair 3].flatten := by
    simp only [outerWord, Map.map_append, sideRead, List.flatten_cons, List.flatten_nil,
      Append.append_nil, Append.append_assoc, -eq_self, -iff_self]
    rfl
  have outerRead : outerWord (joinSideBanks width sides pairs).1 =
      childSide 0 0 ++ childSide 1 0 ++ childSide 1 1 ++ childSide 3 1 ++
        childSide 3 2 ++ childSide 2 2 ++ childSide 2 3 ++ childSide 0 3 := by
    simp only [outerWord, joinSideBanks_side, joinBoundaryCodes, Map.map_append,
      Map.map_map, Append.append_assoc, -eq_self, -iff_self]
    rfl
  have pairRead : pairWord (joinSideBanks width sides pairs).2 =
      childPair 0 ++ childPair 1 ++ childPair 2 ++ childPair 3 ++
        verticalLower ++ verticalUpper ++ horizontalLeft ++ horizontalRight := by
    dsimp only [joinSideBanks]
    rewrite [pairWord_append, pairWord_append, pairWord_append, pairWord_append,
      pairWord_append, pairWord_append, pairWord_append]
    rewrite [pairWord_block width 0 pairs, pairWord_block width 1 pairs,
      pairWord_block width 2 pairs, pairWord_block width 3 pairs]
    rewrite [pairWord_map, pairWord_map, pairWord_map, pairWord_map]
    rfl
  have lowerVertical : List.Perm (childSide 0 1 ++ childSide 1 3) verticalLower :=
    Permutation.interleave_zip_reverse _ _ (sides 1) (sides 3) verticalSize
  have upperVertical : List.Perm (childSide 2 1 ++ childSide 3 3) verticalUpper :=
    Permutation.interleave_zip_reverse _ _ (sides 1) (sides 3) verticalSize
  have leftHorizontal : List.Perm (childSide 0 2 ++ childSide 2 0) horizontalLeft :=
    Permutation.interleave_zip_reverse _ _ (sides 2) (sides 0) horizontalSize
  have rightHorizontal : List.Perm (childSide 1 2 ++ childSide 3 0) horizontalRight :=
    Permutation.interleave_zip_reverse _ _ (sides 2) (sides 0) horizontalSize
  have combine {first second before after : List (SideOccurrence (4 * width))}
      (left : List.Perm first second) (right : List.Perm before after) :
      List.Perm (first ++ before) (second ++ after) :=
    (Permutation.append_right before left).trans (Permutation.append_left second right)
  have interfaces := combine lowerVertical (combine upperVertical (combine leftHorizontal rightHorizontal))
  have retained := Permutation.append_left
    (childSide 0 0 ++ childSide 1 0 ++ childSide 1 1 ++ childSide 3 1 ++
      childSide 3 2 ++ childSide 2 2 ++ childSide 2 3 ++ childSide 0 3 ++
      childPair 0 ++ childPair 1 ++ childPair 2 ++ childPair 3) interfaces
  have shuffled := reorderSideBlocks
    (childSide 0 0) (childSide 0 1) (childSide 0 2) (childSide 0 3) (childPair 0)
    (childSide 1 0) (childSide 1 1) (childSide 1 2) (childSide 1 3) (childPair 1)
    (childSide 2 0) (childSide 2 1) (childSide 2 2) (childSide 2 3) (childPair 2)
    (childSide 3 0) (childSide 3 1) (childSide 3 2) (childSide 3 3) (childPair 3)
  rewrite [← inputRead] at shuffled
  apply shuffled.trans
  rewrite [outerRead, pairRead]
  simpa only [List.flatten_cons, List.flatten_nil, Append.append_nil, Append.append_assoc,
    -eq_self, -iff_self] using retained

/-- The computed outer word retains exactly the original bounded boundary codes. -/
private theorem decomposeSides_codes (depth : Nat) (side : Fin 4) :
    ((decomposeSides depth).width_eq ▸ (decomposeSides depth).sides side : List (Fin (4 ^ depth))) =
      boundaryCodes depth side := by
  induction depth with
  | zero =>
      by_cases bottom : side.val = 0
      · have selected : side = 0 := Fin.ext bottom
        cases selected
        rfl
      · by_cases right : side.val = 1
        · have selected : side = 1 := Fin.ext right
          cases selected
          rfl
        · by_cases top : side.val = 2
          · have selected : side = 2 := Fin.ext top
            cases selected
            rfl
          · have bounded := side.isLt
            have selected : side = 3 := Fin.ext (by omega0)
            cases selected
            rfl
  | succ depth retained => exact joinSideBanks_codes depth (decomposeSides depth) side retained

/-- Every computed outer side word retains the original dyadic side length. -/
public theorem decomposeSides_length (depth : Nat) (side : Fin 4) :
    ((decomposeSides depth).sides side).length = 2 ^ depth := by
  have original := congrArg List.length (decomposeSides_codes depth side)
  rewrite [codeCast_length] at original
  exact original.trans (boundaryCodes_length depth side)

/-- The computed outer and paired words contain exactly all original leaf-side occurrences.

Structural recursion preserves the original four quadrant blocks. The
computed sibling pairs account for every removed inner side, and all
inherited pairs keep their complete original occurrence multiplicities.
No boundary-count or incidence conclusion is supplied to the construction.
-/
public theorem decomposeSides_permutation (depth : Nat) :
    let retained := decomposeSides depth
    List.Perm (sideOccurrences retained.width)
      ((List.ofFn (fun side : Fin 4 =>
        (retained.sides side).map (fun code => (code, side)))).flatten ++
        retained.pairs.flatMap (fun pair => [pair.1, pair.2])) := by
  dsimp only
  rewrite [OfFn.Basic.flatten_four]
  induction depth with
  | zero => exact Permutation.refl _
  | succ depth original =>
      let lower := decomposeSides depth
      let width := lower.width
      change List.Perm (sideOccurrences (4 * width))
        (outerWord (joinSideBanks width lower.sides lower.pairs).1 ++
          pairWord (joinSideBanks width lower.sides lower.pairs).2)
      have retained : List.Perm (sideOccurrences width) (outerWord lower.sides ++ pairWord lower.pairs) := original
      have combine {first second before after : List (SideOccurrence (4 * width))}
          (left : List.Perm first second) (right : List.Perm before after) :
          List.Perm (first ++ before) (second ++ after) :=
        (Permutation.append_right before left).trans (Permutation.append_left second right)
      have blocks := combine (Permutation.map (blockSide width 0) retained)
        (combine (Permutation.map (blockSide width 1) retained)
          (combine (Permutation.map (blockSide width 2) retained)
            (Permutation.map (blockSide width 3) retained)))
      have complete := joinSideBanks_permutation width lower.sides lower.pairs
        ((decomposeSides_length depth 1).trans (decomposeSides_length depth 3).symm)
        ((decomposeSides_length depth 2).trans (decomposeSides_length depth 0).symm)
      rewrite [sideOccurrences_blocks]
      simp only [outerWord, Append.append_assoc, -eq_self, -iff_self] at blocks complete ⊢
      exact blocks.trans complete

/-- Two exact finite-code bound transports compose without changing the original word. -/
private theorem codeCast_trans {first middle last : Nat} (before : first = middle) (after : middle = last)
    (codes : List (Fin first)) :
    (after ▸ (before ▸ codes : List (Fin middle)) : List (Fin last)) = before.trans after ▸ codes := by
  cases before
  cases after
  rfl

/-- Read the actual original leaf indices along a parent side in counterclockwise order.

The side codes are bottom, right, top and left. Structural recursion reuses
one lower-depth occurrence list before embedding its two actual child
blocks. Only the original proved cardinality is transported to the same
retained dyadic cell list; no cell, mesh or scanner factory runs per entry.
-/
@[expose] public def boundaryIndices (depth : Nat) (box : Box) (side : Fin 4) : List (Fin (cells depth box).length) :=
  (cells_length depth box).symm ▸ boundaryCodes depth side

/-- The actual side-index bank retains precisely the original dyadic number of boundary occurrences. -/
public theorem boundaryIndices_length (depth : Nat) (box : Box) (side : Fin 4) :
    (boundaryIndices depth box side).length = 2 ^ depth := by
  exact (codeCast_length (cells_length depth box).symm (boundaryCodes depth side)).trans
    (boundaryCodes_length depth side)

/-- Every bounded leaf-side occurrence belongs to the complete original four-side word. -/
private theorem sideOccurrences_mem {width : Nat} (entry : SideOccurrence width) :
    entry ∈ sideOccurrences width := by
  let word := [(entry.1, (0 : Fin 4)), (entry.1, (1 : Fin 4)),
    (entry.1, (2 : Fin 4)), (entry.1, (3 : Fin 4))]
  have present : word ∈ List.ofFn (fun code : Fin width =>
      [(code, (0 : Fin 4)), (code, (1 : Fin 4)), (code, (2 : Fin 4)), (code, (3 : Fin 4))]) :=
    OfFn.Basic.mem_ofFn.mpr ⟨entry.1, rfl⟩
  have inside : entry ∈ word := by
    rcases entry with ⟨code, side⟩
    refine Fin.cases (List.mem_cons_self) (fun rest => Fin.cases
      (List.mem_cons_of_mem _ List.mem_cons_self) (fun rest => Fin.cases
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun rest => Fin.cases
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (fun empty => Fin.elim0 empty) rest) rest) rest) side
  exact mem_flatten_of_mem present inside

/-- Every retained leaf side is on an original outer word or in one actual computed internal pair.

The constructive occurrence permutation preserves every bounded side.
Membership recovers its displayed outer side or its original pair and
orientation, without a supplied boundary classification or count.
-/
public theorem decomposeSides_cases (depth : Nat)
    (entry : SideOccurrence (decomposeSides depth).width) :
    (∃ side : Fin 4, entry.1 ∈ (decomposeSides depth).sides side ∧ entry.2 = side) ∨
      ∃ pair ∈ (decomposeSides depth).pairs, entry = pair.1 ∨ entry = pair.2 := by
  have member := (Permutation.mem_iff (decomposeSides_permutation depth) entry).mp (sideOccurrences_mem entry)
  rcases Membership.mem_append.mp member with outer | inner
  · rcases Flatten.block_of_member _ outer with ⟨word, present, inside⟩
    rcases OfFn.Basic.mem_ofFn.mp present with ⟨side, original⟩
    rewrite [← original] at inside
    rcases Map.mem_map.mp inside with ⟨code, codeMember, same⟩
    exact .inl ⟨side, congrArg Prod.fst same ▸ codeMember, (congrArg Prod.snd same).symm⟩
  · rcases Flatten.mem_flatMap.mp inner with ⟨pair, pairMember, inside⟩
    rcases Membership.mem_cons.mp inside with first | inside
    · exact .inr ⟨pair, pairMember, .inl first⟩
    · exact .inr ⟨pair, pairMember, .inr (Membership.mem_singleton.mp inside)⟩

/-- The complete original four-side occurrence word has no repeated bounded leaf-side pair. -/
public theorem sideOccurrences_nodup (width : Nat) : (sideOccurrences width).Nodup := by
  let fiber (code : Fin width) : List (SideOccurrence width) :=
    [(code, 0), (code, 1), (code, 2), (code, 3)]
  have unique : (List.ofFn (fun code : Fin width => code)).Nodup :=
    OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)
  have fibers (code : Fin width) : (fiber code).Nodup :=
    Nodup.nodup_map_of_injective (function := fun side : Fin 4 => (code, side))
      (fun _ _ same => congrArg Prod.snd same)
      (by decide : ([0, 1, 2, 3] : List (Fin 4)).Nodup)
  have disjoint (first last : Fin width) (different : first ≠ last) (entry : SideOccurrence width)
      (firstMember : entry ∈ fiber first) (lastMember : entry ∈ fiber last) : False := by
    change entry ∈ ([0, 1, 2, 3] : List (Fin 4)).map (fun side => (first, side)) at firstMember
    change entry ∈ ([0, 1, 2, 3] : List (Fin 4)).map (fun side => (last, side)) at lastMember
    rcases Map.mem_map.mp firstMember with ⟨_, _, firstReading⟩
    rcases Map.mem_map.mp lastMember with ⟨_, _, lastReading⟩
    exact different ((congrArg Prod.fst firstReading).trans (congrArg Prod.fst lastReading).symm)
  have flat := Nodup.flatMap fiber unique (fun code _ => fibers code)
    (fun first _ last _ different entry firstMember => disjoint first last different entry firstMember)
  rewrite [Flatten.flatMap_eq, OfFn.Basic.map_ofFn] at flat
  exact flat

/-- The same retained original outer side words contain no repeated bounded occurrence. -/
public theorem decomposeSides_outer_nodup (depth : Nat) :
    ((List.ofFn (fun side : Fin 4 =>
      ((decomposeSides depth).sides side).map (fun code => (code, side)))).flatten).Nodup :=
  (Permutation.nodup_append_parts
    (Permutation.nodup (decomposeSides_permutation depth)
      (sideOccurrences_nodup (decomposeSides depth).width))).1

/-- The retained computed outer word is the same original parent-side occurrence word.

Only the exact stored width and original cell-list cardinality are
transported. The result identifies the ordered leaf codes with the
existing boundary API, without rebuilding a cell or boundary bank.
-/
public theorem decomposeSides_boundary (depth : Nat) (box : Box) (side : Fin 4) :
    (((decomposeSides depth).width_eq.trans (cells_length depth box).symm) ▸
      (decomposeSides depth).sides side : List (Fin (cells depth box).length)) = boundaryIndices depth box side := by
  calc
    _ = (cells_length depth box).symm ▸
        ((decomposeSides depth).width_eq ▸ (decomposeSides depth).sides side : List (Fin (4 ^ depth))) :=
      (codeCast_trans (decomposeSides depth).width_eq (cells_length depth box).symm
        ((decomposeSides depth).sides side)).symm
    _ = (cells_length depth box).symm ▸ boundaryCodes depth side :=
      congrArg (fun codes : List (Fin (4 ^ depth)) => (cells_length depth box).symm ▸ codes)
        (decomposeSides_codes depth side)
    _ = boundaryIndices depth box side := rfl

/-- An original quadrant-block position reads the same retained child cell without rebuilding its list.

The child bits are the actual original horizontal and vertical selections.
The source bound belongs to the same parent list; its row-major offset is
fixed by those bits and the original dyadic cardinality.
-/
public theorem cells_child_readback (depth : Nat) (box : Box) (xHigh yHigh : Bool)
    (index : Nat) (small : index < 4 ^ depth)
    (bound : ((if yHigh then 2 else 0) + (if xHigh then 1 else 0)) * 4 ^ depth + index <
      (cells (depth + 1) box).length) :
    (cells (depth + 1) box)[((if yHigh then 2 else 0) + (if xHigh then 1 else 0)) * 4 ^ depth + index]'bound =
      (cells depth (child box xHigh yHigh))[index]'(by rewrite [cells_length]; exact small) := by
  let width := 4 ^ depth
  let a := cells depth (child box false false)
  let b := cells depth (child box true false)
  let c := cells depth (child box false true)
  let d := cells depth (child box true true)
  have sizeA : a.length = width := cells_length depth _
  have sizeB : b.length = width := cells_length depth _
  have sizeC : c.length = width := cells_length depth _
  have sizeD : d.length = width := cells_length depth _
  have aBound : index < a.length := by rewrite [sizeA]; exact small
  have bBound : index < b.length := by rewrite [sizeB]; exact small
  have cBound : index < c.length := by rewrite [sizeC]; exact small
  have dBound : index < d.length := by rewrite [sizeD]; exact small
  cases xHigh <;> cases yHigh
  · change (((a ++ b) ++ c) ++ d)[0 * width + index]'bound = a[index]'aBound
    have shift : 0 * width + index = index := by
      omega0
    have inAB : index < (a ++ b).length := by
      rewrite [Append.length_append, sizeA, sizeB]
      omega0
    have inABC : index < ((a ++ b) ++ c).length := by
      rewrite [Append.length_append, Append.length_append, sizeA, sizeB, sizeC]
      omega0
    have inAll : index < (((a ++ b) ++ c) ++ d).length := by
      rewrite [Append.length_append, Append.length_append, Append.length_append, sizeA, sizeB, sizeC, sizeD]
      omega0
    exact (getElem_congr rfl shift bound).trans
      ((Append.getElem_append_left ((a ++ b) ++ c) d _ inABC inAll).trans
        ((Append.getElem_append_left (a ++ b) c _ inAB inABC).trans
          (Append.getElem_append_left a b index aBound inAB)))
  · change (((a ++ b) ++ c) ++ d)[2 * width + index]'bound = c[index]'cBound
    have shift : 2 * width + index = (a ++ b).length + index := by
      rewrite [Append.length_append, sizeA, sizeB]
      omega0
    have inABC : (a ++ b).length + index < ((a ++ b) ++ c).length := by
      rewrite [Append.length_append, Append.length_append, sizeA, sizeB, sizeC]
      omega0
    have inAll : (a ++ b).length + index < (((a ++ b) ++ c) ++ d).length := by
      rewrite [Append.length_append, Append.length_append, Append.length_append, sizeA, sizeB, sizeC, sizeD]
      omega0
    exact (getElem_congr rfl shift bound).trans
      ((Append.getElem_append_left ((a ++ b) ++ c) d _ inABC inAll).trans
        (Append.getElem_append_right (a ++ b) c index cBound inABC))
  · change (((a ++ b) ++ c) ++ d)[1 * width + index]'bound = b[index]'bBound
    have shift : 1 * width + index = a.length + index := by
      rewrite [sizeA]
      omega0
    have inAB : a.length + index < (a ++ b).length := by
      rewrite [Append.length_append, sizeA, sizeB]
      omega0
    have inABC : a.length + index < ((a ++ b) ++ c).length := by
      rewrite [Append.length_append, Append.length_append, sizeA, sizeB, sizeC]
      omega0
    have inAll : a.length + index < (((a ++ b) ++ c) ++ d).length := by
      rewrite [Append.length_append, Append.length_append, Append.length_append, sizeA, sizeB, sizeC, sizeD]
      omega0
    exact (getElem_congr rfl shift bound).trans
      ((Append.getElem_append_left ((a ++ b) ++ c) d _ inABC inAll).trans
        ((Append.getElem_append_left (a ++ b) c _ inAB inABC).trans
          (Append.getElem_append_right a b index bBound inAB)))
  · change (((a ++ b) ++ c) ++ d)[3 * width + index]'bound = d[index]'dBound
    have shift : 3 * width + index = ((a ++ b) ++ c).length + index := by
      rewrite [Append.length_append, Append.length_append, sizeA, sizeB, sizeC]
      omega0
    have inAll : ((a ++ b) ++ c).length + index < (((a ++ b) ++ c) ++ d).length := by
      rewrite [Append.length_append, Append.length_append, Append.length_append, sizeA, sizeB, sizeC, sizeD]
      omega0
    exact (getElem_congr rfl shift bound).trans
      (Append.getElem_append_right ((a ++ b) ++ c) d index dBound inAll)

/-- Select the actual first or following quadrant traversed along one parent side. -/
@[expose] public def boundaryChild (box : Box) (side : Fin 4) (following : Bool) : Box :=
  if side.val = 0 then child box following false
  else if side.val = 1 then child box true following
  else if side.val = 2 then child box (!following) true
  else child box false (!following)

/-- The first selected child starts at the same original parent-side corner. -/
private theorem boundaryChild_start (box : Box) (side : Fin 4) :
    Corners.sideStart (boundaryChild box side false) side = Corners.sideStart box side := by
  by_cases bottom : side.val = 0
  · simp only [boundaryChild, Corners.sideStart, ite_eq_left bottom]
    rfl
  · by_cases right : side.val = 1
    · simp only [boundaryChild, Corners.sideStart, ite_eq_right bottom, ite_eq_left right]
      rfl
    · by_cases top : side.val = 2
      · simp only [boundaryChild, Corners.sideStart, ite_eq_right bottom, ite_eq_right right, ite_eq_left top]
        rfl
      · simp only [boundaryChild, Corners.sideStart, ite_eq_right bottom, ite_eq_right right, ite_eq_right top]
        rfl

/-- The two actual selected child sides meet at the same original midpoint corner. -/
private theorem boundaryChild_meeting (box : Box) (side : Fin 4) :
    Corners.sideFinish (boundaryChild box side false) side =
      Corners.sideStart (boundaryChild box side true) side := by
  by_cases bottom : side.val = 0
  · simp only [boundaryChild, Corners.sideFinish, Corners.sideStart, ite_eq_left bottom]
    rfl
  · by_cases right : side.val = 1
    · simp only [boundaryChild, Corners.sideFinish, Corners.sideStart, ite_eq_right bottom, ite_eq_left right]
      rfl
    · by_cases top : side.val = 2
      · simp only [boundaryChild, Corners.sideFinish, Corners.sideStart, ite_eq_right bottom,
        ite_eq_right right, ite_eq_left top]
        rfl
      · simp only [boundaryChild, Corners.sideFinish, Corners.sideStart, ite_eq_right bottom,
        ite_eq_right right, ite_eq_right top]
        rfl

/-- The following selected child finishes at the same original parent-side corner. -/
private theorem boundaryChild_finish (box : Box) (side : Fin 4) :
    Corners.sideFinish (boundaryChild box side true) side = Corners.sideFinish box side := by
  by_cases bottom : side.val = 0
  · simp only [boundaryChild, Corners.sideFinish, ite_eq_left bottom]
    rfl
  · by_cases right : side.val = 1
    · simp only [boundaryChild, Corners.sideFinish, ite_eq_right bottom, ite_eq_left right]
      rfl
    · by_cases top : side.val = 2
      · simp only [boundaryChild, Corners.sideFinish, ite_eq_right bottom, ite_eq_right right, ite_eq_left top]
        rfl
      · simp only [boundaryChild, Corners.sideFinish, ite_eq_right bottom, ite_eq_right right, ite_eq_right top]
        rfl

/-- Every actual row-major quadrant code is bounded by the original parent cell list. -/
public theorem boundaryCode_bound (depth : Nat) (box : Box) (quadrant : Fin 4) (index : Fin (4 ^ depth)) :
    quadrant.val * 4 ^ depth + index.val < (cells (depth + 1) box).length := by
  have actual := (block quadrant index).isLt
  change quadrant.val * 4 ^ depth + index.val < 4 * 4 ^ depth at actual
  rewrite [cells_length, pow_succ, Nat.mul_comm (4 ^ depth) 4]
  exact actual

/-- An actual embedded child code reads the same original child-side leaf. -/
public theorem boundaryChild_readback (depth : Nat) (box : Box) (side : Fin 4)
    (following : Bool) (index : Fin (4 ^ depth)) :
    (cells (depth + 1) box)[(boundaryQuadrant side following).val * 4 ^ depth + index.val]'
      (boundaryCode_bound depth box _ index) =
      (cells depth (boundaryChild box side following))[index.val]'
        (by rewrite [cells_length]; exact index.isLt) := by
  by_cases bottom : side.val = 0
  · have chosen : side = (0 : Fin 4) := Fin.ext bottom
    cases chosen
    cases following
    · exact cells_child_readback depth box false false index.val index.isLt (boundaryCode_bound depth box 0 index)
    · exact cells_child_readback depth box true false index.val index.isLt (boundaryCode_bound depth box 1 index)
  · by_cases right : side.val = 1
    · have chosen : side = (1 : Fin 4) := Fin.ext right
      cases chosen
      cases following
      · exact cells_child_readback depth box true false index.val index.isLt (boundaryCode_bound depth box 1 index)
      · exact cells_child_readback depth box true true index.val index.isLt (boundaryCode_bound depth box 3 index)
    · by_cases top : side.val = 2
      · have chosen : side = (2 : Fin 4) := Fin.ext top
        cases chosen
        cases following
        · exact cells_child_readback depth box true true index.val index.isLt (boundaryCode_bound depth box 3 index)
        · exact cells_child_readback depth box false true index.val index.isLt (boundaryCode_bound depth box 2 index)
      · have range := side.isLt
        have chosen : side = (3 : Fin 4) := Fin.ext (by omega0)
        cases chosen
        cases following
        · exact cells_child_readback depth box false true index.val index.isLt (boundaryCode_bound depth box 2 index)
        · exact cells_child_readback depth box false false index.val index.isLt (boundaryCode_bound depth box 0 index)

/-- Each actual embedded boundary-code bank reads precisely the original child leaf bank. -/
private theorem boundaryCodes_child_intervals (reading : Gaussian → Coordinate)
    (depth : Nat) (box : Box) (side : Fin 4) (following : Bool) :
    ((boundaryCodes depth side).map (block (boundaryQuadrant side following))).map
      (fun code =>
        let index := Fin.cast (show 4 * 4 ^ depth = 4 ^ (depth + 1) from
          by rewrite [pow_succ]; exact Nat.mul_comm 4 (4 ^ depth)) code
        (⟨reading (Corners.sideStart ((cells (depth + 1) box)[index.val]'
          (by rewrite [cells_length]; exact index.isLt)) side),
        reading (Corners.sideFinish ((cells (depth + 1) box)[index.val]'
          (by rewrite [cells_length]; exact index.isLt)) side)⟩ : EndpointInterval)) =
    (boundaryCodes depth side).map
      (fun index => (⟨reading (Corners.sideStart ((cells depth (boundaryChild box side following))[index.val]'
          (by rewrite [cells_length]; exact index.isLt)) side),
        reading (Corners.sideFinish ((cells depth (boundaryChild box side following))[index.val]'
          (by rewrite [cells_length]; exact index.isLt)) side)⟩ : EndpointInterval)) := by
  rewrite [Map.map_map]
  apply Map.map_congr_left
  intro index member
  change (⟨reading (Corners.sideStart
      ((cells (depth + 1) box)[(boundaryQuadrant side following).val * 4 ^ depth + index.val]'
        (boundaryCode_bound depth box _ index)) side),
    reading (Corners.sideFinish
      ((cells (depth + 1) box)[(boundaryQuadrant side following).val * 4 ^ depth + index.val]'
        (boundaryCode_bound depth box _ index)) side)⟩ : EndpointInterval) = _
  have same := boundaryChild_readback depth box side following index
  rewrite [same]
  rfl

/-- The original code order chains both actual Gaussian endpoint readings through the selected child midpoint. -/
private theorem boundaryCodes_chain (reading : Gaussian → Coordinate) (depth : Nat) (box : Box) (side : Fin 4) :
    EndpointInterval.Chain (reading (Corners.sideStart box side)) (reading (Corners.sideFinish box side))
      ((boundaryCodes depth side).map (fun index =>
        (⟨reading (Corners.sideStart ((cells depth box)[index.val]'
            (by rewrite [cells_length]; exact index.isLt)) side),
          reading (Corners.sideFinish ((cells depth box)[index.val]'
            (by rewrite [cells_length]; exact index.isLt)) side)⟩ : EndpointInterval))) := by
  induction depth generalizing box with
  | zero => exact .cons (.nil _)
  | succ depth retained =>
      dsimp only [boundaryCodes]
      rewrite [codeCast_map]
      dsimp only [joinBoundaryCodes]
      rewrite [Map.map_append, boundaryCodes_child_intervals, boundaryCodes_child_intervals]
      have first := retained (boundaryChild box side false)
      have following := retained (boundaryChild box side true)
      have meeting := congrArg reading (boundaryChild_meeting box side)
      rewrite [← meeting] at following
      have joined := EndpointInterval.Chain.append first following
      rewrite [boundaryChild_start, boundaryChild_finish] at joined
      exact joined

/-- The actual ordered boundary leaf sides chain the same original parent endpoints.

Every supplied coordinate reader follows the exact same retained code word.
The proof uses genuine child-cell readbacks and original midpoint meetings;
no endpoint, mesh or path cache is regenerated.
-/
public theorem boundaryIndices_chain (reading : Gaussian → Coordinate)
    (depth : Nat) (box : Box) (side : Fin 4) :
    EndpointInterval.Chain (reading (Corners.sideStart box side)) (reading (Corners.sideFinish box side))
      ((boundaryIndices depth box side).map (fun index =>
        (⟨reading (Corners.sideStart ((cells depth box)[index.val]'index.isLt) side),
          reading (Corners.sideFinish ((cells depth box)[index.val]'index.isLt) side)⟩ : EndpointInterval))) := by
  have transport {count : Nat} (same : 4 ^ depth = count) (values : List Box)
      (size : values.length = count) (codes : List (Fin (4 ^ depth))) :
      ((same ▸ codes : List (Fin count)).map (fun index =>
        (⟨reading (Corners.sideStart (values[index.val]'
          (by rewrite [size]; exact index.isLt)) side),
          reading (Corners.sideFinish (values[index.val]'
          (by rewrite [size]; exact index.isLt)) side)⟩ : EndpointInterval))) =
      codes.map (fun index =>
        (⟨reading (Corners.sideStart (values[index.val]'
          (by rewrite [size, ← same]; exact index.isLt)) side),
          reading (Corners.sideFinish (values[index.val]'
          (by rewrite [size, ← same]; exact index.isLt)) side)⟩ : EndpointInterval)) := by
    cases same
    rfl
  dsimp only [boundaryIndices]
  rewrite [transport (cells_length depth box).symm (cells depth box) rfl]
  exact boundaryCodes_chain reading depth box side

/-- Every actual dyadic parent side retains at least one bounded leaf occurrence. -/
public theorem boundaryIndices_nonempty (depth : Nat) (box : Box) (side : Fin 4) :
    0 < (boundaryIndices depth box side).length := by
  rewrite [boundaryIndices_length]
  exact Nat.two_pow_pos depth

/-- The first actual retained boundary leaf starts at the same original parent-side corner. -/
public theorem boundaryIndices_start (depth : Nat) (box : Box) (side : Fin 4) :
    let indices := boundaryIndices depth box side
    let first := indices[0]'(boundaryIndices_nonempty depth box side)
    Corners.sideStart ((cells depth box)[first.val]'first.isLt) side = Corners.sideStart box side := by
  have each (reading : Gaussian → Coordinate) :
      let indices := boundaryIndices depth box side
      let first := indices[0]'(boundaryIndices_nonempty depth box side)
      reading (Corners.sideStart ((cells depth box)[first.val]'first.isLt) side) =
        reading (Corners.sideStart box side) := by
    let indices := boundaryIndices depth box side
    let entry (index : Fin (cells depth box).length) : EndpointInterval :=
      ⟨reading (Corners.sideStart ((cells depth box)[index.val]'index.isLt) side),
        reading (Corners.sideFinish ((cells depth box)[index.val]'index.isLt) side)⟩
    have nonempty : 0 < (indices.map entry).length := by
      rewrite [Map.length_map]
      exact boundaryIndices_nonempty depth box side
    have first := EndpointInterval.Chain.first_start (boundaryIndices_chain reading depth box side) nonempty
    have original := congrArg EndpointInterval.start
      (Map.getElem_map entry indices 0 (boundaryIndices_nonempty depth box side) nonempty)
    exact original.symm.trans first
  exact Data.Gaussian.Basic.ext (each (fun point => point.re)) (each (fun point => point.im))

/-- Consecutive actual retained boundary leaf sides meet at the same Gaussian parameter point. -/
public theorem boundaryIndices_adjacent (depth : Nat) (box : Box) (side : Fin 4)
    (index : Nat) (following : index + 1 < (boundaryIndices depth box side).length) :
    let indices := boundaryIndices depth box side
    let first := indices[index]'(Nat.lt_trans (Nat.lt_succ_self index) following)
    let last := indices[index + 1]'following
    Corners.sideFinish ((cells depth box)[first.val]'first.isLt) side =
      Corners.sideStart ((cells depth box)[last.val]'last.isLt) side := by
  have each (reading : Gaussian → Coordinate) :
      let indices := boundaryIndices depth box side
      let first := indices[index]'(Nat.lt_trans (Nat.lt_succ_self index) following)
      let last := indices[index + 1]'following
      reading (Corners.sideFinish ((cells depth box)[first.val]'first.isLt) side) =
        reading (Corners.sideStart ((cells depth box)[last.val]'last.isLt) side) := by
    let indices := boundaryIndices depth box side
    let entry (code : Fin (cells depth box).length) : EndpointInterval :=
      ⟨reading (Corners.sideStart ((cells depth box)[code.val]'code.isLt) side),
        reading (Corners.sideFinish ((cells depth box)[code.val]'code.isLt) side)⟩
    have firstBound : index < indices.length := Nat.lt_trans (Nat.lt_succ_self index) following
    have nextBound : index + 1 < (indices.map entry).length := by rewrite [Map.length_map]; exact following
    have firstMapped : index < (indices.map entry).length := Nat.lt_trans (Nat.lt_succ_self index) nextBound
    have joined := EndpointInterval.Chain.adjacent (boundaryIndices_chain reading depth box side) index nextBound
    rewrite [Map.getElem_map entry indices index firstBound firstMapped,
      Map.getElem_map entry indices (index + 1) following nextBound] at joined
    exact joined
  exact Data.Gaussian.Basic.ext (each (fun point => point.re)) (each (fun point => point.im))

/-- The last actual retained boundary leaf finishes at the same original parent-side corner. -/
public theorem boundaryIndices_finish (depth : Nat) (box : Box) (side : Fin 4)
    (index : Fin (boundaryIndices depth box side).length)
    (last : index.val + 1 = (boundaryIndices depth box side).length) :
    let selected := (boundaryIndices depth box side)[index.val]'index.isLt
    Corners.sideFinish ((cells depth box)[selected.val]'selected.isLt) side = Corners.sideFinish box side := by
  have each (reading : Gaussian → Coordinate) :
      let selected := (boundaryIndices depth box side)[index.val]'index.isLt
      reading (Corners.sideFinish ((cells depth box)[selected.val]'selected.isLt) side) =
        reading (Corners.sideFinish box side) := by
    let indices := boundaryIndices depth box side
    let entry (code : Fin (cells depth box).length) : EndpointInterval :=
      ⟨reading (Corners.sideStart ((cells depth box)[code.val]'code.isLt) side),
        reading (Corners.sideFinish ((cells depth box)[code.val]'code.isLt) side)⟩
    have mapped : index.val < (indices.map entry).length := by rewrite [Map.length_map]; exact index.isLt
    have mappedLast : index.val + 1 = (indices.map entry).length :=
      last.trans (Map.length_map entry indices).symm
    have terminal := EndpointInterval.Chain.last_finish
      (boundaryIndices_chain reading depth box side) index.val mapped mappedLast
    have original := congrArg EndpointInterval.finish (Map.getElem_map entry indices index.val index.isLt mapped)
    exact original.symm.trans terminal
  exact Data.Gaussian.Basic.ext (each (fun point => point.re)) (each (fun point => point.im))

/-- A coordinate stationary on every original side remains the parent coordinate at each retained leaf. -/
private theorem boundaryIndices_constant (reading : Gaussian → Coordinate)
    (depth : Nat) (box : Box) (side : Fin 4)
    (stationary : ∀ leaf : Box, reading (Corners.sideStart leaf side) = reading (Corners.sideFinish leaf side))
    (index : Fin (boundaryIndices depth box side).length) :
    let selected := (boundaryIndices depth box side)[index.val]'index.isLt
    reading (Corners.sideStart ((cells depth box)[selected.val]'selected.isLt) side) =
      reading (Corners.sideStart box side) := by
  let indices := boundaryIndices depth box side
  let entry (code : Fin (cells depth box).length) : EndpointInterval :=
    ⟨reading (Corners.sideStart ((cells depth box)[code.val]'code.isLt) side),
      reading (Corners.sideFinish ((cells depth box)[code.val]'code.isLt) side)⟩
  have mapped : index.val < (indices.map entry).length := by rewrite [Map.length_map]; exact index.isLt
  have each : ∀ interval ∈ indices.map entry, interval.start = interval.finish := by
    intro interval member
    rcases Map.mem_map.mp member with ⟨code, retained, same⟩
    cases same
    exact stationary _
  have original := EndpointInterval.Chain.stationary_readback
    (boundaryIndices_chain reading depth box side) each index.val mapped
  have selected := congrArg EndpointInterval.start (Map.getElem_map entry indices index.val index.isLt mapped)
  exact selected.symm.trans original.1

/-- Every retained boundary index reads a leaf on that same original parent side.

The actual selected coordinate is the lower ordinate, upper abscissa,
upper ordinate or lower abscissa for bottom, right, top or left. Its
identity follows from the genuine endpoint chain and each original
axis-aligned side's stationary transverse coordinate.
-/
public theorem boundaryIndices_on_side (depth : Nat) (box : Box) (side : Fin 4)
    (index : Fin (boundaryIndices depth box side).length) :
    let selected := (boundaryIndices depth box side)[index.val]'index.isLt
    let leaf := (cells depth box)[selected.val]'selected.isLt
    if side.val = 0 then leaf.yLower = box.yLower
    else if side.val = 1 then leaf.xUpper = box.xUpper
    else if side.val = 2 then leaf.yUpper = box.yUpper
    else leaf.xLower = box.xLower := by
  by_cases bottom : side.val = 0
  · have chosen : side = (0 : Fin 4) := Fin.ext bottom
    cases chosen
    exact boundaryIndices_constant (fun point => point.im) depth box 0 (fun _ => rfl) index
  · by_cases right : side.val = 1
    · have chosen : side = (1 : Fin 4) := Fin.ext right
      cases chosen
      exact boundaryIndices_constant (fun point => point.re) depth box 1 (fun _ => rfl) index
    · by_cases top : side.val = 2
      · have chosen : side = (2 : Fin 4) := Fin.ext top
        cases chosen
        exact boundaryIndices_constant (fun point => point.im) depth box 2 (fun _ => rfl) index
      · have range := side.isLt
        have chosen : side = (3 : Fin 4) := Fin.ext (by omega0)
        cases chosen
        exact boundaryIndices_constant (fun point => point.re) depth box 3 (fun _ => rfl) index

/-- Membership at the next depth is membership below one of the four children.

The existential Boolean pair identifies one of the four retained children.
Membership is transported through the original concatenation order. -/
public theorem mem_cells_succ {depth : Nat} {box small : Box} :
    small ∈ cells (depth + 1) box ↔
      ∃ xHigh yHigh : Bool, small ∈ cells depth (child box xHigh yHigh) := by
  constructor
  · intro member
    rcases Membership.mem_append.mp member with first | fourth
    · rcases Membership.mem_append.mp first with first | third
      · rcases Membership.mem_append.mp first with first | second
        · exact ⟨false, false, first⟩
        · exact ⟨true, false, second⟩
      · exact ⟨false, true, third⟩
    · exact ⟨true, true, fourth⟩
  · rintro ⟨xHigh, yHigh, member⟩
    cases xHigh <;> cases yHigh
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))
    · exact List.mem_append_left _ (List.mem_append_right _ member)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member))
    · exact List.mem_append_right _ member

/-- Every leaf box refines the original box.

The base leaf is the original box. Each recursive leaf refines its selected
child, whose endpoints already refine the parent. -/
public theorem cells_refine (depth : Nat) (box : Box) {small : Box} (member : small ∈ cells depth box) :
    small.Refines box := by
  induction depth generalizing box with
  | zero =>
    have equal := Membership.mem_singleton.mp member; subst small; exact Rational.Box.refines_refl _
  | succ depth inductionHypothesis =>
      rcases mem_cells_succ.mp member with ⟨xHigh, yHigh, member⟩
      exact (inductionHypothesis _ member).trans (child_refines box xHigh yHigh)

/-- Every leaf below a proper box is proper.

The original box has strict endpoint order in both coordinates. Each selected
quadrant and every descendant retain those two inequalities. -/
public theorem cells_proper (depth : Nat) {box : Box} (proper : box.Proper)
    {small : Box} (member : small ∈ cells depth box) : small.Proper := by
  induction depth generalizing box with
  | zero => have equal := Membership.mem_singleton.mp member; subst small; exact proper
  | succ depth inductionHypothesis =>
      rcases mem_cells_succ.mp member with ⟨xHigh, yHigh, member⟩
      exact inductionHypothesis (child_proper proper xHigh yHigh) member

/-- Every retained dyadic leaf has the original parent horizontal width times one half to the depth.

The actual leaf membership supplies its original child at each finite
level. The existing child width identity gives the same factor for every
choice, without identifying leaf coordinates or rebuilding the cell bank.
-/
public theorem cells_widthX (depth : Nat) (box : Box) {small : Box} (member : small ∈ cells depth box) :
    small.widthX = box.widthX * (1 / 2 : Coordinate) ^ depth := by
  induction depth generalizing box with
  | zero =>
      have equal := Membership.mem_singleton.mp member
      subst small
      rewrite [pow_zero, _root_.mul_one]
      rfl
  | succ depth retained =>
      rcases mem_cells_succ.mp member with ⟨xHigh, yHigh, member⟩
      rewrite [retained _ member, child_widthX, pow_succ]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Every retained dyadic leaf has the original parent vertical width times one half to the depth.

The actual leaf membership follows the same finite child banks. Each
original child halves its retained vertical width independently of the
horizontal selection and preserves the displayed uniform depth factor.
-/
public theorem cells_widthY (depth : Nat) (box : Box) {small : Box} (member : small ∈ cells depth box) :
    small.widthY = box.widthY * (1 / 2 : Coordinate) ^ depth := by
  induction depth generalizing box with
  | zero =>
      have equal := Membership.mem_singleton.mp member
      subst small
      rewrite [pow_zero, _root_.mul_one]
      rfl
  | succ depth retained =>
      rcases mem_cells_succ.mp member with ⟨xHigh, yHigh, member⟩
      rewrite [retained _ member, child_widthY, pow_succ]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Adjacent parent boxes have exactly reversed original vertical side occurrences at every common dyadic depth.

The true parent supporting line and both vertical endpoints coincide.
Uniform original leaf widths and the two genuine side chains identify
all ordered endpoint pairs, including their original multiplicities.
No boundary-count or incidence-cancellation hypothesis is required.
-/
public theorem boundary_vertical_reversed (depth : Nat) (first second : Box)
    (line : first.xUpper = second.xLower)
    (lower : first.yLower = second.yLower) (upper : first.yUpper = second.yUpper) :
    (boundaryIndices depth first 1).map (fun index =>
      let leaf := (cells depth first)[index.val]'index.isLt
      (Corners.sideStart leaf 1, Corners.sideFinish leaf 1)) =
    (boundaryIndices depth second 3).reverse.map (fun index =>
      let leaf := (cells depth second)[index.val]'index.isLt
      (Corners.sideFinish leaf 3, Corners.sideStart leaf 3)) := by
  let segment (parent : Box) (index : Fin (cells depth parent).length) : EndpointInterval :=
    let leaf := (cells depth parent)[index.val]'index.isLt
    ⟨leaf.yLower, leaf.yUpper⟩
  let firstIntervals := (boundaryIndices depth first 1).map (segment first)
  let secondIntervals := (boundaryIndices depth second 3).reverse.map (segment second)
  have firstChain := boundaryIndices_chain (fun point => point.im) depth first 1
  change EndpointInterval.Chain first.yLower first.yUpper firstIntervals at firstChain
  have secondChain := EndpointInterval.Chain.reverse
    (boundaryIndices_chain (fun point => point.im) depth second 3)
  rewrite [← Reverse.map_reverse, Map.map_map] at secondChain
  change EndpointInterval.Chain second.yLower second.yUpper secondIntervals at secondChain
  have aligned : EndpointInterval.Chain first.yLower second.yUpper secondIntervals :=
    Eq.ndrec (motive := fun initial => EndpointInterval.Chain initial second.yUpper secondIntervals)
      secondChain lower.symm
  have lengths : firstIntervals.length = secondIntervals.length := by
    change ((boundaryIndices depth first 1).map (segment first)).length =
      ((boundaryIndices depth second 3).reverse.map (segment second)).length
    rewrite [Map.length_map, Map.length_map, Reverse.length_reverse,
      boundaryIndices_length, boundaryIndices_length]
    rfl
  let step := first.widthY * (1 / 2 : Coordinate) ^ depth
  have secondWidth : second.widthY = first.widthY :=
    (congrArg₂ (fun bottom top : Coordinate => top - bottom) lower upper).symm
  have eachStep (parent : Box) (indices : List (Fin (cells depth parent).length))
      (width : parent.widthY = first.widthY) :
      ∀ interval ∈ indices.map (segment parent), interval.finish = interval.start + step := by
    intro interval member
    rcases Map.mem_map.mp member with ⟨index, _member, equal⟩
    cases equal
    let leaf := (cells depth parent)[index.val]'index.isLt
    have actual := cells_widthY depth parent (List.getElem_mem index.isLt)
    rewrite [width] at actual
    change leaf.yUpper - leaf.yLower = step at actual
    change leaf.yUpper = leaf.yLower + step
    calc
      leaf.yUpper = leaf.yLower + (leaf.yUpper - leaf.yLower) := by ring1
      _ = leaf.yLower + step := congrArg (fun value => leaf.yLower + value) actual
  have same := EndpointInterval.Chain.eq_of_uniform_step firstChain aligned lengths
    (eachStep first (boundaryIndices depth first 1) rfl)
    (eachStep second (boundaryIndices depth second 3).reverse secondWidth)
  let embed (interval : EndpointInterval) : Gaussian × Gaussian :=
    (⟨first.xUpper, interval.start⟩, ⟨first.xUpper, interval.finish⟩)
  have firstReading :
      (boundaryIndices depth first 1).map (fun index =>
        let leaf := (cells depth first)[index.val]'index.isLt
        (Corners.sideStart leaf 1, Corners.sideFinish leaf 1)) = firstIntervals.map embed := by
    change _ = ((boundaryIndices depth first 1).map (segment first)).map embed
    rewrite [Map.map_map]
    apply Map.map_congr_left
    intro index member
    rcases Membership.getElem_of_mem member with ⟨position, bound, selected⟩
    have actual := boundaryIndices_on_side depth first 1 ⟨position, bound⟩
    dsimp only at actual
    rewrite [selected] at actual
    let leaf := (cells depth first)[index.val]'index.isLt
    change leaf.xUpper = first.xUpper at actual
    change ((⟨leaf.xUpper, leaf.yLower⟩ : Gaussian), (⟨leaf.xUpper, leaf.yUpper⟩ : Gaussian)) =
      (⟨first.xUpper, leaf.yLower⟩, ⟨first.xUpper, leaf.yUpper⟩)
    exact congrArg (fun x : Coordinate =>
      ((⟨x, leaf.yLower⟩ : Gaussian), (⟨x, leaf.yUpper⟩ : Gaussian))) actual
  have secondReading :
      (boundaryIndices depth second 3).reverse.map (fun index =>
        let leaf := (cells depth second)[index.val]'index.isLt
        (Corners.sideFinish leaf 3, Corners.sideStart leaf 3)) = secondIntervals.map embed := by
    change _ = ((boundaryIndices depth second 3).reverse.map (segment second)).map embed
    rewrite [Map.map_map]
    apply Map.map_congr_left
    intro index member
    have original := Reverse.mem_reverse (boundaryIndices depth second 3) |>.mp member
    rcases Membership.getElem_of_mem original with ⟨position, bound, selected⟩
    have actual := boundaryIndices_on_side depth second 3 ⟨position, bound⟩
    dsimp only at actual
    rewrite [selected] at actual
    let leaf := (cells depth second)[index.val]'index.isLt
    change leaf.xLower = second.xLower at actual
    change ((⟨leaf.xLower, leaf.yLower⟩ : Gaussian), (⟨leaf.xLower, leaf.yUpper⟩ : Gaussian)) =
      (⟨first.xUpper, leaf.yLower⟩, ⟨first.xUpper, leaf.yUpper⟩)
    exact congrArg (fun x : Coordinate =>
      ((⟨x, leaf.yLower⟩ : Gaussian), (⟨x, leaf.yUpper⟩ : Gaussian))) (actual.trans line.symm)
  exact firstReading.trans ((congrArg (fun intervals => intervals.map embed) same).trans secondReading.symm)

/-- Adjacent parent boxes have exactly reversed original horizontal side occurrences at every common dyadic depth.

The true parent supporting line and both horizontal endpoints coincide.
The counterclockwise upper side is directed leftward; its negative
uniform step agrees with the genuinely reversed lower-side chain.
-/
public theorem boundary_horizontal_reversed (depth : Nat) (first second : Box)
    (line : first.yUpper = second.yLower)
    (lower : first.xLower = second.xLower) (upper : first.xUpper = second.xUpper) :
    (boundaryIndices depth first 2).map (fun index =>
      let leaf := (cells depth first)[index.val]'index.isLt
      (Corners.sideStart leaf 2, Corners.sideFinish leaf 2)) =
    (boundaryIndices depth second 0).reverse.map (fun index =>
      let leaf := (cells depth second)[index.val]'index.isLt
      (Corners.sideFinish leaf 0, Corners.sideStart leaf 0)) := by
  let segment (parent : Box) (index : Fin (cells depth parent).length) : EndpointInterval :=
    let leaf := (cells depth parent)[index.val]'index.isLt
    ⟨leaf.xUpper, leaf.xLower⟩
  let firstIntervals := (boundaryIndices depth first 2).map (segment first)
  let secondIntervals := (boundaryIndices depth second 0).reverse.map (segment second)
  have firstChain := boundaryIndices_chain (fun point => point.re) depth first 2
  change EndpointInterval.Chain first.xUpper first.xLower firstIntervals at firstChain
  have secondChain := EndpointInterval.Chain.reverse
    (boundaryIndices_chain (fun point => point.re) depth second 0)
  rewrite [← Reverse.map_reverse, Map.map_map] at secondChain
  change EndpointInterval.Chain second.xUpper second.xLower secondIntervals at secondChain
  have aligned : EndpointInterval.Chain first.xUpper second.xLower secondIntervals :=
    Eq.ndrec (motive := fun initial => EndpointInterval.Chain initial second.xLower secondIntervals)
      secondChain upper.symm
  have lengths : firstIntervals.length = secondIntervals.length := by
    change ((boundaryIndices depth first 2).map (segment first)).length =
      ((boundaryIndices depth second 0).reverse.map (segment second)).length
    rewrite [Map.length_map, Map.length_map, Reverse.length_reverse,
      boundaryIndices_length, boundaryIndices_length]
    rfl
  let step := -(first.widthX * (1 / 2 : Coordinate) ^ depth)
  have secondWidth : second.widthX = first.widthX :=
    (congrArg₂ (fun left right : Coordinate => right - left) lower upper).symm
  have eachStep (parent : Box) (indices : List (Fin (cells depth parent).length))
      (width : parent.widthX = first.widthX) :
      ∀ interval ∈ indices.map (segment parent), interval.finish = interval.start + step := by
    intro interval member
    rcases Map.mem_map.mp member with ⟨index, _member, equal⟩
    cases equal
    let leaf := (cells depth parent)[index.val]'index.isLt
    have actual := cells_widthX depth parent (List.getElem_mem index.isLt)
    rewrite [width] at actual
    change leaf.xUpper - leaf.xLower = first.widthX * (1 / 2 : Coordinate) ^ depth at actual
    change leaf.xLower = leaf.xUpper + step
    calc
      leaf.xLower = leaf.xUpper + -(leaf.xUpper - leaf.xLower) := by ring1
      _ = leaf.xUpper + step := congrArg (fun value => leaf.xUpper + -value) actual
  have same := EndpointInterval.Chain.eq_of_uniform_step firstChain aligned lengths
    (eachStep first (boundaryIndices depth first 2) rfl)
    (eachStep second (boundaryIndices depth second 0).reverse secondWidth)
  let embed (interval : EndpointInterval) : Gaussian × Gaussian :=
    (⟨interval.start, first.yUpper⟩, ⟨interval.finish, first.yUpper⟩)
  have firstReading :
      (boundaryIndices depth first 2).map (fun index =>
        let leaf := (cells depth first)[index.val]'index.isLt
        (Corners.sideStart leaf 2, Corners.sideFinish leaf 2)) = firstIntervals.map embed := by
    change _ = ((boundaryIndices depth first 2).map (segment first)).map embed
    rewrite [Map.map_map]
    apply Map.map_congr_left
    intro index member
    rcases Membership.getElem_of_mem member with ⟨position, bound, selected⟩
    have actual := boundaryIndices_on_side depth first 2 ⟨position, bound⟩
    dsimp only at actual
    rewrite [selected] at actual
    let leaf := (cells depth first)[index.val]'index.isLt
    change leaf.yUpper = first.yUpper at actual
    change ((⟨leaf.xUpper, leaf.yUpper⟩ : Gaussian), (⟨leaf.xLower, leaf.yUpper⟩ : Gaussian)) =
      (⟨leaf.xUpper, first.yUpper⟩, ⟨leaf.xLower, first.yUpper⟩)
    exact congrArg (fun y : Coordinate =>
      ((⟨leaf.xUpper, y⟩ : Gaussian), (⟨leaf.xLower, y⟩ : Gaussian))) actual
  have secondReading :
      (boundaryIndices depth second 0).reverse.map (fun index =>
        let leaf := (cells depth second)[index.val]'index.isLt
        (Corners.sideFinish leaf 0, Corners.sideStart leaf 0)) = secondIntervals.map embed := by
    change _ = ((boundaryIndices depth second 0).reverse.map (segment second)).map embed
    rewrite [Map.map_map]
    apply Map.map_congr_left
    intro index member
    have original := Reverse.mem_reverse (boundaryIndices depth second 0) |>.mp member
    rcases Membership.getElem_of_mem original with ⟨position, bound, selected⟩
    have actual := boundaryIndices_on_side depth second 0 ⟨position, bound⟩
    dsimp only at actual
    rewrite [selected] at actual
    let leaf := (cells depth second)[index.val]'index.isLt
    change leaf.yLower = second.yLower at actual
    change ((⟨leaf.xUpper, leaf.yLower⟩ : Gaussian), (⟨leaf.xLower, leaf.yLower⟩ : Gaussian)) =
      (⟨leaf.xUpper, first.yUpper⟩, ⟨leaf.xLower, first.yUpper⟩)
    exact congrArg (fun y : Coordinate =>
      ((⟨leaf.xUpper, y⟩ : Gaussian), (⟨leaf.xLower, y⟩ : Gaussian))) (actual.trans line.symm)
  exact firstReading.trans ((congrArg (fun intervals => intervals.map embed) same).trans secondReading.symm)

/-- Actual original child-cell readbacks preserve reversed endpoints in their parent block occurrences. -/
private theorem blockSides_opposite (depth : Nat) (box : Box) (firstQuadrant secondQuadrant : Fin 4)
    (firstX firstY secondX secondY : Bool)
    (firstCode : firstQuadrant.val = (if firstY then 2 else 0) + (if firstX then 1 else 0))
    (secondCode : secondQuadrant.val = (if secondY then 2 else 0) + (if secondX then 1 else 0))
    (first second : SideOccurrence (4 ^ depth))
    (opposite : SideOpposite depth (child box firstX firstY) (child box secondX secondY) rfl (first, second)) :
    SideOpposite (depth + 1) box box
      (show 4 * 4 ^ depth = 4 ^ (depth + 1) from
        by rewrite [pow_succ]; exact Nat.mul_comm 4 (4 ^ depth))
      (blockSide (4 ^ depth) firstQuadrant first, blockSide (4 ^ depth) secondQuadrant second) := by
  have firstBound := boundaryCode_bound depth box firstQuadrant first.1
  have secondBound := boundaryCode_bound depth box secondQuadrant second.1
  rewrite [firstCode] at firstBound
  rewrite [secondCode] at secondBound
  have firstOriginal := cells_child_readback depth box firstX firstY first.1.val first.1.isLt firstBound
  have secondOriginal := cells_child_readback depth box secondX secondY second.1.val second.1.isLt secondBound
  have firstCell := (getElem_congr rfl
    (congrArg (fun code : Nat => code * 4 ^ depth + first.1.val) firstCode)
    (boundaryCode_bound depth box firstQuadrant first.1)).trans firstOriginal
  have secondCell := (getElem_congr rfl
    (congrArg (fun code : Nat => code * 4 ^ depth + second.1.val) secondCode)
    (boundaryCode_bound depth box secondQuadrant second.1)).trans secondOriginal
  change Corners.sideStart
      ((cells (depth + 1) box)[firstQuadrant.val * 4 ^ depth + first.1.val]'
        (boundaryCode_bound depth box firstQuadrant first.1)) first.2 =
      Corners.sideFinish
        ((cells (depth + 1) box)[secondQuadrant.val * 4 ^ depth + second.1.val]'
          (boundaryCode_bound depth box secondQuadrant second.1)) second.2 ∧
    Corners.sideFinish
      ((cells (depth + 1) box)[firstQuadrant.val * 4 ^ depth + first.1.val]'
        (boundaryCode_bound depth box firstQuadrant first.1)) first.2 =
      Corners.sideStart
        ((cells (depth + 1) box)[secondQuadrant.val * 4 ^ depth + second.1.val]'
          (boundaryCode_bound depth box secondQuadrant second.1)) second.2
  rewrite [firstCell, secondCell]
  exact opposite

/-- Two retained original code words have reversed ordered physical endpoint pairs. -/
private abbrev CodeSidesReversed (depth : Nat) (firstBox secondBox : Box) (firstSide secondSide : Fin 4)
    (firstCodes secondCodes : List (Fin (4 ^ depth))) : Prop :=
  firstCodes.map (fun code =>
    let leaf := (cells depth firstBox)[code.val]'(by rewrite [cells_length]; exact code.isLt)
    (Corners.sideStart leaf firstSide, Corners.sideFinish leaf firstSide)) =
  secondCodes.reverse.map (fun code =>
    let leaf := (cells depth secondBox)[code.val]'(by rewrite [cells_length]; exact code.isLt)
    (Corners.sideFinish leaf secondSide, Corners.sideStart leaf secondSide))

/-- The actual vertical parent-side reversal retains the same original row-major code words. -/
private theorem boundaryCodes_vertical_reversed (depth : Nat) (first second : Box)
    (line : first.xUpper = second.xLower)
    (lower : first.yLower = second.yLower) (upper : first.yUpper = second.yUpper) :
    CodeSidesReversed depth first second 1 3 (boundaryCodes depth 1) (boundaryCodes depth 3) := by
  have same := boundary_vertical_reversed depth first second line lower upper
  rewrite [Reverse.map_reverse] at same
  dsimp only [boundaryIndices] at same
  rewrite [codeCast_map, codeCast_map] at same
  rewrite [← Reverse.map_reverse] at same
  exact same

/-- The actual horizontal parent-side reversal retains the same original row-major code words. -/
private theorem boundaryCodes_horizontal_reversed (depth : Nat) (first second : Box)
    (line : first.yUpper = second.yLower)
    (lower : first.xLower = second.xLower) (upper : first.xUpper = second.xUpper) :
    CodeSidesReversed depth first second 2 0 (boundaryCodes depth 2) (boundaryCodes depth 0) := by
  have same := boundary_horizontal_reversed depth first second line lower upper
  rewrite [Reverse.map_reverse] at same
  dsimp only [boundaryIndices] at same
  rewrite [codeCast_map, codeCast_map] at same
  rewrite [← Reverse.map_reverse] at same
  exact same

/-- Each actual reversed-zip entry inherits the genuine two-parent physical side reversal. -/
private theorem sideOpposite_of_zip (depth : Nat) (firstBox secondBox : Box) (firstSide secondSide : Fin 4)
    (firstCodes secondCodes : List (Fin (4 ^ depth)))
    (reversed : CodeSidesReversed depth firstBox secondBox firstSide secondSide firstCodes secondCodes)
    (pair : Fin (4 ^ depth) × Fin (4 ^ depth)) (member : pair ∈ firstCodes.zip secondCodes.reverse) :
    SideOpposite depth firstBox secondBox rfl ((pair.1, firstSide), (pair.2, secondSide)) := by
  have endpoints := Zip.keys_eq_of_mem_zip
    (fun code : Fin (4 ^ depth) =>
      let leaf := (cells depth firstBox)[code.val]'(by rewrite [cells_length]; exact code.isLt)
      (Corners.sideStart leaf firstSide, Corners.sideFinish leaf firstSide))
    (fun code : Fin (4 ^ depth) =>
      let leaf := (cells depth secondBox)[code.val]'(by rewrite [cells_length]; exact code.isLt)
      (Corners.sideFinish leaf secondSide, Corners.sideStart leaf secondSide))
    firstCodes secondCodes.reverse reversed pair member
  exact ⟨congrArg Prod.fst endpoints, congrArg Prod.snd endpoints⟩

/-- Every computed child or sibling pair has actual opposite parameter endpoints in the original parent bank. -/
private theorem joinSideBanks_opposite (depth : Nat) (box : Box) (lower : SideDecomposition depth)
    (codes : ∀ side : Fin 4,
      (lower.width_eq ▸ lower.sides side : List (Fin (4 ^ depth))) = boundaryCodes depth side)
    (children : ∀ xHigh yHigh : Bool, ∀ pair ∈ lower.pairs,
      SideOpposite depth (child box xHigh yHigh) (child box xHigh yHigh) lower.width_eq pair)
    (pair : SideOccurrence (4 * lower.width) × SideOccurrence (4 * lower.width))
    (member : pair ∈ (joinSideBanks lower.width lower.sides lower.pairs).2) :
    SideOpposite (depth + 1) box box
      ((congrArg (fun count => 4 * count) lower.width_eq).trans
        (show 4 * 4 ^ depth = 4 ^ (depth + 1) from
          by rewrite [pow_succ]; exact Nat.mul_comm 4 (4 ^ depth))) pair := by
  rcases lower with ⟨width, size, sides, pairs⟩
  cases size
  change ∀ side : Fin 4, sides side = boundaryCodes depth side at codes
  change ∀ xHigh yHigh : Bool, ∀ retained ∈ pairs,
    SideOpposite depth (child box xHigh yHigh) (child box xHigh yHigh) rfl retained at children
  let opposite := SideOpposite (depth + 1) box box
    (show 4 * 4 ^ depth = 4 ^ (depth + 1) from
      by rewrite [pow_succ]; exact Nat.mul_comm 4 (4 ^ depth))
  change opposite pair
  have mapped {Value : Type} (values : List Value)
      (build : Value → SideOccurrence (4 * 4 ^ depth) × SideOccurrence (4 * 4 ^ depth))
      (each : ∀ value ∈ values, opposite (build value)) :
      ∀ retained ∈ values.map build, opposite retained := by
    intro retained retainedMember
    rcases Map.mem_map.mp retainedMember with ⟨value, original, same⟩
    cases same
    exact each value original
  have append {first second : List (SideOccurrence (4 * 4 ^ depth) × SideOccurrence (4 * 4 ^ depth))}
      (before : ∀ retained ∈ first, opposite retained) (after : ∀ retained ∈ second, opposite retained) :
      ∀ retained ∈ first ++ second, opposite retained := by
    intro retained retainedMember
    rcases Membership.mem_append.mp retainedMember with original | original
    · exact before retained original
    · exact after retained original
  have inherited (quadrant : Fin 4) (xHigh yHigh : Bool)
      (selected : quadrant.val = (if yHigh then 2 else 0) + (if xHigh then 1 else 0)) :
      ∀ retained ∈ pairs.map (fun original =>
        (blockSide (4 ^ depth) quadrant original.1, blockSide (4 ^ depth) quadrant original.2)),
          opposite retained :=
    mapped pairs _ (fun original originalMember =>
      blockSides_opposite depth box quadrant quadrant xHigh yHigh xHigh yHigh selected selected
        original.1 original.2 (children xHigh yHigh original originalMember))
  have lowerVerticalCodes : CodeSidesReversed depth (child box false false) (child box true false)
      1 3 (sides 1) (sides 3) := by
    rewrite [codes 1, codes 3]
    exact boundaryCodes_vertical_reversed depth _ _ rfl rfl rfl
  have upperVerticalCodes : CodeSidesReversed depth (child box false true) (child box true true)
      1 3 (sides 1) (sides 3) := by
    rewrite [codes 1, codes 3]
    exact boundaryCodes_vertical_reversed depth _ _ rfl rfl rfl
  have leftHorizontalCodes : CodeSidesReversed depth (child box false false) (child box false true)
      2 0 (sides 2) (sides 0) := by
    rewrite [codes 2, codes 0]
    exact boundaryCodes_horizontal_reversed depth _ _ rfl rfl rfl
  have rightHorizontalCodes : CodeSidesReversed depth (child box true false) (child box true true)
      2 0 (sides 2) (sides 0) := by
    rewrite [codes 2, codes 0]
    exact boundaryCodes_horizontal_reversed depth _ _ rfl rfl rfl
  have lowerVertical := mapped ((sides 1).zip (sides 3).reverse)
    (fun original => ((block (0 : Fin 4) original.1, (1 : Fin 4)),
      (block (1 : Fin 4) original.2, (3 : Fin 4))))
    (fun original originalMember => blockSides_opposite depth box 0 1 false false true false rfl rfl
      (original.1, 1) (original.2, 3)
      (sideOpposite_of_zip depth _ _ 1 3 (sides 1) (sides 3) lowerVerticalCodes original originalMember))
  have upperVertical := mapped ((sides 1).zip (sides 3).reverse)
    (fun original => ((block (2 : Fin 4) original.1, (1 : Fin 4)),
      (block (3 : Fin 4) original.2, (3 : Fin 4))))
    (fun original originalMember => blockSides_opposite depth box 2 3 false true true true rfl rfl
      (original.1, 1) (original.2, 3)
      (sideOpposite_of_zip depth _ _ 1 3 (sides 1) (sides 3) upperVerticalCodes original originalMember))
  have leftHorizontal := mapped ((sides 2).zip (sides 0).reverse)
    (fun original => ((block (0 : Fin 4) original.1, (2 : Fin 4)),
      (block (2 : Fin 4) original.2, (0 : Fin 4))))
    (fun original originalMember => blockSides_opposite depth box 0 2 false false false true rfl rfl
      (original.1, 2) (original.2, 0)
      (sideOpposite_of_zip depth _ _ 2 0 (sides 2) (sides 0) leftHorizontalCodes original originalMember))
  have rightHorizontal := mapped ((sides 2).zip (sides 0).reverse)
    (fun original => ((block (1 : Fin 4) original.1, (2 : Fin 4)),
      (block (3 : Fin 4) original.2, (0 : Fin 4))))
    (fun original originalMember => blockSides_opposite depth box 1 3 true false true true rfl rfl
      (original.1, 2) (original.2, 0)
      (sideOpposite_of_zip depth _ _ 2 0 (sides 2) (sides 0) rightHorizontalCodes original originalMember))
  have all := append (append (append (append (append (append (append
    (inherited 0 false false rfl) (inherited 1 true false rfl)) (inherited 2 false true rfl))
    (inherited 3 true true rfl)) lowerVertical) upperVertical) leftHorizontal) rightHorizontal
  exact all pair member

/-- Every computed internal side pair has genuinely reversed original physical endpoints.

The proof follows the same retained recursive tuple. Original child-cell
readbacks transport inherited pairs, while the actual vertical and
horizontal parent-side chains identify each cached reversed-zip pair.
No incidence, scan count or winding premise is used.
-/
public theorem decomposeSides_opposite (depth : Nat) (box : Box)
    (pair : SideOccurrence (decomposeSides depth).width × SideOccurrence (decomposeSides depth).width)
    (member : pair ∈ (decomposeSides depth).pairs) :
    SideOpposite depth box box (decomposeSides depth).width_eq pair := by
  induction depth generalizing box with
  | zero => exact (List.not_mem_nil member).elim
  | succ depth retained =>
      exact joinSideBanks_opposite depth box (decomposeSides depth)
        (decomposeSides_codes depth)
        (fun xHigh yHigh original originalMember => retained _ original originalMember) pair member

/-- Concatenate two separated lists when all cross pairs are separated.

Each list has pairwise separated interiors, and every left-to-right cross pair
is separated. These facts certify the same concatenated list. -/
private theorem pairwise_append {left right : List Box}
    (leftSeparated : left.Pairwise InteriorSeparated)
    (rightSeparated : right.Pairwise InteriorSeparated)
    (cross : forall first, first ∈ left -> forall second, second ∈ right -> first.InteriorSeparated second) :
    (left ++ right).Pairwise InteriorSeparated := by
  induction leftSeparated with
  | nil => exact rightSeparated
  | @cons first rest firstSeparated restSeparated inductionHypothesis =>
      refine .cons ?_ (inductionHypothesis (fun first member second secondMember =>
        cross first (List.mem_cons_of_mem _ member) second secondMember))
      intro second member
      rcases Membership.mem_append.mp member with inRest | inRight
      · exact firstSeparated second inRest
      · exact cross first (List.mem_cons_self) second inRight

/-- Leaves of interior-separated parent boxes remain interior-separated.

The original parents have separated interiors. Refinement of both retained
leaves preserves their separation. -/
private theorem separated_leaves {first second : Box}
    (separated : first.InteriorSeparated second) (depth : Nat)
    {firstSmall secondSmall : Box}
    (firstMember : firstSmall ∈ cells depth first) (secondMember : secondSmall ∈ cells depth second) :
    firstSmall.InteriorSeparated secondSmall :=
  separated.of_refines (cells_refine depth first firstMember) (cells_refine depth second secondMember)

/-- Shared edges are allowed, but no two leaf interiors overlap.

Horizontal and vertical midpoint cuts separate the original child interiors.
Refinement and explicit cross-pair membership preserve that separation through
the full list. -/
public theorem cells_interiorSeparated (depth : Nat) (box : Box) :
    (cells depth box).Pairwise InteriorSeparated := by
  induction depth generalizing box with
  | zero => exact .cons (fun _ member => (List.not_mem_nil member).elim) .nil
  | succ depth inductionHypothesis =>
      have bottom : (cells depth (child box false false) ++ cells depth (child box true false)).Pairwise
          InteriorSeparated :=
        pairwise_append (inductionHypothesis _) (inductionHypothesis _)
          (fun _ firstMember _ secondMember =>
            separated_leaves (child_horizontal_separated box false false) depth firstMember secondMember)
      have top : (cells depth (child box false true) ++ cells depth (child box true true)).Pairwise
          InteriorSeparated :=
        pairwise_append (inductionHypothesis _) (inductionHypothesis _)
          (fun _ firstMember _ secondMember =>
            separated_leaves (child_horizontal_separated box true true) depth firstMember secondMember)
      rw [cells, Append.append_assoc (cells depth (child box false false) ++ cells depth (child box true false))]
      apply pairwise_append bottom top
      intro first firstMember second secondMember
      rcases Membership.mem_append.mp firstMember with firstMember | firstMember <;>
        rcases Membership.mem_append.mp secondMember with secondMember | secondMember
      · exact separated_leaves (child_vertical_separated box false false) depth firstMember secondMember
      · exact separated_leaves (child_vertical_separated box false true) depth firstMember secondMember
      · exact separated_leaves (child_vertical_separated box true false) depth firstMember secondMember
      · exact separated_leaves (child_vertical_separated box true true) depth firstMember secondMember

/-- The original proper dyadic leaf bank contains no repeated box occurrences.

Every displayed leaf inherits the original proper coordinate intervals.
Its pairwise interior-separation certificate therefore rules out equality
at different positions of that same retained list.
-/
public theorem cells_nodup (depth : Nat) {box : Box} (proper : box.Proper) : (cells depth box).Nodup := by
  have derive : ∀ values : List Box, values.Pairwise InteriorSeparated →
      (∀ leaf ∈ values, leaf.Proper) → values.Nodup := by
    intro values
    induction values with
    | nil => intro _ _; exact .nil
    | cons first rest inductionHypothesis =>
        intro separated allProper
        have parts := List.pairwise_cons.mp separated
        refine .cons ?_ (inductionHypothesis parts.2 (fun leaf member =>
          allProper leaf (List.mem_cons_of_mem first member)))
        intro leaf member
        exact (parts.1 leaf member).ne (allProper first List.mem_cons_self)
  exact derive _ (cells_interiorSeparated depth box) (fun _ member => cells_proper depth proper member)

/-- An executable covering witness, selected by two comparisons at each level.

Each level uses the two original midpoint comparisons to select a child. The
recursion follows that child without constructing a different covering list. -/
@[expose] public def locate (depth : Nat) (box : Box) (point
  : Gaussian) : Box :=
  match depth with
  | 0 => box
  | depth + 1 => PreparedBoxPartitions.locate depth
      (child box
        (highHalf box.xLower box.xUpper point.re)
        (highHalf box.yLower box.yUpper point.im)) point

/-- The recursive locator returns a member of the leaf list.

The locator selects one of the four retained children at every step. Its
recursively returned box belongs to the corresponding subtree list. -/
public theorem locate_mem (depth : Nat) (box : Box) (point : Gaussian) : locate depth box point ∈ cells depth box := by
  induction depth generalizing box with
  | zero => exact List.mem_singleton_self _
  | succ depth inductionHypothesis =>
      exact mem_cells_succ.mpr ⟨_, _, inductionHypothesis _⟩

/-- The recursive locator preserves containment of the query point.

Both midpoint comparisons preserve containment in the selected child. Repeating
that argument retains the original bounded point at the final depth. -/
public theorem locate_contains (depth : Nat) {box : Box} {point : Gaussian} (inside : box.Contains point) :
    (locate depth box point).Contains point := by
  induction depth generalizing box with
  | zero => exact inside
  | succ depth inductionHypothesis => exact inductionHypothesis (child_contains inside)

/-- Dividing the initial value by four advances the quarter-radius sequence one
step.

Both sides divide the same supplied rational by the corresponding finite power
of four. Their extra factor is the same nonzero denominator four. -/
private theorem quarterRadius_step (value : Coordinate) (depth : Nat) :
    quarterRadius (value / 4) depth =
      quarterRadius value (depth + 1) := by
  rw [quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow, pow_succ]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The exact per-leaf squared diameter includes the full refinement depth.

The original squared diagonal is divided by four at every quadrant step. The
depth-zero leaf retains the original diagonal exactly. -/
public theorem cells_diagonalSq (depth : Nat) (box : Box) {small : Box} (member : small ∈ cells depth box) :
    small.diagonalSq = quarterRadius box.diagonalSq depth := by
  induction depth generalizing box with
  | zero =>
      have equal := Membership.mem_singleton.mp member
      subst small
      rewrite [quarterRadius_eq_mul_pow, pow_zero, _root_.mul_one]
      exact Eq.refl _
  | succ depth inductionHypothesis =>
      rcases mem_cells_succ.mp member with ⟨xHigh, yHigh, member⟩
      rw [inductionHypothesis _ member, child_diagonalSq, quarterRadius_step]

/-- A finite structural sum, also used for exact area and error budgets.

The recursion accumulates each supplied scalar in the original box-list order.
Empty lists contribute zero. -/
@[expose] public def sumCells (value : Box ->
  Coordinate) : List
  Box ->
  Coordinate
  | [] => 0
  | box :: rest => value box + PreparedBoxPartitions.sumCells value rest

/-- The finite cell sum is additive over list concatenation.

The structural sum follows the supplied list order. Associativity of rational
addition combines the two retained partial sums. -/
public theorem sumCells_append (value : Box -> Coordinate) (left right : List Box) :
    sumCells value (left ++ right) = sumCells value left + sumCells value right := by
  induction left with
  | nil => simp only [List.nil_append, sumCells]; ring1
  | cons head tail inductionHypothesis =>
      simp only [List.cons_append, sumCells, inductionHypothesis]
      ring1

/-- Total area is unchanged even though there are `4^depth` leaves.

Each original quadrant has one quarter of its parent area. The four depth-
matched subtree sums recover that area exactly. -/
public theorem cells_content (depth : Nat) (box : Box) :
    sumCells Content.boxContent (cells depth box) = Content.boxContent box := by
  induction depth generalizing box with
  | zero => change _ + 0 = _; ring1
  | succ depth inductionHypothesis =>
      rw [cells]
      simp only [sumCells_append, inductionHypothesis, child_content]
      calc
        _ = (Content.boxContent box / 4) * 4 := by ring1
        _ = _ := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)

/-- A common right scalar factors out of the cell sum.

The factor is fixed across the supplied list. Scalar distributivity transports
the original structural accumulation without changing its entries. -/
public theorem sumCells_mul_right (value : Box -> Coordinate) (boxes : List Box) (factor : Coordinate) :
    sumCells (fun box => value box * factor) boxes = sumCells value boxes * factor := by
  induction boxes with
  | nil => change 0 = 0 * factor; ring1
  | cons box rest inductionHypothesis =>
      simp only [sumCells, inductionHypothesis]
      ring1

/-- A common left scalar factors out of the cell sum.

The factor is fixed across the supplied list. Scalar distributivity transports
the original structural accumulation without changing its entries. -/
public theorem sumCells_mul_left (value : Box -> Coordinate) (boxes : List Box) (factor : Coordinate) :
    sumCells (fun box => factor * value box) boxes = factor * sumCells value boxes := by
  induction boxes with
  | nil => change 0 = factor * 0; ring1
  | cons box rest inductionHypothesis =>
      simp only [sumCells, inductionHypothesis]
      ring1

/-- Pointwise equality on the actual cell list preserves its sum.

Equality is required only for entries belonging to the retained list. List
induction specializes that evidence at each head and preserves the unchanged
tail. -/
public theorem sumCells_congr (left right : Box -> Coordinate) (boxes : List Box)
    (equal : forall box, box ∈ boxes -> left box = right box) : sumCells left boxes = sumCells right boxes := by
  induction boxes with
  | nil => rfl
  | cons box rest inductionHypothesis =>
      rw [sumCells, sumCells, equal box List.mem_cons_self,
        inductionHypothesis (fun box member => equal box (List.mem_cons_of_mem _ member))]

/-- Pointwise upper bounds on the actual cell list bound its sum.

The supplied bound applies to every retained list entry. Rational addition
transports the specialized head bound and the recursive tail bound. -/
public theorem sumCells_mono (left right : Box -> Coordinate) (boxes : List Box)
    (bound : forall box, box ∈ boxes -> left box <= right box) : sumCells left boxes <= sumCells right boxes := by
  induction boxes with
  | nil => exact le_rfl
  | cons box rest inductionHypothesis =>
      exact Arithmetic.add_le_add_direct (bound box List.mem_cons_self)
        (inductionHypothesis (fun box member => bound box (List.mem_cons_of_mem _ member)))

/-- The structural cell sum equals the sum over the list's finite indices.

Each finite index reads the same retained list entry. The successor equation of
the finite sum agrees with the original head-and-tail accumulation. -/
public theorem sumCells_eq_sumFin (value : Box -> Coordinate) (boxes : List Box) :
    sumCells value boxes = FiniteSum.Fin.sumFin
      (fun index : Fin boxes.length => value boxes[index.val]) := by
  induction boxes with
  | nil => rfl
  | cons box rest inductionHypothesis =>
      rw [FiniteSum.Fin.sumFin_succ]
      change value box + sumCells value rest = value box + FiniteSum.Fin.sumFin
        (fun index : Fin rest.length => value rest[index.val])
      rw [inductionHypothesis]

/-- An explicit square-root-free upper bound for the Euclidean diameter. -/
@[expose] public def span (box : Box) : Coordinate := box.widthX +
  box.widthY

/-- The sum of the two box widths is nonnegative.

Both widths come from weakly ordered endpoints. Adding their nonnegative
differences gives the displayed width bound. -/
public theorem span_nonnegative (box : Box) : 0 <= span box :=
  add_nonneg box.widthX_nonneg box.widthY_nonneg

/-- The squared diagonal is bounded by the square of the width sum.

The two widths are nonnegative, so their cross product is nonnegative. Adding
twice that product gives the square of the same width sum. -/
public theorem diagonalSq_le_span_sq (box : Box) : box.diagonalSq <= span box ^ 2 := by
  calc
    box.diagonalSq <= box.diagonalSq + 2 * (box.widthX * box.widthY) :=
      le_add_of_nonneg_right (Arithmetic.mul_nonneg_direct (by decide)
        (Arithmetic.mul_nonneg_direct box.widthX_nonneg box.widthY_nonneg))
    _ = span box ^ 2 := by
      rewrite [diagonalSq_eq_original]
      change (box.widthX ^ 2 + box.widthY ^ 2) + 2 * (box.widthX * box.widthY) = _
      unfold span
      ring1

/-- Each quadrant has half the parent's width sum.

The selected child halves both coordinate widths. Adding those retained widths
halves their original sum. -/
public theorem child_span (box : Box) (xHigh yHigh : Bool) : span (child box xHigh yHigh) = span box / 2 := by
  unfold span
  rw [child_widthX, child_widthY]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The width sum of a leaf is the parent width sum times one half to the depth.

Each quadrant halves both widths. Repeated refinement therefore multiplies the
original width sum by the displayed finite power. -/
public theorem cells_span (depth : Nat) (box : Box) {small : Box} (member : small ∈ cells depth box) :
    span small = span box * (1 / 2 : Coordinate) ^ depth := by
  induction depth generalizing box with
  | zero => have equal := Membership.mem_singleton.mp member; subst small; rw [pow_zero, mul_one]
  | succ depth inductionHypothesis =>
      rcases mem_cells_succ.mp member with ⟨xHigh, yHigh, member⟩
      rw [inductionHypothesis _ member, child_span, pow_succ]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The area-weighted local mesh width decays despite the growing leaf count.

Every leaf has the same depth-dependent width factor relative to the parent.
Factoring it out leaves the exact original total area. -/
public theorem totalAreaSpan_eq (depth : Nat) (box : Box) :
    sumCells (fun small => Content.boxContent small * span small) (cells depth box) =
      Content.boxContent box * span box * (1 / 2 : Coordinate) ^ depth := by
  calc
    _ = sumCells (fun small => Content.boxContent small *
        (span box * (1 / 2 : Coordinate) ^ depth)) (cells depth box) :=
      sumCells_congr _ _ _ (fun small member => by rw [cells_span depth box member])
    _ = _ := by rw [sumCells_mul_right, cells_content]; ring1

/-- Two spatial quarterings per request index give the standard quarter-rate total
error.

There are `16^index` rectangles, already accounted for in the area-weighted
finite sum. The two quarterings retain the original request index and scale. -/
public theorem totalAreaSpan_quarterRate (index : Nat) (box : Box) (scale : Coordinate) :
    sumCells (fun small => scale * (Content.boxContent small * span small)) (cells (2 * index) box) =
      quarterRadius (scale * (Content.boxContent box * span box)) index := by
  rw [sumCells_mul_left, totalAreaSpan_eq, quarterRadius_eq_mul_pow,
    pow_mul, show (1 / 2 : Coordinate) ^ 2 = 1 / 4 by decide]
  ring1

/-- A local area-times-width error bound gives the full global rate without
assuming that the number of faces stays fixed.

The supplied error is bounded on each actual retained leaf. Summing those
specialized bounds gives the original area-weighted quarter-radius allowance. -/
public theorem totalError_le_quarterRate (index : Nat) (box : Box) (scale : Coordinate)
    (error : Box -> Coordinate)
    (localBound : forall small, small ∈ cells (2 * index) box ->
      error small <= scale * (Content.boxContent small * span small)) :
    sumCells error (cells (2 * index) box) <=
      quarterRadius (scale * (Content.boxContent box * span box)) index :=
  (sumCells_mono _ _ _ localBound).trans_eq (totalAreaSpan_quarterRate index box scale)

/-- Exact cached cut coordinates and the four original quadrant boxes of the same parent.

The two original midpoint readings and all four original child equations
remain indices of the retained tuple. No mesh, path or chart owner is copied.
-/
public abbrev Children (box : Box) :=
  {saved : Gaussian × ((Box × Box) × (Box × Box)) //
    saved.1.re = midpoint box.xLower box.xUpper ∧ saved.1.im = midpoint box.yLower box.yUpper ∧
    saved.2.1.1 = child box false false ∧ saved.2.1.2 = child box true false ∧
    saved.2.2.1 = child box false true ∧ saved.2.2.2 = child box true true}

namespace Children

/-- Read the retained original pair of cut coordinates without recomputing either midpoint. -/
public def center {box : Box} (saved : Children box) : Gaussian := saved.val.1

/-- Read one of the four actual retained original boxes in bottom-left, bottom-right, top-left, top-right order. -/
public def get {box : Box} (saved : Children box) (xHigh yHigh : Bool) : Box :=
  match yHigh, xHigh with
  | false, false => saved.val.2.1.1
  | false, true => saved.val.2.1.2
  | true, false => saved.val.2.2.1
  | true, true => saved.val.2.2.2

/-- The stored cuts are the same original midpoint readings. -/
public theorem center_original {box : Box} (saved : Children box) :
    saved.center.re = midpoint box.xLower box.xUpper ∧ saved.center.im = midpoint box.yLower box.yUpper :=
  ⟨saved.property.1, saved.property.2.1⟩

/-- Every retained child is the exact original quadrant constructor at the same parent and Boolean indices. -/
public theorem get_original {box : Box} (saved : Children box) (xHigh yHigh : Bool) :
    saved.get xHigh yHigh = child box xHigh yHigh := by
  cases xHigh with
  | false =>
      cases yHigh with
      | false => exact saved.property.2.2.1
      | true => exact saved.property.2.2.2.2.1
  | true =>
      cases yHigh with
      | false => exact saved.property.2.2.2.1
      | true => exact saved.property.2.2.2.2.2

/-- Adopt both supplied cuts and all four actual child caches with their original constructor provenance. -/
public def ofCaches (box : Box) (center : Gaussian) (lowerLeft lowerRight upperLeft upperRight : Box)
    (center_original : center.re = midpoint box.xLower box.xUpper ∧ center.im = midpoint box.yLower box.yUpper)
    (lowerLeft_original : lowerLeft = child box false false)
    (lowerRight_original : lowerRight = child box true false)
    (upperLeft_original : upperLeft = child box false true)
    (upperRight_original : upperRight = child box true true) : Children box :=
  ⟨(center, ((lowerLeft, lowerRight), (upperLeft, upperRight))), center_original.1, center_original.2,
    lowerLeft_original, lowerRight_original, upperLeft_original, upperRight_original⟩

/-- Compute the two genuine cuts once and construct the four actual original child boxes once.

Both left children share the same original vertical half and cut; both right
children share the other half. Every horizontal child receives the same
already computed y-coordinate cut. Later getters read the retained boxes only.
-/
public def ofBox (box : Box) : Children box :=
  let xCut := midpoint box.xLower box.xUpper
  let yCut := midpoint box.yLower box.yUpper
  let center : Gaussian := ⟨xCut, yCut⟩
  let left := box.verticalLeft xCut (midpoint_between box.x_valid)
  let right := box.verticalRight xCut (midpoint_between box.x_valid)
  let lowerLeft := left.horizontalLower yCut (midpoint_between box.y_valid)
  let lowerRight := right.horizontalLower yCut (midpoint_between box.y_valid)
  let upperLeft := left.horizontalUpper yCut (midpoint_between box.y_valid)
  let upperRight := right.horizontalUpper yCut (midpoint_between box.y_valid)
  ofCaches box center lowerLeft lowerRight upperLeft upperRight ⟨rfl, rfl⟩ rfl rfl rfl rfl

end Children

/-- The original bounded side inventory is its exact ordered word of four-side rows.

The row order and repeated occurrences are unchanged; the equation only
reads the original stored enumeration through finite list operations.
-/
public theorem sideOccurrences_eq (width : Nat) :
    sideOccurrences width = (List.ofFn (fun code : Fin width => code)).flatMap
      (fun code => [(code, (0 : Fin 4)), (code, 1), (code, 2), (code, 3)]) := by
  rewrite [Flatten.flatMap_eq, OfFn.Basic.map_ofFn]
  rfl

end Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
