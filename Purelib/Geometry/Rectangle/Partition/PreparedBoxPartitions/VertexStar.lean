module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Indices
import Purelib.Geometry.Rectangle.Partition.RectangularEdgeUniqueness
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Basic

/-! # Corner walks on the original uniformly refined box leaves -/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib.Data.List
open Purelib.Data.Rat.Fraction.Order.Basic (le_antisymm)
open Purelib.Geometry
open Purelib.Geometry.Rational.Box.Gaussian
open RectangularEdgeUniqueness

/-- Read a rectangle with the same first horizontal interval and the same last vertical interval. -/
private def mixed (first last : Box) : Box :=
  ⟨first.xLower, first.xUpper, last.yLower, last.yUpper, first.x_valid, last.y_valid⟩

/-- Independent coordinates of two original leaf occurrences read another leaf of the same mixed parent.

At every retained quadrant the required two bits are the horizontal bit
of the first leaf and the vertical bit of the second.
-/
private theorem mixed_mem (depth : Nat) {firstRoot lastRoot first last : Box}
    (firstMember : first ∈ cells depth firstRoot) (lastMember : last ∈ cells depth lastRoot) :
    mixed first last ∈ cells depth (mixed firstRoot lastRoot) := by
  induction depth generalizing firstRoot lastRoot with
  | zero =>
      have sameFirst := Membership.mem_singleton.mp firstMember
      have sameLast := Membership.mem_singleton.mp lastMember
      exact Membership.mem_singleton.mpr (congrArg₂ mixed sameFirst sameLast)
  | succ depth retained =>
      obtain ⟨firstX, firstY, firstInside⟩ := mem_cells_succ.mp firstMember
      obtain ⟨lastX, lastY, lastInside⟩ := mem_cells_succ.mp lastMember
      exact mem_cells_succ.mpr ⟨firstX, lastY, retained firstInside lastInside⟩

/-- A point occurring as a box corner has both of its original endpoint coordinates. -/
private theorem endpoint_coordinates (box : Box) (point : Gaussian)
    (atCorner : ∃ side : Fin 4, Corners.sideStart box side = point) :
    (point.re = box.xLower ∨ point.re = box.xUpper) ∧ (point.im = box.yLower ∨ point.im = box.yUpper) := by
  obtain ⟨side, read⟩ := atCorner
  have cases : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · exact ⟨.inl (congrArg (fun point : Gaussian => point.re) read.symm),
      .inl (congrArg (fun point : Gaussian => point.im) read.symm)⟩
  · exact ⟨.inr (congrArg (fun point : Gaussian => point.re) read.symm),
      .inl (congrArg (fun point : Gaussian => point.im) read.symm)⟩
  · exact ⟨.inr (congrArg (fun point : Gaussian => point.re) read.symm),
      .inr (congrArg (fun point : Gaussian => point.im) read.symm)⟩
  · exact ⟨.inl (congrArg (fun point : Gaussian => point.re) read.symm),
      .inr (congrArg (fun point : Gaussian => point.im) read.symm)⟩

/-- Distinct original cells of a pairwise separated list remain separated in either order. -/
private theorem separated_of_members {boxes : List Box} (separated : boxes.Pairwise Rational.Box.InteriorSeparated)
    {first last : Box} (firstMember : first ∈ boxes) (lastMember : last ∈ boxes) (distinct : first ≠ last) :
    first.InteriorSeparated last := by
  induction separated with
  | nil => exact (List.not_mem_nil firstMember).elim
  | @cons head tail across remaining retained =>
      rcases Membership.mem_cons.mp firstMember with firstRead | firstTail
      · rcases Membership.mem_cons.mp lastMember with lastRead | lastTail
        · exact (distinct (firstRead.trans lastRead.symm)).elim
        · exact firstRead.symm ▸ across last lastTail
      · rcases Membership.mem_cons.mp lastMember with lastRead | lastTail
        · exact lastRead.symm ▸ Rational.Box.interiorSeparated_symm (across first firstTail)
        · exact retained firstTail lastTail

/-- Two displayed leaves cross at the specified point through original opposite directed sides. -/
public abbrev SideCrossing (first last : Box) (point : Gaussian) : Prop :=
  ∃ firstSide lastSide : Fin 4,
    Corners.sideStart first firstSide = Corners.sideFinish last lastSide ∧
    Corners.sideFinish first firstSide = Corners.sideStart last lastSide ∧
    (point = Corners.sideStart first firstSide ∨ point = Corners.sideFinish first firstSide)

/-- Reversing a crossing keeps both original side occurrences and the same corner. -/
private theorem SideCrossing.reverse {first last : Box} {point : Gaussian} (crossing : SideCrossing first last point) :
    SideCrossing last first point := by
  obtain ⟨firstSide, lastSide, start, finish, atSide⟩ := crossing
  exact ⟨lastSide, firstSide, finish.symm, start.symm,
    atSide.elim (fun same => .inr (same.trans start)) (fun same => .inl (same.trans finish))⟩

/-- Horizontal neighbors share the displayed right and left sides through their original corner. -/
private theorem crosses_right {first last : Box} {point : Gaussian}
    (x : first.xUpper = last.xLower) (lowY : first.yLower = last.yLower) (highY : first.yUpper = last.yUpper)
    (atX : point.re = first.xUpper) (atY : point.im = first.yLower ∨ point.im = first.yUpper) :
    SideCrossing first last point := by
  let make := Purelib.Data.Gaussian.Components.Basic.point
  refine ⟨1, 3, congrArg₂ make x lowY, congrArg₂ make x highY, ?_⟩
  exact atY.elim (fun reading => .inl (Purelib.Data.Gaussian.Basic.ext atX reading))
    (fun reading => .inr (Purelib.Data.Gaussian.Basic.ext atX reading))

/-- Vertical neighbors share the displayed top and bottom sides through their original corner. -/
private theorem crosses_above {first last : Box} {point : Gaussian}
    (y : first.yUpper = last.yLower) (lowX : first.xLower = last.xLower) (highX : first.xUpper = last.xUpper)
    (atX : point.re = first.xLower ∨ point.re = first.xUpper) (atY : point.im = first.yUpper) :
    SideCrossing first last point := by
  let make := Purelib.Data.Gaussian.Components.Basic.point
  refine ⟨2, 0, congrArg₂ make highX y, congrArg₂ make lowX y, ?_⟩
  exact atX.elim (fun reading => .inr (Purelib.Data.Gaussian.Basic.ext reading atY))
    (fun reading => .inl (Purelib.Data.Gaussian.Basic.ext reading atY))

/-- Cells in the same retained leaf row either coincide or cross horizontally at their common corner. -/
private theorem horizontal {first last : Box} {point : Gaussian}
    (proper : first.Proper) (separated : first = last ∨ first.InteriorSeparated last)
    (lowY : first.yLower = last.yLower) (highY : first.yUpper = last.yUpper)
    (firstAt : first.Contains point) (lastAt : last.Contains point)
    (atY : point.im = first.yLower ∨ point.im = first.yUpper) :
    first = last ∨ SideCrossing first last point := by
  rcases separated with same | left | right | below | above
  · exact .inl same
  · have atX := le_antisymm _ _ (firstAt.2.1) (left.trans lastAt.1)
    have equal := le_antisymm _ _ left (lastAt.1.trans firstAt.2.1)
    exact .inr (crosses_right equal lowY highY atX atY)
  · have atX := le_antisymm _ _ lastAt.2.1 (right.trans firstAt.1)
    have equal := le_antisymm _ _ right (firstAt.1.trans lastAt.2.1)
    exact .inr ((crosses_right equal lowY.symm highY.symm atX
      (atY.elim (fun value => .inl (value.trans lowY)) (fun value => .inr (value.trans highY)))).reverse)
  · exact (not_le_of_gt proper.2 (below.trans_eq lowY.symm)).elim
  · exact (not_le_of_gt proper.2 (highY.symm ▸ above)).elim

/-- Cells in the same retained leaf column either coincide or cross vertically at their common corner. -/
private theorem vertical {first last : Box} {point : Gaussian}
    (proper : first.Proper) (separated : first = last ∨ first.InteriorSeparated last)
    (lowX : first.xLower = last.xLower) (highX : first.xUpper = last.xUpper)
    (firstAt : first.Contains point) (lastAt : last.Contains point)
    (atX : point.re = first.xLower ∨ point.re = first.xUpper) :
    first = last ∨ SideCrossing first last point := by
  rcases separated with same | left | right | below | above
  · exact .inl same
  · exact (not_le_of_gt proper.1 (left.trans_eq lowX.symm)).elim
  · exact (not_le_of_gt proper.1 (highX.symm ▸ right)).elim
  · have atY := le_antisymm _ _ firstAt.2.2.2 (below.trans lastAt.2.2.1)
    have equal := le_antisymm _ _ below (lastAt.2.2.1.trans firstAt.2.2.2)
    exact .inr (crosses_above equal lowX highX atX atY)
  · have atY := le_antisymm _ _ lastAt.2.2.2 (above.trans firstAt.2.2.1)
    have equal := le_antisymm _ _ above (firstAt.2.2.1.trans lastAt.2.2.2)
    exact .inr ((crosses_above equal lowX.symm highX.symm
      (atX.elim (fun value => .inl (value.trans lowX)) (fun value => .inr (value.trans highX)))) atY).reverse

/-- Compare the four original rational endpoints of the supplied boxes. -/
private def boxEquality (first last : Box) : Decidable (first = last) :=
  if same : (first.xLower, first.xUpper, first.yLower, first.yUpper) =
      (last.xLower, last.xUpper, last.yLower, last.yUpper) then
    .isTrue (Rational.Box.ext (congrArg Prod.fst same) (congrArg (fun values => values.2.1) same)
      (congrArg (fun values => values.2.2.1) same) (congrArg (fun values => values.2.2.2) same))
  else .isFalse (fun sameBox => same (congrArg
    (fun box : Box => (box.xLower, box.xUpper, box.yLower, box.yUpper)) sameBox))

/-- Two actual dyadic leaves through one corner connect through a third original leaf.

The intermediate leaf uses the last leaf's horizontal interval and the
first leaf's vertical interval. Each nontrivial step retains both exact
opposite side occurrences, with the same corner as one of their endpoints.
-/
public theorem corner_steps (depth : Nat) (box : Box) (proper : box.Proper) (point : Gaussian)
    (first last : Fin (cells depth box).length)
    (firstAt : ∃ side : Fin 4, Corners.sideStart ((cells depth box).get first) side = point)
    (lastAt : ∃ side : Fin 4, Corners.sideStart ((cells depth box).get last) side = point) :
    ∃ middle : Fin (cells depth box).length,
      (first = middle ∨
        SideCrossing ((cells depth box).get first) ((cells depth box).get middle) point) ∧
      (middle = last ∨
        SideCrossing ((cells depth box).get middle) ((cells depth box).get last) point) := by
  let source := cells depth box
  let left := source.get first
  let right := source.get last
  let middle := mixed right left
  have original : mixed box box = box := rfl
  have leftMember : left ∈ source := List.getElem_mem first.isLt
  have rightMember : right ∈ source := List.getElem_mem last.isLt
  have midMember : middle ∈ source :=
    Eq.mp (congrArg (fun parent => middle ∈ cells depth parent) original) (mixed_mem depth rightMember leftMember)
  obtain ⟨index, bound, read⟩ := Membership.getElem_of_mem midMember
  have middleRead : source.get ⟨index, bound⟩ = middle := read
  have split {before after : Box} (beforeMember : before ∈ source) (afterMember : after ∈ source) :
      before = after ∨ before.InteriorSeparated after := by
    cases boxEquality before after with
    | isTrue same => exact .inl same
    | isFalse distinct =>
        exact .inr (separated_of_members (cells_interiorSeparated depth box) beforeMember afterMember distinct)
  have leftAt : left.Contains point := by
    obtain ⟨side, reading⟩ := firstAt
    exact reading ▸ Corners.sideStart_inside left side
  have rightAt : right.Contains point := by
    obtain ⟨side, reading⟩ := lastAt
    exact reading ▸ Corners.sideStart_inside right side
  have midAt : middle.Contains point := ⟨rightAt.1, rightAt.2.1, leftAt.2.2.1, leftAt.2.2.2⟩
  have leftStep := horizontal (cells_proper depth proper leftMember) (split leftMember midMember)
    rfl rfl leftAt midAt (endpoint_coordinates left point firstAt).2
  have rightStep := vertical (cells_proper depth proper midMember) (split midMember rightMember)
    rfl rfl midAt rightAt (endpoint_coordinates right point lastAt).1
  let position : Fin source.length := ⟨index, bound⟩
  have leftRead := Eq.mpr (congrArg (fun between => left = between ∨ SideCrossing left between point)
    middleRead) leftStep
  have rightRead := Eq.mpr (congrArg (fun between => between = right ∨ SideCrossing between right point)
    middleRead) rightStep
  let unique := cells_nodup depth proper
  exact ⟨position,
    leftRead.imp (fun same => Fin.ext (Nodup.getElem_index_injective unique first.isLt bound same)) id,
    rightRead.imp (fun same => Fin.ext (Nodup.getElem_index_injective unique bound last.isLt same)) id⟩

/-- The stored side-code width and the original leaf list have the same extent. -/
private abbrev geometryCode (depth : Nat) (box : Box) (code : Fin (decomposeSides depth).width) :=
  Fin.cast ((decomposeSides depth).width_eq.trans (cells_length depth box).symm) code

/-- Read the same proper leaf at an original side-decomposition code. -/
private abbrev sideLeaf (depth : Nat) (box : Box) (code : Fin (decomposeSides depth).width) :=
  (cells depth box).get (geometryCode depth box code)

/-- Read a directed side's original exact Gaussian endpoints. -/
private abbrev sideKey (depth : Nat) (box : Box) (occurrence : SideOccurrence (decomposeSides depth).width) :=
  let leaf := sideLeaf depth box occurrence.1
  (Corners.sideStart leaf occurrence.2, Corners.sideFinish leaf occurrence.2)

/-- Interpret the original counterclockwise side code as its rectangle edge kind. -/
private def sideKind (side : Fin 4) : RectangleEdge.Kind :=
  if side.val = 0 then .bottom else if side.val = 1 then .right else if side.val = 2 then .top else .left

/-- An original leaf side has the ordered endpoints of its same rectangle edge kind. -/
private theorem key_kind (box : Box) (side : Fin 4) :
    (Corners.sideStart box side, Corners.sideFinish box side) = RectangleEdge.coordinates box (sideKind side) := by
  have cases : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Every displayed native side reads as a positive side of its original leaf. -/
private theorem key_is_side (box : Box) (side : Fin 4) :
    PreparedBoxBoundary.Side box (Corners.sideStart box side, Corners.sideFinish box side) := by
  have cases : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

/-- Distinct directed sides of the same proper dyadic partition have distinct exact keys. -/
private theorem key_injective (depth : Nat) (box : Box) (proper : box.Proper) :
    Function.Injective (sideKey depth box) := by
  intro first last equal
  let left := sideLeaf depth box first.1
  let right := sideLeaf depth box last.1
  have leftMember : left ∈ cells depth box := List.getElem_mem (geometryCode depth box first.1).isLt
  have rightMember : right ∈ cells depth box := List.getElem_mem (geometryCode depth box last.1).isLt
  have leftProper := cells_proper depth proper leftMember
  have rightProper := cells_proper depth proper rightMember
  have edgeKeys := (key_kind left first.2).symm.trans (equal.trans (key_kind right last.2))
  have sides : first.2 = last.2 := by
    have injective : ∀ a b : Fin 4, sideKind a = sideKind b → a = b := by decide
    exact injective first.2 last.2 (RectangleEdge.kind_eq_of_coordinates leftProper rightProper edgeKeys)
  have leafEq : left = right := by
    cases boxEquality left right with
    | isTrue same => exact same
    | isFalse same => exact (RectangleEdge.separated_coordinates_ne leftProper rightProper
        (separated_of_members (cells_interiorSeparated depth box) leftMember rightMember same)
        (sideKind first.2) (sideKind last.2) edgeKeys).elim
  have codes : first.1 = last.1 :=
    Fin.ext (Nodup.getElem_index_injective (cells_nodup depth proper)
      (geometryCode depth box first.1).isLt (geometryCode depth box last.1).isLt leafEq)
  exact Prod.ext codes sides

/-- A bounded occurrence remains in its original word when only the count is transported. -/
private theorem cast_member {first last : Nat} (same : first = last) {word : List (Fin first)}
    {index : Fin first} (member : index ∈ word) :
    Fin.cast same index ∈ (same ▸ word : List (Fin last)) := by
  cases same
  exact member

/-- An outer occurrence of the retained side bank reads in the original directed boundary. -/
private theorem outer_key_mem (depth : Nat) (box : Box) (code : Fin (decomposeSides depth).width)
    (side : Fin 4) (member : code ∈ (decomposeSides depth).sides side) :
    sideKey depth box (code, side) ∈ PreparedBoxBoundary.boundaryEdges depth box := by
  let width := (decomposeSides depth).width_eq.trans (cells_length depth box).symm
  have listed := cast_member width member
  have kept := (decomposeSides_boundary depth box side) ▸ listed
  obtain ⟨index, bound, read⟩ := Membership.getElem_of_mem kept
  let readKey := fun leaf : Fin (cells depth box).length =>
    (Corners.sideStart ((cells depth box).get leaf) side, Corners.sideFinish ((cells depth box).get leaf) side)
  have edge := PreparedBoxBoundary.boundaryIndex_mem depth box side ⟨index, bound⟩
  exact Eq.mp (congrArg (fun key => key ∈ PreparedBoxBoundary.boundaryEdges depth box)
    (congrArg readKey read)) edge

/-- Two exact opposite directed sides occur in their own retained internal pair.

The original occurrence decomposition either puts a side on the parent
boundary or in an internal pair. The parent boundary cannot reverse a side
of a contained proper leaf. In the internal case, exact signed endpoint
injectivity identifies the opposite member of the retained pair.
-/
public theorem decomposeSides_opposite_mem (depth : Nat) (box : Box) (proper : box.Proper)
    (first last : SideOccurrence (decomposeSides depth).width)
    (opposite : SideOpposite depth box box (decomposeSides depth).width_eq (first, last)) :
    (first, last) ∈ (decomposeSides depth).pairs ∨ (last, first) ∈ (decomposeSides depth).pairs := by
  let key := sideKey depth box
  have reversed : key last = (key first).swap := Prod.ext opposite.2.symm opposite.1.symm
  rcases decomposeSides_cases depth first with ⟨side, member, atSide⟩ | ⟨pair, member, inPair⟩
  · have boundary : key first ∈ PreparedBoxBoundary.boundaryEdges depth box := by
      change sideKey depth box (first.1, first.2) ∈ _
      rewrite [atSide]
      exact outer_key_mem depth box first.1 side member
    have lastMember : sideLeaf depth box last.1 ∈ cells depth box :=
      List.getElem_mem (geometryCode depth box last.1).isLt
    have reverseSide : PreparedBoxBoundary.Side (sideLeaf depth box last.1) (key first).swap :=
      reversed ▸ key_is_side (sideLeaf depth box last.1) last.2
    exact ((PreparedBoxBoundary.boundaryEdges_not_reverse_side depth box proper
      (cells_proper depth proper lastMember) (cells_refine depth box lastMember) boundary) reverseSide).elim
  · have pairEnds := decomposeSides_opposite depth box pair member
    rcases inPair with firstRead | lastRead
    · have other : last = pair.2 := key_injective depth box proper (reversed.trans
        ((congrArg (fun occurrence => (key occurrence).swap) firstRead).trans
          (Prod.ext pairEnds.2.symm pairEnds.1.symm).symm))
      exact .inl ((congrArg₂ Prod.mk firstRead other).symm ▸ member)
    · have other : last = pair.1 := key_injective depth box proper (reversed.trans
        ((congrArg (fun occurrence => (key occurrence).swap) lastRead).trans
          (Prod.ext pairEnds.1 pairEnds.2).symm))
      exact .inr ((congrArg₂ Prod.mk other lastRead).symm ▸ member)

end Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
