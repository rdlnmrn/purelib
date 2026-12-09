module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Topology.Chain.PathBoundary.Vertices
import Purelib.Data.List.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Basic

/-! Proper rectangle perimeters have distinct original source vertices.
Strict directed intervals assign each corner to exactly one of the four
ordered sides, and reversing the closed word preserves that uniqueness.
-/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Rational

/-- Either endpoint channel of a proper horizontal dyadic side has no repeated original vertex.

The strict half-interval directions separate the two original child words
at their retained midpoint, for both source and target endpoint readings.
-/
private theorem horizontal_vertices_nodup (depth : Nat) (lower upper height : Fraction.Rational)
    (proper : lower < upper) (finish : Bool) :
    ((horizontalEdges depth lower upper height).map (fun edge => if finish then edge.2 else edge.1)).Nodup := by
  induction depth generalizing lower upper with
  | zero => exact Nodup.nodup_singleton _
  | succ depth ih =>
      have middle := PreparedBoxPartitions.midpoint_between proper.1
      rewrite [horizontalEdges, Map.map_append]
      apply Nodup.nodup_append (ih lower _ (PreparedBoxPartitions.half_proper proper false))
        (ih _ upper (PreparedBoxPartitions.half_proper proper true))
      intro first firstMember last lastMember equal
      rcases Map.mem_map.mp firstMember with ⟨left, leftMember, rfl⟩
      rcases Map.mem_map.mp lastMember with ⟨right, rightMember, rfl⟩
      have leftBounds := horizontalEdges_bounds depth lower _ height middle.1 leftMember
      have rightBounds := horizontalEdges_bounds depth _ upper height middle.2 rightMember
      cases finish with
      | false =>
          have direction := horizontalEdges_geometry depth lower _ height
            (PreparedBoxPartitions.half_proper proper false) leftMember
          have before := direction.1.trans_le leftBounds.2
          have after := rightBounds.1
          change left.1 = right.1 at equal
          rewrite [equal] at before
          exact before.2 after
      | true =>
          have direction := horizontalEdges_geometry depth _ upper height
            (PreparedBoxPartitions.half_proper proper true) rightMember
          have after := rightBounds.1.trans_lt direction.1
          change left.2 = right.2 at equal
          rewrite [equal] at leftBounds
          exact after.2 leftBounds.2

/-- Either endpoint channel of a proper vertical dyadic side has no repeated original vertex.

The original vertical bounds and strict endpoint direction separate both
child words at the retained midpoint, without comparing edge functions.
-/
private theorem vertical_vertices_nodup (depth : Nat) (horizontal lower upper : Fraction.Rational)
    (proper : lower < upper) (finish : Bool) :
    ((verticalEdges depth horizontal lower upper).map (fun edge => if finish then edge.2 else edge.1)).Nodup := by
  induction depth generalizing lower upper with
  | zero => exact Nodup.nodup_singleton _
  | succ depth ih =>
      have middle := PreparedBoxPartitions.midpoint_between proper.1
      rewrite [verticalEdges, Map.map_append]
      apply Nodup.nodup_append (ih lower _ (PreparedBoxPartitions.half_proper proper false))
        (ih _ upper (PreparedBoxPartitions.half_proper proper true))
      intro first firstMember last lastMember equal
      rcases Map.mem_map.mp firstMember with ⟨left, leftMember, rfl⟩
      rcases Map.mem_map.mp lastMember with ⟨right, rightMember, rfl⟩
      have leftBounds := verticalEdges_bounds depth horizontal lower _ middle.1 leftMember
      have rightBounds := verticalEdges_bounds depth horizontal _ upper middle.2 rightMember
      cases finish with
      | false =>
          have direction := verticalEdges_geometry depth horizontal lower _
            (PreparedBoxPartitions.half_proper proper false) leftMember
          have before := direction.1.trans_le leftBounds.2
          change left.1 = right.1 at equal
          rewrite [equal] at before
          exact before.2 rightBounds.1
      | true =>
          have direction := verticalEdges_geometry depth horizontal _ upper
            (PreparedBoxPartitions.half_proper proper true) rightMember
          have after := rightBounds.1.trans_lt direction.1
          change left.2 = right.2 at equal
          rewrite [equal] at leftBounds
          exact after.2 leftBounds.2

/-- Reversing the original edge word reads its same target vertices in reverse order as sources. -/
private theorem reverse_sources (edges : List Edge) :
    (reverseEdges edges).map Prod.fst = (edges.map Prod.snd).reverse := by
  rewrite [reverseEdges, Map.map_map]
  exact Reverse.map_reverse Prod.snd edges

/-- Every source of a proper rectangle's ordered dyadic perimeter occurs exactly once.

The four strict side directions assign each corner to only its outgoing
side. Proper interval bounds separate all retained source occurrences
within a side and between the four original side words.
-/
theorem boundaryEdges_sources_nodup (depth : Nat) (box : Box) (proper : box.Proper) :
    ((boundaryEdges depth box).map Prod.fst).Nodup := by
  let bottom := horizontalEdges depth box.xLower box.xUpper box.yLower
  let right := verticalEdges depth box.xUpper box.yLower box.yUpper
  let top := reverseEdges (horizontalEdges depth box.xLower box.xUpper box.yUpper)
  let left := reverseEdges (verticalEdges depth box.xLower box.yLower box.yUpper)
  have bottomGeometry (point : Gaussian.Basic.Canonical) (member : point ∈ bottom.map Prod.fst) :
      point.re < box.xUpper ∧ point.im = box.yLower := by
    rcases Map.mem_map.mp member with ⟨edge, included, rfl⟩
    have direction := horizontalEdges_geometry depth _ _ _ proper.1 included
    have bounds := horizontalEdges_bounds depth _ _ _ proper.1.le included
    exact ⟨direction.1.trans_le bounds.2, direction.2.1⟩
  have rightGeometry (point : Gaussian.Basic.Canonical) (member : point ∈ right.map Prod.fst) :
      point.im < box.yUpper ∧ point.re = box.xUpper := by
    rcases Map.mem_map.mp member with ⟨edge, included, rfl⟩
    have direction := verticalEdges_geometry depth _ _ _ proper.2 included
    have bounds := verticalEdges_bounds depth _ _ _ proper.2.le included
    exact ⟨direction.1.trans_le bounds.2, direction.2.1⟩
  have topGeometry (point : Gaussian.Basic.Canonical) (member : point ∈ top.map Prod.fst) :
      box.xLower < point.re ∧ point.im = box.yUpper := by
    rcases Map.mem_map.mp member with ⟨edge, included, rfl⟩
    have original := (mem_reverseEdges _ edge.swap).mp included
    have direction := horizontalEdges_geometry depth _ _ _ proper.1 original
    have bounds := horizontalEdges_bounds depth _ _ _ proper.1.le original
    exact ⟨bounds.1.trans_lt direction.1, direction.2.2⟩
  have leftGeometry (point : Gaussian.Basic.Canonical) (member : point ∈ left.map Prod.fst) :
      box.yLower < point.im ∧ point.re = box.xLower := by
    rcases Map.mem_map.mp member with ⟨edge, included, rfl⟩
    have original := (mem_reverseEdges _ edge.swap).mp included
    have direction := verticalEdges_geometry depth _ _ _ proper.2 original
    have bounds := verticalEdges_bounds depth _ _ _ proper.2.le original
    exact ⟨bounds.1.trans_lt direction.1, direction.2.2⟩
  have bottomRight : ∀ first ∈ bottom.map Prod.fst, ∀ last ∈ right.map Prod.fst, first ≠ last := by
    intro first firstMember last lastMember same
    have before := (bottomGeometry first firstMember).1
    rewrite [same, (rightGeometry last lastMember).2] at before
    exact before.2 (Basic.le_refl _)
  have bottomTop : ∀ first ∈ bottom.map Prod.fst, ∀ last ∈ top.map Prod.fst, first ≠ last := by
    intro first firstMember last lastMember same
    have height := (bottomGeometry first firstMember).2.symm.trans
      ((congrArg (fun point : Gaussian.Basic.Canonical => point.im) same).trans (topGeometry last lastMember).2)
    exact proper.2.2 (height ▸ Basic.le_refl box.yLower)
  have bottomLeft : ∀ first ∈ bottom.map Prod.fst, ∀ last ∈ left.map Prod.fst, first ≠ last := by
    intro first firstMember last lastMember same
    have after := (leftGeometry last lastMember).1
    rewrite [← same, (bottomGeometry first firstMember).2] at after
    exact after.2 (Basic.le_refl _)
  have rightTop : ∀ first ∈ right.map Prod.fst, ∀ last ∈ top.map Prod.fst, first ≠ last := by
    intro first firstMember last lastMember same
    have before := (rightGeometry first firstMember).1
    rewrite [same, (topGeometry last lastMember).2] at before
    exact before.2 (Basic.le_refl _)
  have rightLeft : ∀ first ∈ right.map Prod.fst, ∀ last ∈ left.map Prod.fst, first ≠ last := by
    intro first firstMember last lastMember same
    have width := (rightGeometry first firstMember).2.symm.trans
      ((congrArg (fun point : Gaussian.Basic.Canonical => point.re) same).trans (leftGeometry last lastMember).2)
    exact proper.1.2 (width.symm ▸ Basic.le_refl box.xUpper)
  have topLeft : ∀ first ∈ top.map Prod.fst, ∀ last ∈ left.map Prod.fst, first ≠ last := by
    intro first firstMember last lastMember same
    have after := (topGeometry first firstMember).1
    rewrite [same, (leftGeometry last lastMember).2] at after
    exact after.2 (Basic.le_refl _)
  have topUnique : (top.map Prod.fst).Nodup := by
    rewrite [reverse_sources]
    exact Nodup.reverse (horizontal_vertices_nodup depth _ _ _ proper.1 true)
  have leftUnique : (left.map Prod.fst).Nodup := by
    rewrite [reverse_sources]
    exact Nodup.reverse (vertical_vertices_nodup depth _ _ _ proper.2 true)
  have topLeftUnique := Nodup.nodup_append topUnique leftUnique topLeft
  have rightUnique : (right.map Prod.fst ++ (top.map Prod.fst ++ left.map Prod.fst)).Nodup := by
    apply Nodup.nodup_append (vertical_vertices_nodup depth _ _ _ proper.2 false) topLeftUnique
    intro first firstMember last lastMember
    rcases Membership.mem_append.mp lastMember with topMember | leftMember
    · exact rightTop first firstMember last topMember
    · exact rightLeft first firstMember last leftMember
  change ((bottom ++ (right ++ (top ++ left))).map Prod.fst).Nodup
  rewrite [Map.map_append, Map.map_append, Map.map_append]
  apply Nodup.nodup_append (horizontal_vertices_nodup depth _ _ _ proper.1 false) rightUnique
  intro first firstMember last lastMember
  rcases Membership.mem_append.mp lastMember with rightMember | remaining
  · exact bottomRight first firstMember last rightMember
  · rcases Membership.mem_append.mp remaining with topMember | leftMember
    · exact bottomTop first firstMember last topMember
    · exact bottomLeft first firstMember last leftMember

/-- The same proper rectangle's reversed dyadic perimeter also has distinct original source vertices. -/
theorem reverseBoundaryEdges_sources_nodup (depth : Nat) (box : Box) (proper : box.Proper) :
    ((reverseEdges (boundaryEdges depth box)).map Prod.fst).Nodup := by
  rewrite [reverse_sources]
  exact Nodup.reverse ((boundaryEdges_closed depth box).targets_nodup
    (boundaryEdges_sources_nodup depth box proper))

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
