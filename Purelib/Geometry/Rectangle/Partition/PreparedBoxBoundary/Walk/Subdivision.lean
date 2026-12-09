module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Refinement
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! A signed original rectangle subedge has an ordered dyadic descendant
word with the same two endpoints. Its direction is retained even on top
and left sides; no containing-leaf witness is selected by the operation. -/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- Swapping two endpoints leaves their retained scalar midpoint unchanged. -/
private theorem midpoint_swap (first last : Fraction.Rational) :
    PreparedBoxPartitions.midpoint first last = PreparedBoxPartitions.midpoint last first := by
  have twice (left right : Fraction.Rational) :
      PreparedBoxPartitions.midpoint left right * 2 = left + right := by
    calc
      _ = left * 2 + (right - left) / 2 * 2 := by unfold PreparedBoxPartitions.midpoint; ring1
      _ = left * 2 + (right - left) := congrArg (left * 2 + ·)
        (Fraction.Field.div_mul_cancel_of_ne (right - left) 2 (by decide))
      _ = left + right := by ring1
  apply Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Fraction.Rational) ≠ 0)
  calc
    PreparedBoxPartitions.midpoint first last * 2 = first + last := twice first last
    _ = last + first := by ring1
    _ = PreparedBoxPartitions.midpoint last first * 2 := (twice last first).symm

/-- Swapping a horizontal interval reverses its complete directed dyadic word. -/
theorem horizontalEdges_swap (depth : Nat) (first last height : Fraction.Rational) :
    horizontalEdges depth last first height = reverseEdges (horizontalEdges depth first last height) := by
  induction depth generalizing first last with
  | zero => rfl
  | succ depth previous =>
      change horizontalEdges depth last (PreparedBoxPartitions.midpoint last first) height ++
          horizontalEdges depth (PreparedBoxPartitions.midpoint last first) first height =
        reverseEdges (horizontalEdges depth first (PreparedBoxPartitions.midpoint first last) height ++
          horizontalEdges depth (PreparedBoxPartitions.midpoint first last) last height)
      rewrite [midpoint_swap last first, reverseEdges_append]
      exact congrArg₂ List.append (previous (PreparedBoxPartitions.midpoint first last) last)
        (previous first (PreparedBoxPartitions.midpoint first last))

/-- Swapping a vertical interval reverses its complete directed dyadic word. -/
theorem verticalEdges_swap (depth : Nat) (horizontal first last : Fraction.Rational) :
    verticalEdges depth horizontal last first = reverseEdges (verticalEdges depth horizontal first last) := by
  induction depth generalizing first last with
  | zero => rfl
  | succ depth previous =>
      change verticalEdges depth horizontal last (PreparedBoxPartitions.midpoint last first) ++
          verticalEdges depth horizontal (PreparedBoxPartitions.midpoint last first) first =
        reverseEdges (verticalEdges depth horizontal first (PreparedBoxPartitions.midpoint first last) ++
          verticalEdges depth horizontal (PreparedBoxPartitions.midpoint first last) last)
      rewrite [midpoint_swap last first, reverseEdges_append]
      exact congrArg₂ List.append (previous (PreparedBoxPartitions.midpoint first last) last)
        (previous first (PreparedBoxPartitions.midpoint first last))

/-- The original directed axis subedge's dyadic descendants in its same traversal order.

Horizontal edges use their actual ordered real endpoints; the other branch
uses the actual ordered imaginary endpoints and original first real
coordinate. For an axis edge both branches retain its original endpoints.
The operation reuses the existing horizontal and vertical subdivisions.
-/
def descendants (extra : Nat) (edge : Edge) : List Edge :=
  if edge.1.im = edge.2.im then horizontalEdges extra edge.1.re edge.2.re edge.1.im
  else verticalEdges extra edge.1.re edge.1.im edge.2.im

/-- A horizontal signed key reads its original ordered real coordinates. -/
theorem descendants_of_horizontal (extra : Nat) (edge : Edge) (horizontal : edge.1.im = edge.2.im) :
    descendants extra edge = horizontalEdges extra edge.1.re edge.2.re edge.1.im := by
  unfold descendants
  rewrite [ite_eq_left horizontal]
  rfl

/-- A key with distinct imaginary coordinates reads its original vertical order. -/
theorem descendants_of_not_horizontal (extra : Nat) (edge : Edge) (different : edge.1.im ≠ edge.2.im) :
    descendants extra edge = verticalEdges extra edge.1.re edge.1.im edge.2.im := by
  unfold descendants
  rewrite [ite_eq_right different]
  rfl

/-- Horizontal descendants read the original two ordered real endpoints. -/
theorem descendants_horizontal (extra : Nat) (first last height : Fraction.Rational) :
    descendants extra (⟨⟨first, height⟩, ⟨last, height⟩⟩ : Edge) =
      horizontalEdges extra first last height := by
  unfold descendants
  rewrite [ite_eq_left rfl]
  rfl

/-- A nonstationary vertical edge reads its original two ordered imaginary endpoints. -/
theorem descendants_vertical (extra : Nat) (horizontal first last : Fraction.Rational)
    (different : first ≠ last) :
    descendants extra (⟨⟨horizontal, first⟩, ⟨horizontal, last⟩⟩ : Edge) =
      verticalEdges extra horizontal first last := by
  unfold descendants
  rewrite [ite_eq_right different]
  rfl

/-- Every original directed subedge contributes exactly `2 ^ extra` descendants. -/
theorem descendants_length (extra : Nat) (edge : Edge) :
    (descendants extra edge).length = 2 ^ extra := by
  unfold descendants
  split
  · exact horizontalEdges_length _ _ _ _
  · exact verticalEdges_length _ _ _ _

/-- Reversing an original axis edge reverses its complete descendant word. -/
theorem descendants_swap (extra : Nat) (edge : Edge)
    (axis : edge.1.im = edge.2.im ∨ edge.1.re = edge.2.re) :
    descendants extra edge.swap = reverseEdges (descendants extra edge) := by
  by_cases horizontal : edge.1.im = edge.2.im
  · have first : descendants extra edge = horizontalEdges extra edge.1.re edge.2.re edge.1.im := by
      unfold descendants
      rewrite [ite_eq_left horizontal]
      rfl
    have last : descendants extra edge.swap = horizontalEdges extra edge.2.re edge.1.re edge.2.im := by
      change descendants extra (edge.2, edge.1) = _
      unfold descendants
      rewrite [ite_eq_left horizontal.symm]
      rfl
    exact last.trans ((congrArg (horizontalEdges extra edge.2.re edge.1.re) horizontal.symm).trans
      ((horizontalEdges_swap extra edge.1.re edge.2.re edge.1.im).trans (congrArg reverseEdges first.symm)))
  · have vertical : edge.1.re = edge.2.re := axis.resolve_left horizontal
    have first : descendants extra edge = verticalEdges extra edge.1.re edge.1.im edge.2.im := by
      unfold descendants
      rewrite [ite_eq_right horizontal]
      rfl
    have last : descendants extra edge.swap = verticalEdges extra edge.2.re edge.2.im edge.1.im := by
      change descendants extra (edge.2, edge.1) = _
      unfold descendants
      rewrite [ite_eq_right (fun same => horizontal same.symm)]
      rfl
    exact last.trans ((congrArg (fun real => verticalEdges extra real edge.2.im edge.1.im) vertical.symm).trans
      ((verticalEdges_swap extra edge.1.re edge.1.im edge.2.im).trans (congrArg reverseEdges first.symm)))

/-- The complete descendant word has the same exact two endpoints as its original axis edge. -/
theorem descendants_endpoints (extra : Nat) (edge : Edge)
    (axis : edge.1.im = edge.2.im ∨ edge.1.re = edge.2.re) :
    PathEndpoints Prod.fst Prod.snd (descendants extra edge) edge.1 edge.2 := by
  by_cases horizontal : edge.1.im = edge.2.im
  · have same : descendants extra edge = horizontalEdges extra edge.1.re edge.2.re edge.1.im := by
      unfold descendants
      rewrite [ite_eq_left horizontal]
      rfl
    have first : (⟨edge.1.re, edge.1.im⟩ : Gaussian.Basic.Canonical) = edge.1 := Gaussian.Basic.ext rfl rfl
    have last : (⟨edge.2.re, edge.1.im⟩ : Gaussian.Basic.Canonical) = edge.2 := Gaussian.Basic.ext rfl horizontal
    exact same.symm ▸
      (((horizontalEdges_endpoints extra edge.1.re edge.2.re edge.1.im).castStart first).castFinish last)
  · have vertical : edge.1.re = edge.2.re := axis.resolve_left horizontal
    have same : descendants extra edge = verticalEdges extra edge.1.re edge.1.im edge.2.im := by
      unfold descendants
      rewrite [ite_eq_right horizontal]
      rfl
    have first : (⟨edge.1.re, edge.1.im⟩ : Gaussian.Basic.Canonical) = edge.1 := Gaussian.Basic.ext rfl rfl
    have last : (⟨edge.1.re, edge.2.im⟩ : Gaussian.Basic.Canonical) = edge.2 := Gaussian.Basic.ext vertical rfl
    exact same.symm ▸ (((verticalEdges_endpoints extra edge.1.re edge.1.im edge.2.im).castStart first).castFinish last)

/-- Every displayed rectangle side lies on its original horizontal or vertical coordinate line. -/
theorem Side.axis {box : Box} {edge : Edge} (side : Side box edge) :
    edge.1.im = edge.2.im ∨ edge.1.re = edge.2.re := by
  rcases side with same | same | same | same
  · exact same ▸ Or.inl rfl
  · exact same ▸ Or.inr rfl
  · exact same ▸ Or.inl rfl
  · exact same ▸ Or.inr rfl

/-- An original exterior occurrence lies on an axis through its same retained endpoints. -/
theorem boundaryEdges_axis (depth : Nat) (box : Box) {edge : Edge}
    (member : edge ∈ boundaryEdges depth box) : edge.1.im = edge.2.im ∨ edge.1.re = edge.2.re := by
  refine Exists.elim (boundaryEdges_supported depth box member) ?_
  intro leaf supported
  rcases supported.2 with side | side
  · exact side.axis
  · exact side.axis.elim (fun same => .inl same.symm) (fun same => .inr same.symm)

/-- Strict scalar order rules out equality through its original asymmetric weak bounds. -/
private theorem ne_of_strict {first last : Fraction.Rational} (less : first < last) : first ≠ last := by
  intro same
  exact less.2 (same ▸ Fraction.Order.Basic.le_refl first)

/-- A positive horizontal coarse occurrence's descendants remain in the same finer horizontal word. -/
private theorem horizontal_descendants_mem (depth extra : Nat) (first last height : Fraction.Rational)
    (proper : first < last) {coarse fine : Edge}
    (coarseMember : coarse ∈ horizontalEdges depth first last height)
    (fineMember : fine ∈ descendants extra coarse) :
    fine ∈ horizontalEdges (depth + extra) first last height := by
  have geometry := horizontalEdges_geometry depth first last height proper coarseMember
  have same : descendants extra coarse = horizontalEdges extra coarse.1.re coarse.2.re coarse.1.im := by
    unfold descendants
    rewrite [ite_eq_left (geometry.2.1.trans geometry.2.2.symm)]
    rfl
  exact (horizontalEdges_add depth extra first last height).symm ▸
    Flatten.mem_flatMap.mpr ⟨coarse, coarseMember, same ▸ fineMember⟩

/-- A positive vertical coarse occurrence's descendants remain in the same finer vertical word. -/
private theorem vertical_descendants_mem (depth extra : Nat) (horizontal first last : Fraction.Rational)
    (proper : first < last) {coarse fine : Edge}
    (coarseMember : coarse ∈ verticalEdges depth horizontal first last)
    (fineMember : fine ∈ descendants extra coarse) :
    fine ∈ verticalEdges (depth + extra) horizontal first last := by
  have geometry := verticalEdges_geometry depth horizontal first last proper coarseMember
  have same : descendants extra coarse = verticalEdges extra coarse.1.re coarse.1.im coarse.2.im := by
    unfold descendants
    rewrite [ite_eq_right (ne_of_strict geometry.1)]
    rfl
  exact (verticalEdges_add depth extra horizontal first last).symm ▸
    Flatten.mem_flatMap.mpr ⟨coarse, coarseMember, same ▸ fineMember⟩

/-- Every descendant of a signed coarse exterior occurrence belongs to the same finer exterior.

The old occurrence supplies its side and orientation. Top and left
traversals reverse their complete original descendant words; no fine
key-membership or containing-leaf certificate is required from a caller.
-/
theorem descendants_boundary_mem (depth extra : Nat) (box : Box) (proper : box.Proper)
    {coarse fine : Edge} (coarseMember : coarse ∈ boundaryEdges depth box)
    (fineMember : fine ∈ descendants extra coarse) : fine ∈ boundaryEdges (depth + extra) box := by
  rcases Membership.mem_append.mp coarseMember with bottom | remaining
  · exact Membership.mem_append.mpr (.inl (horizontal_descendants_mem depth extra _ _ _ proper.1 bottom fineMember))
  · rcases Membership.mem_append.mp remaining with right | remaining
    · exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr
        (.inl (vertical_descendants_mem depth extra _ _ _ proper.2 right fineMember))))
    · rcases Membership.mem_append.mp remaining with top | left
      · rcases Map.mem_map.mp top with ⟨original, reversed, same⟩
        have originalMember := (Reverse.mem_reverse _).mp reversed
        have geometry := horizontalEdges_geometry depth box.xLower box.xUpper box.yUpper proper.1 originalMember
        have axis : original.1.im = original.2.im ∨ original.1.re = original.2.re :=
          .inl (geometry.2.1.trans geometry.2.2.symm)
        have signed : fine ∈ reverseEdges (descendants extra original) := by
          exact (descendants_swap extra original axis) ▸ (same.symm ▸ fineMember)
        have originalFine : fine.swap ∈ descendants extra original :=
          (mem_reverseEdges (descendants extra original) fine.swap).mp signed
        have inTop := horizontal_descendants_mem depth extra _ _ _ proper.1 originalMember originalFine
        have signedFine : fine ∈ reverseEdges (horizontalEdges (depth + extra) box.xLower box.xUpper box.yUpper) :=
          (mem_reverseEdges _ fine.swap).mpr inTop
        exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr
          (.inr (Membership.mem_append.mpr (.inl signedFine)))))
      · rcases Map.mem_map.mp left with ⟨original, reversed, same⟩
        have originalMember := (Reverse.mem_reverse _).mp reversed
        have geometry := verticalEdges_geometry depth box.xLower box.yLower box.yUpper proper.2 originalMember
        have axis : original.1.im = original.2.im ∨ original.1.re = original.2.re :=
          .inr (geometry.2.1.trans geometry.2.2.symm)
        have signed : fine ∈ reverseEdges (descendants extra original) := by
          exact (descendants_swap extra original axis) ▸ (same.symm ▸ fineMember)
        have originalFine : fine.swap ∈ descendants extra original :=
          (mem_reverseEdges (descendants extra original) fine.swap).mp signed
        have inLeft := vertical_descendants_mem depth extra _ _ _ proper.2 originalMember originalFine
        have signedFine : fine ∈ reverseEdges (verticalEdges (depth + extra) box.xLower box.yLower box.yUpper) :=
          (mem_reverseEdges _ fine.swap).mpr inLeft
        exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr
          (.inr (Membership.mem_append.mpr (.inr signedFine)))))

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
