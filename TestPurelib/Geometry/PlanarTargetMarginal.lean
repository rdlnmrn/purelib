module

import Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarTarget
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle
import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
import Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
import Purelib.Geometry.Triangles.BoxRefinement.Incidence
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

namespace TestPurelib.Geometry.PlanarTargetMarginal

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Algebra.FiniteSum.Fin

/-- The original positively oriented source rectangle. -/
private def source : Box := Box.unit

/-- A strict target box whose interior meets both original source faces. -/
private def target : Box := ⟨1 / 4, 3 / 4, 1 / 8, 5 / 8, by decide, by decide⟩

/-- Retain upper and lower face occurrences in the atlas's original index order. -/
private def sourceFace : Fin 2 → CoordinateTriangle :=
  Fin.cases (upperTriangle source) (fun _ => lowerTriangle source)

/-- The source rectangle has strictly positive coordinate widths. -/
private theorem sourceProper : source.Proper := ⟨by decide, by decide⟩

/-- The original source family as the exact order consumed by the global cuts. -/
private abbrev sourceFaces := List.ofFn sourceFace

/-- Locate the retained diagonal in the exact ordered original source pair. -/
private def pair : EdgePair (Corners.upperRight source) (Corners.lowerLeft source) sourceFaces :=
  ⟨⟨[], upperTriangle source, [lowerTriangle source], rfl, Corners.upperLeft source, .inl rfl⟩,
    ⟨[], lowerTriangle source, [], rfl, Corners.lowerRight source, .inr (.inl rfl)⟩⟩

/-- The original directed lower diagonal occurrence. -/
private def forward : IndexedSide sourceFaces := faceSide ⟨1, by decide⟩ 2

/-- The original directed upper diagonal occurrence. -/
private def reverse : IndexedSide sourceFaces := faceSide ⟨0, by decide⟩ 0

/-- The reverse directed occurrence reads the first retained pair index. -/
private theorem leftIndex : pair.left.faceIndex = reverse.val.source := by
  apply Fin.ext
  rw [pair.left.faceIndex_value]
  rfl

/-- The forward directed occurrence reads the later retained pair index. -/
private theorem rightIndex : pair.rightFaceIndex = forward.val.source := by
  apply Fin.ext
  rw [pair.rightFaceIndex_value]
  rfl

/-- Retain the actual directed diagonal at the two original source indices. -/
private def diagonal : IndexedSeamPair sourceFaces :=
  IndexedSeamPair.ofSides pair forward reverse leftIndex rightIndex forward.coordinates reverse.coordinates

/-- Read the two original directed side indices of the retained diagonal. -/
private theorem diagonal_sides : diagonal.forwardSide = forward ∧ diagonal.reverseSide = reverse :=
  IndexedSeamPair.ofSides_readback pair forward reverse leftIndex rightIndex forward.coordinates reverse.coordinates

/-- Read the diagonal's exact indexed occurrence bank. -/
private theorem diagonal_bank : IndexedSeamPair.sideBank [diagonal] [] = [reverse, forward] := by
  rw [IndexedSeamPair.sideBank_eq]
  change [diagonal.reverseSide, diagonal.forwardSide] = _
  rw [diagonal_sides.1, diagonal_sides.2]

/-- The four original source sides remaining after pairing its diagonal. -/
private def outer : List (IndexedSide sourceFaces) :=
  [faceSide ⟨0, by decide⟩ 1, faceSide ⟨0, by decide⟩ 2,
    faceSide ⟨1, by decide⟩ 0, faceSide ⟨1, by decide⟩ 1]

/-- Use the original executable atlas coverage selector on the same two indexed source faces. -/
private def cover (p : Canonical) (inside : target.StrictContains p) :
    {index : Fin 2 // FaceContains (sourceFace index) (point p)} := by
  have sourceContains : source.Contains p :=
    ⟨(show source.xLower ≤ target.xLower by decide).trans inside.1.le,
      inside.2.1.le.trans (show target.xUpper ≤ source.xUpper by decide),
      (show source.yLower ≤ target.yLower by decide).trans inside.2.2.1.le,
      inside.2.2.2.le.trans (show target.yUpper ≤ source.yUpper by decide)⟩
  let found := Rectangle.choose source sourceProper rfl (point p) sourceContains
  refine ⟨found.val, ?_⟩
  let i := found.val
  have covered := found.property
  change Rectangle.FaceContains (Rectangle.positions source) i (point p) at covered
  change FaceContains (sourceFace i) (point p)
  exact Fin.cases (fun h => h) (Fin.cases (fun h => h) (fun empty => Fin.elim0 empty)) i covered

/-- Each original source triangle has positive actual signed area. -/
private theorem positive (i : Fin 2) : 0 < coordinateArea (sourceFace i) :=
  Fin.cases (show 0 < coordinateArea (upperTriangle source) by decide +kernel)
    (Fin.cases (show 0 < coordinateArea (lowerTriangle source) by decide +kernel)
      (fun empty => Fin.elim0 empty)) i

/-- The strict interior of the upper original triangle is strictly above the source diagonal. -/
private theorem upper_strict (inside : FaceInterior (upperTriangle source)) :
    inside.point.x < inside.point.y := by
  have reading := congrArg (fun point : Point Rational => point.y - point.x) inside.point_eq
  have height : inside.point.y - inside.point.x = inside.thirdWeight := by
    refine reading.trans ?_
    change (inside.firstWeight * 0 + inside.secondWeight * 1 + inside.thirdWeight * 1) -
      (inside.firstWeight * 0 + inside.secondWeight * 1 + inside.thirdWeight * 0) = inside.thirdWeight
    ring1
  exact Arithmetic.lt_of_sub_pos_direct (height ▸ inside.thirdPositive)

/-- The strict interior of the lower original triangle is strictly below the source diagonal. -/
private theorem lower_strict (inside : FaceInterior (lowerTriangle source)) :
    inside.point.y < inside.point.x := by
  have reading := congrArg (fun point : Point Rational => point.x - point.y) inside.point_eq
  have width : inside.point.x - inside.point.y = inside.secondWeight := by
    refine reading.trans ?_
    change (inside.firstWeight * 0 + inside.secondWeight * 1 + inside.thirdWeight * 1) -
      (inside.firstWeight * 0 + inside.secondWeight * 0 + inside.thirdWeight * 1) = inside.secondWeight
    ring1
  exact Arithmetic.lt_of_sub_pos_direct (width ▸ inside.secondPositive)

/-- The original unit source's normalized diagonal equality is ordinary coordinate equality. -/
private theorem normalized (p : Point Rational) (same : (Rectangle.normalize source p).x =
    (Rectangle.normalize source p).y) : p.x = p.y := by
  change (p.x - 0) / (1 - 0) = (p.y - 0) / (1 - 0) at same
  have one : (1 : Rational) - 0 = 1 := by decide +kernel
  have inverse : (1 : Rational)⁻¹ = 1 := by decide +kernel
  rw [one, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, inverse] at same
  calc
    _ = (p.x - 0) * 1 := by ring1
    _ = (p.y - 0) * 1 := same
    _ = _ := by ring1

/-- Strict source interior cannot also be in the other original closed source face. -/
private theorem separated (i j : Fin 2) (inside : FaceInterior (sourceFace i))
    (covered : FaceContains (sourceFace j) inside.point) : i = j := by
  refine Fin.cases
    (Fin.cases (fun _ _ => rfl) (Fin.cases ?_ (fun empty => Fin.elim0 empty)) j)
    (Fin.cases (Fin.cases ?_ (Fin.cases (fun _ _ => rfl) (fun empty => Fin.elim0 empty)) j)
      (fun empty => Fin.elim0 empty)) i inside covered
  · intro strict low
    have upper := strict.contains
    have same := (Rectangle.intersection source sourceProper rfl strict.point).mp ⟨upper, low⟩
    exact ((upper_strict strict).ne (normalized strict.point same.2)).elim
  · intro strict upper
    have low := strict.contains
    have same := (Rectangle.intersection source sourceProper rfl strict.point).mp ⟨upper, low⟩
    exact ((lower_strict strict).ne (normalized strict.point same.2).symm).elim

/-- The displayed exterior list retains its four original cyclic positions. -/
private theorem outer_cases (side : IndexedSide sourceFaces) (member : side ∈ outer) :
    side = faceSide (faces := sourceFaces) ⟨0, by decide⟩ 1 ∨
      side = faceSide (faces := sourceFaces) ⟨0, by decide⟩ 2 ∨
      side = faceSide (faces := sourceFaces) ⟨1, by decide⟩ 0 ∨
      side = faceSide (faces := sourceFaces) ⟨1, by decide⟩ 1 := by
  unfold outer at member
  rcases Membership.mem_cons.mp member with first | rest
  · exact .inl first
  · rcases Membership.mem_cons.mp rest with second | rest
    · exact .inr (.inl second)
    · rcases Membership.mem_cons.mp rest with third | last
      · exact .inr (.inr (.inl third))
      · exact .inr (.inr (.inr (Membership.mem_singleton.mp last)))

/-- Original face and corner keys distinguish coincident coordinate occurrences. -/
private def key (side : IndexedSide sourceFaces) : Nat × Nat :=
  (side.val.source.val, side.val.first.val)

/-- The original four exterior sides appear once each. -/
private theorem outerDistinct : outer.Nodup := by
  unfold outer
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
    List.pairwise_cons.mpr ⟨?_, List.Pairwise.cons (by intro _ member; cases member) .nil⟩⟩⟩
  · intro side member equal
    rcases Membership.mem_cons.mp member with first | rest
    · cases first
      exact (of_decide_eq_false rfl) (congrArg key equal)
    · rcases Membership.mem_cons.mp rest with second | last
      · cases second
        exact (of_decide_eq_false rfl) (congrArg key equal)
      · cases Membership.mem_singleton.mp last
        exact (of_decide_eq_false rfl) (congrArg key equal)
  · intro side member equal
    rcases Membership.mem_cons.mp member with first | last
    · cases first
      exact (of_decide_eq_false rfl) (congrArg key equal)
    · cases Membership.mem_singleton.mp last
      exact (of_decide_eq_false rfl) (congrArg key equal)
  · intro side member equal
    have same := Membership.mem_singleton.mp member
    cases same
    exact (of_decide_eq_false rfl) (congrArg key equal)

/-- The two original diagonal occurrences appear once each. -/
private theorem pairedDistinct : (IndexedSeamPair.sideBank [diagonal] []).Nodup := by
  rw [diagonal_bank]
  refine List.pairwise_cons.mpr ⟨?_, List.Pairwise.cons (by intro _ member; cases member) .nil⟩
  intro side member equal
  have same := Membership.mem_singleton.mp member
  cases same
  exact (of_decide_eq_false rfl) (congrArg key equal)

/-- No original exterior side is one of the retained diagonal occurrences. -/
private theorem disjoint (side : IndexedSide sourceFaces) (member : side ∈ outer) :
    side ∉ IndexedSeamPair.sideBank [diagonal] [] := by
  rw [diagonal_bank]
  intro candidate
  rcases Membership.mem_cons.mp candidate with reverse | rest
  · rcases outer_cases side member with rfl | rfl | rfl | rfl <;>
      exact (of_decide_eq_false rfl) (congrArg key reverse)
  · have forward := Membership.mem_singleton.mp rest
    rcases outer_cases side member with rfl | rfl | rfl | rfl <;>
      exact (of_decide_eq_false rfl) (congrArg key forward)

/-- The original exterior and single diagonal occurrences cover the complete source cyclic sides. -/
private theorem exhaustive (side : IndexedSide sourceFaces) : side.CoveredBy outer [diagonal] [] := by
  apply (side.coveredBy_iff _ _ _).mpr
  have faces : side.val.source = ⟨0, by decide⟩ ∨ side.val.source = ⟨1, by decide⟩ :=
    Fin.cases (.inl rfl) (Fin.cases (.inr rfl) (fun empty => Fin.elim0 empty)) side.val.source
  have corners : side.val.first = 0 ∨ side.val.first = 1 ∨ side.val.first = 2 := by
    refine Fin.cases (.inl rfl) (Fin.cases (.inr (.inl rfl))
      (Fin.cases (.inr (.inr rfl)) (fun empty => Fin.elim0 empty))) side.val.first
  rcases faces with first | last <;> rcases corners with zero | one | two
  · refine .inr (.inl ⟨diagonal, .head [], .inl ?_⟩)
    rw [diagonal_sides.2]
    exact Subtype.ext (indexedSide_eq_of_indices _ _ first zero)
  · exact .inl (by
      have same := Subtype.ext (indexedSide_eq_of_indices side (faceSide ⟨0, by decide⟩ 1) first one)
      rw [same]
      exact .head _)
  · exact .inl (by
      have same := Subtype.ext (indexedSide_eq_of_indices side (faceSide ⟨0, by decide⟩ 2) first two)
      rw [same]
      exact .tail _ (.head _))
  · exact .inl (by
      have same := Subtype.ext (indexedSide_eq_of_indices side (faceSide ⟨1, by decide⟩ 0) last zero)
      rw [same]
      exact .tail _ (.tail _ (.head _)))
  · exact .inl (by
      have same := Subtype.ext (indexedSide_eq_of_indices side (faceSide ⟨1, by decide⟩ 1) last one)
      rw [same]
      exact .tail _ (.tail _ (.tail _ (.head _))))
  · refine .inr (.inl ⟨diagonal, .head [], .inr ?_⟩)
    rw [diagonal_sides.1]
    exact Subtype.ext (indexedSide_eq_of_indices _ _ last two)

/-- The strict target box does not meet any original source exterior segment. -/
private theorem distant (side : IndexedSide sourceFaces) (member : side ∈ outer) (p : Canonical)
    (position : DiagonalCrossing.SegmentPosition p (sourceCoordinates sourceFaces side.val).1
      (sourceCoordinates sourceFaces side.val).2) : ¬ target.Contains p := by
  have cases := outer_cases side member
  intro inside
  rcases cases with rfl | rfl | rfl | rfl
  · rw [(faceSide (faces := sourceFaces) ⟨0, by decide⟩ 1).coordinates] at position
    let t := position.time
    have reading := congrArg Point.y position.reading
    change (1 - t) * 1 + t * 1 = p.im at reading
    have line : p.im = 1 := reading.symm.trans (by ring1)
    have upper := inside.2.2.2
    rw [line] at upper
    exact (show ¬ (1 : Rational) ≤ target.yUpper by decide) upper
  · rw [(faceSide (faces := sourceFaces) ⟨0, by decide⟩ 2).coordinates] at position
    let t := position.time
    have reading := congrArg Point.x position.reading
    change (1 - t) * 0 + t * 0 = p.re at reading
    have line : p.re = 0 := reading.symm.trans (by ring1)
    have lower := inside.1
    rw [line] at lower
    exact (show ¬ target.xLower ≤ (0 : Rational) by decide) lower
  · rw [(faceSide (faces := sourceFaces) ⟨1, by decide⟩ 0).coordinates] at position
    let t := position.time
    have reading := congrArg Point.y position.reading
    change (1 - t) * 0 + t * 0 = p.im at reading
    have line : p.im = 0 := reading.symm.trans (by ring1)
    have lower := inside.2.2.1
    rw [line] at lower
    exact (show ¬ target.yLower ≤ (0 : Rational) by decide) lower
  · rw [(faceSide (faces := sourceFaces) ⟨1, by decide⟩ 1).coordinates] at position
    let t := position.time
    have reading := congrArg Point.x position.reading
    change (1 - t) * 1 + t * 1 = p.re at reading
    have line : p.re = 1 := reading.symm.trans (by ring1)
    have upper := inside.2.1
    rw [line] at upper
    exact (show ¬ (1 : Rational) ≤ target.xUpper by decide) upper

/-- The original indexed clips on both sides of the interior diagonal add to the target area. -/
theorem actual_target_marginal :
    sumFin (fun i : Fin 2 => cellArea target (sourceFace i)) = 1 / 4 := by
  have reading := PlanarTarget.cellArea_sum target ⟨by decide, by decide⟩ sourceFace cover positive separated
    outer [diagonal] [] outerDistinct pairedDistinct disjoint exhaustive distant
  exact reading.trans (by decide +kernel)

end TestPurelib.Geometry.PlanarTargetMarginal
