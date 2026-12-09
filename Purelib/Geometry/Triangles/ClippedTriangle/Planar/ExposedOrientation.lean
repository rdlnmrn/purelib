module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ExposedSupport
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Direction of exposed original occurrences

The direction is measured in the counterclockwise orientation of the retained
box side, while the signed area is that of the original triangle.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- Signed displacement in the counterclockwise direction of a box side. -/
@[expose] def sideAdvance (boundary : Fin 4) (first last : Canonical) : Rational :=
  if boundary.val = 0 then last.re - first.re
  else if boundary.val = 1 then last.im - first.im
  else if boundary.val = 2 then first.re - last.re
  else first.im - last.im

private theorem equal_of_sub_zero (a b : Rational) (zero : a - b = 0) : a = b := by
  calc
    a = (a - b) + b := by ring1
    _ = 0 + b := congrArg (fun value : Rational => value + b) zero
    _ = b := by ring1

private theorem supported_area (box : Box) (boundary : Fin 4) (a b c : Canonical)
    (bottom : ∀ v, sideDistance box 0 v = v.im - box.yLower)
    (right : ∀ v, sideDistance box 1 v = box.xUpper - v.re)
    (top : ∀ v, sideDistance box 2 v = box.yUpper - v.im)
    (left : ∀ v, sideDistance box 3 v = v.re - box.xLower)
    (ha : sideDistance box boundary a = 0) (hb : sideDistance box boundary b = 0) :
    coordinateTriangleArea a b c = sideAdvance boundary a b * sideDistance box boundary c / 2 := by
  revert ha hb
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · intro ha hb
    change sideDistance box (0 : Fin 4) a = 0 at ha
    change sideDistance box (0 : Fin 4) b = 0 at hb
    change coordinateTriangleArea a b c = sideAdvance (0 : Fin 4) a b *
      sideDistance box (0 : Fin 4) c / 2
    rw [bottom] at ha hb ⊢
    change coordinateTriangleArea a b c = (b.re - a.re) * (c.im - box.yLower) / 2
    have aa : a.im = box.yLower := equal_of_sub_zero _ _ ha
    have bb : b.im = box.yLower := equal_of_sub_zero _ _ hb
    dsimp only [coordinateTriangleArea]
    rw [aa, bb]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · intro ha hb
    change sideDistance box (1 : Fin 4) a = 0 at ha
    change sideDistance box (1 : Fin 4) b = 0 at hb
    change coordinateTriangleArea a b c = sideAdvance (1 : Fin 4) a b *
      sideDistance box (1 : Fin 4) c / 2
    rw [right] at ha hb ⊢
    change coordinateTriangleArea a b c = (b.im - a.im) * (box.xUpper - c.re) / 2
    have aa : a.re = box.xUpper := (equal_of_sub_zero _ _ ha).symm
    have bb : b.re = box.xUpper := (equal_of_sub_zero _ _ hb).symm
    dsimp only [coordinateTriangleArea]
    rw [aa, bb]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · intro ha hb
    change sideDistance box (2 : Fin 4) a = 0 at ha
    change sideDistance box (2 : Fin 4) b = 0 at hb
    change coordinateTriangleArea a b c = sideAdvance (2 : Fin 4) a b *
      sideDistance box (2 : Fin 4) c / 2
    rw [top] at ha hb ⊢
    change coordinateTriangleArea a b c = (a.re - b.re) * (box.yUpper - c.im) / 2
    have aa : a.im = box.yUpper := (equal_of_sub_zero _ _ ha).symm
    have bb : b.im = box.yUpper := (equal_of_sub_zero _ _ hb).symm
    dsimp only [coordinateTriangleArea]
    rw [aa, bb]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · intro ha hb
    change sideDistance box (3 : Fin 4) a = 0 at ha
    change sideDistance box (3 : Fin 4) b = 0 at hb
    change coordinateTriangleArea a b c = sideAdvance (3 : Fin 4) a b *
      sideDistance box (3 : Fin 4) c / 2
    rw [left] at ha hb ⊢
    change coordinateTriangleArea a b c = (a.im - b.im) * (c.re - box.xLower) / 2
    have aa : a.re = box.xLower := equal_of_sub_zero _ _ ha
    have bb : b.re = box.xLower := equal_of_sub_zero _ _ hb
    dsimp only [coordinateTriangleArea]
    rw [aa, bb]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Every original nonzero leaf has the sign of its original parent.

The exact leaf index and original line sequence are retained; the nonnegative
factor supplied by the refinement is strictly positive for a nonzero leaf.
-/
theorem exposedSide_area_sign {box : Box} {original : CoordinateTriangle}
    (side : IndexedSide (boxLineSequence box original).leaves)
    (nonzero : coordinateTriangleArea
      ((boxLineSequence box original).leaves.get side.val.source).first
      ((boxLineSequence box original).leaves.get side.val.source).second
      ((boxLineSequence box original).leaves.get side.val.source).third ≠ 0) :
    (0 < coordinateTriangleArea original.first original.second original.third →
      0 < coordinateTriangleArea
        ((boxLineSequence box original).leaves.get side.val.source).first
        ((boxLineSequence box original).leaves.get side.val.source).second
        ((boxLineSequence box original).leaves.get side.val.source).third) ∧
    (coordinateTriangleArea original.first original.second original.third < 0 →
      coordinateTriangleArea
        ((boxLineSequence box original).leaves.get side.val.source).first
        ((boxLineSequence box original).leaves.get side.val.source).second
        ((boxLineSequence box original).leaves.get side.val.source).third < 0) := by
  let face := (boxLineSequence box original).leaves.get side.val.source
  have refinement := (boxLineSequence box original).refine [] [] .original
  rw [List.nil_append, List.append_nil] at refinement
  obtain ⟨factor, factorNonnegative, reading⟩ := refinement.factor face (List.getElem_mem side.val.source.isLt)
  have factorNonzero : factor ≠ 0 := by
    intro zero
    apply nonzero
    change coordinateTriangleArea face.first face.second face.third = 0
    rw [reading, zero, Fraction.Field.zero_mul_direct]
  have factorPositive : 0 < factor := lt_of_le_of_ne factorNonnegative (Ne.symm factorNonzero)
  constructor
  · intro positive
    exact (Arithmetic.mul_pos_direct factorPositive positive).trans_eq reading.symm
  · intro negative
    exact reading.trans_lt (Arithmetic.mul_neg_of_pos_of_neg_direct factorPositive negative)

private theorem selectedSide_direction_of_readbacks {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves)
    (selected : selectedSide work.selected.val side = true)
    (boundary : Fin 4)
    (support : sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0)
    (nonzero : coordinateTriangleArea
      ((boxLineSequence box original).leaves.get side.val.source).first
      ((boxLineSequence box original).leaves.get side.val.source).second
      ((boxLineSequence box original).leaves.get side.val.source).third ≠ 0)
    (bottom : ∀ v, sideDistance box 0 v = v.im - box.yLower)
    (right : ∀ v, sideDistance box 1 v = box.xUpper - v.re)
    (top : ∀ v, sideDistance box 2 v = box.yUpper - v.im)
    (left : ∀ v, sideDistance box 3 v = v.re - box.xLower) :
    (0 < coordinateTriangleArea original.first original.second original.third →
      0 < sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
        (sourceCoordinates (boxLineSequence box original).leaves side.val).2) ∧
    (coordinateTriangleArea original.first original.second original.third < 0 →
      sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
        (sourceCoordinates (boxLineSequence box original).leaves side.val).2 < 0) := by
  let face := (boxLineSequence box original).leaves.get side.val.source
  have contained := (work.selectedIndex_contained side.val.source).mp selected
  change VertexwiseContained box face at contained
  have oppositeInside : box.Contains (coordinateOpposite face side.val.first) := by
    revert contained
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side.val.first
    · intro inside; exact inside.2.2
    · intro inside; exact inside.1
    · intro inside; exact inside.2.1
  have distanceNonnegative := sideDistance_nonnegative box boundary _ oppositeInside
  rw [side.coordinates] at support ⊢
  change sideDistance box boundary (coordinateSide face side.val.first).1 = 0 ∧
    sideDistance box boundary (coordinateSide face side.val.first).2 = 0 at support
  have areaReading := (CyclicFace.coordinateSide face side.val.first).area |>.trans
    (supported_area box boundary _ _ _ bottom right top left support.1 support.2)
  have signs := exposedSide_area_sign side nonzero
  constructor
  · intro positive
    have areaPositive := signs.1 positive
    change 0 < coordinateTriangleArea face.first face.second face.third at areaPositive
    rw [areaReading] at areaPositive
    have product := (Field.lt_div_iff_pos (by decide : (0 : Rational) < 2)).mp areaPositive
    rw [Fraction.Field.zero_mul_direct] at product
    have commuted : 0 < sideDistance box boundary (coordinateOpposite face side.val.first) *
        sideAdvance boundary (coordinateSide face side.val.first).1 (coordinateSide face side.val.first).2 := by
      rw [mul_comm]
      exact product
    exact Arithmetic.pos_of_mul_pos_right_direct commuted distanceNonnegative
  · intro negative
    have areaNegative := signs.2 negative
    change coordinateTriangleArea face.first face.second face.third < 0 at areaNegative
    rw [areaReading] at areaNegative
    have product := (Field.div_lt_iff_pos (by decide : (0 : Rational) < 2)).mp areaNegative
    rw [Fraction.Field.zero_mul_direct] at product
    have positive := Arithmetic.neg_lt_neg_direct product
    have commuted : 0 < sideDistance box boundary (coordinateOpposite face side.val.first) *
        -sideAdvance boundary (coordinateSide face side.val.first).1 (coordinateSide face side.val.first).2 := by
      have identity : -(sideAdvance boundary (coordinateSide face side.val.first).1
          (coordinateSide face side.val.first).2 * sideDistance box boundary
          (coordinateOpposite face side.val.first)) =
        sideDistance box boundary (coordinateOpposite face side.val.first) *
          -sideAdvance boundary (coordinateSide face side.val.first).1
            (coordinateSide face side.val.first).2 := by ring1
      rw [neg_zero, identity] at positive
      exact positive
    have advancePositive := Arithmetic.pos_of_mul_pos_right_direct commuted distanceNonnegative
    have result := Arithmetic.neg_lt_neg_direct advancePositive
    rw [neg_neg, neg_zero] at result
    exact result

/-- A selected nonzero original occurrence follows the orientation of its parent on any supporting box side.

Both endpoints are the retained original source coordinates. The two strict
implications apply to either parent orientation; no direction is asserted for
zero-area leaves. Selection refers to the original face index and does not
assert exposure.
-/
theorem FilteredIncidence.selectedSide_direction {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves)
    (selected : selectedSide work.selected.val side = true)
    (boundary : Fin 4)
    (support : sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0)
    (nonzero : coordinateTriangleArea
      ((boxLineSequence box original).leaves.get side.val.source).first
      ((boxLineSequence box original).leaves.get side.val.source).second
      ((boxLineSequence box original).leaves.get side.val.source).third ≠ 0) :
    (0 < coordinateTriangleArea original.first original.second original.third →
      0 < sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
        (sourceCoordinates (boxLineSequence box original).leaves side.val).2) ∧
    (coordinateTriangleArea original.first original.second original.third < 0 →
      sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
        (sourceCoordinates (boxLineSequence box original).leaves side.val).2 < 0) :=
  selectedSide_direction_of_readbacks work side selected boundary support nonzero
    (sideDistance_bottom box) (sideDistance_right box) (sideDistance_top box) (sideDistance_left box)

/-- An exposed nonzero original occurrence follows the orientation of its parent on any supporting box side.

Both endpoints are the retained original source coordinates. The two strict
implications apply to either parent orientation; no direction is asserted for
zero-area leaves, whose individual exposed-edge contributions may be nonzero.
-/
theorem FilteredIncidence.exposedSide_direction {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves) (member : side ∈ work.exposedSides)
    (boundary : Fin 4)
    (support : sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0)
    (nonzero : coordinateTriangleArea
      ((boxLineSequence box original).leaves.get side.val.source).first
      ((boxLineSequence box original).leaves.get side.val.source).second
      ((boxLineSequence box original).leaves.get side.val.source).third ≠ 0) :
    (0 < coordinateTriangleArea original.first original.second original.third →
      0 < sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
        (sourceCoordinates (boxLineSequence box original).leaves side.val).2) ∧
    (coordinateTriangleArea original.first original.second original.third < 0 →
      sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
        (sourceCoordinates (boxLineSequence box original).leaves side.val).2 < 0) :=
  work.selectedSide_direction side (work.exposedSide_selected side member).1 boundary support nonzero

/-- A proper box supplies a supporting side and the signed direction of an exposed nonzero occurrence.

The supporting side and both source endpoints belong to the same retained box
and occurrence. Zero-area occurrences remain in the exposed bank and their
individual contributions require separate accounting in the exposed fold.
-/
theorem FilteredIncidence.exposedSide_supported_direction {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper)
    (side : IndexedSide (boxLineSequence box original).leaves) (member : side ∈ work.exposedSides)
    (nonzero : coordinateTriangleArea
      ((boxLineSequence box original).leaves.get side.val.source).first
      ((boxLineSequence box original).leaves.get side.val.source).second
      ((boxLineSequence box original).leaves.get side.val.source).third ≠ 0) :
    ∃ boundary : Fin 4,
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0 ∧
      (0 < coordinateTriangleArea original.first original.second original.third →
        0 < sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
          (sourceCoordinates (boxLineSequence box original).leaves side.val).2) ∧
      (coordinateTriangleArea original.first original.second original.third < 0 →
        sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
          (sourceCoordinates (boxLineSequence box original).leaves side.val).2 < 0) := by
  obtain ⟨boundary, support⟩ := work.exposedSide_same_support proper side member
  exact ⟨boundary, support.1, support.2, work.exposedSide_direction side member boundary support nonzero⟩

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
