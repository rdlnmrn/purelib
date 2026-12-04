module

public import Purelib.Geometry.Triangles.InteriorPoint.Edge
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.BoxEdges
import Purelib.Tactic.Ring

/-! Shared strict points of original triangles along split edges. -/

public section

namespace Purelib.Geometry.Triangles.InteriorPoint

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane
open Point
open Point.Vector (displacement)
open Point.Determinant (positionDeterminant)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- Reverse the last two vertices of a strict witness, retaining its point. -/
private def swapLast {a b c : Point Rational} (inside : InteriorPoint a b c) :
    InteriorPoint a c b where
  firstWeight := inside.firstWeight
  secondWeight := inside.thirdWeight
  thirdWeight := inside.secondWeight
  firstPositive := inside.firstPositive
  secondPositive := inside.thirdPositive
  thirdPositive := inside.secondPositive
  normalized := by
    calc
      _ = inside.firstWeight + inside.secondWeight + inside.thirdWeight := by ring1
      _ = 1 := inside.normalized
  point := inside.point
  point_eq := inside.point_eq.trans (by
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1)

/-- A common strict ray in two first edge children gives a shared original interior point.

Each original edge is split at the same supplied point with a strictly positive
parameter. The two ray gates and orientations concern the actual first children;
the original ordered vertices and the common computed point are retained.
-/
theorem shared_of_first_child_ray {p a b c d e f : Point Rational}
    (s t : Rational) (sPositive : 0 < s) (sUpper : s ≤ 1)
    (tPositive : 0 < t) (tUpper : t ≤ 1)
    (firstSplit : p = Affine.affineCombination (1 - s) a s b)
    (secondSplit : p = Affine.affineCombination (1 - t) d t e)
    (direction : Point Rational)
    (firstPositive : 0 < positionDeterminant (displacement p a) (displacement p c))
    (secondPositive : 0 < positionDeterminant (displacement p d) (displacement p f))
    (firstGates : 0 < positionDeterminant (displacement p a) direction ∧
      0 < positionDeterminant direction (displacement p c))
    (secondGates : 0 < positionDeterminant (displacement p d) direction ∧
      0 < positionDeterminant direction (displacement p f)) :
    ∃ first : InteriorPoint a b c, ∃ second : InteriorPoint d e f,
      first.point = second.point := by
  obtain ⟨first, second, same⟩ := BoxRefinement.common_corner_ray p a c d f direction
    firstPositive secondPositive firstGates secondGates
  refine ⟨edgeFirstParent s sUpper sPositive firstSplit (swapLast first),
    edgeFirstParent t tUpper tPositive secondSplit (swapLast second), ?_⟩
  exact (edgeFirstParent_readback s sUpper sPositive firstSplit (swapLast first)).1.trans
    (same.trans (edgeFirstParent_readback t tUpper tPositive secondSplit (swapLast second)).1.symm)

/-- A common inward ray for two vertical lower edge rays and right-hand apices.

The constructed direction uses a common positive horizontal component and a
vertical component strictly below both apex slopes. It is strictly inside each
oriented corner cone, without comparing the two slopes by division.
-/
theorem vertical_right_lower_ray (p a c d f : Point Rational)
    (aLine : a.x = p.x) (dLine : d.x = p.x)
    (aBelow : a.y < p.y) (dBelow : d.y < p.y)
    (cRight : p.x < c.x) (fRight : p.x < f.x) :
    ∃ direction : Point Rational,
      0 < positionDeterminant (displacement p a) (displacement p c) ∧
      0 < positionDeterminant (displacement p d) (displacement p f) ∧
      (0 < positionDeterminant (displacement p a) direction ∧
       0 < positionDeterminant direction (displacement p c)) ∧
      (0 < positionDeterminant (displacement p d) direction ∧
       0 < positionDeterminant direction (displacement p f)) := by
  let u := c.x - p.x
  let v := f.x - p.x
  let m := min (v * (c.y - p.y)) (u * (f.y - p.y))
  let direction : Point Rational := ⟨u * v, m - 1⟩
  have up : 0 < u := Arithmetic.sub_pos_direct cRight
  have vp : 0 < v := Arithmetic.sub_pos_direct fRight
  have ap : 0 < p.y - a.y := Arithmetic.sub_pos_direct aBelow
  have dp : 0 < p.y - d.y := Arithmetic.sub_pos_direct dBelow
  have h1 : 0 < v * (c.y - p.y) - (m - 1) := by
    have nonneg : 0 ≤ v * (c.y - p.y) - m :=
      Arithmetic.sub_nonneg_direct (Basic.min_le_left _ _)
    exact (Arithmetic.add_pos_of_nonneg_of_pos_direct nonneg (by decide : (0 : Rational) < 1)).trans_eq (by ring1)
  have h2 : 0 < u * (f.y - p.y) - (m - 1) := by
    have nonneg : 0 ≤ u * (f.y - p.y) - m :=
      Arithmetic.sub_nonneg_direct (Basic.min_le_right _ _)
    exact (Arithmetic.add_pos_of_nonneg_of_pos_direct nonneg (by decide : (0 : Rational) < 1)).trans_eq (by ring1)
  refine ⟨direction, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := Arithmetic.mul_pos_direct ap up
    convert h using 1; dsimp only [positionDeterminant, displacement, u]; rw [aLine]; ring1
  · have h := Arithmetic.mul_pos_direct dp vp
    convert h using 1; dsimp only [positionDeterminant, displacement, v]; rw [dLine]; ring1
  · have h := Arithmetic.mul_pos_direct ap (Arithmetic.mul_pos_direct up vp)
    convert h using 1; dsimp only [positionDeterminant, displacement, direction, u, v]; rw [aLine]; ring1
  · have h := Arithmetic.mul_pos_direct up h1
    convert h using 1; dsimp only [positionDeterminant, displacement, direction, u, v]; ring1
  · have h := Arithmetic.mul_pos_direct dp (Arithmetic.mul_pos_direct up vp)
    convert h using 1; dsimp only [positionDeterminant, displacement, direction, u, v]; rw [dLine]; ring1
  · have h := Arithmetic.mul_pos_direct vp h2
    convert h using 1; dsimp only [positionDeterminant, displacement, direction, u, v]; ring1

/-- Two vertical right-hand triangles share an interior point when both first endpoints are lower. -/
theorem shared_vertical_right_first_lower {p a b c d e f : Point Rational}
    (s t : Rational) (sPositive : 0 < s) (sUpper : s ≤ 1)
    (tPositive : 0 < t) (tUpper : t ≤ 1)
    (firstSplit : p = Affine.affineCombination (1 - s) a s b)
    (secondSplit : p = Affine.affineCombination (1 - t) d t e)
    (aLine : a.x = p.x) (dLine : d.x = p.x)
    (aBelow : a.y < p.y) (dBelow : d.y < p.y)
    (cRight : p.x < c.x) (fRight : p.x < f.x) :
    ∃ first : InteriorPoint a b c, ∃ second : InteriorPoint d e f,
      first.point = second.point := by
  obtain ⟨direction, firstPositive, secondPositive, firstGates, secondGates⟩ :=
    vertical_right_lower_ray p a c d f aLine dLine aBelow dBelow cRight fRight
  exact shared_of_first_child_ray s t sPositive sUpper tPositive tUpper
    firstSplit secondSplit direction firstPositive secondPositive firstGates secondGates

/-- Swap the first two vertices while preserving the actual point. -/
private def swapFirst {a b c : Point Rational} (inside : InteriorPoint a b c) :
    InteriorPoint b a c := (swapLast inside).rotate.rotate

/-- A strict interpolation on a noncollapsed scalar segment has a lower endpoint. -/
private theorem lower_endpoint {p a b : Point Rational} (s : Rational)
    (positive : 0 < s) (upper : s < 1)
    (split : p = Affine.affineCombination (1 - s) a s b)
    (different : a.y ≠ b.y) : a.y < p.y ∨ b.y < p.y := by
  have equation := congrArg (fun q : Point Rational => q.y) split
  change p.y = (1 - s) * a.y + s * b.y at equation
  cases Basic.le_total a.y b.y with
  | inl order =>
    have strict : a.y < b.y := lt_of_le_of_ne order different
    have h := Arithmetic.mul_pos_direct positive (Arithmetic.sub_pos_direct strict)
    apply Or.inl
    apply Arithmetic.lt_of_sub_pos_direct
    calc
      0 < s * (b.y - a.y) := h
      _ = p.y - a.y := by rewrite [equation]; ring1
  | inr order =>
    have strict : b.y < a.y := lt_of_le_of_ne order (Ne.symm different)
    have h := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct upper)
      (Arithmetic.sub_pos_direct strict)
    apply Or.inr
    apply Arithmetic.lt_of_sub_pos_direct
    calc
      0 < (1 - s) * (a.y - b.y) := h
      _ = p.y - b.y := by rewrite [equation]; ring1

/-- Reversing a segment replaces its interpolation parameter by its complement. -/
private theorem reverse_split {p a b : Point Rational} (s : Rational)
    (split : p = Affine.affineCombination (1 - s) a s b) :
    p = Affine.affineCombination (1 - (1 - s)) b (1 - s) a := by
  apply split.trans
  apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- The complement of a nonnegative parameter is at most one. -/
private theorem complement_upper {s : Rational} (nonnegative : 0 ≤ s) : 1 - s ≤ 1 := by
  exact (Arithmetic.sub_le_sub_left_direct nonnegative 1).trans_eq (by ring1)

/-- Two right-hand triangles meeting strictly on a vertical edge share an interior point.

Both edge parameters are strictly between zero and one and both original
edges have distinct endpoints. Either edge may be listed in either order.
The two resulting witnesses retain their original vertices and the same point.
-/
theorem shared_vertical_right {p a b c d e f : Point Rational}
    (s t : Rational) (sPositive : 0 < s) (sUpper : s < 1)
    (tPositive : 0 < t) (tUpper : t < 1)
    (firstSplit : p = Affine.affineCombination (1 - s) a s b)
    (secondSplit : p = Affine.affineCombination (1 - t) d t e)
    (aLine : a.x = p.x) (bLine : b.x = p.x)
    (dLine : d.x = p.x) (eLine : e.x = p.x)
    (firstDistinct : a.y ≠ b.y) (secondDistinct : d.y ≠ e.y)
    (cRight : p.x < c.x) (fRight : p.x < f.x) :
    ∃ first : InteriorPoint a b c, ∃ second : InteriorPoint d e f,
      first.point = second.point := by
  have sp : 0 < 1 - s := Arithmetic.sub_pos_direct sUpper
  have tp : 0 < 1 - t := Arithmetic.sub_pos_direct tUpper
  have su : 1 - s ≤ 1 := complement_upper sPositive.le
  have tu : 1 - t ≤ 1 := complement_upper tPositive.le
  have firstOrder := lower_endpoint s sPositive sUpper firstSplit firstDistinct
  have secondOrder := lower_endpoint t tPositive tUpper secondSplit secondDistinct
  cases firstOrder with
  | inl al =>
    cases secondOrder with
    | inl dl =>
      exact shared_vertical_right_first_lower s t sPositive sUpper.le tPositive tUpper.le
        firstSplit secondSplit aLine dLine al dl cRight fRight
    | inr el =>
      obtain ⟨first, second, same⟩ := shared_vertical_right_first_lower s (1 - t)
        sPositive sUpper.le tp tu firstSplit (reverse_split t secondSplit)
        aLine eLine al el cRight fRight
      exact ⟨first, swapFirst second, same⟩
  | inr bl =>
    cases secondOrder with
    | inl dl =>
      obtain ⟨first, second, same⟩ := shared_vertical_right_first_lower (1 - s) t
        sp su tPositive tUpper.le (reverse_split s firstSplit) secondSplit
        bLine dLine bl dl cRight fRight
      exact ⟨swapFirst first, second, same⟩
    | inr el =>
      obtain ⟨first, second, same⟩ := shared_vertical_right_first_lower (1 - s) (1 - t)
        sp su tp tu (reverse_split s firstSplit) (reverse_split t secondSplit)
        bLine eLine bl el cRight fRight
      exact ⟨swapFirst first, swapFirst second, same⟩

/-- Rotate a rational point through a quarter turn. -/
private def quarter (point : Point Rational) : Point Rational := ⟨point.y, -point.x⟩

/-- Undo the quarter turn on a rational point. -/
private def unquarter (point : Point Rational) : Point Rational := ⟨-point.y, point.x⟩

/-- A strict point of the rotated triangle yields one of the original triangle. -/
private def unquarterInterior {a b c : Point Rational}
    (inside : InteriorPoint (quarter a) (quarter b) (quarter c)) : InteriorPoint a b c where
  firstWeight := inside.firstWeight
  secondWeight := inside.secondWeight
  thirdWeight := inside.thirdWeight
  firstPositive := inside.firstPositive
  secondPositive := inside.secondPositive
  thirdPositive := inside.thirdPositive
  normalized := inside.normalized
  point := unquarter inside.point
  point_eq := (congrArg unquarter inside.point_eq).trans (by
    apply Point.ext <;> dsimp only [unquarter, quarter, Affine.affineCombinationThree]
    ring1)

/-- A common strict point after a quarter turn pulls back to the original triangles. -/
private theorem shared_of_quarter {a b c d e f : Point Rational}
    (shared : ∃ first : InteriorPoint (quarter a) (quarter b) (quarter c),
      ∃ second : InteriorPoint (quarter d) (quarter e) (quarter f), first.point = second.point) :
    ∃ first : InteriorPoint a b c, ∃ second : InteriorPoint d e f, first.point = second.point := by
  obtain ⟨first, second, same⟩ := shared
  exact ⟨unquarterInterior first, unquarterInterior second, congrArg unquarter same⟩

/-- A quarter turn preserves the specified affine interpolation. -/
private theorem quarter_split {p a b : Point Rational} (s : Rational)
    (split : p = Affine.affineCombination (1 - s) a s b) :
    quarter p = Affine.affineCombination (1 - s) (quarter a) s (quarter b) := by
  apply (congrArg quarter split).trans
  apply Point.ext <;> dsimp only [quarter, Affine.affineCombination]
  ring1

/-- Negating both values preserves their distinction. -/
private theorem neg_distinct {a b : Rational} (different : a ≠ b) : -a ≠ -b := by
  intro equal
  apply different
  have h := congrArg (fun x : Rational => -x) equal
  calc
    a = -(-a) := by ring1
    _ = -(-b) := h
    _ = b := by ring1

/-- Two triangles above the same strict horizontal edge share a strict point.

The original ordered vertices and both actual point readbacks are retained,
including when the edge orders differ.
-/
theorem shared_horizontal_up {p a b c d e f : Point Rational}
    (s t : Rational) (sPositive : 0 < s) (sUpper : s < 1)
    (tPositive : 0 < t) (tUpper : t < 1)
    (firstSplit : p = Affine.affineCombination (1 - s) a s b)
    (secondSplit : p = Affine.affineCombination (1 - t) d t e)
    (aLine : a.y = p.y) (bLine : b.y = p.y)
    (dLine : d.y = p.y) (eLine : e.y = p.y)
    (firstDistinct : a.x ≠ b.x) (secondDistinct : d.x ≠ e.x)
    (cAbove : p.y < c.y) (fAbove : p.y < f.y) :
    ∃ first : InteriorPoint a b c, ∃ second : InteriorPoint d e f,
      first.point = second.point := by
  apply shared_of_quarter
  exact shared_vertical_right (p := quarter p) s t sPositive sUpper tPositive tUpper
    (quarter_split s firstSplit) (quarter_split t secondSplit)
    aLine bLine dLine eLine (neg_distinct firstDistinct) (neg_distinct secondDistinct)
    cAbove fAbove

/-- Two triangles left of the same strict vertical edge share a strict point.

The original ordered vertices and both actual point readbacks are retained,
including when the edge orders differ.
-/
theorem shared_vertical_left {p a b c d e f : Point Rational}
    (s t : Rational) (sPositive : 0 < s) (sUpper : s < 1)
    (tPositive : 0 < t) (tUpper : t < 1)
    (firstSplit : p = Affine.affineCombination (1 - s) a s b)
    (secondSplit : p = Affine.affineCombination (1 - t) d t e)
    (aLine : a.x = p.x) (bLine : b.x = p.x)
    (dLine : d.x = p.x) (eLine : e.x = p.x)
    (firstDistinct : a.y ≠ b.y) (secondDistinct : d.y ≠ e.y)
    (cLeft : c.x < p.x) (fLeft : f.x < p.x) :
    ∃ first : InteriorPoint a b c, ∃ second : InteriorPoint d e f,
      first.point = second.point := by
  apply shared_of_quarter
  exact shared_horizontal_up (p := quarter p) s t sPositive sUpper tPositive tUpper
    (quarter_split s firstSplit) (quarter_split t secondSplit)
    (congrArg Neg.neg aLine) (congrArg Neg.neg bLine)
    (congrArg Neg.neg dLine) (congrArg Neg.neg eLine) firstDistinct secondDistinct
    (Arithmetic.neg_lt_neg_direct cLeft) (Arithmetic.neg_lt_neg_direct fLeft)

/-- Two triangles below the same strict horizontal edge share a strict point.

The original ordered vertices and both actual point readbacks are retained,
including when the edge orders differ.
-/
theorem shared_horizontal_down {p a b c d e f : Point Rational}
    (s t : Rational) (sPositive : 0 < s) (sUpper : s < 1)
    (tPositive : 0 < t) (tUpper : t < 1)
    (firstSplit : p = Affine.affineCombination (1 - s) a s b)
    (secondSplit : p = Affine.affineCombination (1 - t) d t e)
    (aLine : a.y = p.y) (bLine : b.y = p.y)
    (dLine : d.y = p.y) (eLine : e.y = p.y)
    (firstDistinct : a.x ≠ b.x) (secondDistinct : d.x ≠ e.x)
    (cBelow : c.y < p.y) (fBelow : f.y < p.y) :
    ∃ first : InteriorPoint a b c, ∃ second : InteriorPoint d e f,
      first.point = second.point := by
  apply shared_of_quarter
  exact shared_vertical_left (p := quarter p) s t sPositive sUpper tPositive tUpper
    (quarter_split s firstSplit) (quarter_split t secondSplit)
    aLine bLine dLine eLine (neg_distinct firstDistinct) (neg_distinct secondDistinct)
    cBelow fBelow

end Purelib.Geometry.Triangles.InteriorPoint
