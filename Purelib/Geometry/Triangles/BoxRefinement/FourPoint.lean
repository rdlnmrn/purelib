module

public import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing.Reversal
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Affine certificates for four points -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

/-- Equal nonnegative affine masses on the two diagonals give their bounded crossing.

The common positive mass normalizes the four supplied coefficients. The returned
point and both parameters read the original vertices, including endpoint cases.
-/
def DiagonalCrossing.ofBalancedWeights (a b c d : Canonical)
    (wa wb wc wd : Rational)
    (ha : 0 ≤ wa) (hb : 0 ≤ wb) (hc : 0 ≤ wc) (hd : 0 ≤ wd)
    (positive : 0 < wa + wc) (balance : wa + wc = wb + wd)
    (reading : Affine.affineCombination wa (point a) wc (point c) =
      Affine.affineCombination wb (point b) wd (point d)) :
    DiagonalCrossing a b c d := by
  let mass := wa + wc
  let first := wc / mass
  let second := wd / mass
  have massPositive : 0 < mass := positive
  have firstLower : 0 ≤ first := Field.div_nonneg_direct hc massPositive.le
  have secondLower : 0 ≤ second := Field.div_nonneg_direct hd massPositive.le
  have firstUpper : first ≤ 1 := by
    apply (Field.div_le_iff_pos massPositive).mpr
    have h := Arithmetic.add_le_add_right_direct ha wc
    dsimp only [mass]
    calc
      wc = 0 + wc := by ring1
      _ ≤ wa + wc := h
      _ = 1 * (wa + wc) := by ring1
  have secondUpper : second ≤ 1 := by
    apply (Field.div_le_iff_pos massPositive).mpr
    have h := Arithmetic.add_le_add_right_direct hb wd
    dsimp only [mass]
    calc
      wd = 0 + wd := by ring1
      _ ≤ wb + wd := h
      _ = 1 * (wa + wc) := by rw [balance]; ring1
  have firstComplement : 1 - first = wa / mass := by
    apply Fraction.Field.mul_right_cancel_of_ne massPositive.ne'
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ massPositive.ne']
    have scaled := Fraction.Field.div_mul_cancel_of_ne wc mass massPositive.ne'
    dsimp only [first]
    calc
      (1 - wc / mass) * mass = mass - (wc / mass) * mass := by ring1
      _ = wa := by rw [scaled]; dsimp only [mass]; ring1
  have secondComplement : 1 - second = wb / mass := by
    apply Fraction.Field.mul_right_cancel_of_ne massPositive.ne'
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ massPositive.ne']
    have scaled := Fraction.Field.div_mul_cancel_of_ne wd mass massPositive.ne'
    dsimp only [second]
    calc
      (1 - wd / mass) * mass = mass - (wd / mass) * mass := by ring1
      _ = wb := by rw [scaled]; dsimp only [mass]; rw [balance]; ring1
  let crossing := CoordinateFan.coordinate
    (Affine.affineCombination (1 - first) (point a) first (point c))
  refine ⟨crossing, first, second, firstLower, firstUpper, secondLower, secondUpper, ?_, ?_⟩
  · apply Point.ext <;> rfl
  · have scalar (projection : Point Rational → Rational)
        (linear : ∀ (x y : Rational) (p q : Point Rational),
          projection (Affine.affineCombination x p y q) = x * projection p + y * projection q) :
        projection (Affine.affineCombination (1 - first) (point a) first (point c)) =
          projection (Affine.affineCombination (1 - second) (point b) second (point d)) := by
      rw [linear, linear, firstComplement, secondComplement]
      dsimp only [first, second]
      repeat rw [Fraction.Field.div_eq_mul_inv_direct]
      have projected := congrArg projection reading
      rw [linear, linear] at projected
      calc
        _ = (wa * projection (point a) + wc * projection (point c)) * mass⁻¹ := by ring1
        _ = (wb * projection (point b) + wd * projection (point d)) * mass⁻¹ :=
          congrArg (fun x : Rational => x * mass⁻¹) projected
        _ = _ := by ring1
    apply Point.ext
    · exact scalar Point.x (by intros; rfl)
    · exact scalar Point.y (by intros; rfl)

/-- A negative first barycentric coefficient and two nonnegative coefficients
construct the crossing of the first-to-query and second-to-third segments. -/
private def crossingOfNegativeFirst (a b c d : Canonical) (u v w : Rational)
    (hu : u ≤ 0) (hv : 0 ≤ v) (hw : 0 ≤ w) (sum : u + v + w = 1)
    (reading : Affine.affineCombinationThree u (point a) v (point b) w (point c) = point d) :
    DiagonalCrossing a b d c := by
  have negative : 0 ≤ -u := by
    simpa only [neg_zero] using Arithmetic.neg_le_neg_direct hu
  have positive : 0 < -u + 1 := by
    exact Arithmetic.add_pos_of_nonneg_of_pos_direct negative (by decide)
  have balance : -u + 1 = v + w := by
    calc
      _ = -u + (u + v + w) := by rw [sum]
      _ = _ := by ring1
  apply DiagonalCrossing.ofBalancedWeights a b d c (-u) v 1 w negative hv (by decide) hw positive balance
  apply Point.ext
  · have h := congrArg Point.x reading
    change u * (point a).x + v * (point b).x + w * (point c).x = (point d).x at h
    dsimp only [Affine.affineCombination]
    calc
      _ = ((point d).x - (u * (point a).x + v * (point b).x + w * (point c).x)) +
          (v * (point b).x + w * (point c).x) := by ring1
      _ = _ := by rw [h]; ring1
  · have h := congrArg Point.y reading
    change u * (point a).y + v * (point b).y + w * (point c).y = (point d).y at h
    dsimp only [Affine.affineCombination]
    calc
      _ = ((point d).y - (u * (point a).y + v * (point b).y + w * (point c).y)) +
          (v * (point b).y + w * (point c).y) := by ring1
      _ = _ := by rw [h]; ring1

/-- Two nonpositive barycentric coefficients place the first original vertex
in the triangle of the query and the other two original vertices. -/
private theorem memberOfTwoNonpositive (a b c d : Canonical) (u v w : Rational)
    (positive : 0 < u) (hv : v ≤ 0) (hw : w ≤ 0) (sum : u + v + w = 1)
    (reading : Affine.affineCombinationThree u (point a) v (point b) w (point c) = point d) :
    LiesOnTriangle (point a) (point d) (point b) (point c) := by
  have nv : 0 ≤ -v := by simpa only [neg_zero] using Arithmetic.neg_le_neg_direct hv
  have nw : 0 ≤ -w := by simpa only [neg_zero] using Arithmetic.neg_le_neg_direct hw
  refine LiesOnTriangle.ofWeights _ _ _ _ (1 / u) (-v / u) (-w / u)
    (Field.div_nonneg_direct (by decide) positive.le)
    (Field.div_nonneg_direct nv positive.le) (Field.div_nonneg_direct nw positive.le) ?_ ?_
  · repeat rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = (1 - v - w) * u⁻¹ := by ring1
      _ = u * u⁻¹ := by rw [← sum]; ring1
      _ = 1 := Fraction.Field.mul_inv_cancel u positive.ne'
  · apply Point.ext
    · have h := congrArg Point.x reading
      change u * (point a).x + v * (point b).x + w * (point c).x = (point d).x at h
      dsimp only [Affine.affineCombinationThree]
      rw [← h]
      repeat rw [Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = (u * u⁻¹) * (point a).x := by ring1
        _ = _ := by rw [Fraction.Field.mul_inv_cancel u positive.ne']; ring1
    · have h := congrArg Point.y reading
      change u * (point a).y + v * (point b).y + w * (point c).y = (point d).y at h
      dsimp only [Affine.affineCombinationThree]
      rw [← h]
      repeat rw [Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = (u * u⁻¹) * (point a).y := by ring1
        _ = _ := by rw [Fraction.Field.mul_inv_cancel u positive.ne']; ring1

/-- Exchanging the two original diagonal pairs retains the same crossing. -/
private def swapDiagonals {a b c d : Canonical} (value : DiagonalCrossing a b c d) :
    DiagonalCrossing b a d c :=
  ⟨value.crossing, value.secondTime, value.firstTime, value.secondLower, value.secondUpper,
    value.firstLower, value.firstUpper, value.second_eq, value.first_eq⟩

/-- The remaining coefficient in a normalized triple is positive when the
other two are nonpositive. -/
private theorem positiveOfTwoNonpositive (u v w : Rational) (hv : v ≤ 0) (hw : w ≤ 0)
    (sum : u + v + w = 1) : 0 < u := by
  have nv : 0 ≤ -v := by simpa only [neg_zero] using Arithmetic.neg_le_neg_direct hv
  have nw : 0 ≤ -w := by simpa only [neg_zero] using Arithmetic.neg_le_neg_direct hw
  have h := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (show (0 : Rational) < 1 by decide) nv) nw
  have eq : 1 + -v + -w = u := by rw [← sum]; ring1
  exact h.trans_eq eq

/-- A supplied affine representation of the fourth point yields a four-point alternative.

The signed coefficients are classified constructively. Each membership or
crossing retains the original points, including zero coefficients and endpoints.
-/
theorem fourPoint_of_affine (a b c d : Canonical) (u v w : Rational)
    (sum : u + v + w = 1)
    (reading : Affine.affineCombinationThree u (point a) v (point b) w (point c) = point d) :
    LiesOnTriangle (point d) (point a) (point b) (point c) ∨
    LiesOnTriangle (point a) (point d) (point b) (point c) ∨
    LiesOnTriangle (point b) (point d) (point a) (point c) ∨
    LiesOnTriangle (point c) (point d) (point a) (point b) ∨
    Nonempty (DiagonalCrossing a b c d) ∨ Nonempty (DiagonalCrossing a b d c) ∨
    Nonempty (DiagonalCrossing a c b d) := by
  have readB : Affine.affineCombinationThree v (point b) u (point a) w (point c) = point d := by
    apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  have readC : Affine.affineCombinationThree w (point c) u (point a) v (point b) = point d := by
    apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  have sumB : v + u + w = 1 := by calc
    _ = u + v + w := by ring1
    _ = 1 := sum
  have sumC : w + u + v = 1 := by calc
    _ = u + v + w := by ring1
    _ = 1 := sum
  by_cases hu : 0 ≤ u
  · by_cases hv : 0 ≤ v
    · by_cases hw : 0 ≤ w
      · exact .inl (LiesOnTriangle.ofWeights _ _ _ _ u v w hu hv hw sum reading)
      · have wn : w ≤ 0 := (Arithmetic.lt_of_not_ge_direct hw).le
        exact .inr (.inr (.inr (.inr (.inr (.inr
          ⟨swapDiagonals (crossingOfNegativeFirst c a b d w u v wn hu hv sumC readC)⟩)))))
    · have vn : v ≤ 0 := (Arithmetic.lt_of_not_ge_direct hv).le
      by_cases hw : 0 ≤ w
      · exact .inr (.inr (.inr (.inr (.inl
          ⟨swapDiagonals (crossingOfNegativeFirst b a c d v u w vn hu hw sumB readB)⟩))))
      · have wn : w ≤ 0 := (Arithmetic.lt_of_not_ge_direct hw).le
        exact .inr (.inl (memberOfTwoNonpositive a b c d u v w
          (positiveOfTwoNonpositive u v w vn wn sum) vn wn sum reading))
  · have un : u ≤ 0 := (Arithmetic.lt_of_not_ge_direct hu).le
    by_cases hv : 0 ≤ v
    · by_cases hw : 0 ≤ w
      · exact .inr (.inr (.inr (.inr (.inr (.inl
          ⟨crossingOfNegativeFirst a b c d u v w un hv hw sum reading⟩)))))
      · have wn : w ≤ 0 := (Arithmetic.lt_of_not_ge_direct hw).le
        exact .inr (.inr (.inl (memberOfTwoNonpositive b a c d v u w
          (positiveOfTwoNonpositive v u w un wn sumB) un wn sumB readB)))
    · have vn : v ≤ 0 := (Arithmetic.lt_of_not_ge_direct hv).le
      by_cases hw : 0 ≤ w
      · exact .inr (.inr (.inr (.inl (memberOfTwoNonpositive c a b d w u v
          (positiveOfTwoNonpositive w u v un vn sumC) un vn sumC readC))))
      · have wn : w ≤ 0 := (Arithmetic.lt_of_not_ge_direct hw).le
        exact False.elim (hu (positiveOfTwoNonpositive u v w vn wn sum).le)

/-- A positively oriented rational triangle gives affine coordinates for any point. -/
private theorem affineOfPositiveArea (a b c d : Canonical)
    (positive : 0 < positionDeterminant (displacement (point c) (point a))
      (displacement (point c) (point b))) :
    ∃ u v w : Rational, u + v + w = 1 ∧
      Affine.affineCombinationThree u (point a) v (point b) w (point c) = point d := by
  let area := positionDeterminant (displacement (point c) (point a)) (displacement (point c) (point b))
  let direction := displacement (point c) (point d)
  let coordinates := LiesOnTriangle.cornerCoordinates (displacement (point c) (point a))
    (displacement (point c) (point b)) direction area
  have original : point d = ⟨(point c).x + 1 * direction.x, (point c).y + 1 * direction.y⟩ := by
    apply Point.ext <;> dsimp only [direction, displacement] <;> ring1
  have h := LiesOnTriangle.corner_ray_readback (point c) (point a) (point b) direction area
    positive rfl coordinates rfl 1 (point d) original
  refine ⟨coordinates.x, coordinates.y, 1 - coordinates.x - coordinates.y, by ring1, ?_⟩
  apply Eq.trans _ h
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- A nonzero original triangle area gives affine coordinates for any fourth point. -/
private theorem affineOfNonzeroArea (a b c d : Canonical)
    (nonzero : positionDeterminant (displacement (point c) (point a))
      (displacement (point c) (point b)) ≠ 0) :
    ∃ u v w : Rational, u + v + w = 1 ∧
      Affine.affineCombinationThree u (point a) v (point b) w (point c) = point d := by
  let area := positionDeterminant (displacement (point c) (point a)) (displacement (point c) (point b))
  by_cases positive : 0 < area
  · exact affineOfPositiveArea a b c d positive
  · have negative : area < 0 := by
      apply Arithmetic.lt_of_not_ge_direct
      intro nonnegative
      have nonpositive : area ≤ 0 := Arithmetic.le_of_not_gt_direct positive
      exact nonzero (Basic.le_antisymm area 0 nonpositive nonnegative)
    have swapped : 0 < positionDeterminant (displacement (point c) (point b))
        (displacement (point c) (point a)) := by
      have h := Arithmetic.neg_lt_neg_direct negative
      have equal : positionDeterminant (displacement (point c) (point b))
          (displacement (point c) (point a)) = -area := by
        dsimp only [area, positionDeterminant]
        ring1
      simpa only [neg_zero, ← equal] using h
    obtain ⟨v, u, w, sum, reading⟩ := affineOfPositiveArea b a c d swapped
    refine ⟨u, v, w, ?_, ?_⟩
    · exact (show u + v + w = v + u + w by ring1).trans sum
    · apply Eq.trans _ reading
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- A nonconstant coordinate and a vanishing cross product reconstruct the same
unbounded affine line parameter in both coordinates. -/
private theorem lineParameter (low high value lowOther highOther valueOther : Rational)
    (nonzero : high - low ≠ 0)
    (collinear : (valueOther - lowOther) * (high - low) =
      (value - low) * (highOther - lowOther)) :
    ∃ t : Rational, (1 - t) * low + t * high = value ∧
      (1 - t) * lowOther + t * highOther = valueOther := by
  let t := (value - low) / (high - low)
  have along : t * (high - low) = value - low :=
    Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
  have other : t * (highOther - lowOther) = valueOther - lowOther := by
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = (t * (high - low)) * (highOther - lowOther) := by ring1
      _ = (value - low) * (highOther - lowOther) := by rw [along]
      _ = (valueOther - lowOther) * (high - low) := collinear.symm
  refine ⟨t, ?_, ?_⟩
  · calc
      _ = low + t * (high - low) := by ring1
      _ = value := by rw [along]; ring1
  · calc
      _ = lowOther + t * (highOther - lowOther) := by ring1
      _ = valueOther := by rw [other]; ring1

/-- Three zero-area points with a distinct first pair have an exact affine
parameter on that original line, without requiring it to be bounded. -/
private theorem affineOnLine (a b c : Canonical) (distinct : a ≠ b)
    (zero : positionDeterminant (displacement (point c) (point a))
      (displacement (point c) (point b)) = 0) :
    ∃ t : Rational, Affine.affineCombination (1 - t) (point a) t (point b) = point c := by
  have cross : ((point c).y - (point a).y) * ((point b).x - (point a).x) =
      ((point c).x - (point a).x) * ((point b).y - (point a).y) := by
    have h := zero
    dsimp only [positionDeterminant, displacement] at h
    calc
      _ = (((point a).x - (point c).x) * ((point b).y - (point c).y) -
          ((point b).x - (point c).x) * ((point a).y - (point c).y)) +
          (((point c).x - (point a).x) * ((point b).y - (point a).y)) := by ring1
      _ = _ := by rw [h]; ring1
  by_cases xeq : (point a).x = (point b).x
  · have yne : (point b).y - (point a).y ≠ 0 := by
      intro h
      apply distinct
      apply Canonical.ext
      · exact xeq
      · change (point a).y = (point b).y
        calc
          _ = (point b).y - ((point b).y - (point a).y) := by ring1
          _ = _ := by rw [h]; ring1
    obtain ⟨t, yt, xt⟩ := lineParameter (point a).y (point b).y (point c).y
      (point a).x (point b).x (point c).x yne cross.symm
    refine ⟨t, ?_⟩
    apply Point.ext
    · exact xt
    · exact yt
  · have xne : (point b).x - (point a).x ≠ 0 := by
      intro h
      apply xeq
      calc
        (point a).x = (point b).x - ((point b).x - (point a).x) := by ring1
        _ = _ := by rw [h]; ring1
    obtain ⟨t, xt, yt⟩ := lineParameter (point a).x (point b).x (point c).x
      (point a).y (point b).y (point c).y xne cross
    refine ⟨t, ?_⟩
    apply Point.ext
    · exact xt
    · exact yt

/-- Exchange the first and third vertices of the same closed triangle. -/
private theorem swapFirstThird {p a b c : Point Rational} (h : LiesOnTriangle p a b c) :
    LiesOnTriangle p c b a := by
  obtain ⟨u, v, w, hu, hv, hw, sum, reading⟩ := h
  refine LiesOnTriangle.ofWeights _ _ _ _ w v u hw hv hu ?_ ?_
  · exact (show w + v + u = u + v + w by ring1).trans sum
  · apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- Four rational planar coordinates contain one original point in the closed
triangle of the other three, or two of the three original diagonal pairs meet.

Each crossing retains the actual common point and bounded parameters. The proof
includes coincident points, collinear triples and all boundary configurations.
-/
theorem fourPoint (a b c d : Canonical) :
    LiesOnTriangle (point d) (point a) (point b) (point c) ∨
    LiesOnTriangle (point a) (point d) (point b) (point c) ∨
    LiesOnTriangle (point b) (point d) (point a) (point c) ∨
    LiesOnTriangle (point c) (point d) (point a) (point b) ∨
    Nonempty (DiagonalCrossing a b c d) ∨ Nonempty (DiagonalCrossing a b d c) ∨
    Nonempty (DiagonalCrossing a c b d) := by
  by_cases nonzero : positionDeterminant (displacement (point c) (point a))
      (displacement (point c) (point b)) ≠ 0
  · obtain ⟨u, v, w, sum, reading⟩ := affineOfNonzeroArea a b c d nonzero
    exact fourPoint_of_affine a b c d u v w sum reading
  · have zero : positionDeterminant (displacement (point c) (point a))
        (displacement (point c) (point b)) = 0 := by
      by_cases h : positionDeterminant (displacement (point c) (point a))
          (displacement (point c) (point b)) = 0
      · exact h
      · exact False.elim (nonzero h)
    by_cases same : a = b
    · subst b
      apply Or.inr
      apply Or.inl
      apply LiesOnTriangle.ofWeights (point a) (point d) (point a) (point c)
        0 1 0 (by decide) (by decide) (by decide) (by ring1)
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
    · obtain ⟨t, line⟩ := affineOnLine a b c same zero
      have reading : Affine.affineCombinationThree (1 - t) (point a) t (point b) 0 (point d) = point c := by
        apply Eq.trans _ line
        apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1
      have h := fourPoint_of_affine a b d c (1 - t) t 0 (by ring1) reading
      rcases h with memberC | memberA | memberB | memberD | crossingOne | crossingTwo | crossingThree
      · exact .inr (.inr (.inr (.inl memberC.rotate.rotate)))
      · exact .inr (.inl (swapFirstThird memberA))
      · exact .inr (.inr (.inl (swapFirstThird memberB)))
      · exact .inl memberD.rotate
      · exact .inr (.inr (.inr (.inr (.inr (.inl crossingOne)))))
      · exact .inr (.inr (.inr (.inr (.inl crossingTwo))))
      · obtain ⟨value⟩ := crossingThree
        exact .inr (.inr (.inr (.inr (.inr (.inr ⟨value.reverseSecond⟩)))))

end Purelib.Geometry.Triangles.BoxRefinement
