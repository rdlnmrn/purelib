module

public import Purelib.Geometry.Plane.Metric.Turning.Axis
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Rational clocks for independent positive rescaling of two corner rays -/

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

namespace CornerClock

/-- The positive affine scale of the two original normalized ray weights. -/
@[expose] public def denominator (initial terminal time : Rational) : Rational :=
  initial * (1 - time) + terminal * time

/-- The exact clock on the unscaled connector selected by the positive rescaled rays. -/
@[expose] public def value (initial terminal time : Rational) : Rational :=
  terminal * time / denominator initial terminal time

/-- The derivative of the same fractional rational clock. -/
@[expose] public def speed (initial terminal time : Rational) : Rational :=
  initial * terminal / denominator initial terminal time ^ 2

/-- A shared lower bound on the two positive endpoint scales bounds the whole original clock denominator. -/
public theorem denominator_floor {initial terminal floor time : Rational}
    (firstFloor : floor ≤ initial) (lastFloor : floor ≤ terminal) (before : 0 ≤ time) (after : time ≤ 1) :
    floor ≤ denominator initial terminal time := by
  have complement := Arithmetic.sub_nonneg_direct after
  calc
    floor = floor * (1 - time) + floor * time := by ring1
    _ ≤ denominator initial terminal time := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct firstFloor complement)
      (Arithmetic.mul_le_mul_of_nonneg_right_direct lastFloor before)

/-- The exact original endpoints of the fractional clock are zero and one. -/
public theorem endpoints {initial terminal : Rational} (terminalNonzero : terminal ≠ 0) :
    value initial terminal 0 = 0 ∧ value initial terminal 1 = 1 := by
  unfold value denominator
  rw [show terminal * 0 = 0 by ring1, show initial * (1 - 1) + terminal * 1 = terminal by ring1,
    show terminal * 1 = terminal by ring1]
  exact ⟨Fraction.Field.zero_div_direct _, Fraction.Field.mul_inv_cancel terminal terminalNonzero⟩

/-- The exact difference across an original tag interval is its length times the two positive reciprocals. -/
private theorem step_eq {initial terminal first last : Rational}
    (firstNonzero : denominator initial terminal first ≠ 0)
    (lastNonzero : denominator initial terminal last ≠ 0) :
    value initial terminal last - value initial terminal first =
      initial * terminal * (last - first) /
        (denominator initial terminal last * denominator initial terminal first) := by
  unfold value
  rw [Fraction.Field.div_sub_div_direct _ _ _ _ lastNonzero firstNonzero]
  apply congrArg (fun numerator : Rational => numerator /
    (denominator initial terminal last * denominator initial terminal first))
  unfold denominator
  ring1

/-- The actual mapped cell runs forward, with a width bounded by its two endpoint scales and the common floor. -/
public theorem step_bounds {initial terminal floor first last : Rational}
    (positive : 0 < floor) (firstFloor : floor ≤ initial) (lastFloor : floor ≤ terminal)
    (firstBefore : 0 ≤ first) (firstAfter : first ≤ 1) (lastBefore : 0 ≤ last) (lastAfter : last ≤ 1)
    (ordered : first ≤ last) :
    0 ≤ value initial terminal last - value initial terminal first ∧
      value initial terminal last - value initial terminal first ≤
        (initial * terminal / floor ^ 2) * (last - first) := by
  let left := denominator initial terminal first
  let right := denominator initial terminal last
  let width := last - first
  have leftFloor : floor ≤ left := denominator_floor firstFloor lastFloor firstBefore firstAfter
  have rightFloor : floor ≤ right := denominator_floor firstFloor lastFloor lastBefore lastAfter
  have leftPos := positive.trans_le leftFloor
  have rightPos := positive.trans_le rightFloor
  have determinant := Arithmetic.mul_pos_direct (positive.trans_le firstFloor) (positive.trans_le lastFloor)
  have widthNonnegative := Arithmetic.sub_nonneg_direct ordered
  have numeratorNonnegative := Arithmetic.mul_nonneg_direct determinant.le widthNonnegative
  have both := Arithmetic.mul_pos_direct rightPos leftPos
  have floorSq := Arithmetic.exact_rational_sq_pos positive.ne'
  have floorBound : floor ^ 2 ≤ right * left :=
    (show floor ^ 2 = floor * floor by ring1).trans_le
      (Arithmetic.mul_le_mul_direct rightFloor leftFloor positive.le rightPos.le)
  rw [step_eq leftPos.ne' rightPos.ne']
  refine ⟨Field.div_nonneg_direct numeratorNonnegative both.le, ?_⟩
  have result := Field.div_le_div_of_nonneg_left_direct numeratorNonnegative floorSq floorBound
  refine result.trans_eq ?_
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The mapped clock's exact variation beyond its tag derivative is quadratic in the tag displacement. -/
public theorem step_remainder {initial terminal floor first last : Rational}
    (positive : 0 < floor) (firstFloor : floor ≤ initial) (lastFloor : floor ≤ terminal)
    (firstBefore : 0 ≤ first) (firstAfter : first ≤ 1) (lastBefore : 0 ≤ last) (lastAfter : last ≤ 1) :
    Fraction.abs (value initial terminal last - value initial terminal first -
      speed initial terminal first * (last - first)) ≤
        (initial * terminal * Fraction.abs (initial - terminal) * (floor⁻¹) ^ 3) * (last - first) ^ 2 := by
  let a := denominator initial terminal first
  let b := denominator initial terminal last
  let u := a⁻¹
  let v := b⁻¹
  let h := last - first
  let det := initial * terminal
  have aFloor : floor ≤ a := denominator_floor firstFloor lastFloor firstBefore firstAfter
  have bFloor : floor ≤ b := denominator_floor firstFloor lastFloor lastBefore lastAfter
  have aPos := positive.trans_le aFloor
  have bPos := positive.trans_le bFloor
  have ainv : a * u = 1 := Fraction.Field.mul_inv_cancel _ aPos.ne'
  have binv : b * v = 1 := Fraction.Field.mul_inv_cancel _ bPos.ne'
  have gap : a - b = (initial - terminal) * h := by
    dsimp only [a, b, denominator, h]
    ring1
  have reciprocal : v - u = (initial - terminal) * h * (u * v) := by
    rw [← gap]
    calc
      _ = (a * u) * v - (b * v) * u := by
        rw [ainv, binv, Fraction.Field.one_mul, Fraction.Field.one_mul]
      _ = _ := by ring1
  rw [step_eq aPos.ne' bPos.ne']
  change Fraction.abs (det * h / (b * a) - det / a ^ 2 * h) ≤ _
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.inv_mul_direct, Fraction.Field.inv_pow_direct]
  change Fraction.abs (det * h * (v * u) - det * u ^ 2 * h) ≤ _
  rw [show det * h * (v * u) - det * u ^ 2 * h = det * h * u * (v - u) by ring1, reciprocal]
  rw [show det * h * u * ((initial - terminal) * h * (u * v)) =
    (det * (initial - terminal)) * (u ^ 2 * v) * h ^ 2 by ring1,
    abs_mul_direct, abs_mul_direct, abs_mul_direct]
  have uNonnegative := (Field.inv_pos_direct aPos).le
  have vNonnegative := (Field.inv_pos_direct bPos).le
  have detNonnegative := (Arithmetic.mul_pos_direct (positive.trans_le firstFloor)
    (positive.trans_le lastFloor)).le
  rw [abs_of_nonnegative detNonnegative,
    abs_of_nonnegative (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct u) vNonnegative),
    abs_of_nonnegative (Arithmetic.sq_nonneg_direct h)]
  have uLe := Field.inv_le_inv_of_pos_direct positive aFloor
  have vLe := Field.inv_le_inv_of_pos_direct positive bFloor
  have uv := Arithmetic.mul_le_mul_direct (Arithmetic.pow_le_pow_direct uNonnegative uLe 2) vLe vNonnegative
    (Arithmetic.sq_nonneg_direct (floor⁻¹))
  have powered : u ^ 2 * v ≤ (floor⁻¹) ^ 3 := uv.trans_eq (by ring1)
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct powered
      (Arithmetic.mul_nonneg_direct detNonnegative (Arithmetic.abs_nonneg_direct _)))
    (Arithmetic.sq_nonneg_direct h)

/-- The two independent positive ray scales preserve the turning law with their actual projective clock.

The ray is multiplied by the positive affine denominator. Its quadrance
therefore gains the denominator squared, while the alternating product
gains the product of the two original endpoint scales.
-/
public theorem affineTurningForm_eq (form : Gram Rational) (first last : Point Rational)
    {initial terminal floor time : Rational}
    (positive : 0 < floor) (firstFloor : floor ≤ initial) (lastFloor : floor ≤ terminal)
    (before : 0 ≤ time) (after : time ≤ 1) :
    form.affineTurningForm ⟨initial * first.x, initial * first.y⟩
      ⟨terminal * last.x, terminal * last.y⟩ time =
        speed initial terminal time * form.affineTurningForm first last (value initial terminal time) := by
  let d := denominator initial terminal time
  let t := value initial terminal time
  let p := affineCombination (1 - t) first t last
  let u : Point Rational := ⟨initial * first.x, initial * first.y⟩
  let v : Point Rational := ⟨terminal * last.x, terminal * last.y⟩
  let r := affineCombination (1 - time) u time v
  have dPos : 0 < d := positive.trans_le (denominator_floor firstFloor lastFloor before after)
  have clock : t * d = terminal * time := Fraction.Field.div_mul_cancel_of_ne _ _ dPos.ne'
  have ray : r = ⟨d * p.x, d * p.y⟩ := by
    have coordinate (a b : Rational) :
        (1 - time) * (initial * a) + time * (terminal * b) = d * ((1 - t) * a + t * b) := by
      symm
      calc
        _ = d * a - (t * d) * a + (t * d) * b := by ring1
        _ = _ := by rw [clock]; dsimp only [d, denominator]; ring1
    exact Point.ext (coordinate first.x last.x) (coordinate first.y last.y)
  have quadrance : form.quadrance r = d ^ 2 * form.quadrance p := by
    rw [ray, form.quadrance_scale]
  have firstDet : positionDeterminant r ⟨v.x - u.x, v.y - u.y⟩ =
      (initial * terminal) * positionDeterminant first last := by
    dsimp only [positionDeterminant, r, u, v, affineCombination]
    ring1
  have lastDet : positionDeterminant p ⟨last.x - first.x, last.y - first.y⟩ =
      positionDeterminant first last := by
    dsimp only [positionDeterminant, p, affineCombination]
    ring1
  change positionDeterminant r ⟨v.x - u.x, v.y - u.y⟩ / form.quadrance r =
      (initial * terminal / d ^ 2) * (positionDeterminant p ⟨last.x - first.x, last.y - first.y⟩ /
        form.quadrance p)
  rw [quadrance, firstDet, lastDet]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  ring1

end CornerClock

end Purelib.Geometry.Plane.Metric.Gram
