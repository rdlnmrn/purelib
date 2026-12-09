module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Product
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.SlopeProduct
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Imaginary
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Antipodal
import Purelib.Data.Rat.Interval.Arithmetic.Positive
import Purelib.Approximation.Gaussian.Logarithm.Chart.Slope
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Sample
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Finite rational enclosures on the positive slope square. -/

namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic (sq_nonneg_direct add_le_add_right_direct mul_le_mul_of_nonneg_left_direct
  add_le_add_direct mul_le_mul_direct sub_nonneg_direct add_pos_of_pos_of_nonneg_direct mul_nonneg_direct
  le_of_sub_nonneg_direct le_of_sq_le_sq_direct)
open Interval (Bounds)
open Interval.Arithmetic (constant add sub scale mul floorAt dividePositive)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Approximation.Gaussian.Logarithm.Chart.Slope (linearStep linear_center)

private def divideAt (p q : Bounds) (f : Rational) (pos : 0 < f) : Bounds :=
  dividePositive p (floorAt q f) (pos.trans_le (Fraction.Order.Basic.le_max_left _ _))

private def squareBox (p : Bounds) : Bounds := floorAt (mul p p) 0

private def stepBox (h v : Bounds) : Bounds × Bounds :=
  let d := add (constant 4) (squareBox v)
  (divideAt (mul (scale 2 h) v) d 4 (by decide), divideAt (scale 4 h) d 4 (by decide))

private def slopeBox (x : Bounds) : Bounds × Bounds :=
  let h := scale (1 / 2) x
  let a := stepBox h h
  let b := stepBox h (add x h)
  (add b.1 a.1, add b.2 a.2)

private def errorBound (north : Bool) : Rational :=
  2 * (6 * (1 / 27) ^ 2 + 2 * ((1 / 27) ^ 2 + (if north then 1 / 128 else 0)))

private def payment (s t r k : Bounds) (north : Bool) : Bool :=
  let a := slopeBox s
  let b := slopeBox t
  let c := slopeBox k
  let radial := divideAt (scale 2 (sub r (constant 1))) (add r (constant 1)) 1 (by decide)
  let re := sub (add c.1 radial) (add a.1 b.1)
  let im := sub (add c.2 (constant (if north then 101 / 64 else 0))) (add a.2 b.2)
  decide (2 * (errorBound north + ((squareBox re).upper + (squareBox im).upper)) ≤ 1 / 4)

private theorem exact_mem (x : Rational) : (constant x).Contains x := ⟨le_rfl, le_rfl⟩

private theorem divideAt_mem {p q : Bounds} {x y f : Rational} (pos : 0 < f) (hy : f ≤ y)
    (px : p.Contains x) (qy : q.Contains y) : (divideAt p q f pos).Contains (x / y) :=
  Interval.Arithmetic.dividePositive_contains _ px (Interval.Arithmetic.floorAt_contains qy hy)

private theorem square_mem {p : Bounds} {x : Rational} (inside : p.Contains x) : (squareBox p).Contains (x ^ 2) := by
  apply Interval.Arithmetic.floorAt_contains _ (sq_nonneg_direct x)
  rw [pow_two]
  exact Interval.Arithmetic.mul_contains _ _ inside inside

private abbrev ContainsPoint (ranges : Bounds × Bounds) (value : Canonical) :=
  ranges.1.Contains value.re ∧ ranges.2.Contains value.im

private theorem step_mem {h v : Bounds} {x y : Rational} (hx : h.Contains x) (vy : v.Contains y) :
    ContainsPoint (stepBox h v) (linearStep x y) := by
  have safe : (4 : Rational) ≤ 4 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg_direct y)
  have den := Interval.Arithmetic.add_contains _ _ (exact_mem 4) (square_mem vy)
  exact ⟨divideAt_mem (by decide) safe
    (Interval.Arithmetic.mul_contains _ _ (Interval.Arithmetic.scale_contains 2 h hx) vy) den,
    divideAt_mem (by decide) safe (Interval.Arithmetic.scale_contains 4 h hx) den⟩

private theorem slope_mem {b : Bounds} {t : Rational} (ht : b.Contains t) :
    ContainsPoint (slopeBox b) (Reading.unitSlopeBall t).center := by
  let h := scale (1 / 2) b
  have half : h.Contains (t / 2) := by
    have eq : (1 / 2 : Rational) * t = t / 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct t 2, show (2 : Rational)⁻¹ = 1 / 2 by decide]
      exact Fraction.Field.mul_comm _ _
    rw [← eq]
    exact Interval.Arithmetic.scale_contains _ _ ht
  have first := step_mem half half
  have second := step_mem half (Interval.Arithmetic.add_contains _ _ ht half)
  change ContainsPoint _ _
  rw [show (Reading.unitSlopeBall t).center = _ from linear_center t]
  exact ⟨Interval.Arithmetic.add_contains _ _ second.1 first.1, Interval.Arithmetic.add_contains _ _ second.2 first.2⟩

private theorem radial_center (r : Rational) : (radialBall r).center = (⟨2 * (r - 1) / (r + 1), 0⟩ : Canonical) := by
  change Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Sample.outputFactor _ = _
  rw [Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Sample.outputFactor_eq]
  apply Purelib.Data.Gaussian.Basic.ext
  · change 2 * ((r - 1) / (r + 1)) - 0 * 0 = _
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change 2 * 0 + 0 * _ = 0
    ring1

private theorem product_radius (r k : Rational) (north : Bool) :
    (productBall r k north).radiusSq = errorBound north := by
  let d : Rational := (1 / 27) ^ 2
  let sl := 2 * (d + 2 * (d + 0))
  cases north with
  | false =>
    change 2 * (sl + 2 * (d + 0)) = 2 * (6 * d + 2 * (d + 0))
    dsimp only [sl]
    ring1
  | true =>
    change 2 * (sl + 2 * (d + 1 / 128)) = 2 * (6 * d + 2 * (d + 1 / 128))
    dsimp only [sl]
    ring1

private theorem phase_im (north : Bool) :
    ((if north then Reading.quarterBall else Purelib.Approximation.Gaussian.Enclosure.Ball.point 0).center).im =
      (if north then 101 / 64 else 0) := by cases north <;> rfl

private theorem payment_sound {sb tb rb kb : Bounds} {s t r k : Rational} (north : Bool)
    (hs : sb.Contains s) (ht : tb.Contains t) (hr : rb.Contains r) (hk : kb.Contains k) (positive : 0 ≤ r)
    (paid : payment sb tb rb kb north = true) :
    let a := (Reading.unitSlopeBall s).add (Reading.unitSlopeBall t)
    let b := productBall r k north
    2 * (b.radiusSq + Purelib.Data.Gaussian.Norm.Basic.normSq (b.center - a.center)) ≤ 1 / 4 := by
  intro a b
  let x := slopeBox sb
  let y := slopeBox tb
  let z := slopeBox kb
  let radial := divideAt (scale 2 (sub rb (constant 1))) (add rb (constant 1)) 1 (by decide)
  let re := sub (add z.1 radial) (add x.1 y.1)
  let im := sub (add z.2 (constant (if north then 101 / 64 else 0))) (add x.2 y.2)
  have radialMem : radial.Contains (2 * (r - 1) / (r + 1)) :=
    divideAt_mem (by decide) ((show (1 : Rational) = 0 + 1 by decide).trans_le
      (add_le_add_right_direct positive 1))
      (Interval.Arithmetic.scale_contains _ _ (Interval.Arithmetic.sub_contains hr (exact_mem 1)))
      (Interval.Arithmetic.add_contains _ _ hr (exact_mem 1))
  have real := Interval.Arithmetic.sub_contains (Interval.Arithmetic.add_contains _ _ (slope_mem hk).1 radialMem)
    (Interval.Arithmetic.add_contains _ _ (slope_mem hs).1 (slope_mem ht).1)
  have imag := Interval.Arithmetic.sub_contains
    (Interval.Arithmetic.add_contains _ _ (slope_mem hk).2 (exact_mem (if north then 101 / 64 else 0)))
    (Interval.Arithmetic.add_contains _ _ (slope_mem hs).2 (slope_mem ht).2)
  let u := (Reading.unitSlopeBall k).center
  let q := (Reading.unitSlopeBall s).center
  let v := (Reading.unitSlopeBall t).center
  have er : (b.center - a.center).re = u.re + (2 * (r - 1) / (r + 1)) - (q.re + v.re) := by
    change (u.re + ((radialBall r).center.re + _) - (q.re + v.re)) = _
    rw [radial_center]
    cases north <;> change u.re + (_ + 0) - _ = _ <;> ring1
  have ei : (b.center - a.center).im = u.im + (if north then 101 / 64 else 0) - (q.im + v.im) := by
    change (u.im + ((radialBall r).center.im + _) - (q.im + v.im)) = _
    rw [radial_center, phase_im]
    change u.im + (0 + _) - _ = _
    ring1
  have size : b.radiusSq = errorBound north := product_radius r k north
  have bound : 2 * (errorBound north + ((squareBox re).upper + (squareBox im).upper)) ≤ 1 / 4 := of_decide_eq_true paid
  change 2 * (b.radiusSq + ((b.center - a.center).re ^ 2 + (b.center - a.center).im ^ 2)) ≤ 1 / 4
  rw [size, er, ei]
  exact (mul_le_mul_of_nonneg_left_direct
    (add_le_add_direct le_rfl
      (add_le_add_direct (square_mem real).2 (square_mem imag).2)) (by decide)).trans bound

private def chartPaid (s t dominant transverse : Bounds) (north : Bool) : Bool :=
  let r := floorAt dominant (1 / 2)
  let k := divideAt (if north then scale (-1) transverse else transverse) r (1 / 2) (by decide)
  payment s t r k north

private def boxPaid (s t : Bounds) : Bool :=
  let re := sub (constant 1) (mul s t)
  let im := add s t
  decide (t.upper < s.lower) ||
    ((decide (re.upper < im.lower) || chartPaid s t re im false) &&
      (decide (im.upper < re.lower) || chartPaid s t im re true))

private def cover : Nat → Bounds → Bounds → Bool
  | 0, s, t => boxPaid s t
  | n + 1, s, t =>
    boxPaid s t || (cover n (Interval.Bisection.leftHalf s) (Interval.Bisection.leftHalf t) &&
      cover n (Interval.Bisection.leftHalf s) (Interval.Bisection.rightHalf t) &&
      cover n (Interval.Bisection.rightHalf s) (Interval.Bisection.leftHalf t) &&
      cover n (Interval.Bisection.rightHalf s) (Interval.Bisection.rightHalf t))

private theorem and_parts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem or_parts {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction

private theorem covered {s t : Rational} {sb tb : Bounds} (depth : Nat) (hs : sb.Contains s) (ht : tb.Contains t)
    (checked : cover depth sb tb = true) : ∃ a b : Bounds, a.Contains s ∧ b.Contains t ∧ boxPaid a b = true := by
  induction depth generalizing sb tb with
  | zero => exact ⟨sb, tb, hs, ht, checked⟩
  | succ n ih =>
    rcases or_parts checked with here | children
    · exact ⟨sb, tb, hs, ht, here⟩
    · have last := and_parts children
      have mid := and_parts last.1
      have first := and_parts mid.1
      rcases Interval.Bisection.inside_half hs with sl | sr <;> rcases Interval.Bisection.inside_half ht with tl | tr
      · exact ih sl tl first.1
      · exact ih sl tr first.2
      · exact ih sr tl mid.2
      · exact ih sr tr last.2

private def unitInterval : Bounds := ⟨0, 1, by decide⟩

private theorem square_paid : cover 5 unitInterval unitInterval = true := by decide +kernel

private abbrev Paid (s t r k : Rational) (north : Bool) :=
  let a := (Reading.unitSlopeBall s).add (Reading.unitSlopeBall t)
  let b := productBall r k north
  2 * (b.radiusSq + Purelib.Data.Gaussian.Norm.Basic.normSq (b.center - a.center)) ≤ 1 / 4

private theorem chart_paid_at {sb tb db nb : Bounds} {s t d n : Rational} (north : Bool)
    (ps : sb.Contains s) (pt : tb.Contains t) (pd : db.Contains d) (pn : nb.Contains n)
    (floor : 1 / 2 ≤ d) (checked : chartPaid sb tb db nb north = true) :
    Paid s t d ((if north then -n else n) / d) north := by
  let r := floorAt db (1 / 2)
  have pr := Interval.Arithmetic.floorAt_contains pd floor
  have hn : (if north then scale (-1) nb else nb).Contains (if north then -n else n) := by
    cases north with
    | false => exact pn
    | true =>
      have neg : (-1 : Rational) * n = -n := by ring1
      exact neg ▸ Interval.Arithmetic.scale_contains (-1) nb pn
  have pk := divideAt_mem (by decide : (0 : Rational) < 1 / 2) floor hn pr
  exact payment_sound north ps pt pr pk ((by decide : (0 : Rational) ≤ 1 / 2).trans floor) checked

private theorem square_estimate (s t : Rational) (hs : unitInterval.Contains s) (ht : unitInterval.Contains t)
    (hOrder : s ≤ t) (north : Bool) :
    let re := 1 - s * t
    let im := s + t
    let d := if north then im else re
    let n := if north then re else im
    n ≤ d → 1 / 2 ≤ d → Paid s t d ((if north then -n else n) / d) north := by
  intro re im d n ordered floor
  obtain ⟨sb, tb, ps, pt, checked⟩ := covered 5 hs ht square_paid
  have pr := Interval.Arithmetic.sub_contains (exact_mem 1) (Interval.Arithmetic.mul_contains sb tb ps pt)
  have pi := Interval.Arithmetic.add_contains sb tb ps pt
  have reject {a b : Bounds} {x y : Rational} (hx : a.Contains x) (hy : b.Contains y) (yx : y ≤ x)
      (excluded : decide (a.upper < b.lower) = true) : False :=
    (not_lt_of_ge yx) ((hx.2.trans_lt (of_decide_eq_true excluded)).trans_le hy.1)
  rcases or_parts checked with belowDiag | both
  · exact (reject pt ps hOrder belowDiag).elim
  cases north with
  | false =>
    rcases or_parts (and_parts both).1 with outside | inside
    · exact (reject pr pi ordered outside).elim
    · exact chart_paid_at false ps pt pr pi floor inside
  | true =>
    rcases or_parts (and_parts both).2 with outside | inside
    · exact (reject pi pr ordered outside).elim
    · exact chart_paid_at true ps pt pi pr floor inside

private theorem square_le {x y : Rational} (hx : 0 ≤ x) (hy : 0 ≤ y) (le : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [pow_two, pow_two]
  exact mul_le_mul_direct le le hx hy

private theorem dominant_floor {x y d : Rational} (sum : 1 ≤ x + y) (left : x ≤ d) (right : y ≤ d) : 1 / 2 ≤ d := by
  have twice := mul_le_mul_of_nonneg_left_direct (sum.trans (add_le_add_direct left right))
    (by decide : (0 : Rational) ≤ 1 / 2)
  have half : (1 / 2 : Rational) * (d + d) = d := by
    calc
      _ = ((1 / 2 : Rational) + 1 / 2) * d := by ring1
      _ = d := by rw [show (1 / 2 : Rational) + 1 / 2 = 1 by decide, Fraction.Field.one_mul]
  exact (show (1 / 2 : Rational) = (1 / 2) * 1 by decide).trans_le (twice.trans_eq half)

private def positive_slopes (s t : Rational) (hs : unitInterval.Contains s) (ht : unitInterval.Contains t)
    (hOrder : s ≤ t) :
    SlopeLaw s t := by
  let a : Canonical := ⟨1, s⟩
  let b : Canonical := ⟨1, t⟩
  have nz (x : Rational) : (⟨1, x⟩ : Canonical) ≠ 0 :=
    fun h => (by decide : (1 : Rational) ≠ 0) (congrArg Basic.re h)
  by_cases ns : s = 0
  · exact of_real_left (nz s) (nz t) ns
  by_cases nt : t = 0
  · exact (of_real_left (nz t) (nz s) nt).comm
  let z := a * b
  have re : z.re = 1 - s * t := by change 1 * 1 - _ = _; ring1
  have im : z.im = s + t := by change 1 * t + s * 1 = _; ring1
  by_cases zero : z.re = 0
  · exact of_axis_product (nz s) (nz t) (Or.inr zero)
  have re0 : 0 < z.re := by
    apply LE.le.lt_of_ne _ (Ne.symm zero)
    rw [re]
    exact sub_nonneg_direct ((mul_le_mul_direct hs.2 ht.2 ht.1 (by decide)).trans_eq
      (by decide : (1 : Rational) * 1 = 1))
  have im0 : 0 < z.im := im.symm ▸ add_pos_of_pos_of_nonneg_direct (hs.1.lt_of_ne (Ne.symm ns)) ht.1
  have re2 : z.re ≤ 2 := by
    rw [re]
    have product := mul_nonneg_direct hs.1 ht.1
    have upper : 1 - s * t ≤ 1 := le_of_sub_nonneg_direct
      (product.trans_eq (show s * t = 1 - (1 - s * t) by ring1))
    exact upper.trans (by decide)
  have im2 : z.im ≤ 2 := im.trans_le ((add_le_add_direct hs.2 ht.2).trans_eq (by decide : (1 : Rational) + 1 = 2))
  have combined : 1 ≤ z.re + z.im := by
    have ps : s * t ≤ s := (mul_le_mul_of_nonneg_left_direct ht.2 hs.1).trans_eq (show s * 1 = s by ring1)
    have nonneg := add_le_add_direct (sub_nonneg_direct ps) ht.1
    rw [re, im]
    apply le_of_sub_nonneg_direct
    exact (show (0 : Rational) = 0 + 0 by decide).trans_le (nonneg.trans_eq (by ring1))
  have sheet : RayCocycle.rayCocycle a b = 0 := by
    unfold RayCocycle.rayCocycle
    rw [(RayCocycle.rayRegion_eq_upper_iff a).mpr (Or.inl (hs.1.lt_of_ne (Ne.symm ns))),
      (RayCocycle.rayRegion_eq_upper_iff b).mpr (Or.inl (ht.1.lt_of_ne (Ne.symm nt))),
      (RayCocycle.rayRegion_eq_upper_iff (a * b)).mpr (Or.inl im0)]
  let c := coordinates z (Canonical.mul_ne_zero (nz s) (nz t))
  have bs : s ^ 2 ≤ 1 := (square_le hs.1 (by decide) hs.2).trans_eq (by decide : (1 : Rational) ^ 2 = 1)
  have bt : t ^ 2 ≤ 1 := (square_le ht.1 (by decide) ht.2).trans_eq (by decide : (1 : Rational) ^ 2 = 1)
  if hor : z.im ^ 2 ≤ z.re ^ 2 then
    have order := le_of_sq_le_sq_direct re0.le hor
    have floor := dominant_floor combined le_rfl order
    have radius : c.radius = z.re := by rw [coordinates_radius, ite_eq_left hor, ite_eq_left re0]
    have slope : c.slope = z.im / z.re := by rw [coordinates_slope, ite_eq_left hor]
    apply of_slope_balls s t bs bt false
    · rw [coordinates_axis, ite_eq_left hor, ite_eq_left re0]
      rfl
    · exact radius ▸ floor
    · exact radius ▸ re2
    · exact sheet
    · change Paid s t c.radius c.slope false
      rw [slope, radius, re, im]
      exact square_estimate s t hs ht hOrder false (im ▸ re ▸ order) (re ▸ floor)
  else
    have order : z.re ≤ z.im := le_of_not_gt (fun bad => hor (square_le im0.le re0.le bad.le))
    have floor := dominant_floor combined order le_rfl
    have radius : c.radius = z.im := by rw [coordinates_radius, ite_eq_right hor, ite_eq_left im0]
    have slope : c.slope = -(z.re / z.im) := by rw [coordinates_slope, ite_eq_right hor]
    apply of_slope_balls s t bs bt true
    · rw [coordinates_axis, ite_eq_right hor, ite_eq_left im0]
      rfl
    · exact radius ▸ floor
    · exact radius ▸ im2
    · exact sheet
    · change Paid s t c.radius c.slope true
      have sign : -(z.re / z.im) = (-z.re) / z.im := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [slope, sign, radius, re, im]
      exact square_estimate s t hs ht hOrder true (im ▸ re ▸ order) (im ▸ floor)

/-- Every pair of nonzero Gaussian rationals satisfies the signed finite-prefix principal logarithm product law.

The exact ray cocycle selects the full turn. Rational scaling, reflection and cancellation reduce the comparison
to positive slopes, where a finite subdivision certifies the original CCL chart readings. -/
public def multiplication {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) : ProductLaw u v hu hv :=
  of_ordered_slopes hu hv fun s t hs order ht => positive_slopes s t ⟨hs, order.trans ht⟩ ⟨hs.trans order, ht⟩ order

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
