module

public import Purelib.Geometry.Rational.Affine
public import Purelib.Data.Gaussian.Norm.Basic
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Interval.Gap
import Purelib.Tactic.Ring

/-! # Exact point clearance on a rational affine segment -/

namespace Purelib.Geometry.Rational.Affine.Segment

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

set_option genInjectivity false in
/-- A minimizing parameter and its exact squared distance to the excluded point.

The lower bound holds on the whole closed rational unit interval, including
both endpoints. The original segment can be stationary or have any direction.
-/
public structure ClosestPoint (start finish excluded : Canonical) where
  /-- The original affine parameter of the closest point. -/
  parameter : Rational
  /-- The parameter is in the closed unit interval. -/
  inside : 0 ≤ parameter ∧ parameter ≤ 1
  /-- The retained minimum squared distance. -/
  distanceSq : Rational
  /-- The squared distance is attained at the retained parameter. -/
  distanceSq_eq : distanceSq = normSq (line start (finish - start) parameter - excluded)
  /-- Every point on the original closed segment satisfies the same lower bound. -/
  lower : ∀ t : Rational, 0 ≤ t → t ≤ 1 →
    distanceSq ≤ normSq (line start (finish - start) t - excluded)

constructive_injectivity ClosestPoint

/-- Multiplication by the conjugate direction puts the displacement on a horizontal line. -/
private theorem aligned (start finish excluded : Canonical) (t : Rational) :
    Basic.conj (finish - start) * (line start (finish - start) t - excluded) =
      Basic.conj (finish - start) * (start - excluded) +
        ⟨t * normSq (finish - start), 0⟩ := by
  have distribute : ∀ a d e : Canonical,
      Basic.conj d * (a + Cast.Path.ofCoordinate t * d - e) =
        Basic.conj d * (a - e) + ⟨t * normSq d, 0⟩ := by
    intro a d e
    apply Basic.ext <;>
      simp only [Basic.conj, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
        Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im, Norm.Basic.normSq] <;>
      ring1
  exact distribute start (finish - start) excluded

/-- A directed real interval attains its squared interval-gap bound. -/
private def closestReading (bounds : Interval.Bounds) :
    {x : Rational // bounds.Contains x ∧ x ^ 2 = Interval.Gap.gap bounds ^ 2} :=
  if lower : 0 ≤ bounds.lower then
    ⟨bounds.lower, ⟨le_rfl, bounds.valid⟩, by rw [Interval.Gap.gap, ite_eq_left lower]⟩
  else if upper : bounds.upper ≤ 0 then
    ⟨bounds.upper, ⟨bounds.valid, le_rfl⟩, by
      rw [Interval.Gap.gap, ite_eq_right lower, ite_eq_left upper]
      ring1⟩
  else
    ⟨0, ⟨(Arithmetic.lt_of_not_ge_direct lower).le, (Arithmetic.lt_of_not_ge_direct upper).le⟩,
      by rw [Interval.Gap.gap, ite_eq_right lower, ite_eq_right upper]⟩

/-- Compute the closest point by clipping in the horizontal direction of the original segment.

The nonstationary branch multiplies the displacement by the conjugate
direction. Its imaginary coordinate is constant, and its real coordinate
traverses one directed rational interval. An exact scalar interpolation
returns the minimizing parameter in the original segment. The stationary
branch uses parameter zero and does not divide.
-/
public def closestPoint (start finish excluded : Canonical) : ClosestPoint start finish excluded := by
  by_cases stationary : finish = start
  · refine ⟨0, ⟨le_rfl, by decide⟩, normSq (start - excluded), ?_, ?_⟩
    · rw [line_zero]
    · intro t _ _
      rw [stationary, line_self]
  · let direction := finish - start
    let ray := Basic.conj direction
    let origin := ray * (start - excluded)
    let scale := normSq direction
    let left := origin.re
    let right := left + scale
    have direction_ne : direction ≠ 0 := by
      intro zero
      apply stationary
      calc
        finish = (finish - start) + start := by ring1
        _ = start := by change direction + start = start; rw [zero, Basic.zero_add]
    have positive : 0 < scale := Norm.Basic.normSq_pos direction_ne
    have right_sub : right - left = scale := by change left + scale - left = scale; ring1
    have ordered : left ≤ right := Arithmetic.le_of_sub_nonneg_direct (right_sub.symm ▸ positive.le)
    let bounds : Interval.Bounds := ⟨left, right, ordered⟩
    let closest := closestReading bounds
    have between : min left right ≤ closest.val ∧ closest.val ≤ max left right :=
      (Interval.ConvexCombination.between_endpoints_iff left right closest.val).mpr (.inl closest.property.1)
    let parameter := Interval.ConvexCombination.segmentParameter left right closest.val
    have inside : 0 ≤ parameter ∧ parameter ≤ 1 :=
      Interval.ConvexCombination.segmentParameter_bounds left right closest.val between
    have selected : left + parameter * scale = closest.val := by
      have interpolated := Interval.ConvexCombination.segmentParameter_interpolates left right closest.val between
      rw [right_sub] at interpolated
      exact interpolated
    let value := normSq (line start direction parameter - excluded)
    refine ⟨parameter, inside, value, rfl, ?_⟩
    intro t fromZero toOne
    have tBetween : bounds.Contains (left + t * scale) := by
      have covered := Box.coordinate_between
        (lower := left) (upper := right) (first := left) (last := right)
        ⟨le_rfl, ordered⟩ ⟨ordered, le_rfl⟩ ⟨fromZero, toOne⟩
      rw [right_sub] at covered
      exact covered
    have square : closest.val ^ 2 ≤ (left + t * scale) ^ 2 :=
      closest.property.2.trans_le (Interval.Gap.gap_sq_le bounds tBetween)
    have scaled (u : Rational) :
        normSq (line start direction u - excluded) * scale =
          (left + u * scale) ^ 2 + origin.im ^ 2 := by
      calc
        _ = normSq (ray * (line start direction u - excluded)) := by
          rw [Norm.Basic.normSq_mul, Norm.Basic.normSq_conj, Purelib.Data.Rat.Fraction.mul_comm]
        _ = _ := by
          rw [show ray * (line start direction u - excluded) = origin + ⟨u * scale, 0⟩ from
            aligned start finish excluded u]
          change (left + u * scale) ^ 2 + (origin.im + 0) ^ 2 = _
          ring1
    apply Arithmetic.le_of_mul_le_mul_right_direct _ positive
    rw [show value * scale = (left + parameter * scale) ^ 2 + origin.im ^ 2 from scaled parameter,
      scaled t, selected]
    exact Arithmetic.add_le_add_right_direct square _

/-- Whole-interval avoidance of the given point on the original affine segment. -/
@[expose] public def Avoids (start finish excluded : Canonical) : Prop :=
  ∀ t : Rational, 0 ≤ t → t ≤ 1 → line start (finish - start) t ≠ excluded

/-- Any linear functional constant along an affine segment and distinct from its value at
`excluded` certifies whole-interval avoidance. -/
public theorem Avoids.ofLinear {start finish excluded : Canonical} (a b : Rational)
    (const_eq : a * (finish.re - start.re) + b * (finish.im - start.im) = 0)
    (neq : a * start.re + b * start.im ≠ a * excluded.re + b * excluded.im) :
    Avoids start finish excluded := by
  intro time _ _ hits
  have hre := congrArg Canonical.re hits
  have him := congrArg Canonical.im hits
  change start.re + (time * (finish.re - start.re) - 0 * (finish.im - start.im)) = excluded.re at hre
  change start.im + (time * (finish.im - start.im) + 0 * (finish.re - start.re)) = excluded.im at him
  apply neq
  calc
    a * start.re + b * start.im
      = a * start.re + b * start.im +
          time * (a * (finish.re - start.re) + b * (finish.im - start.im)) := by
            rw [const_eq]; ring1
    _ = a * (start.re + (time * (finish.re - start.re) - 0 * (finish.im - start.im))) +
          b * (start.im + (time * (finish.im - start.im) + 0 * (finish.re - start.re))) := by
            ring1
    _ = a * excluded.re + b * excluded.im := by rw [hre, him]

/-- An affine segment with constant imaginary part distinct from `excluded.im` avoids `excluded`. -/
public theorem Avoids.ofConstIm {start finish excluded : Canonical}
    (imEq : finish.im = start.im) (imNe : start.im ≠ excluded.im) :
    Avoids start finish excluded :=
  Avoids.ofLinear 0 1 (by rw [imEq]; ring1) (by
    intro h
    apply imNe
    calc
      start.im = 0 * start.re + 1 * start.im := by ring1
      _ = 0 * excluded.re + 1 * excluded.im := h
      _ = excluded.im := by ring1)

/-- An affine segment with constant real part distinct from `excluded.re` avoids `excluded`. -/
public theorem Avoids.ofConstRe {start finish excluded : Canonical}
    (reEq : finish.re = start.re) (reNe : start.re ≠ excluded.re) :
    Avoids start finish excluded :=
  Avoids.ofLinear 1 0 (by rw [reEq]; ring1) (by
    intro h
    apply reNe
    calc
      start.re = 1 * start.re + 0 * start.im := by ring1
      _ = 1 * excluded.re + 0 * excluded.im := h
      _ = excluded.re := by ring1)

/-- A positive exact minimum clearance for the given affine segment. -/
@[expose] public def Clearance (start finish excluded : Canonical) : Type :=
  {nearest : ClosestPoint start finish excluded // 0 < nearest.distanceSq}

/-- A point collision at a retained parameter of the same original affine segment. -/
@[expose] public def Collision (start finish excluded : Canonical) : Type :=
  {t : Rational // 0 ≤ t ∧ t ≤ 1 ∧ line start (finish - start) t = excluded}

/-- Positive clearance excludes the point at every closed unit parameter. -/
public theorem Clearance.avoids {start finish excluded : Canonical}
    (clear : Clearance start finish excluded) : Avoids start finish excluded := by
  intro t fromZero toOne hits
  have lower := clear.val.lower t fromZero toOne
  rw [hits, Basic.sub_self, Norm.Basic.normSq_zero] at lower
  exact clear.property.2 lower

/-- The retained collision refutes whole-interval avoidance. -/
public theorem Collision.not_avoids {start finish excluded : Canonical}
    (hit : Collision start finish excluded) : ¬ Avoids start finish excluded :=
  fun avoids => avoids hit.val hit.property.1 hit.property.2.1 hit.property.2.2

/-- Decide exact whole-segment clearance, retaining either its minimum or a collision.

One minimizing parameter and distance are computed and reused. Failure
exhibits the rational parameter and exact hit, not merely a failed bound.
-/
public def checkClearance (start finish excluded : Canonical) :
    Sum (Clearance start finish excluded) (Collision start finish excluded) := by
  let nearest := closestPoint start finish excluded
  let point := line start (finish - start) nearest.parameter
  if zero : nearest.distanceSq = 0 then
    have displacement : point - excluded = 0 :=
      Norm.Basic.normSq_eq_zero.mp (nearest.distanceSq_eq.symm.trans zero)
    have hits : point = excluded := by
      calc
        point = (point - excluded) + excluded := by ring1
        _ = excluded := by rw [displacement, Basic.zero_add]
    exact .inr ⟨nearest.parameter, nearest.inside.1, nearest.inside.2, hits⟩
  else
    have nonnegative : 0 ≤ nearest.distanceSq :=
      (Norm.Basic.normSq_nonneg (point - excluded)).trans_eq nearest.distanceSq_eq.symm
    exact .inl ⟨nearest, ⟨nonnegative, fun lower =>
      zero (Purelib.Data.Rat.Fraction.Order.Basic.le_antisymm _ _ lower nonnegative)⟩⟩

namespace Clearance

/-- Intrinsic avoidance computes a positive bound without requiring a successful search. -/
public def ofAvoidance {start finish excluded : Canonical} (avoids : Avoids start finish excluded) :
    Clearance start finish excluded :=
  match checkClearance start finish excluded with
  | .inl clear => clear
  | .inr hit => False.elim (hit.not_avoids avoids)

end Clearance

end Purelib.Geometry.Rational.Affine.Segment
