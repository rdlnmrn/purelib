module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.ArcChord
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Same-ray intersection with an original cap chord

The scalar factor is expressed in the original quarter-circle parameter. Its
bounds use the exact endpoint-distance factorization.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RayChord

open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat

/-- The numerator of the same-ray radial factor. -/
@[expose] def numerator (c t d : Rational) : Rational := c * d * (1 + t ^ 2)

/-- The denominator of the same-ray radial factor. -/
@[expose] def denominator (c t d : Rational) : Rational :=
  t * (c + d - (1 - c * d) * t)

/-- The radial factor from the original arc point to the same-ray chord point. -/
@[expose] def factor (c t d : Rational) : Rational := numerator c t d / denominator c t d

/-- The radial deficit factors as the product of the two endpoint distances. -/
theorem denominator_sub_numerator (c t d : Rational) :
    denominator c t d - numerator c t d = (t - c) * (d - t) := by
  dsimp only [denominator, numerator]
  ring1

/-- Positive endpoint parameters give a positive radial numerator. -/
theorem numerator_pos (c t d : Rational) (cPositive : 0 < c) (dPositive : 0 < d) :
    0 < numerator c t d := by
  have square := Order.Arithmetic.sq_nonneg_direct t
  have one : (0 : Rational) < 1 := by decide
  have pos : 0 < 1 + t ^ 2 := Order.Arithmetic.add_pos_of_pos_of_nonneg_direct one square
  exact Order.Arithmetic.mul_pos_direct (Order.Arithmetic.mul_pos_direct cPositive dPositive) pos

/-- Between positive endpoints, the radial denominator is positive and dominates its numerator. -/
theorem denominator_bounds (c t d : Rational) (cPositive : 0 < c)
    (ct : c ≤ t) (td : t ≤ d) :
    0 < denominator c t d ∧ numerator c t d ≤ denominator c t d := by
  have dPositive := cPositive.trans_le (ct.trans td)
  have difference : 0 ≤ denominator c t d - numerator c t d := by
    rewrite [denominator_sub_numerator]
    exact Order.Arithmetic.mul_nonneg_direct (Order.Arithmetic.sub_nonneg_direct ct)
      (Order.Arithmetic.sub_nonneg_direct td)
  have bound := Order.Arithmetic.le_of_sub_nonneg_direct difference
  exact ⟨(numerator_pos c t d cPositive dPositive).trans_le bound, bound⟩

/-- The same-ray factor lies in the unit interval for every point between positive endpoints. -/
theorem factor_bounds (c t d : Rational) (cPositive : 0 < c)
    (ct : c ≤ t) (td : t ≤ d) : 0 ≤ factor c t d ∧ factor c t d ≤ 1 := by
  have bounds := denominator_bounds c t d cPositive ct td
  constructor
  · exact Order.Field.div_nonneg_direct (numerator_pos c t d cPositive
      (cPositive.trans_le (ct.trans td))).le bounds.1.le
  · apply (Order.Field.div_le_iff_pos bounds.1).mpr
    exact bounds.2.trans_eq (by ring1)

/-- The second endpoint's weight in the same-ray chord intersection. -/
@[expose] def chordWeight (c t d : Rational) : Rational :=
  (c * (t - c) * (1 + d ^ 2)) / ((d - c) * (c + d - (1 - c * d) * t))

/-- The chord-weight denominator exceeds its numerator by the complementary endpoint term. -/
theorem chord_weight_deficit (c t d : Rational) :
    (d - c) * (c + d - (1 - c * d) * t) - c * (t - c) * (1 + d ^ 2) =
      d * (d - t) * (1 + c ^ 2) := by
  ring1

/-- For distinct positive endpoints, the chord weight and its complement are nonnegative. -/
theorem chord_weight_bounds (c t d : Rational) (cPositive : 0 < c)
    (cd : c < d) (ct : c ≤ t) (td : t ≤ d) :
    0 ≤ chordWeight c t d ∧ chordWeight c t d ≤ 1 := by
  have tPositive := cPositive.trans_le ct
  have dPositive := cPositive.trans cd
  have shapePositive : 0 < c + d - (1 - c * d) * t := by
    apply Order.Arithmetic.pos_of_mul_pos_right_direct (left := t)
    · exact (denominator_bounds c t d cPositive ct td).1
    · exact tPositive.le
  have widthPositive := Order.Arithmetic.sub_pos_direct cd
  have denominatorPositive := Order.Arithmetic.mul_pos_direct widthPositive shapePositive
  have firstNonnegative : 0 ≤ c * (t - c) * (1 + d ^ 2) := by
    apply Order.Arithmetic.mul_nonneg_direct
    · exact Order.Arithmetic.mul_nonneg_direct cPositive.le (Order.Arithmetic.sub_nonneg_direct ct)
    · exact (Order.Arithmetic.add_pos_of_pos_of_nonneg_direct
        (by decide : (0 : Rational) < 1) (Order.Arithmetic.sq_nonneg_direct d)).le
  have secondNonnegative : 0 ≤ d * (d - t) * (1 + c ^ 2) := by
    apply Order.Arithmetic.mul_nonneg_direct
    · exact Order.Arithmetic.mul_nonneg_direct dPositive.le (Order.Arithmetic.sub_nonneg_direct td)
    · exact (Order.Arithmetic.add_pos_of_pos_of_nonneg_direct
        (by decide : (0 : Rational) < 1) (Order.Arithmetic.sq_nonneg_direct c)).le
  have difference : 0 ≤ (d - c) * (c + d - (1 - c * d) * t) -
      c * (t - c) * (1 + d ^ 2) := by
    rewrite [chord_weight_deficit]
    exact secondNonnegative
  constructor
  · exact Order.Field.div_nonneg_direct firstNonnegative denominatorPositive.le
  · apply (Order.Field.div_le_iff_pos denominatorPositive).mpr
    exact (Order.Arithmetic.le_of_sub_nonneg_direct difference).trans_eq (by ring1)

/-- The distinct-endpoint chord-weight denominator is positive. -/
theorem chord_denominator_pos (c t d : Rational) (cPositive : 0 < c)
    (cd : c < d) (ct : c ≤ t) (td : t ≤ d) :
    0 < (d - c) * (c + d - (1 - c * d) * t) := by
  have shapePositive : 0 < c + d - (1 - c * d) * t := by
    apply Order.Arithmetic.pos_of_mul_pos_right_direct (left := t)
    · exact (denominator_bounds c t d cPositive ct td).1
    · exact (cPositive.trans_le ct).le
  exact Order.Arithmetic.mul_pos_direct (Order.Arithmetic.sub_pos_direct cd) shapePositive

open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open ArcChord

variable {boundaries : Boundaries} {index : Quadrant}

/-- The same-ray cap point is the convex chord of the same two original arc parameters.

The scale is retained and only the radial factor changes it. This equality is
in inverse-rotated quarter coordinates and uses the original preparation.
-/
theorem cap_chord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c t d : Rational) (cPositive : 0 < c) (cd : c < d)
    (ct : c ≤ t) (td : t ≤ d) :
    cap prepared (scale * factor c t d) t =
      capChord prepared scale c d (chordWeight c t d) := by
  let e : Rational := (d - c) * (c + d - (1 - c * d) * t)
  let f : Rational := denominator c t d
  let qc : Rational := c ^ 2 + 1
  let qt : Rational := t ^ 2 + 1
  let qd : Rational := d ^ 2 + 1
  have ep : 0 < e := chord_denominator_pos c t d cPositive cd ct td
  have fp : 0 < f := (denominator_bounds c t d cPositive ct td).1
  have qcne : qc ≠ 0 := Circle.denominator_real_nonzero c
  have qtne : qt ≠ 0 := Circle.denominator_real_nonzero t
  have qdne : qd ≠ 0 := Circle.denominator_real_nonzero d
  have wprod : chordWeight c t d * e = c * (t - c) * (1 + d ^ 2) :=
    Fraction.Field.div_mul_cancel_of_ne _ _ ep.ne'
  have fprod : factor c t d * f = c * d * (1 + t ^ 2) :=
    Fraction.Field.div_mul_cancel_of_ne _ _ fp.ne'
  have xprod (u : Rational) : ((arc prepared u).x - 1) * (u ^ 2 + 1) = -2 * u ^ 2 := by
    have h := arc_x_product prepared u
    calc
      _ = (arc prepared u).x * (u ^ 2 + 1) - (u ^ 2 + 1) := by ring1
      _ = _ := by rewrite [h]; ring1
  have yprod (u : Rational) := arc_y_product prepared u
  have allne : e * f * qt * qc * qd ≠ 0 :=
    Fraction.Field.mul_ne_zero_direct
      (Fraction.Field.mul_ne_zero_direct
        (Fraction.Field.mul_ne_zero_direct
          (Fraction.Field.mul_ne_zero_direct ep.ne' fp.ne') qtne) qcne) qdne
  apply Point.ext
  · apply Fraction.Field.mul_right_cancel_of_ne allne
    dsimp only [capChord]
    rewrite [cap_readback, cap_readback, cap_readback]
    change (1 - scale * factor c t d + scale * factor c t d * (arc prepared t).x) *
      (e * f * qt * qc * qd) =
      ((1 - chordWeight c t d) * (1 - scale + scale * (arc prepared c).x) +
        chordWeight c t d * (1 - scale + scale * (arc prepared d).x)) * (e * f * qt * qc * qd)
    have residual : ((1 - scale * factor c t d + scale * factor c t d * (arc prepared t).x) -
      ((1 - chordWeight c t d) * (1 - scale + scale * (arc prepared c).x) +
        chordWeight c t d * (1 - scale + scale * (arc prepared d).x))) *
        (e * f * qt * qc * qd) = 0 := by
      calc
        _ = scale * ((factor c t d * f) * (((arc prepared t).x - 1) * qt) * e * qc * qd -
            (e - chordWeight c t d * e) * (((arc prepared c).x - 1) * qc) * f * qt * qd -
            (chordWeight c t d * e) * (((arc prepared d).x - 1) * qd) * f * qt * qc) := by ring1
        _ = 0 := by
          rewrite [fprod, wprod, xprod t, xprod c, xprod d]
          dsimp only [e, f, denominator, qc, qt, qd]
          ring1
    calc
      _ = ((1 - scale * factor c t d + scale * factor c t d * (arc prepared t).x) -
          ((1 - chordWeight c t d) * (1 - scale + scale * (arc prepared c).x) +
            chordWeight c t d * (1 - scale + scale * (arc prepared d).x))) * (e * f * qt * qc * qd) +
          ((1 - chordWeight c t d) * (1 - scale + scale * (arc prepared c).x) +
            chordWeight c t d * (1 - scale + scale * (arc prepared d).x)) * (e * f * qt * qc * qd) := by ring1
      _ = _ := by rewrite [residual]; ring1
  · apply Fraction.Field.mul_right_cancel_of_ne allne
    dsimp only [capChord]
    rewrite [cap_readback, cap_readback, cap_readback]
    change (scale * factor c t d * (arc prepared t).y) * (e * f * qt * qc * qd) =
      ((1 - chordWeight c t d) * (scale * (arc prepared c).y) +
        chordWeight c t d * (scale * (arc prepared d).y)) * (e * f * qt * qc * qd)
    have residual : (scale * factor c t d * (arc prepared t).y -
      ((1 - chordWeight c t d) * (scale * (arc prepared c).y) +
        chordWeight c t d * (scale * (arc prepared d).y))) * (e * f * qt * qc * qd) = 0 := by
      calc
        _ = scale * ((factor c t d * f) * ((arc prepared t).y * qt) * e * qc * qd -
            (e - chordWeight c t d * e) * ((arc prepared c).y * qc) * f * qt * qd -
            (chordWeight c t d * e) * ((arc prepared d).y * qd) * f * qt * qc) := by ring1
        _ = 0 := by
          rewrite [fprod, wprod, yprod t, yprod c, yprod d]
          dsimp only [e, f, denominator, qc, qt, qd]
          ring1
    calc
      _ = (scale * factor c t d * (arc prepared t).y -
          ((1 - chordWeight c t d) * (scale * (arc prepared c).y) +
            chordWeight c t d * (scale * (arc prepared d).y))) * (e * f * qt * qc * qd) +
          ((1 - chordWeight c t d) * (scale * (arc prepared c).y) +
            chordWeight c t d * (scale * (arc prepared d).y)) * (e * f * qt * qc * qd) := by ring1
      _ = _ := by rewrite [residual]; ring1

/-- At the first endpoint the radial factor is exactly one, including coincident endpoints. -/
theorem factor_first (c d : Rational) (cPositive : 0 < c) (cd : c ≤ d) :
    factor c c d = 1 := by
  have positive := (denominator_bounds c c d cPositive (Order.Basic.le_refl c) cd).1
  have identity := denominator_sub_numerator c c d
  have same : numerator c c d = denominator c c d := by
    calc
      _ = denominator c c d - (denominator c c d - numerator c c d) := by ring1
      _ = _ := by rewrite [identity]; ring1
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  calc
    _ = numerator c c d := Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
    _ = denominator c c d := same
    _ = _ := by ring1

/-- At the last endpoint the radial factor is exactly one. -/
theorem factor_last (c d : Rational) (cPositive : 0 < c) (cd : c ≤ d) :
    factor c d d = 1 := by
  have positive := (denominator_bounds c d d cPositive cd (Order.Basic.le_refl d)).1
  have identity := denominator_sub_numerator c d d
  have same : numerator c d d = denominator c d d := by
    calc
      _ = denominator c d d - (denominator c d d - numerator c d d) := by ring1
      _ = _ := by rewrite [identity]; ring1
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  calc
    _ = numerator c d d := Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
    _ = denominator c d d := same
    _ = _ := by ring1

/-- The original rotated cap map intersects its own original fixed-scale endpoint chord.

The supplied preparation, quadrant, scale and both endpoint occurrences are
unchanged; the two weights are nonnegative and sum to one.
-/
theorem original_cap_chord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c t d : Rational) (cPositive : 0 < c) (cd : c < d)
    (ct : c ≤ t) (td : t ≤ d) :
    (Map.ofPrepared prepared).eval ⟨scale * factor c t d, t⟩ =
      originalCapChord prepared scale c d (chordWeight c t d) ∧
    0 ≤ chordWeight c t d ∧ chordWeight c t d ≤ 1 ∧
    0 ≤ 1 - chordWeight c t d ∧ 0 ≤ factor c t d ∧ factor c t d ≤ 1 := by
  have equality : Quadrant.unrotate index ((Map.ofPrepared prepared).eval ⟨scale * factor c t d, t⟩) =
      Quadrant.unrotate index (originalCapChord prepared scale c d (chordWeight c t d)) := by
    rewrite [unrotate_originalCapChord]
    exact cap_chord prepared scale c t d cPositive cd ct td
  have rotated := congrArg (Quadrant.rotate index) equality
  rewrite [Quadrant.rotate_unrotate, Quadrant.rotate_unrotate] at rotated
  exact ⟨rotated, (chord_weight_bounds c t d cPositive cd ct td).1,
    (chord_weight_bounds c t d cPositive cd ct td).2,
    Order.Arithmetic.sub_nonneg_direct (chord_weight_bounds c t d cPositive cd ct td).2,
    (factor_bounds c t d cPositive ct td).1, (factor_bounds c t d cPositive ct td).2⟩

/-- A coincident positive interval has its actual cap point as its coincident chord. -/
theorem cap_chord_coincident (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale c weight : Rational) (cPositive : 0 < c) :
    cap prepared (scale * factor c c c) c = capChord prepared scale c c weight := by
  rewrite [factor_first c c cPositive (Order.Basic.le_refl c)]
  dsimp only [capChord]
  rewrite [cap_readback, cap_readback]
  apply Point.ext <;> ring1

/-- The zero-time axis is the first endpoint of the chord beginning at zero. -/
theorem cap_chord_axis (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale d : Rational) : cap prepared (scale * factor 0 0 d) 0 = capChord prepared scale 0 d 0 := by
  have arcZero : arc prepared 0 = (⟨1, 0⟩ : Point Rational) := by
    rewrite [arc_readback]
    decide
  dsimp only [capChord]
  rewrite [cap_readback, cap_readback, cap_readback, arcZero]
  apply Point.ext <;> ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RayChord
