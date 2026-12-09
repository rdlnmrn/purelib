module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Scale
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Exact rational ray 2-cocycle on `ℚ(i)ˣ`

Defines the purely rational ray 2-cocycle `rayCocycle : Canonical → Canonical → Int`
taking values in `{-1, 0, +1}` using only exact rational sign comparisons of real
and imaginary parts (branch cut along `(-∞, 0]`). Proves positive-scaling
invariance, commutativity, the 2-cocycle associativity law, conjugation cut
characterization, right-half-plane vanishing, and the small-sector quadruple
triviality lemma—with zero transcendental dependencies.
-/

namespace Purelib.Topology.Chern.RayCocycle

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-! ## Compact rational order helpers -/

private theorem pos_ne_zero {x : Rational} (h : 0 < x) : x ≠ 0 :=
  fun h0 => h.2 (by rw [h0])

private theorem neg_ne_zero {x : Rational} (h : x < 0) : x ≠ 0 :=
  fun h0 => h.2 (by rw [h0])

private theorem lt_of_le_of_lt {a b c : Rational} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨h1.trans h2.1, fun hca => h2.2 (hca.trans h1)⟩

private theorem lt_of_lt_of_le {a b c : Rational} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨h1.1.trans h2, fun hca => h1.2 (h2.trans hca)⟩

private theorem lt_trans {a b c : Rational} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 h2.1

private theorem lt_irrefl {a : Rational} (h : a < a) : False :=
  h.2 (Basic.le_refl a)

private theorem not_lt_of_ge {a b : Rational} (h1 : a ≤ b) (h2 : b < a) : False :=
  h2.2 h1

private theorem neg_pos_of_neg {x : Rational} (h : x < 0) : 0 < -x := by
  have h1 := Arithmetic.add_lt_add_right_direct h (-x)
  have hL : x + -x = 0 := by ring0
  have hR : (0 : Rational) + -x = -x := by ring0
  rw [hL, hR] at h1
  exact h1

private theorem neg_neg_of_pos {x : Rational} (h : 0 < x) : -x < 0 := by
  have h1 := Arithmetic.add_lt_add_right_direct h (-x)
  have hL : (0 : Rational) + -x = -x := by ring0
  have hR : x + -x = 0 := by ring0
  rw [hL, hR] at h1
  exact h1

private theorem neg_nonpos_of_nonneg {x : Rational} (h : 0 ≤ x) : -x ≤ 0 := by
  have h1 := Arithmetic.add_le_add_right_direct h (-x)
  have hL : (0 : Rational) + -x = -x := by ring0
  have hR : x + -x = 0 := by ring0
  rw [hL, hR] at h1
  exact h1

private theorem add_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := Arithmetic.add_lt_add_right_direct ha b
  have hL : (0 : Rational) + b = b := by ring0
  rw [hL] at h1
  exact lt_trans hb h1

private theorem add_neg {a b : Rational} (ha : a < 0) (hb : b < 0) : a + b < 0 := by
  have h1 := Arithmetic.add_lt_add_right_direct ha b
  have hL : (0 : Rational) + b = b := by ring0
  rw [hL] at h1
  exact lt_trans h1 hb

private theorem mul_neg_of_pos_of_neg {a b : Rational} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := Arithmetic.mul_pos_direct ha (neg_pos_of_neg hb)
  have heq : -(a * -b) = a * b := by ring0
  rw [← heq]
  exact neg_neg_of_pos h

private theorem mul_neg_of_neg_of_pos {a b : Rational} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h := mul_neg_of_pos_of_neg hb ha
  have heq : b * a = a * b := by ring0
  rw [heq] at h
  exact h

private theorem mul_pos_of_neg_of_neg {a b : Rational} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have h := Arithmetic.mul_pos_direct (neg_pos_of_neg ha) (neg_pos_of_neg hb)
  have heq : (-a) * (-b) = a * b := by ring0
  rw [heq] at h
  exact h

private theorem trichotomy (x : Rational) : (0 < x) ∨ (x = 0) ∨ (x < 0) := by
  cases Basic.le_total 0 x with
  | inl h0x =>
      by_cases hx0 : x ≤ 0
      · exact Or.inr (Or.inl (Basic.le_antisymm x 0 hx0 h0x))
      · exact Or.inl ⟨h0x, hx0⟩
  | inr hx0 =>
      by_cases h0x : 0 ≤ x
      · exact Or.inr (Or.inl (Basic.le_antisymm x 0 hx0 h0x))
      · exact Or.inr (Or.inr ⟨hx0, h0x⟩)

private theorem sq_add_one_pos (x : Rational) : 0 < x ^ 2 + 1 := by
  have h := Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct x) (1 : Rational)
  have hL : (0 : Rational) + 1 = 1 := by ring0
  rw [hL] at h
  exact lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) h

private theorem nonzero_of_im_pos {z : Canonical} (h : 0 < z.im) : z ≠ 0 := by
  intro h0; rw [h0] at h; exact lt_irrefl h

private theorem nonzero_of_im_neg {z : Canonical} (h : z.im < 0) : z ≠ 0 := by
  intro h0; rw [h0] at h; exact lt_irrefl h

private theorem nonzero_of_re_pos {z : Canonical} (h : 0 < z.re) : z ≠ 0 := by
  intro h0; rw [h0] at h; exact lt_irrefl h

private theorem nonzero_of_re_neg {z : Canonical} (h : z.re < 0) : z ≠ 0 := by
  intro h0; rw [h0] at h; exact lt_irrefl h

private theorem mul_ne_zero {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := by
  intro h0
  have h1 := congrArg (u⁻¹ * ·) h0
  have hL : u⁻¹ * (u * v) = (u⁻¹ * u) * v := by ring0
  have hR : u⁻¹ * (0 : Canonical) = 0 := by ring0
  rw [hL, hR, Canonical.inv_mul_cancel u hu] at h1
  have h1v : (1 : Canonical) * v = v := by ring0
  rw [h1v] at h1
  exact hv h1

private theorem normSq_pos {z : Canonical} (hz : z ≠ 0) : 0 < Canonical.normSq z := by
  have h := Purelib.Data.Gaussian.Norm.Basic.normSq_pos hz
  rwa [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical] at h

private theorem mul_re_eq (u v : Canonical) : (u * v).re = u.re * v.re - u.im * v.im := rfl
private theorem mul_im_eq (u v : Canonical) : (u * v).im = u.re * v.im + u.im * v.re := rfl
private theorem conj_re_eq (u : Canonical) : (Canonical.conj u).re = u.re := rfl
private theorem conj_im_eq (u : Canonical) : (Canonical.conj u).im = -u.im := rfl

/-! ## Ray regions and exact rational 2-cocycle -/

public section

/-- Partition of `ℚ(i)ˣ` into three ray regions with branch cut along `(-∞, 0]`:
- `posReal`: `Im z = 0 ∧ Re z > 0` (ray `0`)
- `upper`: `Im z > 0 ∨ (Im z = 0 ∧ Re z < 0)` (half-open upper semicircle `(0, π]`)
- `lower`: `Im z < 0` (open lower semicircle `(-π, 0)`) -/
inductive RayRegion where
  /-- Positive real ray `Im z = 0 ∧ Re z > 0`. -/
  | posReal
  /-- Half-open upper semicircle `Im z > 0 ∨ (Im z = 0 ∧ Re z < 0)`. -/
  | upper
  /-- Open lower semicircle `Im z < 0`. -/
  | lower
  deriving DecidableEq, Repr

/-- Classify a Gaussian rational into its ray region (for `z ≠ 0`; maps `0` to `posReal`). -/
@[expose] def rayRegion (z : Canonical) : RayRegion :=
  if 0 < z.im then .upper
  else if z.im < 0 then .lower
  else if z.re < 0 then .upper
  else .posReal

/-- Exact rational ray 2-cocycle `w : ℚ(i)ˣ × ℚ(i)ˣ → {-1, 0, +1}` tracking branch-cut
crossings across `(-∞, 0]`. -/
@[expose] def rayCocycle (u v : Canonical) : Int :=
  match rayRegion u, rayRegion v, rayRegion (u * v) with
  | .upper, .upper, .lower => 1
  | .upper, .upper, .posReal => 1
  | .lower, .lower, .upper => -1
  | _, _, _ => 0

/-- Two rays contribute at most one full turn in either orientation. -/
theorem rayCocycle_values (u v : Canonical) :
    rayCocycle u v = 0 ∨ rayCocycle u v = 1 ∨ rayCocycle u v = -1 := by
  unfold rayCocycle
  cases rayRegion u <;> cases rayRegion v <;> cases rayRegion (u * v) <;> decide

/-- Four-link oriented plaquette cocycle sum `n_□ = w(u₁, u₂) + w(u₁ u₂, u₃) + w(u₁ u₂ u₃, u₄)`. -/
@[expose] def plaquetteCocycle (u₁ u₂ u₃ u₄ : Canonical) : Int :=
  rayCocycle u₁ u₂ + rayCocycle (u₁ * u₂) u₃ + rayCocycle (u₁ * u₂ * u₃) u₄

end

/-! ## Region classification lemmas -/

private theorem rayRegion_eq_posReal_iff {z : Canonical} (hz : z ≠ 0) :
    rayRegion z = .posReal ↔ z.im = 0 ∧ 0 < z.re := by
  unfold rayRegion
  constructor
  · intro h
    by_cases himPos : 0 < z.im
    · rw [ite_eq_left himPos] at h; cases h
    · rw [ite_eq_right himPos] at h
      by_cases himNeg : z.im < 0
      · rw [ite_eq_left himNeg] at h; cases h
      · rw [ite_eq_right himNeg] at h
        have him0 : z.im = 0 := by
          rcases trichotomy z.im with h1 | h2 | h3
          · exact False.elim (himPos h1)
          · exact h2
          · exact False.elim (himNeg h3)
        by_cases hreNeg : z.re < 0
        · rw [ite_eq_left hreNeg] at h; cases h
        · rcases trichotomy z.re with h1 | h2 | h3
          · exact ⟨him0, h1⟩
          · exfalso; apply hz; apply Canonical.ext; exact h2; exact him0
          · exact False.elim (hreNeg h3)
  · rintro ⟨him0, hrePos⟩
    rw [him0]
    have h1 : ¬((0 : Rational) < 0) := lt_irrefl
    have h2 : ¬(z.re < 0) := fun hlt => lt_irrefl (lt_trans hrePos hlt)
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]

/-- The upper ray region includes the negative real boundary and all points with positive imaginary part. -/
public theorem rayRegion_eq_upper_iff (z : Canonical) :
    rayRegion z = .upper ↔ 0 < z.im ∨ (z.im = 0 ∧ z.re < 0) := by
  unfold rayRegion
  constructor
  · intro h
    by_cases himPos : 0 < z.im
    · exact Or.inl himPos
    · rw [ite_eq_right himPos] at h
      by_cases himNeg : z.im < 0
      · rw [ite_eq_left himNeg] at h; cases h
      · rw [ite_eq_right himNeg] at h
        have him0 : z.im = 0 := by
          rcases trichotomy z.im with h1 | h2 | h3
          · exact False.elim (himPos h1)
          · exact h2
          · exact False.elim (himNeg h3)
        by_cases hreNeg : z.re < 0
        · exact Or.inr ⟨him0, hreNeg⟩
        · rw [ite_eq_right hreNeg] at h; cases h
  · intro h
    rcases h with himPos | ⟨him0, hreNeg⟩
    · rw [ite_eq_left himPos]
    · rw [him0]
      have h1 : ¬((0 : Rational) < 0) := lt_irrefl
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left hreNeg]

private theorem rayRegion_eq_lower_iff (z : Canonical) :
    rayRegion z = .lower ↔ z.im < 0 := by
  unfold rayRegion
  constructor
  · intro h
    by_cases himPos : 0 < z.im
    · rw [ite_eq_left himPos] at h; cases h
    · rw [ite_eq_right himPos] at h
      by_cases himNeg : z.im < 0
      · exact himNeg
      · rw [ite_eq_right himNeg] at h
        by_cases hreNeg : z.re < 0
        · rw [ite_eq_left hreNeg] at h; cases h
        · rw [ite_eq_right hreNeg] at h; cases h
  · intro himNeg
    have hnotPos : ¬(0 < z.im) := fun h => lt_irrefl (lt_trans h himNeg)
    rw [ite_eq_right hnotPos, ite_eq_left himNeg]

private theorem rayRegion_posScale {r : Rational} (hr : 0 < r) (z : Canonical) :
    rayRegion (scale r z) = rayRegion z := by
  by_cases hz : z = 0
  · subst hz
    have h0 : scale r 0 = 0 := by
      apply Canonical.ext
      · change r * 0 = 0; ring0
      · change r * 0 = 0; ring0
    rw [h0]
  · have hscaleNz : scale r z ≠ 0 := by
      intro h0
      have hre := congrArg Canonical.re h0
      have him := congrArg Canonical.im h0
      change r * z.re = 0 at hre
      change r * z.im = 0 at him
      have hzr : z.re = 0 := by
        have h1 := congrArg (r⁻¹ * ·) hre
        have hL : r⁻¹ * (r * z.re) = (r⁻¹ * r) * z.re := by ring0
        have hR : r⁻¹ * 0 = 0 := by ring0
        rw [hL, hR, Fraction.Field.inv_mul_cancel r (pos_ne_zero hr)] at h1
        have h1z : (1 : Rational) * z.re = z.re := by ring0
        rw [h1z] at h1; exact h1
      have hzi : z.im = 0 := by
        have h1 := congrArg (r⁻¹ * ·) him
        have hL : r⁻¹ * (r * z.im) = (r⁻¹ * r) * z.im := by ring0
        have hR : r⁻¹ * 0 = 0 := by ring0
        rw [hL, hR, Fraction.Field.inv_mul_cancel r (pos_ne_zero hr)] at h1
        have h1z : (1 : Rational) * z.im = z.im := by ring0
        rw [h1z] at h1; exact h1
      exact hz (Canonical.ext hzr hzi)
    rcases trichotomy z.im with himPos | him0 | himNeg
    · have hs : 0 < (scale r z).im := Arithmetic.mul_pos_direct hr himPos
      rw [(rayRegion_eq_upper_iff _).mpr (Or.inl hs),
        (rayRegion_eq_upper_iff _).mpr (Or.inl himPos)]
    · rcases trichotomy z.re with hrePos | hre0 | hreNeg
      · have hs1 : (scale r z).im = 0 := by change r * z.im = 0; rw [him0]; ring0
        have hs2 : 0 < (scale r z).re := Arithmetic.mul_pos_direct hr hrePos
        rw [(rayRegion_eq_posReal_iff hscaleNz).mpr ⟨hs1, hs2⟩,
          (rayRegion_eq_posReal_iff hz).mpr ⟨him0, hrePos⟩]
      · exact False.elim (hz (Canonical.ext hre0 him0))
      · have hs1 : (scale r z).im = 0 := by change r * z.im = 0; rw [him0]; ring0
        have hs2 : (scale r z).re < 0 := mul_neg_of_pos_of_neg hr hreNeg
        rw [(rayRegion_eq_upper_iff _).mpr (Or.inr ⟨hs1, hs2⟩),
          (rayRegion_eq_upper_iff _).mpr (Or.inr ⟨him0, hreNeg⟩)]
    · have hs : (scale r z).im < 0 := mul_neg_of_pos_of_neg hr himNeg
      rw [(rayRegion_eq_lower_iff _).mpr hs, (rayRegion_eq_lower_iff _).mpr himNeg]

private theorem mul_posReal_eq_scale {u : Canonical} (hu : u ≠ 0)
    (hreg : rayRegion u = .posReal) (v : Canonical) :
    u * v = scale u.re v := by
  have ⟨him0, _⟩ := (rayRegion_eq_posReal_iff hu).mp hreg
  apply Canonical.ext
  · change u.re * v.re - u.im * v.im = u.re * v.re; rw [him0]; ring0
  · change u.re * v.im + u.im * v.re = u.re * v.im; rw [him0]; ring0

private theorem inv_im_pos_of_lower {z : Canonical} (hz : z.im < 0) : 0 < z⁻¹.im := by
  have hne := nonzero_of_im_neg hz
  have hnPos : 0 < Canonical.normSq z := normSq_pos hne
  change 0 < -z.im / Canonical.normSq z
  exact Field.div_pos_direct (neg_pos_of_neg hz) hnPos

private theorem inv_im_neg_of_upper_im_pos {z : Canonical} (hz : 0 < z.im) : z⁻¹.im < 0 := by
  have hne := nonzero_of_im_pos hz
  have hnPos : 0 < Canonical.normSq z := normSq_pos hne
  change -z.im / Canonical.normSq z < 0
  rw [Fraction.Field.div_eq_mul_inv_direct]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hz) (Field.inv_pos_direct hnPos)

private theorem im_pos_of_inv_im_neg {z : Canonical} (_hz : z ≠ 0) (h : z⁻¹.im < 0) : 0 < z.im := by
  rcases trichotomy z.im with h1 | h2 | h3
  · exact h1
  · exfalso
    have him0 : z⁻¹.im = 0 := by
      change -z.im / Canonical.normSq z = 0
      rw [h2, Fraction.Field.div_eq_mul_inv_direct]; ring0
    rw [him0] at h; exact lt_irrefl h
  · exfalso; exact lt_irrefl (lt_trans (inv_im_pos_of_lower h3) h)

private theorem im_neg_of_inv_im_pos {z : Canonical} (_hz : z ≠ 0) (h : 0 < z⁻¹.im) : z.im < 0 := by
  rcases trichotomy z.im with h1 | h2 | h3
  · exfalso; exact lt_irrefl (lt_trans h (inv_im_neg_of_upper_im_pos h1))
  · exfalso
    have him0 : z⁻¹.im = 0 := by
      change -z.im / Canonical.normSq z = 0
      rw [h2, Fraction.Field.div_eq_mul_inv_direct]; ring0
    rw [him0] at h; exact lt_irrefl h
  · exact h3

private theorem mul_lower_lower_not_posReal {u v : Canonical} (hu : u.im < 0) (hv : v.im < 0) :
    rayRegion (u * v) ≠ .posReal := by
  intro h
  have hne := mul_ne_zero (nonzero_of_im_neg hu) (nonzero_of_im_neg hv)
  have ⟨him0, hrePos⟩ := (rayRegion_eq_posReal_iff hne).mp h
  rw [mul_im_eq] at him0
  rw [mul_re_eq] at hrePos
  -- `u.re * v.im + u.im * v.re = 0` with `u.im < 0, v.im < 0` gives
  -- `u.re * v.re * (u.im * v.im) = -(u.im * v.re)^2 ≤ 0`, so `u.re * v.re ≤ 0 < u.im * v.im`,
  -- contradicting `u.re * v.re - u.im * v.im > 0`!
  have hprodPos : 0 < u.im * v.im := mul_pos_of_neg_of_neg hu hv
  have h1 : (u.re * v.re - u.im * v.im) * (u.im * v.im) =
      u.re * v.im * (u.im * v.re) - (u.im * v.im) ^ 2 := by ring0
  have heq : u.re * v.im = -(u.im * v.re) := by
    have h2 := congrArg (· + -(u.im * v.re)) him0
    have hL : u.re * v.im + u.im * v.re + -(u.im * v.re) = u.re * v.im := by ring0
    have hR : (0 : Rational) + -(u.im * v.re) = -(u.im * v.re) := by ring0
    rw [hL, hR] at h2; exact h2
  rw [heq] at h1
  have hneg : -(u.im * v.re) * (u.im * v.re) - (u.im * v.im) ^ 2 =
      -((u.im * v.re) ^ 2 + (u.im * v.im) ^ 2) := by ring0
  rw [hneg] at h1
  have hpos1 : 0 < (u.re * v.re - u.im * v.im) * (u.im * v.im) :=
    Arithmetic.mul_pos_direct hrePos hprodPos
  have hpos2 : 0 < (u.im * v.re) ^ 2 + (u.im * v.im) ^ 2 := by
    have hs1 : 0 ≤ (u.im * v.re) ^ 2 := Arithmetic.sq_nonneg_direct _
    have hs2 : 0 < (u.im * v.im) ^ 2 := by
      have hsq : (u.im * v.im) ^ 2 = (u.im * v.im) * (u.im * v.im) := by ring0
      rw [hsq]; exact Arithmetic.mul_pos_direct hprodPos hprodPos
    have hadd := Arithmetic.add_le_add_right_direct hs1 ((u.im * v.im) ^ 2)
    have hL : (0 : Rational) + (u.im * v.im) ^ 2 = (u.im * v.im) ^ 2 := by ring0
    rw [hL] at hadd
    exact lt_of_lt_of_le hs2 hadd
  rw [h1] at hpos1
  exact lt_irrefl (lt_trans hpos1 (neg_neg_of_pos hpos2))

private theorem upper_mul_upper_im_pos_factors {u v : Canonical}
    (hu : rayRegion u = .upper) (hv : rayRegion v = .upper)
    (huv : rayRegion (u * v) = .upper) :
    0 < u.im ∧ 0 < v.im := by
  have hu' := (rayRegion_eq_upper_iff u).mp hu
  have hv' := (rayRegion_eq_upper_iff v).mp hv
  have huv' := (rayRegion_eq_upper_iff (u * v)).mp huv
  rcases hu' with huIm | ⟨huIm0, huReNeg⟩
  · rcases hv' with hvIm | ⟨hvIm0, hvReNeg⟩
    · exact ⟨huIm, hvIm⟩
    · exfalso
      have himNeg : (u * v).im < 0 := by
        rw [mul_im_eq, hvIm0]
        have h0 : u.re * 0 + u.im * v.re = u.im * v.re := by ring0
        rw [h0]; exact mul_neg_of_pos_of_neg huIm hvReNeg
      rcases huv' with h1 | ⟨h2, _⟩
      · exact lt_irrefl (lt_trans h1 himNeg)
      · rw [h2] at himNeg; exact lt_irrefl himNeg
  · exfalso
    rcases hv' with hvIm | ⟨hvIm0, hvReNeg⟩
    · have himNeg : (u * v).im < 0 := by
        rw [mul_im_eq, huIm0]
        have h0 : u.re * v.im + 0 * v.re = u.re * v.im := by ring0
        rw [h0]; exact mul_neg_of_neg_of_pos huReNeg hvIm
      rcases huv' with h1 | ⟨h2, _⟩
      · exact lt_irrefl (lt_trans h1 himNeg)
      · rw [h2] at himNeg; exact lt_irrefl himNeg
    · have him0 : (u * v).im = 0 := by rw [mul_im_eq, huIm0, hvIm0]; ring0
      have hrePos : 0 < (u * v).re := by
        rw [mul_re_eq, huIm0, hvIm0]
        have h0 : u.re * v.re - 0 * 0 = u.re * v.re := by ring0
        rw [h0]; exact mul_pos_of_neg_of_neg huReNeg hvReNeg
      rcases huv' with h1 | ⟨_, h2⟩
      · rw [him0] at h1; exact lt_irrefl h1
      · exact lt_irrefl (lt_trans hrePos h2)

/-- **Master 3-factor algebraic lemma (`P3`):** if `u, v, t` all lie in the upper semicircle
`R_+` and both `u * v` and `u * v * t` remain in `R_+`, then `(v * t).im > 0` strictly
(in particular `v * t ∈ R_+`). -/
private theorem upper_triple_right_im_pos {u v t : Canonical}
    (hu : rayRegion u = .upper) (hv : rayRegion v = .upper) (ht : rayRegion t = .upper)
    (huv : rayRegion (u * v) = .upper) (huvt : rayRegion (u * v * t) = .upper) :
    0 < (v * t).im := by
  have ⟨huIm, hvIm⟩ := upper_mul_upper_im_pos_factors hu hv huv
  have ⟨huvIm, htIm⟩ := upper_mul_upper_im_pos_factors huv ht huvt
  let x : Rational := u.re / u.im
  let y : Rational := v.re / v.im
  let z : Rational := t.re / t.im
  have hux : u.re = x * u.im := by
    unfold x; rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre : u.re * u.im⁻¹ * u.im = u.re * (u.im⁻¹ * u.im) := by ring0
    rw [hre, Fraction.Field.inv_mul_cancel u.im (pos_ne_zero huIm)]; ring0
  have hvy : v.re = y * v.im := by
    unfold y; rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre : v.re * v.im⁻¹ * v.im = v.re * (v.im⁻¹ * v.im) := by ring0
    rw [hre, Fraction.Field.inv_mul_cancel v.im (pos_ne_zero hvIm)]; ring0
  have htz : t.re = z * t.im := by
    unfold z; rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre : t.re * t.im⁻¹ * t.im = t.re * (t.im⁻¹ * t.im) := by ring0
    rw [hre, Fraction.Field.inv_mul_cancel t.im (pos_ne_zero htIm)]; ring0
  have hbd : 0 < u.im * v.im := Arithmetic.mul_pos_direct huIm hvIm
  have hbdf : 0 < u.im * v.im * t.im := Arithmetic.mul_pos_direct hbd htIm
  have hxyPos : 0 < x + y := by
    have h1 : (u * v).im = (x + y) * (u.im * v.im) := by
      rw [mul_im_eq, hux, hvy]; ring0
    rw [h1] at huvIm
    rcases trichotomy (x + y) with hpos | h0 | hneg
    · exact hpos
    · exfalso; rw [h0] at huvIm
      have hz0 : (0 : Rational) * (u.im * v.im) = 0 := by ring0
      rw [hz0] at huvIm; exact lt_irrefl huvIm
    · exfalso; exact lt_irrefl (lt_trans huvIm (mul_neg_of_neg_of_pos hneg hbd))
  have huvtImEq : (u * v * t).im = (x * (y + z) + y * z - 1) * (u.im * v.im * t.im) := by
    rw [mul_im_eq, mul_re_eq, mul_im_eq, hux, hvy, htz]; ring0
  have hquadNonneg : 0 ≤ x * (y + z) + y * z - 1 := by
    have hnn : 0 ≤ (u * v * t).im := by
      rcases (rayRegion_eq_upper_iff (u * v * t)).mp huvt with h1 | ⟨h2, _⟩
      · exact h1.1
      · rw [h2]
    rw [huvtImEq] at hnn
    cases Basic.le_total 0 (x * (y + z) + y * z - 1) with
    | inl h => exact h
    | inr hle =>
        by_cases h0 : 0 ≤ x * (y + z) + y * z - 1
        · exact h0
        · exfalso
          have hlt : x * (y + z) + y * z - 1 < 0 := ⟨hle, h0⟩
          exact not_lt_of_ge hnn (mul_neg_of_neg_of_pos hlt hbdf)
  have hyzPos : 0 < y + z := by
    rcases trichotomy (y + z) with hpos | h0 | hneg
    · exact hpos
    · exfalso
      have hval : x * (y + z) + y * z - 1 = -(y ^ 2 + 1) := by
        have hzEq : z = -y := by
          have h1 := congrArg (· + -y) h0
          have hL : y + z + -y = z := by ring0
          have hR : (0 : Rational) + -y = -y := by ring0
          rw [hL, hR] at h1; exact h1
        rw [hzEq]; ring0
      rw [hval] at hquadNonneg
      exact not_lt_of_ge hquadNonneg (neg_neg_of_pos (sq_add_one_pos y))
    · exfalso
      -- `x > -y` and `y + z < 0` gives `x * (y + z) < (-y) * (y + z)`, so
      -- `x * (y + z) + y * z - 1 < -(y^2 + 1) < 0`!
      have hnegYltX : -y < x := by
        have h1 := Arithmetic.add_lt_add_right_direct hxyPos (-y)
        have hL : (0 : Rational) + -y = -y := by ring0
        have hR : x + y + -y = x := by ring0
        rw [hL, hR] at h1; exact h1
      have hdiffPos : 0 < x - (-y) := by
        have h1 := Arithmetic.add_lt_add_right_direct hnegYltX y
        have hL : -y + y = 0 := by ring0
        have hR : x + y = x - (-y) := by ring0
        rw [hL, hR] at h1; exact h1
      have hmulNeg : (x - (-y)) * (y + z) < 0 := mul_neg_of_pos_of_neg hdiffPos hneg
      have hlt1 : x * (y + z) + y * z - 1 < -(y ^ 2 + 1) := by
        have h1 := Arithmetic.add_lt_add_right_direct hmulNeg (-(y ^ 2 + 1))
        have hL : (x - (-y)) * (y + z) + -(y ^ 2 + 1) = x * (y + z) + y * z - 1 := by ring0
        have hR : (0 : Rational) + -(y ^ 2 + 1) = -(y ^ 2 + 1) := by ring0
        rw [hL, hR] at h1; exact h1
      exact not_lt_of_ge hquadNonneg (lt_trans hlt1 (neg_neg_of_pos (sq_add_one_pos y)))
  have hvtIm : (v * t).im = (y + z) * (v.im * t.im) := by
    rw [mul_im_eq, hvy, htz]; ring0
  rw [hvtIm]
  exact Arithmetic.mul_pos_direct hyzPos (Arithmetic.mul_pos_direct hvIm htIm)

private theorem upper_triple_left_im_pos {u v t : Canonical}
    (hu : rayRegion u = .upper) (hv : rayRegion v = .upper) (ht : rayRegion t = .upper)
    (hvt : rayRegion (v * t) = .upper) (huvt : rayRegion (u * v * t) = .upper) :
    0 < (u * v).im := by
  have hcomm1 : v * t = t * v := by ring0
  have hcomm2 : u * v * t = t * v * u := by ring0
  have hcomm3 : v * u = u * v := by ring0
  rw [hcomm1] at hvt
  rw [hcomm2] at huvt
  have h := upper_triple_right_im_pos ht hv hu hvt huvt
  rw [hcomm3] at h
  exact h

private theorem lower_triple_right_lower {u v t : Canonical}
    (hu : rayRegion u = .lower) (hv : rayRegion v = .lower) (ht : rayRegion t = .lower)
    (huv : rayRegion (u * v) = .lower) (huvt : rayRegion (u * v * t) ≠ .upper) :
    rayRegion (v * t) = .lower := by
  have huIm := (rayRegion_eq_lower_iff u).mp hu
  have hvIm := (rayRegion_eq_lower_iff v).mp hv
  have htIm := (rayRegion_eq_lower_iff t).mp ht
  have huvIm := (rayRegion_eq_lower_iff (u * v)).mp huv
  let b : Rational := -u.im
  let d : Rational := -v.im
  let f : Rational := -t.im
  have hb : 0 < b := neg_pos_of_neg huIm
  have hd : 0 < d := neg_pos_of_neg hvIm
  have hf : 0 < f := neg_pos_of_neg htIm
  let x : Rational := -u.re / b
  let y : Rational := -v.re / d
  let z : Rational := -t.re / f
  have hux : u.re = -(x * b) := by
    unfold x; rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre : -(-u.re * b⁻¹ * b) = u.re * (b⁻¹ * b) := by ring0
    rw [hre, Fraction.Field.inv_mul_cancel b (pos_ne_zero hb)]; ring0
  have hvy : v.re = -(y * d) := by
    unfold y; rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre : -(-v.re * d⁻¹ * d) = v.re * (d⁻¹ * d) := by ring0
    rw [hre, Fraction.Field.inv_mul_cancel d (pos_ne_zero hd)]; ring0
  have htz : t.re = -(z * f) := by
    unfold z; rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre : -(-t.re * f⁻¹ * f) = t.re * (f⁻¹ * f) := by ring0
    rw [hre, Fraction.Field.inv_mul_cancel f (pos_ne_zero hf)]; ring0
  have huImEq : u.im = -b := by unfold b; ring0
  have hvImEq : v.im = -d := by unfold d; ring0
  have htImEq : t.im = -f := by unfold f; ring0
  have hbd : 0 < b * d := Arithmetic.mul_pos_direct hb hd
  have hbdf : 0 < b * d * f := Arithmetic.mul_pos_direct hbd hf
  have hxyNeg : x + y < 0 := by
    have h1 : (u * v).im = (x + y) * (b * d) := by
      rw [mul_im_eq, hux, hvy, huImEq, hvImEq]; ring0
    rw [h1] at huvIm
    rcases trichotomy (x + y) with hpos | h0 | hneg
    · exfalso; exact lt_irrefl (lt_trans (Arithmetic.mul_pos_direct hpos hbd) huvIm)
    · exfalso; rw [h0] at huvIm
      have hz0 : (0 : Rational) * (b * d) = 0 := by ring0
      rw [hz0] at huvIm; exact lt_irrefl huvIm
    · exact hneg
  have huvtImEq : (u * v * t).im = -(x * (y + z) + y * z - 1) * (b * d * f) := by
    rw [mul_im_eq, mul_re_eq, mul_im_eq, hux, hvy, htz, huImEq, hvImEq, htImEq]; ring0
  have hquadNonneg : 0 ≤ x * (y + z) + y * z - 1 := by
    have hnp : (u * v * t).im ≤ 0 := by
      rcases trichotomy (u * v * t).im with hpos | h0 | hneg
      · exact False.elim (huvt ((rayRegion_eq_upper_iff _).mpr (Or.inl hpos)))
      · rw [h0]
      · exact hneg.1
    rw [huvtImEq] at hnp
    cases Basic.le_total 0 (x * (y + z) + y * z - 1) with
    | inl h => exact h
    | inr hle =>
        by_cases h0 : 0 ≤ x * (y + z) + y * z - 1
        · exact h0
        · exfalso
          have hlt : x * (y + z) + y * z - 1 < 0 := ⟨hle, h0⟩
          have hpos := Arithmetic.mul_pos_direct (neg_pos_of_neg hlt) hbdf
          exact not_lt_of_ge hnp hpos
  have hyzNeg : y + z < 0 := by
    rcases trichotomy (y + z) with hpos | h0 | hneg
    · exfalso
      have hxLtNegY : x < -y := by
        have h1 := Arithmetic.add_lt_add_right_direct hxyNeg (-y)
        have hL : x + y + -y = x := by ring0
        have hR : (0 : Rational) + -y = -y := by ring0
        rw [hL, hR] at h1; exact h1
      have hdiffNeg : x - (-y) < 0 := by
        have h1 := Arithmetic.add_lt_add_right_direct hxLtNegY y
        have hL : x + y = x - (-y) := by ring0
        have hR : -y + y = 0 := by ring0
        rw [hL, hR] at h1; exact h1
      have hmulNeg : (x - (-y)) * (y + z) < 0 := mul_neg_of_neg_of_pos hdiffNeg hpos
      have hlt1 : x * (y + z) + y * z - 1 < -(y ^ 2 + 1) := by
        have h1 := Arithmetic.add_lt_add_right_direct hmulNeg (-(y ^ 2 + 1))
        have hL : (x - (-y)) * (y + z) + -(y ^ 2 + 1) = x * (y + z) + y * z - 1 := by ring0
        have hR : (0 : Rational) + -(y ^ 2 + 1) = -(y ^ 2 + 1) := by ring0
        rw [hL, hR] at h1; exact h1
      exact not_lt_of_ge hquadNonneg (lt_trans hlt1 (neg_neg_of_pos (sq_add_one_pos y)))
    · exfalso
      have hval : x * (y + z) + y * z - 1 = -(y ^ 2 + 1) := by
        have hzEq : z = -y := by
          have h1 := congrArg (· + -y) h0
          have hL : y + z + -y = z := by ring0
          have hR : (0 : Rational) + -y = -y := by ring0
          rw [hL, hR] at h1; exact h1
        rw [hzEq]; ring0
      rw [hval] at hquadNonneg
      exact not_lt_of_ge hquadNonneg (neg_neg_of_pos (sq_add_one_pos y))
    · exact hneg
  apply (rayRegion_eq_lower_iff _).mpr
  have hvtIm : (v * t).im = (y + z) * (d * f) := by
    rw [mul_im_eq, hvy, htz, hvImEq, htImEq]; ring0
  rw [hvtIm]
  exact mul_neg_of_neg_of_pos hyzNeg (Arithmetic.mul_pos_direct hd hf)

private theorem lower_triple_left_lower {u v t : Canonical}
    (hu : rayRegion u = .lower) (hv : rayRegion v = .lower) (ht : rayRegion t = .lower)
    (hvt : rayRegion (v * t) = .lower) (huvt : rayRegion (u * v * t) ≠ .upper) :
    rayRegion (u * v) = .lower := by
  have hcomm1 : v * t = t * v := by ring0
  have hcomm2 : u * v * t = t * v * u := by ring0
  have hcomm3 : v * u = u * v := by ring0
  rw [hcomm1] at hvt
  rw [hcomm2] at huvt
  have h := lower_triple_right_lower ht hv hu hvt huvt
  rw [hcomm3] at h
  exact h

private theorem upper_upper_lower_equiv {u v t : Canonical}
    (huNz : u ≠ 0) (hvNz : v ≠ 0) (htNz : t ≠ 0)
    (hu : rayRegion u = .upper) (hv : rayRegion v = .upper) (ht : rayRegion t = .lower)
    (huvt : rayRegion (u * v * t) ≠ .upper) :
    rayRegion (u * v) ≠ .upper ↔ rayRegion (v * t) = .upper := by
  have htIm := (rayRegion_eq_lower_iff t).mp ht
  constructor
  · intro huvNotUp
    by_cases hvtUp : rayRegion (v * t) = .upper
    · exact hvtUp
    · exfalso
      -- Since `v * t ≠ upper` and `u * (v * t) ≠ upper`, `v * t` must be `.lower`!
      have hvtLow : rayRegion (v * t) = .lower := by
        cases hreg : rayRegion (v * t) with
        | upper => exact False.elim (hvtUp hreg)
        | lower => rfl
        | posReal =>
            exfalso
            have hvtNz := mul_ne_zero hvNz htNz
            have ⟨_, hvtRePos⟩ := (rayRegion_eq_posReal_iff hvtNz).mp hreg
            have heq : u * v * t = scale (v * t).re u := by
              have hc : u * v * t = (v * t) * u := by ring0
              rw [hc]; exact mul_posReal_eq_scale hvtNz hreg u
            rw [heq, rayRegion_posScale hvtRePos u] at huvt
            exact huvt hu
      -- Negate `t`: `-t` has `(-t).im > 0`, `v * (-t) = -(v * t)` has `im > 0`,
      -- and `u * v * (-t) = -(u * v * t) ∈ R_+` (whether `u * v * t ∈ R_-` or `R_0`)!
      have hnegT : rayRegion (-t) = .upper :=
        (rayRegion_eq_upper_iff (-t)).mpr (Or.inl (neg_pos_of_neg htIm))
      have hvtNeg : rayRegion (v * (-t)) = .upper := by
        have hvtIm := (rayRegion_eq_lower_iff (v * t)).mp hvtLow
        have himEq : (v * (-t)).im = -((v * t).im) := by
          rw [mul_im_eq, mul_im_eq]
          change v.re * (-t.im) + v.im * (-t.re) = -(v.re * t.im + v.im * t.re); ring0
        exact (rayRegion_eq_upper_iff _).mpr (Or.inl (by rw [himEq]; exact neg_pos_of_neg hvtIm))
      have huvtNeg : rayRegion (u * v * (-t)) = .upper := by
        have huvtNz := mul_ne_zero (mul_ne_zero huNz hvNz) htNz
        have himEq : (u * v * (-t)).im = -((u * v * t).im) := by
          rw [mul_im_eq, mul_im_eq]
          change (u * v).re * (-t.im) + (u * v).im * (-t.re) =
            -((u * v).re * t.im + (u * v).im * t.re); ring0
        have hreEq : (u * v * (-t)).re = -((u * v * t).re) := by
          rw [mul_re_eq, mul_re_eq]
          change (u * v).re * (-t.re) - (u * v).im * (-t.im) =
            -((u * v).re * t.re - (u * v).im * t.im); ring0
        cases hreg : rayRegion (u * v * t) with
        | upper => exact False.elim (huvt hreg)
        | lower =>
            have hlt := (rayRegion_eq_lower_iff _).mp hreg
            exact (rayRegion_eq_upper_iff _).mpr (Or.inl (by rw [himEq]; exact neg_pos_of_neg hlt))
        | posReal =>
            have ⟨him0, hrePos⟩ := (rayRegion_eq_posReal_iff huvtNz).mp hreg
            refine (rayRegion_eq_upper_iff _).mpr (Or.inr ⟨?_, ?_⟩)
            · rw [himEq, him0]; ring0
            · rw [hreEq]; exact neg_neg_of_pos hrePos
      have hImPos := upper_triple_left_im_pos hu hv hnegT hvtNeg huvtNeg
      exact huvNotUp ((rayRegion_eq_upper_iff _).mpr (Or.inl hImPos))
  · intro hvtUp huvUp
    -- Apply `upper_triple_left_im_pos` to `(u, v * t, t⁻¹)`!
    have htInvUp : rayRegion t⁻¹ = .upper :=
      (rayRegion_eq_upper_iff t⁻¹).mpr (Or.inl (inv_im_pos_of_lower htIm))
    have hvt_tInv : v * t * t⁻¹ = v := by
      have hre : v * t * t⁻¹ = v * (t * t⁻¹) := by ring0
      rw [hre, Canonical.mul_inv_cancel t htNz]; ring0
    have huvt_tInv : u * (v * t) * t⁻¹ = u * v := by
      have hre : u * (v * t) * t⁻¹ = u * (v * t * t⁻¹) := by ring0
      rw [hre, hvt_tInv]
    have hImPos := upper_triple_left_im_pos hu hvtUp htInvUp
      (by rw [hvt_tInv]; exact hv) (by rw [huvt_tInv]; exact huvUp)
    have hassoc : u * (v * t) = u * v * t := by ring0
    rw [hassoc] at hImPos
    exact huvt ((rayRegion_eq_upper_iff _).mpr (Or.inl hImPos))

private theorem lower_lower_upper_equiv {u v t : Canonical}
    (huNz : u ≠ 0) (hvNz : v ≠ 0) (htNz : t ≠ 0)
    (hu : rayRegion u = .lower) (hv : rayRegion v = .lower) (ht : rayRegion t = .upper)
    (huvt : rayRegion (u * v * t) = .upper) :
    rayRegion (u * v) = .upper ↔ rayRegion (v * t) = .lower := by
  have huIm := (rayRegion_eq_lower_iff u).mp hu
  have hvIm := (rayRegion_eq_lower_iff v).mp hv
  have huInvUp : rayRegion u⁻¹ = .upper :=
    (rayRegion_eq_upper_iff u⁻¹).mpr (Or.inl (inv_im_pos_of_lower huIm))
  have hvInvUp : rayRegion v⁻¹ = .upper :=
    (rayRegion_eq_upper_iff v⁻¹).mpr (Or.inl (inv_im_pos_of_lower hvIm))
  constructor
  · intro huvUp
    by_cases hvtLow : rayRegion (v * t) = .lower
    · exact hvtLow
    · exfalso
      have hvtUp : rayRegion (v * t) = .upper := by
        cases hreg : rayRegion (v * t) with
        | lower => exact False.elim (hvtLow hreg)
        | upper => rfl
        | posReal =>
            exfalso
            have hvtNz := mul_ne_zero hvNz htNz
            have ⟨_, hvtRePos⟩ := (rayRegion_eq_posReal_iff hvtNz).mp hreg
            have heq : u * v * t = scale (v * t).re u := by
              have hc : u * v * t = (v * t) * u := by ring0
              rw [hc]; exact mul_posReal_eq_scale hvtNz hreg u
            rw [heq, rayRegion_posScale hvtRePos u, hu] at huvt
            cases huvt
      -- Apply `upper_triple_right_im_pos` to `(u * v * t, u⁻¹, v⁻¹)`!
      have hp1 : (u * v * t) * u⁻¹ = v * t := by
        have hre : u * v * t * u⁻¹ = (u * u⁻¹) * (v * t) := by ring0
        rw [hre, Canonical.mul_inv_cancel u huNz]; ring0
      have hp2 : (u * v * t) * u⁻¹ * v⁻¹ = t := by
        rw [hp1]
        have hre : v * t * v⁻¹ = (v * v⁻¹) * t := by ring0
        rw [hre, Canonical.mul_inv_cancel v hvNz]; ring0
      have hInvImPos := upper_triple_right_im_pos huvt huInvUp hvInvUp
        (by rw [hp1]; exact hvtUp) (by rw [hp2]; exact ht)
      have hInvEq : u⁻¹ * v⁻¹ = (u * v)⁻¹ := by
        have huvNz := mul_ne_zero huNz hvNz
        have h1 : (u * v) * (u⁻¹ * v⁻¹) = 1 := by
          have hre : (u * v) * (u⁻¹ * v⁻¹) = (u * u⁻¹) * (v * v⁻¹) := by ring0
          rw [hre, Canonical.mul_inv_cancel u huNz, Canonical.mul_inv_cancel v hvNz]; ring0
        have h2 := congrArg ((u * v)⁻¹ * ·) h1
        have hL : (u * v)⁻¹ * ((u * v) * (u⁻¹ * v⁻¹)) = ((u * v)⁻¹ * (u * v)) * (u⁻¹ * v⁻¹) := by ring0
        rw [hL, Canonical.inv_mul_cancel (u * v) huvNz] at h2
        have h1a : (1 : Canonical) * (u⁻¹ * v⁻¹) = u⁻¹ * v⁻¹ := by ring0
        have h1b : (u * v)⁻¹ * (1 : Canonical) = (u * v)⁻¹ := by ring0
        rw [h1a, h1b] at h2; exact h2
      rw [hInvEq] at hInvImPos
      have huvImNeg := im_neg_of_inv_im_pos (mul_ne_zero huNz hvNz) hInvImPos
      rw [(rayRegion_eq_lower_iff _).mpr huvImNeg] at huvUp
      cases huvUp
  · intro hvtLow
    by_cases huvUp : rayRegion (u * v) = .upper
    · exact huvUp
    · exfalso
      have huvLow : rayRegion (u * v) = .lower := by
        cases hreg : rayRegion (u * v) with
        | upper => exact False.elim (huvUp hreg)
        | lower => rfl
        | posReal => exact False.elim (mul_lower_lower_not_posReal huIm hvIm hreg)
      have hvtIm := (rayRegion_eq_lower_iff (v * t)).mp hvtLow
      have huvIm := (rayRegion_eq_lower_iff (u * v)).mp huvLow
      have hvtInvUp : rayRegion (v * t)⁻¹ = .upper :=
        (rayRegion_eq_upper_iff _).mpr (Or.inl (inv_im_pos_of_lower hvtIm))
      have huvInvUp : rayRegion (u * v)⁻¹ = .upper :=
        (rayRegion_eq_upper_iff _).mpr (Or.inl (inv_im_pos_of_lower huvIm))
      -- Apply `upper_triple_right_im_pos` to `(t, (v * t)⁻¹, u⁻¹)`!
      have hvtNz := mul_ne_zero hvNz htNz
      have huvNz := mul_ne_zero huNz hvNz
      have hp1 : t * (v * t)⁻¹ = v⁻¹ := by
        have h1 : (v * t) * v⁻¹ = t := by
          have hre : (v * t) * v⁻¹ = (v * v⁻¹) * t := by ring0
          rw [hre, Canonical.mul_inv_cancel v hvNz]; ring0
        have h2 := congrArg ((v * t)⁻¹ * ·) h1
        have hL : (v * t)⁻¹ * ((v * t) * v⁻¹) = ((v * t)⁻¹ * (v * t)) * v⁻¹ := by ring0
        have hR : (v * t)⁻¹ * t = t * (v * t)⁻¹ := by ring0
        rw [hL, hR, Canonical.inv_mul_cancel (v * t) hvtNz] at h2
        have h1v : (1 : Canonical) * v⁻¹ = v⁻¹ := by ring0
        rw [h1v] at h2; exact h2.symm
      have hp2 : t * (v * t)⁻¹ * u⁻¹ = (u * v)⁻¹ := by
        rw [hp1]
        have h1 : (u * v) * (v⁻¹ * u⁻¹) = 1 := by
          have hre : (u * v) * (v⁻¹ * u⁻¹) = (u * u⁻¹) * (v * v⁻¹) := by ring0
          rw [hre, Canonical.mul_inv_cancel u huNz, Canonical.mul_inv_cancel v hvNz]; ring0
        have h2 := congrArg ((u * v)⁻¹ * ·) h1
        have hL : (u * v)⁻¹ * ((u * v) * (v⁻¹ * u⁻¹)) = ((u * v)⁻¹ * (u * v)) * (v⁻¹ * u⁻¹) := by ring0
        rw [hL, Canonical.inv_mul_cancel (u * v) huvNz] at h2
        have h1a : (1 : Canonical) * (v⁻¹ * u⁻¹) = v⁻¹ * u⁻¹ := by ring0
        have h1b : (u * v)⁻¹ * (1 : Canonical) = (u * v)⁻¹ := by ring0
        rw [h1a, h1b] at h2; exact h2
      have hInvImPos := upper_triple_right_im_pos ht hvtInvUp huInvUp
        (by rw [hp1]; exact hvInvUp) (by rw [hp2]; exact huvInvUp)
      have huvtNz := mul_ne_zero huvNz htNz
      have hInvEq : (v * t)⁻¹ * u⁻¹ = (u * v * t)⁻¹ := by
        have h1 : (u * v * t) * ((v * t)⁻¹ * u⁻¹) = 1 := by
          have hre : (u * v * t) * ((v * t)⁻¹ * u⁻¹) = ((v * t) * (v * t)⁻¹) * (u * u⁻¹) := by ring0
          rw [hre, Canonical.mul_inv_cancel (v * t) hvtNz, Canonical.mul_inv_cancel u huNz]; ring0
        have h2 := congrArg ((u * v * t)⁻¹ * ·) h1
        have hL : (u * v * t)⁻¹ * ((u * v * t) * ((v * t)⁻¹ * u⁻¹)) =
            ((u * v * t)⁻¹ * (u * v * t)) * ((v * t)⁻¹ * u⁻¹) := by ring0
        rw [hL, Canonical.inv_mul_cancel (u * v * t) huvtNz] at h2
        have h1a : (1 : Canonical) * ((v * t)⁻¹ * u⁻¹) = (v * t)⁻¹ * u⁻¹ := by ring0
        have h1b : (u * v * t)⁻¹ * (1 : Canonical) = (u * v * t)⁻¹ := by ring0
        rw [h1a, h1b] at h2; exact h2
      rw [hInvEq] at hInvImPos
      have huvtImNeg := im_neg_of_inv_im_pos huvtNz hInvImPos
      rw [(rayRegion_eq_lower_iff _).mpr huvtImNeg] at huvt
      cases huvt

/-! ## Public algebraic cocycle laws -/

public section

/-- Exactly one of a nonzero point and its antipode lies on the half-open upper semicircle. -/
theorem rayRegion_neg_upper_iff (z : Canonical) (nz : z ≠ 0) :
    rayRegion (-z) = .upper ↔ rayRegion z ≠ .upper := by
  have opposed (x : Rational) (pos : 0 < x) : ¬ 0 < -x := not_lt_of_gt (neg_neg_of_pos pos)
  constructor
  · intro negative upper
    have first := (rayRegion_eq_upper_iff z).mp upper
    have second := (rayRegion_eq_upper_iff (-z)).mp negative
    rcases first with im | ⟨im, re⟩
    · rcases second with him | ⟨him, _⟩
      · exact opposed _ im him
      · exact (neg_neg_of_pos im).ne him
    · rcases second with him | ⟨_, hre⟩
      · change 0 < -z.im at him
        rw [im, show -(0 : Rational) = 0 by decide] at him
        exact lt_irrefl him
      · exact lt_irrefl (lt_trans (neg_pos_of_neg re) hre)
  · intro outside
    apply (rayRegion_eq_upper_iff (-z)).mpr
    rcases trichotomy z.im with im | im | im
    · exact False.elim (outside ((rayRegion_eq_upper_iff z).mpr (Or.inl im)))
    · rcases trichotomy z.re with re | re | re
      · exact Or.inr ⟨(congrArg Neg.neg im).trans (by decide : -(0 : Rational) = 0), neg_neg_of_pos re⟩
      · exact False.elim (nz (Canonical.ext re im))
      · exact False.elim (outside ((rayRegion_eq_upper_iff z).mpr (Or.inr ⟨im, re⟩)))
    · exact Or.inl (neg_pos_of_neg im)

/-- Multiplication by the negative real unit completes a full turn precisely on the half-open upper semicircle. -/
theorem rayCocycle_neg_one_left (z : Canonical) :
    rayCocycle (-1) z = if rayRegion z = .upper then 1 else 0 := by
  by_cases nz : z = 0
  · subst nz; decide
  unfold rayCocycle
  rw [show rayRegion (-1) = .upper by decide, show (-1 : Canonical) * z = -z by ring0]
  by_cases upper : rayRegion z = .upper
  · rw [ite_eq_left upper, upper]
    cases region : rayRegion (-z) with
    | upper => exact False.elim (((rayRegion_neg_upper_iff z nz).mp region) upper)
    | posReal | lower => rfl
  · rw [ite_eq_right upper]
    cases region : rayRegion z with
    | upper => exact False.elim (upper region)
    | posReal | lower => rfl

/-- Positive rational scaling leaves the ray 2-cocycle strictly unchanged. -/
theorem rayCocycle_posScale {r s : Rational} (hr : 0 < r) (hs : 0 < s) (u v : Canonical) :
    rayCocycle (scale r u) (scale s v) = rayCocycle u v := by
  have hmul : scale r u * scale s v = scale (r * s) (u * v) := by
    apply Canonical.ext
    · change (r * u.re) * (s * v.re) - (r * u.im) * (s * v.im) =
        (r * s) * (u.re * v.re - u.im * v.im); ring0
    · change (r * u.re) * (s * v.im) + (r * u.im) * (s * v.re) =
        (r * s) * (u.re * v.im + u.im * v.re); ring0
  unfold rayCocycle
  rw [hmul, rayRegion_posScale hr u, rayRegion_posScale hs v,
    rayRegion_posScale (Arithmetic.mul_pos_direct hr hs) (u * v)]

/-- The ray 2-cocycle is symmetric in its two arguments. -/
theorem rayCocycle_comm (u v : Canonical) : rayCocycle u v = rayCocycle v u := by
  have hmul : u * v = v * u := by ring0
  unfold rayCocycle
  rw [hmul]
  cases rayRegion u <;> cases rayRegion v <;> cases rayRegion (v * u) <;> rfl

/-- Multiplying by a positive real scalar produces zero cocycle value. -/
theorem rayCocycle_posReal_left {u : Canonical} (hu : rayRegion u = .posReal) (v : Canonical) :
    rayCocycle u v = 0 := by
  unfold rayCocycle
  rw [hu]

/-- Multiplying on the right by a positive real scalar produces zero cocycle value. -/
theorem rayCocycle_posReal_right (u : Canonical) {v : Canonical} (hv : rayRegion v = .posReal) :
    rayCocycle u v = 0 := by
  rw [rayCocycle_comm]; exact rayCocycle_posReal_left hv u

/-- Exact 2-cocycle associativity law on `ℚ(i)ˣ`:
`w(u, v) + w(u * v, t) = w(v, t) + w(u, v * t)`. -/
theorem rayCocycle_assoc {u v t : Canonical} (huNz : u ≠ 0) (hvNz : v ≠ 0) (htNz : t ≠ 0) :
    rayCocycle u v + rayCocycle (u * v) t = rayCocycle v t + rayCocycle u (v * t) := by
  have hassoc : u * v * t = u * (v * t) := by ring0
  cases hu : rayRegion u with
  | posReal =>
      have ⟨_, huRePos⟩ := (rayRegion_eq_posReal_iff huNz).mp hu
      have huv : rayRegion (u * v) = rayRegion v := by
        rw [mul_posReal_eq_scale huNz hu v, rayRegion_posScale huRePos v]
      have h1 : rayCocycle u v = 0 := rayCocycle_posReal_left hu v
      have h2 : rayCocycle u (v * t) = 0 := rayCocycle_posReal_left hu (v * t)
      have h3 : rayCocycle (u * v) t = rayCocycle v t := by
        unfold rayCocycle
        rw [huv, hassoc, mul_posReal_eq_scale huNz hu (v * t), rayRegion_posScale huRePos (v * t)]
      rw [h1, h2, h3]; ring0
  | upper =>
      cases hv : rayRegion v with
      | posReal =>
          have ⟨_, hvRePos⟩ := (rayRegion_eq_posReal_iff hvNz).mp hv
          have huv : rayRegion (u * v) = rayRegion u := by
            have hc : u * v = v * u := by ring0
            rw [hc, mul_posReal_eq_scale hvNz hv u, rayRegion_posScale hvRePos u]
          have hvt : rayRegion (v * t) = rayRegion t := by
            rw [mul_posReal_eq_scale hvNz hv t, rayRegion_posScale hvRePos t]
          have huvt : rayRegion (u * v * t) = rayRegion (u * t) := by
            have hc : u * v * t = v * (u * t) := by ring0
            rw [hc, mul_posReal_eq_scale hvNz hv (u * t), rayRegion_posScale hvRePos (u * t)]
          have h1 : rayCocycle u v = 0 := rayCocycle_posReal_right u hv
          have h2 : rayCocycle v t = 0 := rayCocycle_posReal_left hv t
          have h3 : rayCocycle (u * v) t = rayCocycle u (v * t) := by
            unfold rayCocycle; rw [← hassoc, huv, hvt, huvt, hu]
          rw [h1, h2, h3]
      | upper =>
          cases ht : rayRegion t with
          | posReal =>
              have ⟨_, htRePos⟩ := (rayRegion_eq_posReal_iff htNz).mp ht
              have hvt : rayRegion (v * t) = rayRegion v := by
                have hc : v * t = t * v := by ring0
                rw [hc, mul_posReal_eq_scale htNz ht v, rayRegion_posScale htRePos v]
              have huvt : rayRegion (u * (v * t)) = rayRegion (u * v) := by
                have hc : u * (v * t) = t * (u * v) := by ring0
                rw [hc, mul_posReal_eq_scale htNz ht (u * v), rayRegion_posScale htRePos (u * v)]
              have h1 : rayCocycle (u * v) t = 0 := rayCocycle_posReal_right (u * v) ht
              have h2 : rayCocycle v t = 0 := rayCocycle_posReal_right v ht
              have h3 : rayCocycle u (v * t) = rayCocycle u v := by
                unfold rayCocycle; rw [hvt, huvt, hv]
              rw [h1, h2, h3]; ring0
          | upper =>
              unfold rayCocycle
              rw [hu, hv, ht, ← hassoc]
              match huv : rayRegion (u * v), hvt : rayRegion (v * t),
                  huvt : rayRegion (u * v * t) with
              | .posReal, .upper, .upper | .lower, .upper, .upper =>
                  exfalso
                  have h := upper_triple_left_im_pos hu hv ht hvt huvt
                  rw [(rayRegion_eq_upper_iff _).mpr (Or.inl h)] at huv; cases huv
              | .upper, .posReal, .upper | .upper, .lower, .upper =>
                  exfalso
                  have h := upper_triple_right_im_pos hu hv ht huv huvt
                  rw [(rayRegion_eq_upper_iff _).mpr (Or.inl h)] at hvt; cases hvt
              | .posReal, .posReal, _ | .posReal, .lower, _
              | .lower, .posReal, _ | .lower, .lower, _
              | .upper, .upper, _
              | .posReal, .upper, .posReal | .posReal, .upper, .lower
              | .lower, .upper, .posReal | .lower, .upper, .lower
              | .upper, .posReal, .posReal | .upper, .posReal, .lower
              | .upper, .lower, .posReal | .upper, .lower, .lower => rfl
          | lower =>
              have hposLower : ∀ {a b : Canonical}, a ≠ 0 → rayRegion a = .posReal →
                  rayRegion b = .lower → rayRegion (a * b) = .lower := by
                intro a b ha hpa hlb
                have ⟨_, haRe⟩ := (rayRegion_eq_posReal_iff ha).mp hpa
                rw [mul_posReal_eq_scale ha hpa b, rayRegion_posScale haRe b, hlb]
              unfold rayCocycle
              rw [hu, hv, ht, ← hassoc]
              match huv : rayRegion (u * v), hvt : rayRegion (v * t),
                  huvt : rayRegion (u * v * t) with
              | .posReal, _, .upper =>
                  exfalso
                  have hlow := hposLower (mul_ne_zero huNz hvNz) huv ht
                  rw [hlow] at huvt; cases huvt
              | .posReal, .posReal, .posReal | .posReal, .posReal, .lower
              | .posReal, .lower, .posReal | .posReal, .lower, .lower
              | .lower, .posReal, .posReal | .lower, .posReal, .lower
              | .lower, .lower, .posReal | .lower, .lower, .lower =>
                  exfalso
                  have heq := upper_upper_lower_equiv huNz hvNz htNz hu hv ht (by rw [huvt]; decide)
                  have h1 := heq.mp (by rw [huv]; decide)
                  rw [hvt] at h1; cases h1
              | .upper, .upper, .posReal | .upper, .upper, .lower =>
                  exfalso
                  have heq := upper_upper_lower_equiv huNz hvNz htNz hu hv ht (by rw [huvt]; decide)
                  exact heq.mpr hvt huv
              | .upper, a, .upper | .lower, a, .upper => cases a <;> rfl
              | .upper, .posReal, .posReal | .upper, .posReal, .lower
              | .upper, .lower, .posReal | .upper, .lower, .lower
              | .posReal, .upper, .posReal | .posReal, .upper, .lower
              | .lower, .upper, .posReal | .lower, .upper, .lower => rfl
      | lower =>
          cases ht : rayRegion t with
          | posReal =>
              have ⟨_, htRePos⟩ := (rayRegion_eq_posReal_iff htNz).mp ht
              have hvt : rayRegion (v * t) = rayRegion v := by
                have hc : v * t = t * v := by ring0
                rw [hc, mul_posReal_eq_scale htNz ht v, rayRegion_posScale htRePos v]
              have huvt : rayRegion (u * (v * t)) = rayRegion (u * v) := by
                have hc : u * (v * t) = t * (u * v) := by ring0
                rw [hc, mul_posReal_eq_scale htNz ht (u * v), rayRegion_posScale htRePos (u * v)]
              have h1 : rayCocycle (u * v) t = 0 := rayCocycle_posReal_right (u * v) ht
              have h2 : rayCocycle v t = 0 := rayCocycle_posReal_right v ht
              have h3 : rayCocycle u (v * t) = rayCocycle u v := by
                unfold rayCocycle; rw [hvt, huvt, hv]
              rw [h1, h2, h3]; ring0
          | upper =>
              have hc1 : t * u * v = u * v * t := by ring0
              have hc2 : u * t * v = u * v * t := by ring0
              have hc3 : t * u = u * t := by ring0
              have hc4 : t * v = v * t := by ring0
              unfold rayCocycle
              rw [hu, hv, ht, ← hassoc]
              match huv : rayRegion (u * v), hvt : rayRegion (v * t),
                  huvt : rayRegion (u * v * t) with
              | .posReal, .upper, .posReal | .posReal, .upper, .lower
              | .lower, .upper, .posReal | .lower, .upper, .lower =>
                  exfalso
                  have heq1 := upper_upper_lower_equiv htNz huNz hvNz ht hu hv (by rw [hc1, huvt]; decide)
                  have heq2 := upper_upper_lower_equiv huNz htNz hvNz hu ht hv (by rw [hc2, huvt]; decide)
                  rw [hc3] at heq1
                  have h1 := heq2.mpr (by rw [hc4]; exact hvt)
                  have h2 := heq1.mp h1
                  rw [huv] at h2; cases h2
              | .upper, .posReal, .posReal | .upper, .posReal, .lower
              | .upper, .lower, .posReal | .upper, .lower, .lower =>
                  exfalso
                  have heq1 := upper_upper_lower_equiv htNz huNz hvNz ht hu hv (by rw [hc1, huvt]; decide)
                  have heq2 := upper_upper_lower_equiv huNz htNz hvNz hu ht hv (by rw [hc2, huvt]; decide)
                  rw [hc3] at heq1
                  have h1 := heq1.mpr huv
                  have h2 := heq2.mp h1
                  rw [hc4, hvt] at h2; cases h2
              | a, b, .upper => cases a <;> cases b <;> rfl
              | .posReal, .posReal, .posReal | .posReal, .posReal, .lower
              | .posReal, .lower, .posReal | .posReal, .lower, .lower
              | .lower, .posReal, .posReal | .lower, .posReal, .lower
              | .lower, .lower, .posReal | .lower, .lower, .lower
              | .upper, .upper, .posReal | .upper, .upper, .lower => rfl
          | lower =>
              have hcomm1 : v * t = t * v := by ring0
              have hcomm2 : u * v = v * u := by ring0
              have hcomm3 : u * v * t = t * v * u := by ring0
              unfold rayCocycle
              rw [hu, hv, ht, ← hassoc]
              match huv : rayRegion (u * v), hvt : rayRegion (v * t),
                  huvt : rayRegion (u * v * t) with
              | .posReal, .upper, .upper | .upper, .upper, .upper =>
                  exfalso
                  have heq := lower_lower_upper_equiv htNz hvNz huNz ht hv hu (by rw [← hcomm3]; exact huvt)
                  have h1 := heq.mp (by rw [← hcomm1]; exact hvt)
                  rw [← hcomm2, huv] at h1; cases h1
              | .lower, .posReal, .upper | .lower, .lower, .upper =>
                  exfalso
                  have heq := lower_lower_upper_equiv htNz hvNz huNz ht hv hu (by rw [← hcomm3]; exact huvt)
                  have h1 := heq.mpr (by rw [← hcomm2]; exact huv)
                  rw [← hcomm1, hvt] at h1; cases h1
              | a, b, .posReal | a, b, .lower => cases a <;> cases b <;> rfl
              | .posReal, .posReal, .upper | .posReal, .lower, .upper
              | .upper, .posReal, .upper | .upper, .lower, .upper
              | .lower, .upper, .upper => rfl
  | lower =>
      cases hv : rayRegion v with
      | posReal =>
          have ⟨_, hvRePos⟩ := (rayRegion_eq_posReal_iff hvNz).mp hv
          have huv : rayRegion (u * v) = rayRegion u := by
            have hc : u * v = v * u := by ring0
            rw [hc, mul_posReal_eq_scale hvNz hv u, rayRegion_posScale hvRePos u]
          have hvt : rayRegion (v * t) = rayRegion t := by
            rw [mul_posReal_eq_scale hvNz hv t, rayRegion_posScale hvRePos t]
          have huvt : rayRegion (u * v * t) = rayRegion (u * t) := by
            have hc : u * v * t = v * (u * t) := by ring0
            rw [hc, mul_posReal_eq_scale hvNz hv (u * t), rayRegion_posScale hvRePos (u * t)]
          have h1 : rayCocycle u v = 0 := rayCocycle_posReal_right u hv
          have h2 : rayCocycle v t = 0 := rayCocycle_posReal_left hv t
          have h3 : rayCocycle (u * v) t = rayCocycle u (v * t) := by
            unfold rayCocycle; rw [← hassoc, huv, hvt, huvt, hu]
          rw [h1, h2, h3]
      | upper =>
          cases ht : rayRegion t with
          | posReal =>
              have ⟨_, htRePos⟩ := (rayRegion_eq_posReal_iff htNz).mp ht
              have hvt : rayRegion (v * t) = rayRegion v := by
                have hc : v * t = t * v := by ring0
                rw [hc, mul_posReal_eq_scale htNz ht v, rayRegion_posScale htRePos v]
              have huvt : rayRegion (u * (v * t)) = rayRegion (u * v) := by
                have hc : u * (v * t) = t * (u * v) := by ring0
                rw [hc, mul_posReal_eq_scale htNz ht (u * v), rayRegion_posScale htRePos (u * v)]
              have h1 : rayCocycle (u * v) t = 0 := rayCocycle_posReal_right (u * v) ht
              have h2 : rayCocycle v t = 0 := rayCocycle_posReal_right v ht
              have h3 : rayCocycle u (v * t) = rayCocycle u v := by
                unfold rayCocycle; rw [hvt, huvt, hv]
              rw [h1, h2, h3]; ring0
          | upper =>
              have hcomm1 : v * t = t * v := by ring0
              have hcomm2 : u * v = v * u := by ring0
              have hcomm3 : u * v * t = t * v * u := by ring0
              have hposLower : ∀ {a b : Canonical}, a ≠ 0 → rayRegion a = .posReal →
                  rayRegion b = .lower → rayRegion (b * a) = .lower := by
                intro a b ha hpa hlb
                have ⟨_, haRe⟩ := (rayRegion_eq_posReal_iff ha).mp hpa
                have hc : b * a = a * b := by ring0
                rw [hc, mul_posReal_eq_scale ha hpa b, rayRegion_posScale haRe b, hlb]
              unfold rayCocycle
              rw [hu, hv, ht, ← hassoc]
              match huv : rayRegion (u * v), hvt : rayRegion (v * t),
                  huvt : rayRegion (u * v * t) with
              | _, .posReal, .upper =>
                  exfalso
                  have hlow := hposLower (mul_ne_zero hvNz htNz) hvt hu
                  rw [hassoc, hlow] at huvt; cases huvt
              | .posReal, .posReal, .posReal | .posReal, .posReal, .lower
              | .lower, .posReal, .posReal | .lower, .posReal, .lower
              | .posReal, .lower, .posReal | .posReal, .lower, .lower
              | .lower, .lower, .posReal | .lower, .lower, .lower =>
                  exfalso
                  have heq := upper_upper_lower_equiv htNz hvNz huNz ht hv hu (by rw [← hcomm3, huvt]; decide)
                  have h1 := heq.mp (by rw [← hcomm1, hvt]; decide)
                  rw [← hcomm2, huv] at h1; cases h1
              | .upper, .upper, .posReal | .upper, .upper, .lower =>
                  exfalso
                  have heq := upper_upper_lower_equiv htNz hvNz huNz ht hv hu (by rw [← hcomm3, huvt]; decide)
                  exact heq.mpr (by rw [← hcomm2]; exact huv) (by rw [← hcomm1]; exact hvt)
              | a, .upper, .upper | a, .lower, .upper => cases a <;> rfl
              | .upper, .posReal, .posReal | .upper, .posReal, .lower
              | .upper, .lower, .posReal | .upper, .lower, .lower
              | .posReal, .upper, .posReal | .posReal, .upper, .lower
              | .lower, .upper, .posReal | .lower, .upper, .lower => rfl
          | lower =>
              have hc1 : u * t * v = u * v * t := by ring0
              have hc2 : t * u * v = u * v * t := by ring0
              have hc3 : t * u = u * t := by ring0
              have hc4 : t * v = v * t := by ring0
              unfold rayCocycle
              rw [hu, hv, ht, ← hassoc]
              match huv : rayRegion (u * v), hvt : rayRegion (v * t),
                  huvt : rayRegion (u * v * t) with
              | .posReal, .lower, .upper | .upper, .lower, .upper =>
                  exfalso
                  have heq1 := lower_lower_upper_equiv huNz htNz hvNz hu ht hv (by rw [hc1]; exact huvt)
                  have heq2 := lower_lower_upper_equiv htNz huNz hvNz ht hu hv (by rw [hc2]; exact huvt)
                  rw [hc3] at heq2
                  have h1 := heq1.mpr (by rw [hc4]; exact hvt)
                  have h2 := heq2.mp h1
                  rw [huv] at h2; cases h2
              | .lower, .posReal, .upper | .lower, .upper, .upper =>
                  exfalso
                  have heq1 := lower_lower_upper_equiv huNz htNz hvNz hu ht hv (by rw [hc1]; exact huvt)
                  have heq2 := lower_lower_upper_equiv htNz huNz hvNz ht hu hv (by rw [hc2]; exact huvt)
                  rw [hc3] at heq2
                  have h1 := heq2.mpr huv
                  have h2 := heq1.mp h1
                  rw [hc4, hvt] at h2; cases h2
              | a, b, .posReal | a, b, .lower => cases a <;> cases b <;> rfl
              | .posReal, .posReal, .upper | .posReal, .upper, .upper
              | .upper, .posReal, .upper | .upper, .upper, .upper
              | .lower, .lower, .upper => rfl
      | lower =>
          cases ht : rayRegion t with
          | posReal =>
              have ⟨_, htRePos⟩ := (rayRegion_eq_posReal_iff htNz).mp ht
              have hvt : rayRegion (v * t) = rayRegion v := by
                have hc : v * t = t * v := by ring0
                rw [hc, mul_posReal_eq_scale htNz ht v, rayRegion_posScale htRePos v]
              have huvt : rayRegion (u * (v * t)) = rayRegion (u * v) := by
                have hc : u * (v * t) = t * (u * v) := by ring0
                rw [hc, mul_posReal_eq_scale htNz ht (u * v), rayRegion_posScale htRePos (u * v)]
              have h1 : rayCocycle (u * v) t = 0 := rayCocycle_posReal_right (u * v) ht
              have h2 : rayCocycle v t = 0 := rayCocycle_posReal_right v ht
              have h3 : rayCocycle u (v * t) = rayCocycle u v := by
                unfold rayCocycle; rw [hvt, huvt, hv]
              rw [h1, h2, h3]; ring0
          | upper =>
              unfold rayCocycle
              rw [hu, hv, ht, ← hassoc]
              match huv : rayRegion (u * v), hvt : rayRegion (v * t),
                  huvt : rayRegion (u * v * t) with
              | .upper, .posReal, .upper | .upper, .upper, .upper =>
                  exfalso
                  have heq := lower_lower_upper_equiv huNz hvNz htNz hu hv ht huvt
                  have h1 := heq.mp huv
                  rw [hvt] at h1; cases h1
              | .posReal, .lower, .upper | .lower, .lower, .upper =>
                  exfalso
                  have heq := lower_lower_upper_equiv huNz hvNz htNz hu hv ht huvt
                  have h1 := heq.mpr hvt
                  rw [huv] at h1; cases h1
              | a, b, .posReal | a, b, .lower => cases a <;> cases b <;> rfl
              | .posReal, .posReal, .upper | .posReal, .upper, .upper
              | .lower, .posReal, .upper | .lower, .upper, .upper
              | .upper, .lower, .upper => rfl
          | lower =>
              unfold rayCocycle
              rw [hu, hv, ht, ← hassoc]
              match huv : rayRegion (u * v), hvt : rayRegion (v * t),
                  huvt : rayRegion (u * v * t) with
              | .posReal, _, _ =>
                  exfalso
                  exact mul_lower_lower_not_posReal
                    ((rayRegion_eq_lower_iff u).mp hu) ((rayRegion_eq_lower_iff v).mp hv) huv
              | _, .posReal, _ =>
                  exfalso
                  exact mul_lower_lower_not_posReal
                    ((rayRegion_eq_lower_iff v).mp hv) ((rayRegion_eq_lower_iff t).mp ht) hvt
              | .lower, .upper, .posReal | .lower, .upper, .lower =>
                  exfalso
                  have h1 := lower_triple_right_lower hu hv ht huv (by rw [huvt]; decide)
                  rw [hvt] at h1; cases h1
              | .upper, .lower, .posReal | .upper, .lower, .lower =>
                  exfalso
                  have h1 := lower_triple_left_lower hu hv ht hvt (by rw [huvt]; decide)
                  rw [huv] at h1; cases h1
              | .upper, .upper, _ | .lower, .lower, _
              | .upper, .lower, .upper | .lower, .upper, .upper => rfl

/-- Exact conjugation cut characterization: `w(u, conj u) = 1` iff `u` lies on the negative
real ray `(-∞, 0)`, and `0` otherwise. -/
theorem rayCocycle_conj {u : Canonical} (hu : u ≠ 0) :
    rayCocycle u (Canonical.conj u) = if u.im = 0 ∧ u.re < 0 then 1 else 0 := by
  have hprod : u * Canonical.conj u = scale (Canonical.normSq u) 1 := by
    apply Canonical.ext
    · change u.re * u.re - u.im * (-u.im) = Canonical.normSq u * 1
      unfold Canonical.normSq; ring0
    · change u.re * (-u.im) + u.im * u.re = Canonical.normSq u * 0; ring0
  have hprodReg : rayRegion (u * Canonical.conj u) = .posReal := by
    rw [hprod, rayRegion_posScale (normSq_pos hu) 1]
    exact (rayRegion_eq_posReal_iff (by decide +kernel)).mpr ⟨rfl, by decide +kernel⟩
  unfold rayCocycle
  rw [hprodReg]
  rcases trichotomy u.im with himPos | him0 | himNeg
  · have huUp : rayRegion u = .upper := (rayRegion_eq_upper_iff u).mpr (Or.inl himPos)
    have hcuLow : rayRegion (Canonical.conj u) = .lower :=
      (rayRegion_eq_lower_iff _).mpr (by rw [conj_im_eq]; exact neg_neg_of_pos himPos)
    rw [huUp, hcuLow]
    have hnot : ¬(u.im = 0 ∧ u.re < 0) := fun h => by rw [h.1] at himPos; exact lt_irrefl himPos
    rw [ite_eq_right hnot]
  · rcases trichotomy u.re with hrePos | hre0 | hreNeg
    · have huPos : rayRegion u = .posReal := (rayRegion_eq_posReal_iff hu).mpr ⟨him0, hrePos⟩
      rw [huPos]
      have hnot : ¬(u.im = 0 ∧ u.re < 0) := fun h => lt_irrefl (lt_trans hrePos h.2)
      rw [ite_eq_right hnot]
    · exact False.elim (hu (Canonical.ext hre0 him0))
    · have huUp : rayRegion u = .upper := (rayRegion_eq_upper_iff u).mpr (Or.inr ⟨him0, hreNeg⟩)
      have hcuUp : rayRegion (Canonical.conj u) = .upper := by
        refine (rayRegion_eq_upper_iff _).mpr (Or.inr ⟨?_, ?_⟩)
        · rw [conj_im_eq, him0]; ring0
        · rw [conj_re_eq]; exact hreNeg
      rw [huUp, hcuUp, ite_eq_left ⟨him0, hreNeg⟩]
  · have huLow : rayRegion u = .lower := (rayRegion_eq_lower_iff u).mpr himNeg
    have hcuUp : rayRegion (Canonical.conj u) = .upper :=
      (rayRegion_eq_upper_iff _).mpr (Or.inl (by rw [conj_im_eq]; exact neg_pos_of_neg himNeg))
    rw [huLow, hcuUp]
    have hnot : ¬(u.im = 0 ∧ u.re < 0) := fun h => by rw [h.1] at himNeg; exact lt_irrefl himNeg
    rw [ite_eq_right hnot]

/-- Two scalars in the open right half-plane `Re > 0` have zero ray cocycle. -/
theorem rayCocycle_rightHalfPlane_zero {u v : Canonical} (hu : 0 < u.re) (hv : 0 < v.re) :
    rayCocycle u v = 0 := by
  unfold rayCocycle
  rcases trichotomy u.im with huPos | hu0 | huNeg
  · have hru := (rayRegion_eq_upper_iff u).mpr (Or.inl huPos)
    rcases trichotomy v.im with hvPos | hv0 | hvNeg
    · have hrv := (rayRegion_eq_upper_iff v).mpr (Or.inl hvPos)
      have huvPos : 0 < (u * v).im := by
        rw [mul_im_eq]
        exact add_pos (Arithmetic.mul_pos_direct hu hvPos) (Arithmetic.mul_pos_direct huPos hv)
      rw [hru, hrv, (rayRegion_eq_upper_iff _).mpr (Or.inl huvPos)]
    · rw [hru, (rayRegion_eq_posReal_iff (nonzero_of_re_pos hv)).mpr ⟨hv0, hv⟩]
    · rw [hru, (rayRegion_eq_lower_iff v).mpr hvNeg]
  · rw [(rayRegion_eq_posReal_iff (nonzero_of_re_pos hu)).mpr ⟨hu0, hu⟩]
  · have hru := (rayRegion_eq_lower_iff u).mpr huNeg
    rcases trichotomy v.im with hvPos | hv0 | hvNeg
    · rw [hru, (rayRegion_eq_upper_iff v).mpr (Or.inl hvPos)]
    · rw [hru, (rayRegion_eq_posReal_iff (nonzero_of_re_pos hv)).mpr ⟨hv0, hv⟩]
    · have hrv := (rayRegion_eq_lower_iff v).mpr hvNeg
      have huvNeg : (u * v).im < 0 := by
        rw [mul_im_eq]
        exact add_neg (mul_neg_of_pos_of_neg hu hvNeg) (mul_neg_of_neg_of_pos huNeg hv)
      rw [hru, hrv, (rayRegion_eq_lower_iff _).mpr huvNeg]

/-- A scalar `δ` in the small rational sector `Re δ > 0 ∧ 3 * |Im δ| ≤ Re δ` (stated without
`abs` as `-Re δ ≤ 3 * Im δ ∧ 3 * Im δ ≤ Re δ`). -/
@[expose] def InSmallSector (δ : Canonical) : Prop :=
  0 < δ.re ∧ -(δ.re) ≤ 3 * δ.im ∧ 3 * δ.im ≤ δ.re

/-- Small-sector scalars are nonzero. -/
theorem inSmallSector_ne_zero {δ : Canonical} (h : InSmallSector δ) : δ ≠ 0 :=
  nonzero_of_re_pos h.1

/-- Conjugation preserves the small rational sector. -/
theorem inSmallSector_conj {δ : Canonical} (h : InSmallSector δ) :
    InSmallSector (Canonical.conj δ) := by
  refine ⟨h.1, ?_, ?_⟩
  · change -(δ.re) ≤ 3 * (-δ.im)
    have h1 := Arithmetic.neg_le_neg_direct h.2.2
    have hL : -(3 * δ.im) = 3 * (-δ.im) := by ring0
    rw [hL] at h1; exact h1
  · change 3 * (-δ.im) ≤ δ.re
    have h1 := Arithmetic.neg_le_neg_direct h.2.1
    have hL : -(3 * δ.im) = 3 * (-δ.im) := by ring0
    have hR : -(-(δ.re)) = δ.re := by ring0
    rw [hL, hR] at h1; exact h1

/-- Product of two right-half-plane scalars with tangent bounds `|Im u| ≤ a * Re u` and
`|Im v| ≤ b * Re v` (`a, b ≥ 0`, `a * b < 1`) stays in `Re > 0` with tangent bound
`(a + b) / (1 - a * b)`. -/
private theorem sector_mul_bound {u v : Canonical} {a b : Rational}
    (hu : 0 < u.re) (hv : 0 < v.re)
    (huLo : -(a * u.re) ≤ u.im) (huHi : u.im ≤ a * u.re)
    (hvLo : -(b * v.re) ≤ v.im) (hvHi : v.im ≤ b * v.re)
    (hab : a * b < 1) :
    0 < (u * v).re ∧
      -((a + b) * (u.re * v.re)) ≤ (u * v).im ∧ (u * v).im ≤ (a + b) * (u.re * v.re) ∧
      (1 - a * b) * (u.re * v.re) ≤ (u * v).re := by
  have huvPos : 0 < u.re * v.re := Arithmetic.mul_pos_direct hu hv
  have h1ab : 0 < 1 - a * b := by
    have h := Arithmetic.add_lt_add_right_direct hab (-(a * b))
    have hL : a * b + -(a * b) = 0 := by ring0
    have hR : (1 : Rational) + -(a * b) = 1 - a * b := by ring0
    rw [hL, hR] at h; exact h
  -- Bound `u.im * v.im ≤ a * b * (u.re * v.re)` by splitting on sign of `u.im`:
  have himProd : u.im * v.im ≤ a * b * (u.re * v.re) := by
    cases Basic.le_total 0 u.im with
    | inl huNn =>
        have h1 : u.im * v.im ≤ u.im * (b * v.re) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct hvHi huNn
        have hbNn : 0 ≤ b * v.re := by
          have hsum := Arithmetic.add_le_add_direct hvLo hvHi
          have hL : -(b * v.re) + v.im ≤ v.im + b * v.re := hsum
          have h2 := Arithmetic.add_le_add_right_direct hL (b * v.re - v.im)
          have hA : -(b * v.re) + v.im + (b * v.re - v.im) = 0 := by ring0
          have hB : v.im + b * v.re + (b * v.re - v.im) = 2 * (b * v.re) := by ring0
          rw [hA, hB] at h2
          have h3 := Arithmetic.mul_le_mul_of_nonneg_left_direct h2
            (by decide +kernel : (0 : Rational) ≤ (1 : Rational) / 2)
          have hA2 : (1 : Rational) / 2 * 0 = 0 := by ring0
          have hB2 : (1 : Rational) / 2 * (2 * (b * v.re)) = b * v.re := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hc : (2 : Rational)⁻¹ * 2 = 1 := by decide +kernel
            have hre : 1 * (2 : Rational)⁻¹ * (2 * (b * v.re)) = ((2 : Rational)⁻¹ * 2) * (b * v.re) := by ring0
            rw [hre, hc]; ring0
          rw [hA2, hB2] at h3; exact h3
        have h2 : u.im * (b * v.re) ≤ (a * u.re) * (b * v.re) :=
          Arithmetic.mul_le_mul_of_nonneg_right_direct huHi hbNn
        have hR : (a * u.re) * (b * v.re) = a * b * (u.re * v.re) := by ring0
        rw [hR] at h2; exact h1.trans h2
    | inr huNp =>
        have hnegU : 0 ≤ -u.im := by
          have h := Arithmetic.neg_le_neg_direct huNp
          have h0 : -(0 : Rational) = 0 := by ring0
          rw [h0] at h; exact h
        have hnegUHi : -u.im ≤ a * u.re := by
          have h := Arithmetic.neg_le_neg_direct huLo
          have hR : -(-(a * u.re)) = a * u.re := by ring0
          rw [hR] at h; exact h
        have hnegVHi : -v.im ≤ b * v.re := by
          have h := Arithmetic.neg_le_neg_direct hvLo
          have hR : -(-(b * v.re)) = b * v.re := by ring0
          rw [hR] at h; exact h
        have h1 : (-u.im) * (-v.im) ≤ (-u.im) * (b * v.re) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct hnegVHi hnegU
        have hbNn : 0 ≤ b * v.re := by
          have hsum := Arithmetic.add_le_add_direct hvLo hvHi
          have h2 := Arithmetic.add_le_add_right_direct hsum (b * v.re - v.im)
          have hA : -(b * v.re) + v.im + (b * v.re - v.im) = 0 := by ring0
          have hB : v.im + b * v.re + (b * v.re - v.im) = 2 * (b * v.re) := by ring0
          rw [hA, hB] at h2
          have h3 := Arithmetic.mul_le_mul_of_nonneg_left_direct h2
            (by decide +kernel : (0 : Rational) ≤ (1 : Rational) / 2)
          have hA2 : (1 : Rational) / 2 * 0 = 0 := by ring0
          have hB2 : (1 : Rational) / 2 * (2 * (b * v.re)) = b * v.re := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hc : (2 : Rational)⁻¹ * 2 = 1 := by decide +kernel
            have hre : 1 * (2 : Rational)⁻¹ * (2 * (b * v.re)) = ((2 : Rational)⁻¹ * 2) * (b * v.re) := by ring0
            rw [hre, hc]; ring0
          rw [hA2, hB2] at h3; exact h3
        have h2 : (-u.im) * (b * v.re) ≤ (a * u.re) * (b * v.re) :=
          Arithmetic.mul_le_mul_of_nonneg_right_direct hnegUHi hbNn
        have hL : (-u.im) * (-v.im) = u.im * v.im := by ring0
        have hR : (a * u.re) * (b * v.re) = a * b * (u.re * v.re) := by ring0
        rw [hL] at h1; rw [hR] at h2; exact h1.trans h2
  have hreLow : (1 - a * b) * (u.re * v.re) ≤ (u * v).re := by
    rw [mul_re_eq]
    have h := Arithmetic.add_le_add_direct (Basic.le_refl (u.re * v.re))
      (Arithmetic.neg_le_neg_direct himProd)
    have hL : u.re * v.re + -(a * b * (u.re * v.re)) = (1 - a * b) * (u.re * v.re) := by ring0
    have hR : u.re * v.re + -(u.im * v.im) = u.re * v.re - u.im * v.im := by ring0
    rw [hL, hR] at h; exact h
  have hrePos : 0 < (u * v).re := lt_of_lt_of_le (Arithmetic.mul_pos_direct h1ab huvPos) hreLow
  have himLo : -((a + b) * (u.re * v.re)) ≤ (u * v).im := by
    rw [mul_im_eq]
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hvLo hu.1
    have h2 := Arithmetic.mul_le_mul_of_nonneg_right_direct huLo hv.1
    have hsum := Arithmetic.add_le_add_direct h1 h2
    have hL : u.re * -(b * v.re) + -(a * u.re) * v.re = -((a + b) * (u.re * v.re)) := by ring0
    rw [hL] at hsum; exact hsum
  have himHi : (u * v).im ≤ (a + b) * (u.re * v.re) := by
    rw [mul_im_eq]
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hvHi hu.1
    have h2 := Arithmetic.mul_le_mul_of_nonneg_right_direct huHi hv.1
    have hsum := Arithmetic.add_le_add_direct h1 h2
    have hR : u.re * (b * v.re) + (a * u.re) * v.re = (a + b) * (u.re * v.re) := by ring0
    rw [hR] at hsum; exact hsum
  exact ⟨hrePos, himLo, himHi, hreLow⟩

private theorem smallSector_ratio {δ : Canonical} (h : InSmallSector δ) :
    -((1 : Rational) / 3 * δ.re) ≤ δ.im ∧ δ.im ≤ (1 : Rational) / 3 * δ.re := by
  have h3inv : (0 : Rational) ≤ (1 : Rational) / 3 := by decide +kernel
  have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct h.2.1 h3inv
  have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct h.2.2 h3inv
  have hc : ((1 : Rational) / 3) * 3 = 1 := by decide +kernel
  have hL : (1 : Rational) / 3 * (3 * δ.im) = δ.im := by
    have hre : (1 : Rational) / 3 * (3 * δ.im) = (((1 : Rational) / 3) * 3) * δ.im := by ring0
    rw [hre, hc]; ring0
  have hneg : (1 : Rational) / 3 * (-δ.re) = -((1 : Rational) / 3 * δ.re) := by ring0
  rw [hL, hneg] at h1
  rw [hL] at h2
  exact ⟨h1, h2⟩

private theorem tangent_step {z : Canonical} {p q m : Rational}
    (_hm : 0 < m) (hLo : -(p * m) ≤ z.im) (hHi : z.im ≤ p * m)
    (hre : q * m ≤ z.re) (hq : 0 < q) (hp : 0 ≤ p) :
    -((p / q) * z.re) ≤ z.im ∧ z.im ≤ (p / q) * z.re := by
  have hpqNn : 0 ≤ p / q := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    exact Arithmetic.mul_nonneg_direct hp (Field.inv_pos_direct hq).1
  have hscale := Arithmetic.mul_le_mul_of_nonneg_left_direct hre hpqNn
  have hcan : (p / q) * (q * m) = p * m := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre2 : p * q⁻¹ * (q * m) = p * (q⁻¹ * q) * m := by ring0
    rw [hre2, Fraction.Field.inv_mul_cancel q (pos_ne_zero hq)]; ring0
  rw [hcan] at hscale
  exact ⟨(Arithmetic.neg_le_neg_direct hscale).trans hLo, hHi.trans hscale⟩

/-- If four link perturbations `δ₁, δ₂, δ₃, δ₄` lie in the small rational sector
`Re δ > 0 ∧ 3 * |Im δ| ≤ Re δ`, then all four partial products remain in `Re > 0`
and their plaquette cocycle sum vanishes identically (`plaquetteCocycle δ₁ δ₂ δ₃ δ₄ = 0`). -/
theorem rayCocycle_sector_quadruple {δ₁ δ₂ δ₃ δ₄ : Canonical}
    (h₁ : InSmallSector δ₁) (h₂ : InSmallSector δ₂)
    (h₃ : InSmallSector δ₃) (h₄ : InSmallSector δ₄) :
    0 < (δ₁ * δ₂).re ∧ 0 < (δ₁ * δ₂ * δ₃).re ∧ 0 < (δ₁ * δ₂ * δ₃ * δ₄).re ∧
      plaquetteCocycle δ₁ δ₂ δ₃ δ₄ = 0 := by
  have r₁ := smallSector_ratio h₁
  have r₂ := smallSector_ratio h₂
  have r₃ := smallSector_ratio h₃
  have r₄ := smallSector_ratio h₄
  have s12 := sector_mul_bound h₁.1 h₂.1 r₁.1 r₁.2 r₂.1 r₂.2 (by decide +kernel)
  have t12 := tangent_step (Arithmetic.mul_pos_direct h₁.1 h₂.1) s12.2.1 s12.2.2.1 s12.2.2.2
    (by decide +kernel) (by decide +kernel)
  have h12val : ((1 : Rational) / 3 + (1 : Rational) / 3) /
      (1 - (1 : Rational) / 3 * ((1 : Rational) / 3)) = (3 : Rational) / 4 := by decide +kernel
  rw [h12val] at t12
  have s123 := sector_mul_bound s12.1 h₃.1 t12.1 t12.2 r₃.1 r₃.2 (by decide +kernel)
  have t123 := tangent_step (Arithmetic.mul_pos_direct s12.1 h₃.1) s123.2.1 s123.2.2.1 s123.2.2.2
    (by decide +kernel) (by decide +kernel)
  have h123val : ((3 : Rational) / 4 + (1 : Rational) / 3) /
      (1 - (3 : Rational) / 4 * ((1 : Rational) / 3)) = (13 : Rational) / 9 := by decide +kernel
  rw [h123val] at t123
  have s1234 := sector_mul_bound s123.1 h₄.1 t123.1 t123.2 r₄.1 r₄.2 (by decide +kernel)
  refine ⟨s12.1, s123.1, s1234.1, ?_⟩
  unfold plaquetteCocycle
  rw [rayCocycle_rightHalfPlane_zero h₁.1 h₂.1,
    rayCocycle_rightHalfPlane_zero s12.1 h₃.1,
    rayCocycle_rightHalfPlane_zero s123.1 h₄.1]
  rfl

/-- Exact 4-link plaquette cocycle under edgewise product perturbation:
`n_□(u₁ δ₁, u₂ δ₂, u₃ δ₃, u₄ δ₄) - n_□(u₁, u₂, u₃, u₄) =
 n_□(δ₁, δ₂, δ₃, δ₄) + w(u₁ u₂ u₃ u₄, δ₁ δ₂ δ₃ δ₄) - ∑ w(u_k, δ_k)`. -/
theorem plaquetteCocycle_mul_perturbation {u₁ u₂ u₃ u₄ δ₁ δ₂ δ₃ δ₄ : Canonical}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0) (hu₄ : u₄ ≠ 0)
    (hδ₁ : δ₁ ≠ 0) (hδ₂ : δ₂ ≠ 0) (hδ₃ : δ₃ ≠ 0) (hδ₄ : δ₄ ≠ 0) :
    plaquetteCocycle (u₁ * δ₁) (u₂ * δ₂) (u₃ * δ₃) (u₄ * δ₄) -
      plaquetteCocycle u₁ u₂ u₃ u₄ =
      plaquetteCocycle δ₁ δ₂ δ₃ δ₄ +
        rayCocycle (u₁ * u₂ * u₃ * u₄) (δ₁ * δ₂ * δ₃ * δ₄) -
        (rayCocycle u₁ δ₁ + rayCocycle u₂ δ₂ + rayCocycle u₃ δ₃ + rayCocycle u₄ δ₄) := by
  -- 2-factor perturbation identity:
  -- `w(a * d1, b * d2) + w(a, d1) + w(b, d2) = w(a, b) + w(d1, d2) + w(a * b, d1 * d2)`.
  have h2 : ∀ {a b d1 d2 : Canonical}, a ≠ 0 → b ≠ 0 → d1 ≠ 0 → d2 ≠ 0 →
      rayCocycle (a * d1) (b * d2) + rayCocycle a d1 + rayCocycle b d2 =
        rayCocycle a b + rayCocycle d1 d2 + rayCocycle (a * b) (d1 * d2) := by
    intro a b d1 d2 ha hb hd1 hd2
    have e1 := rayCocycle_assoc ha hd1 (mul_ne_zero hb hd2)
    have e2 := rayCocycle_assoc hd1 hb hd2
    have e3 := rayCocycle_assoc ha hb (mul_ne_zero hd1 hd2)
    have hcomm1 : d1 * b = b * d1 := by ring0
    have hcomm2 : d1 * (b * d2) = b * (d1 * d2) := by ring0
    have hcomm3 : a * (b * d1) = a * b * d1 := by ring0
    have hcomm4 : a * b * d1 * d2 = a * b * (d1 * d2) := by ring0
    have e4 := rayCocycle_assoc (mul_ne_zero ha hb) hd1 hd2
    rw [hcomm2] at e1
    rw [hcomm1, rayCocycle_comm d1 b] at e2
    -- Also link `w(b * d1, d2)` vs `w(b, d1 * d2)` via `rayCocycle_assoc hb hd1 hd2`:
    have e5 := rayCocycle_assoc hb hd1 hd2
    have hcomm5 : rayCocycle (a * d1) (b * d2) = rayCocycle (a * d1) (b * d2) := rfl
    clear hcomm3 hcomm4 hcomm5 e4
    -- From e1: `w(a, d1) + w(a*d1, b*d2) = w(d1, b*d2) + w(a, b*(d1*d2))`
    -- From e2: `w(b, d1) + w(b*d1, d2) = w(b, d2) + w(d1, b*d2)` -> `w(d1, b*d2) = w(b, d1) + w(b*d1, d2) - w(b, d2)`
    -- Wait: `e2` is `w(d1, b) + w(d1*b, d2) = w(b, d2) + w(d1, b*d2)`!
    -- From e5: `w(b, d1) + w(b*d1, d2) = w(d1, d2) + w(b, d1*d2)`!
    -- From e3: `w(a, b) + w(a*b, d1*d2) = w(b, d1*d2) + w(a, b*(d1*d2))`!
    -- Combining e1, e2, e5, e3 eliminates `w(d1, b*d2)`, `w(b, d1) + w(b*d1, d2)`, `w(b, d1*d2)`, `w(a, b*(d1*d2))`!
    omega0
  have hu12 := mul_ne_zero hu₁ hu₂
  have hu123 := mul_ne_zero hu12 hu₃
  have hδ12 := mul_ne_zero hδ₁ hδ₂
  have hδ123 := mul_ne_zero hδ12 hδ₃
  have s1 := h2 hu₁ hu₂ hδ₁ hδ₂
  have s2 := h2 hu12 hu₃ hδ12 hδ₃
  have s3 := h2 hu123 hu₄ hδ123 hδ₄
  have hc1 : (u₁ * δ₁) * (u₂ * δ₂) = (u₁ * u₂) * (δ₁ * δ₂) := by ring0
  have hc2 : (u₁ * u₂) * (δ₁ * δ₂) * (u₃ * δ₃) = (u₁ * u₂ * u₃) * (δ₁ * δ₂ * δ₃) := by ring0
  unfold plaquetteCocycle
  rw [hc1, hc2]
  omega0

/-- Exact 2-factor cocycle law under non-unit rational vertex gauge transformation
`a' = conj λ₀ * a * λ₁`, `b' = conj λ₁ * b * λ₂`. -/
theorem rayCocycle_gauge_mul {a b l₀ l₁ l₂ : Canonical}
    (ha : a ≠ 0) (hb : b ≠ 0) (hl₀ : l₀ ≠ 0) (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) :
    let Δ := fun (u ls le : Canonical) =>
      rayCocycle (Canonical.conj ls) u + rayCocycle (Canonical.conj ls * u) le
    rayCocycle (Canonical.conj l₀ * a * l₁) (Canonical.conj l₁ * b * l₂) +
        Δ a l₀ l₁ + Δ b l₁ l₂ =
      rayCocycle a b + Δ (a * b) l₀ l₂ + rayCocycle l₁ (Canonical.conj l₁) := by
  intro Δ
  dsimp only [Δ]
  have hcl₀ : Canonical.conj l₀ ≠ 0 := Canonical.conj_ne_zero hl₀
  have hcl₁ : Canonical.conj l₁ ≠ 0 := Canonical.conj_ne_zero hl₁
  have hnorm1 : l₁ * Canonical.conj l₁ = scale (Canonical.normSq l₁) 1 := by
    apply Canonical.ext
    · change l₁.re * l₁.re - l₁.im * (-l₁.im) = Canonical.normSq l₁ * 1
      unfold Canonical.normSq; ring0
    · change l₁.re * (-l₁.im) + l₁.im * l₁.re = Canonical.normSq l₁ * 0; ring0
  have hnorm1Pos : 0 < Canonical.normSq l₁ := normSq_pos hl₁
  -- Use `rayCocycle_assoc` to peel off `l₁` and `conj l₁`, and collapse `l₁ * conj l₁ = scale ‖l₁‖² 1`!
  have e1 := rayCocycle_assoc (mul_ne_zero hcl₀ ha) hl₁ (mul_ne_zero (mul_ne_zero hcl₁ hb) hl₂)
  have e2 := rayCocycle_assoc hl₁ (mul_ne_zero hcl₁ hb) hl₂
  have e3 := rayCocycle_assoc hl₁ hcl₁ hb
  have e4 := rayCocycle_assoc hcl₀ ha (mul_ne_zero hb hl₂)
  have e5 := rayCocycle_assoc ha hb hl₂
  have e6 := rayCocycle_assoc (mul_ne_zero hcl₀ (mul_ne_zero ha hb)) (by decide +kernel : (1 : Canonical) ≠ 0) hl₂
  clear e6
  -- Simplify `l₁ * (conj l₁ * b) = scale ‖l₁‖² b`:
  have hs1 : l₁ * (Canonical.conj l₁ * b) = scale (Canonical.normSq l₁) b := by
    have hre : l₁ * (Canonical.conj l₁ * b) = (l₁ * Canonical.conj l₁) * b := by ring0
    rw [hre, hnorm1]
    apply Canonical.ext
    · change Canonical.normSq l₁ * 1 * b.re - Canonical.normSq l₁ * 0 * b.im =
        Canonical.normSq l₁ * b.re; ring0
    · change Canonical.normSq l₁ * 1 * b.im + Canonical.normSq l₁ * 0 * b.re =
        Canonical.normSq l₁ * b.im; ring0
  have hs2 : l₁ * (Canonical.conj l₁ * b * l₂) = scale (Canonical.normSq l₁) (b * l₂) := by
    have hre : l₁ * (Canonical.conj l₁ * b * l₂) = l₁ * (Canonical.conj l₁ * b) * l₂ := by ring0
    rw [hre, hs1]
    apply Canonical.ext
    · change Canonical.normSq l₁ * b.re * l₂.re - Canonical.normSq l₁ * b.im * l₂.im =
        Canonical.normSq l₁ * (b.re * l₂.re - b.im * l₂.im); ring0
    · change Canonical.normSq l₁ * b.re * l₂.im + Canonical.normSq l₁ * b.im * l₂.re =
        Canonical.normSq l₁ * (b.re * l₂.im + b.im * l₂.re); ring0
  have hwScale1 : rayCocycle (l₁ * (Canonical.conj l₁ * b)) l₂ = rayCocycle b l₂ := by
    rw [hs1]
    have h1 : l₂ = scale 1 l₂ := by
      apply Canonical.ext
      · change l₂.re = 1 * l₂.re; ring0
      · change l₂.im = 1 * l₂.im; ring0
    conv_lhs => rw [h1]
    exact rayCocycle_posScale hnorm1Pos (by decide +kernel) b l₂
  have hwScale2 : rayCocycle (Canonical.conj l₀ * a) (l₁ * (Canonical.conj l₁ * b * l₂)) =
      rayCocycle (Canonical.conj l₀ * a) (b * l₂) := by
    rw [hs2]
    have h1 : Canonical.conj l₀ * a = scale 1 (Canonical.conj l₀ * a) := by
      apply Canonical.ext
      · change (Canonical.conj l₀ * a).re = 1 * (Canonical.conj l₀ * a).re; ring0
      · change (Canonical.conj l₀ * a).im = 1 * (Canonical.conj l₀ * a).im; ring0
    conv_lhs => rw [h1]
    exact rayCocycle_posScale (by decide +kernel) hnorm1Pos (Canonical.conj l₀ * a) (b * l₂)
  have hwNormB : rayCocycle (l₁ * Canonical.conj l₁) b = 0 := by
    rw [hnorm1]
    apply rayCocycle_posReal_left
    rw [rayRegion_posScale hnorm1Pos 1]
    exact (rayRegion_eq_posReal_iff (by decide +kernel)).mpr ⟨rfl, by decide +kernel⟩
  have e7 := rayCocycle_assoc hcl₀ (mul_ne_zero ha hb) hl₂
  have e8 := rayCocycle_assoc hcl₀ ha hb
  have hass1 : Canonical.conj l₀ * a * (b * l₂) = Canonical.conj l₀ * (a * (b * l₂)) := by ring0
  have hass2 : Canonical.conj l₀ * (a * b) = Canonical.conj l₀ * a * b := by ring0
  rw [hwScale2] at e1
  rw [hwScale1] at e2
  rw [hwNormB] at e3
  -- Link `w(conj l₀ * a, b * l₂)` to `w(a, b) + w(conj l₀, a * b) + w(conj l₀ * (a * b), l₂)`:
  have e9 := rayCocycle_assoc (mul_ne_zero hcl₀ ha) hb hl₂
  rw [← hass2] at e9
  clear e4 e5 e7
  omega0

/-- Self-gauge shift `Δ(h, l, l) = w(l, conj l)` for any nonzero `h` and `l`. -/
theorem gauge_shift_self {h l : Canonical} (hh : h ≠ 0) (hl : l ≠ 0) :
    rayCocycle (Canonical.conj l) h + rayCocycle (Canonical.conj l * h) l =
      rayCocycle l (Canonical.conj l) := by
  have hcl : Canonical.conj l ≠ 0 := Canonical.conj_ne_zero hl
  have e1 := rayCocycle_assoc hcl hh hl
  have hcomm1 : h * l = l * h := by ring0
  have e2 := rayCocycle_assoc hcl hl hh
  have hcomm2 : Canonical.conj l * l = l * Canonical.conj l := by ring0
  have hnorm : l * Canonical.conj l = scale (Canonical.normSq l) 1 := by
    apply Canonical.ext
    · change l.re * l.re - l.im * (-l.im) = Canonical.normSq l * 1
      unfold Canonical.normSq; ring0
    · change l.re * (-l.im) + l.im * l.re = Canonical.normSq l * 0; ring0
  have hw0 : rayCocycle (Canonical.conj l * l) h = 0 := by
    rw [hcomm2, hnorm]
    apply rayCocycle_posReal_left
    rw [rayRegion_posScale (normSq_pos hl) 1]
    exact (rayRegion_eq_posReal_iff (by decide +kernel)).mpr ⟨rfl, by decide +kernel⟩
  rw [hcomm1] at e1
  rw [hw0, rayCocycle_comm (Canonical.conj l) l] at e2
  rw [rayCocycle_comm h l] at e1
  omega0

/-- Exact 4-link plaquette cocycle under non-unit vertex gauge transformation. -/
theorem plaquetteCocycle_gauge {u₁ u₂ u₃ u₄ l₀ l₁ l₂ l₃ : Canonical}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0) (hu₄ : u₄ ≠ 0)
    (hl₀ : l₀ ≠ 0) (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (hl₃ : l₃ ≠ 0) :
    let Δ := fun (u ls le : Canonical) =>
      rayCocycle (Canonical.conj ls) u + rayCocycle (Canonical.conj ls * u) le
    plaquetteCocycle
        (Canonical.conj l₀ * u₁ * l₁) (Canonical.conj l₁ * u₂ * l₂)
        (Canonical.conj l₂ * u₃ * l₃) (Canonical.conj l₃ * u₄ * l₀) -
      plaquetteCocycle u₁ u₂ u₃ u₄ =
      (rayCocycle l₀ (Canonical.conj l₀) + rayCocycle l₁ (Canonical.conj l₁) +
        rayCocycle l₂ (Canonical.conj l₂) + rayCocycle l₃ (Canonical.conj l₃)) -
      (Δ u₁ l₀ l₁ + Δ u₂ l₁ l₂ + Δ u₃ l₂ l₃ + Δ u₄ l₃ l₀) := by
  intro Δ
  have hu12 := mul_ne_zero hu₁ hu₂
  have hu123 := mul_ne_zero hu12 hu₃
  have hu1234 := mul_ne_zero hu123 hu₄
  have g1 := rayCocycle_gauge_mul hu₁ hu₂ hl₀ hl₁ hl₂
  have g2 := rayCocycle_gauge_mul hu12 hu₃ hl₀ hl₂ hl₃
  have g3 := rayCocycle_gauge_mul hu123 hu₄ hl₀ hl₃ hl₀
  have gs := gauge_shift_self hu1234 hl₀
  -- Scale-invariance collapses the intermediate `‖l₁‖²` and `‖l₁‖² ‖l₂‖²` factors!
  have hnorm1 : l₁ * Canonical.conj l₁ = scale (Canonical.normSq l₁) 1 := by
    apply Canonical.ext
    · change l₁.re * l₁.re - l₁.im * (-l₁.im) = Canonical.normSq l₁ * 1
      unfold Canonical.normSq; ring0
    · change l₁.re * (-l₁.im) + l₁.im * l₁.re = Canonical.normSq l₁ * 0; ring0
  have hnorm2 : l₂ * Canonical.conj l₂ = scale (Canonical.normSq l₂) 1 := by
    apply Canonical.ext
    · change l₂.re * l₂.re - l₂.im * (-l₂.im) = Canonical.normSq l₂ * 1
      unfold Canonical.normSq; ring0
    · change l₂.re * (-l₂.im) + l₂.im * l₂.re = Canonical.normSq l₂ * 0; ring0
  have hp1 : (Canonical.conj l₀ * u₁ * l₁) * (Canonical.conj l₁ * u₂ * l₂) =
      scale (Canonical.normSq l₁) (Canonical.conj l₀ * (u₁ * u₂) * l₂) := by
    have hre : (Canonical.conj l₀ * u₁ * l₁) * (Canonical.conj l₁ * u₂ * l₂) =
        (l₁ * Canonical.conj l₁) * (Canonical.conj l₀ * (u₁ * u₂) * l₂) := by ring0
    rw [hre, hnorm1]
    apply Canonical.ext
    · change Canonical.normSq l₁ * 1 * _ - Canonical.normSq l₁ * 0 * _ =
        Canonical.normSq l₁ * _; ring0
    · change Canonical.normSq l₁ * 1 * _ + Canonical.normSq l₁ * 0 * _ =
        Canonical.normSq l₁ * _; ring0
  have hp2 : (Canonical.conj l₀ * u₁ * l₁) * (Canonical.conj l₁ * u₂ * l₂) *
      (Canonical.conj l₂ * u₃ * l₃) =
      scale (Canonical.normSq l₁ * Canonical.normSq l₂)
        (Canonical.conj l₀ * (u₁ * u₂ * u₃) * l₃) := by
    rw [hp1]
    have hre1 : scale (Canonical.normSq l₁) (Canonical.conj l₀ * (u₁ * u₂) * l₂) *
        (Canonical.conj l₂ * u₃ * l₃) =
        scale (Canonical.normSq l₁)
          ((l₂ * Canonical.conj l₂) * (Canonical.conj l₀ * (u₁ * u₂ * u₃) * l₃)) := by
      have hmid : (Canonical.conj l₀ * (u₁ * u₂) * l₂) * (Canonical.conj l₂ * u₃ * l₃) =
          (l₂ * Canonical.conj l₂) * (Canonical.conj l₀ * (u₁ * u₂ * u₃) * l₃) := by ring0
      rw [← hmid]
      exact (Purelib.Data.Gaussian.Scale.scale_mul_product (Canonical.normSq l₁) _ _).symm
    rw [hre1, hnorm2]
    apply Canonical.ext
    · change Canonical.normSq l₁ * (Canonical.normSq l₂ * 1 * _ - Canonical.normSq l₂ * 0 * _) =
        Canonical.normSq l₁ * Canonical.normSq l₂ * _; ring0
    · change Canonical.normSq l₁ * (Canonical.normSq l₂ * 1 * _ + Canonical.normSq l₂ * 0 * _) =
        Canonical.normSq l₁ * Canonical.normSq l₂ * _; ring0
  have h1r : ∀ x : Canonical, x = scale 1 x := fun x => by
    apply Canonical.ext
    · change x.re = 1 * x.re; ring0
    · change x.im = 1 * x.im; ring0
  have hw2 : rayCocycle ((Canonical.conj l₀ * u₁ * l₁) * (Canonical.conj l₁ * u₂ * l₂))
      (Canonical.conj l₂ * u₃ * l₃) =
      rayCocycle (Canonical.conj l₀ * (u₁ * u₂) * l₂) (Canonical.conj l₂ * u₃ * l₃) := by
    rw [hp1]; conv_lhs => rw [h1r (Canonical.conj l₂ * u₃ * l₃)]
    exact rayCocycle_posScale (normSq_pos hl₁) (by decide +kernel) _ _
  have hw3 : rayCocycle
      ((Canonical.conj l₀ * u₁ * l₁) * (Canonical.conj l₁ * u₂ * l₂) *
        (Canonical.conj l₂ * u₃ * l₃))
      (Canonical.conj l₃ * u₄ * l₀) =
      rayCocycle (Canonical.conj l₀ * (u₁ * u₂ * u₃) * l₃) (Canonical.conj l₃ * u₄ * l₀) := by
    rw [hp2]; conv_lhs => rw [h1r (Canonical.conj l₃ * u₄ * l₀)]
    exact rayCocycle_posScale
      (Arithmetic.mul_pos_direct (normSq_pos hl₁) (normSq_pos hl₂))
      (by decide +kernel) _ _
  unfold plaquetteCocycle
  rw [hw2, hw3]
  dsimp only [Δ] at g1 g2 g3 ⊢
  omega0

/-- Exact conjugation cocycle sum: `w(u, v) + w(conj u, conj v)` equals the cut-crossing
difference `w(u, conj u) + w(v, conj v) - w(u * v, conj (u * v))`. -/
theorem rayCocycle_add_conj {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) :
    rayCocycle u v + rayCocycle (Canonical.conj u) (Canonical.conj v) =
      rayCocycle u (Canonical.conj u) + rayCocycle v (Canonical.conj v) -
        rayCocycle (u * v) (Canonical.conj (u * v)) := by
  have hcu := Canonical.conj_ne_zero hu
  have hcv := Canonical.conj_ne_zero hv
  have hnormU : u * Canonical.conj u = scale (Canonical.normSq u) 1 := by
    apply Canonical.ext
    · change u.re * u.re - u.im * (-u.im) = Canonical.normSq u * 1
      unfold Canonical.normSq; ring0
    · change u.re * (-u.im) + u.im * u.re = Canonical.normSq u * 0; ring0
  have hnormV : v * Canonical.conj v = scale (Canonical.normSq v) 1 := by
    apply Canonical.ext
    · change v.re * v.re - v.im * (-v.im) = Canonical.normSq v * 1
      unfold Canonical.normSq; ring0
    · change v.re * (-v.im) + v.im * v.re = Canonical.normSq v * 0; ring0
  have hposU : rayRegion (u * Canonical.conj u) = .posReal := by
    rw [hnormU, rayRegion_posScale (normSq_pos hu) 1]
    exact (rayRegion_eq_posReal_iff (by decide +kernel)).mpr ⟨rfl, by decide +kernel⟩
  have hposV : rayRegion (v * Canonical.conj v) = .posReal := by
    rw [hnormV, rayRegion_posScale (normSq_pos hv) 1]
    exact (rayRegion_eq_posReal_iff (by decide +kernel)).mpr ⟨rfl, by decide +kernel⟩
  -- Use `plaquetteCocycle_mul_perturbation` / `2-factor` identity on `(u, v)` and `(conj u, conj v)`!
  have e1 := rayCocycle_assoc hu hcu (mul_ne_zero hv hcv)
  have e2 := rayCocycle_assoc hcu hv hcv
  have e3 := rayCocycle_assoc hu hv (mul_ne_zero hcu hcv)
  have e4 := rayCocycle_assoc hv hcu hcv
  have hc1 : Canonical.conj u * v = v * Canonical.conj u := by ring0
  have hc2 : Canonical.conj u * (v * Canonical.conj v) = v * (Canonical.conj u * Canonical.conj v) := by ring0
  have hc3 : Canonical.conj u * Canonical.conj v = Canonical.conj (u * v) := (Canonical.conj_mul u v).symm
  have hw0 : rayCocycle (u * Canonical.conj u) (v * Canonical.conj v) = 0 :=
    rayCocycle_posReal_left hposU (v * Canonical.conj v)
  rw [hw0, hc2] at e1
  rw [hc1, rayCocycle_comm (Canonical.conj u) v] at e2
  rw [hc3] at e1 e3 e4
  clear hposV
  omega0

/-- Reversing and conjugating a 4-link plaquette:
`n_□(u₁, u₂, u₃, u₄) + n_□(conj u₄, conj u₃, conj u₂, conj u₁) =
 ∑ w(u_k, conj u_k) - w(h, conj h)`. -/
theorem plaquetteCocycle_add_reverse_conj {u₁ u₂ u₃ u₄ : Canonical}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0) (hu₄ : u₄ ≠ 0) :
    plaquetteCocycle u₁ u₂ u₃ u₄ +
      plaquetteCocycle (Canonical.conj u₄) (Canonical.conj u₃)
        (Canonical.conj u₂) (Canonical.conj u₁) =
      (rayCocycle u₁ (Canonical.conj u₁) + rayCocycle u₂ (Canonical.conj u₂) +
        rayCocycle u₃ (Canonical.conj u₃) + rayCocycle u₄ (Canonical.conj u₄)) -
        rayCocycle (u₁ * u₂ * u₃ * u₄) (Canonical.conj (u₁ * u₂ * u₃ * u₄)) := by
  have hu12 := mul_ne_zero hu₁ hu₂
  have hu123 := mul_ne_zero hu12 hu₃
  have hu34 := mul_ne_zero hu₃ hu₄
  have hu234 := mul_ne_zero hu₂ hu34
  have h1 := rayCocycle_add_conj hu₁ hu₂
  have h2 := rayCocycle_add_conj hu12 hu₃
  have h3 := rayCocycle_add_conj hu123 hu₄
  -- Reassociate `plaquetteCocycle (conj u₄) (conj u₃) (conj u₂) (conj u₁)` to match
  -- `w(conj u₁, conj u₂) + w(conj(u₁ u₂), conj u₃) + w(conj(u₁ u₂ u₃), conj u₄)`!
  have hcu₁ := Canonical.conj_ne_zero hu₁
  have hcu₂ := Canonical.conj_ne_zero hu₂
  have hcu₃ := Canonical.conj_ne_zero hu₃
  have hcu₄ := Canonical.conj_ne_zero hu₄
  have a1 := rayCocycle_assoc hcu₄ hcu₃ (mul_ne_zero hcu₂ hcu₁)
  have a2 := rayCocycle_assoc hcu₃ hcu₂ hcu₁
  have a3 := rayCocycle_assoc (mul_ne_zero hcu₄ hcu₃) hcu₂ hcu₁
  have hm1 : Canonical.conj u₂ * Canonical.conj u₁ = Canonical.conj (u₁ * u₂) := by
    rw [← Canonical.conj_mul]; congr 1; ring0
  have hm2 : Canonical.conj u₃ * Canonical.conj (u₁ * u₂) = Canonical.conj (u₁ * u₂ * u₃) := by
    rw [← Canonical.conj_mul]; congr 1; ring0
  unfold plaquetteCocycle
  rw [hm1] at a1 a2 a3
  rw [hm2] at a1
  rw [rayCocycle_comm (Canonical.conj u₁) (Canonical.conj u₂)] at h1
  rw [rayCocycle_comm (Canonical.conj (u₁ * u₂)) (Canonical.conj u₃)] at h2
  rw [rayCocycle_comm (Canonical.conj (u₁ * u₂ * u₃)) (Canonical.conj u₄)] at h3
  omega0

/-- Exact plaquette-splitting cocycle identity: splitting a plaquette `(u₁, a₂ * b₂, u₃, b₄ * a₄)`
across an interior link `v` into bottom `(u₁, a₂, conj v, a₄)` (holonomy `h₁`) and top
`(v, b₂, u₃, b₄)` (holonomy `h₂`) satisfies
`w(v, conj v) - n_□(bot) - n_□(top) + n_□(coarse) = w(h₁, h₂) - w(a₂, b₂) - w(b₄, a₄)`. -/
theorem plaquetteCocycle_split {u₁ a₂ b₂ u₃ a₄ b₄ v : Canonical}
    (hu₁ : u₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    (ha₄ : a₄ ≠ 0) (hb₄ : b₄ ≠ 0) (hv : v ≠ 0) :
    let h₁ := u₁ * a₂ * Canonical.conj v * a₄
    let h₂ := v * b₂ * u₃ * b₄
    rayCocycle v (Canonical.conj v) -
        plaquetteCocycle u₁ a₂ (Canonical.conj v) a₄ -
        plaquetteCocycle v b₂ u₃ b₄ +
        plaquetteCocycle u₁ (a₂ * b₂) u₃ (b₄ * a₄) =
      rayCocycle h₁ h₂ - rayCocycle a₂ b₂ - rayCocycle b₄ a₄ := by
  intro h₁ h₂
  have hcv := Canonical.conj_ne_zero hv
  -- Helper: `w(x * y, z * w) + w(x, y) + w(z, w) = w(x, z) + w(y, w) + w(x * z, y * w)`
  have hswap : ∀ {x y z w : Canonical}, x ≠ 0 → y ≠ 0 → z ≠ 0 → w ≠ 0 →
      rayCocycle (x * y) (z * w) + rayCocycle x y + rayCocycle z w =
        rayCocycle x z + rayCocycle y w + rayCocycle (x * z) (y * w) := by
    intro x y z w hx hy hz hw
    have e1 := rayCocycle_assoc hx hy (mul_ne_zero hz hw)
    have e2 := rayCocycle_assoc hy hz hw
    have e3 := rayCocycle_assoc hx hz (mul_ne_zero hy hw)
    have e4 := rayCocycle_assoc hz hy hw
    have hc1 : y * z = z * y := by ring0
    have hc2 : y * (z * w) = z * (y * w) := by ring0
    rw [hc2] at e1
    rw [hc1, rayCocycle_comm y z] at e2
    omega0
  -- Decompose `h₁ = (u₁ * a₂ * a₄) * conj v` and `h₂ = (b₂ * u₃ * b₄) * v`!
  have h1assoc : ∀ {x y z : Canonical}, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      rayCocycle (x * y) z + rayCocycle x y = rayCocycle (x * z) y + rayCocycle x z := by
    intro x y z hx hy hz
    have e1 := rayCocycle_assoc hx hy hz
    have e2 := rayCocycle_assoc hx hz hy
    have hc1 : y * z = z * y := by ring0
    rw [hc1, rayCocycle_comm y z] at e1
    omega0
  -- Peel `conj v` out of `plaquetteCocycle u₁ a₂ (conj v) a₄`:
  have pBot1 := h1assoc (mul_ne_zero hu₁ ha₂) hcv ha₄
  have hcBot : u₁ * a₂ * Canonical.conj v * a₄ = (u₁ * a₂ * a₄) * Canonical.conj v := by ring0
  -- Peel `v` out of `plaquetteCocycle v b₂ u₃ b₄`:
  have pTop1 := rayCocycle_assoc hv hb₂ hu₃
  have pTop2 := rayCocycle_assoc hv (mul_ne_zero hb₂ hu₃) hb₄
  have hcTop1 : v * b₂ * u₃ = v * (b₂ * u₃) := by ring0
  have hcTop2 : v * (b₂ * u₃) * b₄ = (b₂ * u₃ * b₄) * v := by ring0
  have hcTop3 : v * b₂ * u₃ * b₄ = (b₂ * u₃ * b₄) * v := by ring0
  -- Combine `h₁ = X * conj v` and `h₂ = Y * v` using `hswap`:
  let X := u₁ * a₂ * a₄
  let Y := b₂ * u₃ * b₄
  have hX : X ≠ 0 := mul_ne_zero (mul_ne_zero hu₁ ha₂) ha₄
  have hY : Y ≠ 0 := mul_ne_zero (mul_ne_zero hb₂ hu₃) hb₄
  have hcomb := hswap hX hcv hY hv
  have hnormV : Canonical.conj v * v = scale (Canonical.normSq v) 1 := by
    apply Canonical.ext
    · change v.re * v.re - (-v.im) * v.im = Canonical.normSq v * 1
      unfold Canonical.normSq; ring0
    · change v.re * v.im + (-v.im) * v.re = Canonical.normSq v * 0; ring0
  have hposV : rayCocycle (X * Y) (Canonical.conj v * v) = 0 := by
    rw [hnormV]
    apply rayCocycle_posReal_right
    rw [rayRegion_posScale (normSq_pos hv) 1]
    exact (rayRegion_eq_posReal_iff (by decide +kernel)).mpr ⟨rfl, by decide +kernel⟩
  -- Now compare `w(u₁, a₂) + w(u₁ * a₂, a₄) + w(b₂, u₃) + w(b₂ * u₃, b₄) + w(X, Y)`
  -- against `plaquetteCocycle u₁ (a₂ * b₂) u₃ (b₄ * a₄) + w(a₂, b₂) + w(b₄, a₄)`!
  -- Using `hswap`:
  -- `w((u₁ * a₂) * a₄, (b₂ * u₃) * b₄) + w(u₁ * a₂, a₄) + w(b₂ * u₃, b₄) =
  --   w(u₁ * a₂, b₂ * u₃) + w(a₄, b₄) + w((u₁ * a₂) * (b₂ * u₃), a₄ * b₄)`
  have sA := hswap (mul_ne_zero hu₁ ha₂) ha₄ (mul_ne_zero hb₂ hu₃) hb₄
  -- `w(u₁ * a₂, b₂ * u₃) + w(u₁, a₂) + w(b₂, u₃) =
  --   w(u₁, b₂) + w(a₂, u₃) + ...` -> better: `hswap` on `(u₁, a₂)` and `(u₃, b₂)`!
  have sB := hswap hu₁ ha₂ hu₃ hb₂
  have sC := rayCocycle_assoc hu₁ (mul_ne_zero ha₂ hb₂) hu₃
  have sD := h1assoc hu₁ hu₃ (mul_ne_zero ha₂ hb₂)
  have hcS1 : b₂ * u₃ = u₃ * b₂ := by ring0
  have hcS2 : (u₁ * a₂) * (b₂ * u₃) = u₁ * (a₂ * b₂) * u₃ := by ring0
  have hcS3 : a₄ * b₄ = b₄ * a₄ := by ring0
  have hcS4 : u₁ * u₃ * (a₂ * b₂) = u₁ * (a₂ * b₂) * u₃ := by ring0
  have hcS5 : (u₁ * (a₂ * b₂)) * u₃ = u₁ * (a₂ * b₂) * u₃ := rfl
  -- From `sB`: `w(u₁ * a₂, u₃ * b₂) + w(u₁, a₂) + w(u₃, b₂) = w(u₁, u₃) + w(a₂, b₂) + w(u₁ * u₃, a₂ * b₂)`
  -- From `sD`: `w(u₁ * u₃, a₂ * b₂) + w(u₁, u₃) = w(u₁ * (a₂ * b₂), u₃) + w(u₁, a₂ * b₂)`!
  have hh1 : h₁ = X * Canonical.conj v := by dsimp only [h₁, X]; ring0
  have hh2 : h₂ = Y * v := by dsimp only [h₂, Y]; ring0
  unfold plaquetteCocycle
  rw [hh1, hh2]
  rw [hcBot, hcTop3] at *
  rw [hposV, rayCocycle_comm (Canonical.conj v) v] at hcomb
  rw [← hcTop1] at pTop2
  rw [rayCocycle_comm v (b₂ * u₃ * b₄)] at pTop2
  rw [hcS2, hcS3, rayCocycle_comm a₄ b₄] at sA
  rw [← hcS1, rayCocycle_comm u₃ b₂] at sB
  dsimp only [X, Y] at hcomb ⊢
  clear sC hcTop2 hcS4 hcS5 hh1 hh2
  omega0

/-- The unit `1 ∈ ℚ(i)ˣ` has trivial left ray cocycle: `w(1, x) = 0`. -/
theorem rayCocycle_one_left (x : Canonical) : rayCocycle 1 x = 0 :=
  rayCocycle_posReal_left (by decide +kernel) x

/-- The unit `1 ∈ ℚ(i)ˣ` has trivial right ray cocycle: `w(x, 1) = 0`. -/
theorem rayCocycle_one_right (x : Canonical) : rayCocycle x 1 = 0 :=
  rayCocycle_posReal_right x (by decide +kernel)

/-- Multiplying the left argument of `rayCocycle` by a positive squared norm `u * conj u`
leaves the cocycle value unchanged. -/
theorem rayCocycle_mul_conj_drop_left (u x y : Canonical) (hu : u ≠ 0) :
    rayCocycle (u * Canonical.conj u * x) y = rayCocycle x y := by
  have hScale : u * Canonical.conj u * x = scale (Canonical.normSq u) x := by
    rw [Canonical.mul_conj u]
    apply Canonical.ext
    · change Canonical.normSq u * x.re - 0 * x.im = Canonical.normSq u * x.re; ring0
    · change Canonical.normSq u * x.im + 0 * x.re = Canonical.normSq u * x.im; ring0
  have hOneY : scale 1 y = y := by
    apply Canonical.ext
    · change 1 * y.re = y.re; ring0
    · change 1 * y.im = y.im; ring0
  calc
    rayCocycle (u * Canonical.conj u * x) y
        = rayCocycle (scale (Canonical.normSq u) x) (scale 1 y) := by rw [hScale, hOneY]
    _ = rayCocycle x y := rayCocycle_posScale (normSq_pos hu) (by decide +kernel) x y

/-- The ray cocycle against a positive squared norm `u * conj u` vanishes identically. -/
theorem rayCocycle_mul_conj_right_zero (x u : Canonical) (hu : u ≠ 0) :
    rayCocycle x (u * Canonical.conj u) = 0 := by
  have hScale : u * Canonical.conj u = scale (Canonical.normSq u) 1 := by
    rw [Canonical.mul_conj u]
    apply Canonical.ext
    · change Canonical.normSq u = Canonical.normSq u * 1; ring0
    · change (0 : Rational) = Canonical.normSq u * 0; ring0
  have hOneX : scale 1 x = x := by
    apply Canonical.ext
    · change 1 * x.re = x.re; ring0
    · change 1 * x.im = x.im; ring0
  calc
    rayCocycle x (u * Canonical.conj u)
        = rayCocycle (scale 1 x) (scale (Canonical.normSq u) 1) := by rw [hScale, hOneX]
    _ = rayCocycle x 1 := rayCocycle_posScale (by decide +kernel) (normSq_pos hu) x 1
    _ = 0 := rayCocycle_one_right x

end

end Purelib.Topology.Chern.RayCocycle
