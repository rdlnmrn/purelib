module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Product
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Imaginary
import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Reflection
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Quadratic.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Reduction of the principal logarithm product law to ordered nonnegative slopes. -/

namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Data.Gaussian
open Basic (Canonical)
open RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

private abbrev slopePoint (s : Rational) : Canonical := ⟨1, s⟩

private theorem slope_nonzero (s : Rational) : slopePoint s ≠ 0 :=
  fun h => (by decide : (1 : Rational) ≠ 0) (congrArg Basic.re h)

/-- The principal product law at the two unit-base slopes, on their original finite charts. -/
public abbrev SlopeLaw (s t : Rational) :=
  ProductLaw ⟨1, s⟩ ⟨1, t⟩ (fun h => (by decide : (1 : Rational) ≠ 0) (congrArg Basic.re h))
    (fun h => (by decide : (1 : Rational) ≠ 0) (congrArg Basic.re h))

private theorem neg_nonneg_of_nonpos {x : Rational} (h : x ≤ 0) : 0 ≤ -x :=
  (by decide : (0 : Rational) = -0).trans_le (Arithmetic.neg_le_neg_direct h)

private def reflected {s t : Rational} (law : SlopeLaw (-s) (-t)) : SlopeLaw s t := by
  have point (x : Rational) : (slopePoint (-x)).conj = slopePoint x := Basic.ext rfl (neg_neg x)
  exact (ProductLaw.castLeft (point t) (ProductLaw.castLeft (point s) law.conjugate_factors).comm).comm

/-- A pair straddling the positive axis with nonnegative total slope is determined by a pair above it.
The product's real coordinate is at least one, so the new slope stays in the same closed unit interval. -/
private def mixed_above (positive : ∀ (s t : Rational), 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → SlopeLaw s t)
    {s t : Rational} (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : t ≤ 0) (ht1 : -t ≤ 1) (total : 0 ≤ s + t) :
    SlopeLaw s t := by
  let a := slopePoint s
  let b := slopePoint t
  let r := 1 - s * t
  let k := (s + t) / r
  have r1 : 1 ≤ r := by
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.mul_nonneg_direct hs (neg_nonneg_of_nonpos ht)).trans_eq (show s * -t = r - 1 by dsimp [r]; ring1)
  have rp : 0 < r := (by decide : (0 : Rational) < 1).trans_le r1
  have upper : s + t ≤ 1 := ((show s + t = t + s by ring1).trans_le
    (Arithmetic.add_le_add_right_direct ht s)).trans ((Fraction.Field.zero_add s).le.trans hs1)
  have k1 : k ≤ 1 := (Fraction.Order.Field.div_le_iff_pos rp).mpr
    ((upper.trans r1).trans_eq (Fraction.Field.one_mul r).symm)
  have base := positive k (-t) (Fraction.Order.Field.div_nonneg_direct total rp.le) k1 (neg_nonneg_of_nonpos ht) ht1
  have coordinates : realPoint r * slopePoint k = a * b := by
    apply Basic.ext
    · change r * 1 - 0 * k = 1 * 1 - s * t
      dsimp [r]; ring1
    · change r * k + 0 * 1 = 1 * t + s * 1
      have exactSlope := Fraction.Field.div_mul_cancel_of_ne (s + t) r rp.ne'
      change k * r = s + t at exactSlope
      calc
        r * k + 0 * 1 = k * r := by ring1
        _ = s + t := exactSlope
        _ = 1 * t + s * 1 := by ring1
  have scaled : ProductLaw (a * b) b.conj (Canonical.mul_ne_zero (slope_nonzero s) (slope_nonzero t))
      (Canonical.conj_ne_zero (slope_nonzero t)) :=
    ProductLaw.castLeft coordinates (base.scale_left r rp)
  have normPos := (Norm.Basic.normSq_pos (slope_nonzero t)).trans_eq (Norm.Basic.normSq_eq_canonical b)
  have inverse : realPoint b.normSq⁻¹ * b.conj = b⁻¹ := by
    apply Basic.ext
    · change b.normSq⁻¹ * b.re - 0 * -b.im = b.re / b.normSq
      rw [Fraction.Field.div_eq_mul_inv_direct]; ring1
    · change b.normSq⁻¹ * -b.im + 0 * b.re = -b.im / b.normSq
      rw [Fraction.Field.div_eq_mul_inv_direct]; ring1
  have divided := ProductLaw.castLeft (hu' := Canonical.inv_ne_zero (slope_nonzero t)) inverse
    (scaled.comm.scale_left _ (Fraction.Order.Field.inv_pos_direct normPos))
  have back := divided.comm.cancel_right
  have undo : (a * b) * b⁻¹ = a := by rw [Basic.mul_assoc, Canonical.mul_inv_cancel b (slope_nonzero t), Basic.mul_one]
  exact (ProductLaw.castLeft (Canonical.inv_inv_nonzero b (slope_nonzero t)) (ProductLaw.castLeft undo back).comm).comm

/-- All nonzero Gaussian rational factors satisfy the signed product law once it holds for
two ordered slopes in the closed triangle from zero to one.

The exact ray cocycle carries each reassociation. A pair on opposite sides of the axis is compared
through its product and the reciprocal of its lower factor. Conjugation covers the lower half-plane. -/
public def of_ordered_slopes {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0)
    (triangle : ∀ (s t : Rational), 0 ≤ s → s ≤ t → t ≤ 1 → SlopeLaw s t) : ProductLaw u v hu hv := by
  have positive (s t : Rational) (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) : SlopeLaw s t := by
    if order : s ≤ t then exact triangle s t hs order ht1
    else exact (triangle t s ht (le_of_lt (lt_of_not_ge order)) hs1).comm
  have upper (s t : Rational) (bs : s ^ 2 ≤ 1) (bt : t ^ 2 ≤ 1) (h : 0 ≤ s + t) : SlopeLaw s t := by
    have posS := Quadratic.le_one_of_sq_le_one bs
    have posT := Quadratic.le_one_of_sq_le_one bt
    have negBound (x : Rational) (bound : x ^ 2 ≤ 1) : -x ≤ 1 :=
      Quadratic.le_one_of_sq_le_one ((show (-x) ^ 2 = x ^ 2 by ring1).trans_le bound)
    if hs : 0 ≤ s then
      if ht : 0 ≤ t then exact positive s t hs posS ht posT
      else exact mixed_above positive hs posS (le_of_not_ge ht) (negBound t bt) h
    else
      have ht : 0 ≤ t := h.trans ((Arithmetic.add_le_add_right_direct (le_of_not_ge hs) t).trans_eq
        (Fraction.Field.zero_add t))
      exact (mixed_above positive ht posT (le_of_not_ge hs) (negBound s bs)
        (h.trans_eq (Fraction.Field.add_comm s t))).comm
  let a := coordinates u hu
  let b := coordinates v hv
  apply of_slopes hu hv
  if upperSum : 0 ≤ a.slope + b.slope then exact upper _ _ a.bounded b.bounded upperSum
  else
    have square (x : Rational) : (-x) ^ 2 = x ^ 2 := by ring1
    apply reflected
    apply upper _ _ ((square _).trans_le a.bounded) ((square _).trans_le b.bounded)
    exact (neg_nonneg_of_nonpos (le_of_not_ge upperSum)).trans_eq
      (show -(a.slope + b.slope) = -a.slope + -b.slope by ring1)

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
