module

public import Purelib.Data.Function.Iterate
public import Purelib.Data.Rat.Fraction.Cast
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.Composition
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Polynomial.Dense.Rational.Enclosure.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Purely rational polynomial covering and grid pullback

Provides oriented rational closed-interval covering `RatCover P orient I J`,
finite polynomial iteration `iterPoly P n`, one-step Lipschitz grid pullback
`pullbackStep`, and multi-step walk pullback `pullbackWalk` entirely over
constructive rationals without real completions or root isolation.
-/

public section

namespace Purelib.Dynamics.Rational.Covering

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Composition (compose eval_compose)
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
  (denseEvalSqLipschitzBound denseHornerSqBounds_nonneg eval_sub_sq_le)
open Purelib.Polynomial.Dense.Rational.Enclosure.Basic (evaluate evaluate_contains)

/-! ### Rational polynomial iteration -/

/-- The identity dense rational polynomial `X`. -/
@[expose] def polyX : CoordinatePolynomial :=
  DensePolynomial.mk [1, 0]

/-- Evaluating `polyX` at any rational returns that rational. -/
@[simp] theorem eval_polyX (x : Rational) : polyX.eval x = x := by
  change (((0 : Rational) * x + 1) * x + 0) = x
  ring1

/-- Finite `n`-fold composition of a dense rational polynomial `P`. -/
@[expose] def iterPoly (P : CoordinatePolynomial) : Nat → CoordinatePolynomial
  | 0 => polyX
  | n + 1 => compose P (iterPoly P n)

/-- Evaluating `iterPoly P n` agrees with `n`-fold scalar iteration of `P.eval`. -/
theorem eval_iterPoly (P : CoordinatePolynomial) :
    ∀ (n : Nat) (x : Rational), (iterPoly P n).eval x =
      Purelib.Data.Function.iterateMap P.eval n x
  | 0, x => eval_polyX x
  | n + 1, x => by
      change (compose P (iterPoly P n)).eval x = Purelib.Data.Function.iterateMap P.eval (n + 1) x
      rw [eval_compose, eval_iterPoly P n x]
      exact (Purelib.Data.Function.iterateMap_add P.eval n 1 x).symm

/-- Splitting `iterPoly P (m + n)` into composition of iterates at any rational point. -/
theorem eval_iterPoly_add (P : CoordinatePolynomial) (m n : Nat) (x : Rational) :
    (iterPoly P (m + n)).eval x = (iterPoly P m).eval ((iterPoly P n).eval x) := by
  rw [eval_iterPoly, eval_iterPoly, eval_iterPoly, Nat.add_comm m n]
  exact Purelib.Data.Function.iterateMap_add P.eval n m x

/-! ### Covering orientation and proper interior subintervals -/

set_option genInjectivity false in
/-- Orientation of an interval covering: increasing or decreasing endpoint map. -/
inductive Orientation where
  /-- Left endpoint maps at or below target lower; right at or above target upper. -/
  | inc
  /-- Right endpoint maps at or below target lower; left at or above target upper. -/
  | dec
  deriving DecidableEq, Repr

constructive_injectivity Orientation

namespace Orientation

/-- Multiply two orientations (composition of monotone endpoint orderings). -/
@[expose] def mul : Orientation → Orientation → Orientation
  | inc, o => o
  | dec, inc => dec
  | dec, dec => inc

/-- Orientation multiplication is associative. -/
theorem mul_assoc : ∀ a b c : Orientation, mul (mul a b) c = mul a (mul b c)
  | inc, _, _ => rfl
  | dec, inc, _ => rfl
  | dec, dec, inc => rfl
  | dec, dec, dec => rfl

/-- Left identity for orientation multiplication. -/
@[simp] theorem inc_mul (o : Orientation) : mul inc o = o := rfl

/-- Right identity for orientation multiplication. -/
@[simp] theorem mul_inc : ∀ o : Orientation, mul o inc = o
  | inc => rfl
  | dec => rfl

end Orientation

/-- A closed rational interval `inner` lies strictly inside the open interior of `outer`
with strictly positive width. -/
@[expose] def InteriorSub (outer inner : Interval.Bounds) : Prop :=
  outer.lower < inner.lower ∧ inner.lower < inner.upper ∧ inner.upper < outer.upper

/-- An interior subinterval refines its outer interval. -/
theorem InteriorSub.refines {outer inner : Interval.Bounds} (h : InteriorSub outer inner) :
    inner.Refines outer :=
  ⟨h.1.le, h.2.2.le⟩

/-- An interior subinterval has strictly positive width. -/
theorem InteriorSub.width_pos {outer inner : Interval.Bounds} (h : InteriorSub outer inner) :
    0 < inner.width :=
  (Basic.lt_iff_zero_lt_sub inner.lower inner.upper).mp h.2.1

/-- An interior subinterval gives a proper outer interval of strictly positive width. -/
theorem InteriorSub.outer_width_pos {outer inner : Interval.Bounds} (h : InteriorSub outer inner) :
    0 < outer.width :=
  (Basic.lt_iff_zero_lt_sub outer.lower outer.upper).mp (h.1.trans (h.2.1.trans h.2.2))

/-- Interior containment is transitive. -/
theorem InteriorSub.trans {a b c : Interval.Bounds} (hab : InteriorSub a b) (hbc : InteriorSub b c) :
    InteriorSub a c :=
  ⟨hab.1.trans hbc.1, hbc.2.1, hbc.2.2.trans hab.2.2⟩

/-- Every point of an interior subinterval lies strictly inside the outer interval. -/
theorem InteriorSub.contains_strict {outer inner : Interval.Bounds} (h : InteriorSub outer inner)
    {x : Rational} (hx : inner.Contains x) :
    outer.lower < x ∧ x < outer.upper :=
  ⟨lt_of_lt_of_le h.1 hx.1, lt_of_le_of_lt hx.2 h.2.2⟩

/-- The rational midpoint `(I.lower + I.upper) / 2` of a rational interval. -/
@[expose] def midpoint (I : Interval.Bounds) : Rational :=
  (I.lower + I.upper) / 2

/-- For a proper interval `I.lower < I.upper`, the midpoint lies strictly inside `I`. -/
theorem midpoint_strict {I : Interval.Bounds} (h : I.lower < I.upper) :
    I.lower < midpoint I ∧ midpoint I < I.upper := by
  have h2 : (0 : Rational) < 2 := by decide
  constructor
  · apply (Field.lt_div_iff_pos h2).mpr
    have hsum : I.lower + I.lower < I.lower + I.upper :=
      Arithmetic.add_lt_add_left_direct h I.lower
    have hmul : I.lower * 2 = I.lower + I.lower := by ring1
    rw [hmul]
    exact hsum
  · apply (Field.div_lt_iff_pos h2).mpr
    have hsum : I.lower + I.upper < I.upper + I.upper :=
      Arithmetic.add_lt_add_right_direct h I.upper
    have hmul : I.upper * 2 = I.upper + I.upper := by ring1
    rw [hmul]
    exact hsum

/-- The midpoint of any rational interval lies in that interval. -/
theorem midpoint_contains (I : Interval.Bounds) : I.Contains (midpoint I) := by
  by_cases heq : I.lower = I.upper
  · have hm : midpoint I = I.lower := by
      unfold midpoint
      rw [heq]
      have h2 : (2 : Rational) ≠ 0 := by decide
      have hsum : I.upper + I.upper = 2 * I.upper := by ring1
      rw [hsum, show 2 * I.upper / 2 = I.upper by
        simp only [Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv]
        rw [show 2 * I.upper * (2 : Rational)⁻¹ = (2 * (2 : Rational)⁻¹) * I.upper by ring1,
          Purelib.Algebra.Field.ExplicitField.mul_inv_cancel 2 h2]
        ring1]
    rw [hm]
    exact ⟨le_rfl, I.valid⟩
  · have hlt : I.lower < I.upper := ⟨I.valid, fun h => heq (Basic.le_antisymm _ _ I.valid h)⟩
    have hs := midpoint_strict hlt
    exact ⟨hs.1.le, hs.2.le⟩

/-- Shrink an interval `I` inward by `margin` on both sides when `2 * margin < I.width`. -/
@[expose] def shrinkInterval (I : Interval.Bounds) (margin : Rational)
    (_hpos : 0 < margin) (hfit : margin + margin < I.width) : Interval.Bounds where
  lower := I.lower + margin
  upper := I.upper - margin
  valid := by
    have hlt : I.lower + margin < I.upper - margin := by
      apply (Basic.lt_iff_zero_lt_sub _ _).mpr
      have heq : (I.upper - margin) - (I.lower + margin) = I.width - (margin + margin) := by
        unfold Interval.Bounds.width
        ring1
      rw [heq]
      exact (Basic.lt_iff_zero_lt_sub _ _).mp hfit
    exact hlt.le

/-- `shrinkInterval` is an interior subinterval of `I`. -/
theorem shrinkInterval_interior (I : Interval.Bounds) (margin : Rational)
    (hpos : 0 < margin) (hfit : margin + margin < I.width) :
    InteriorSub I (shrinkInterval I margin hpos hfit) := by
  dsimp only [InteriorSub, shrinkInterval]
  refine ⟨?_, ?_, ?_⟩
  · have h := Arithmetic.add_lt_add_left_direct hpos I.lower
    simpa only [add_zero] using h
  · apply (Basic.lt_iff_zero_lt_sub _ _).mpr
    have heq : (I.upper - margin) - (I.lower + margin) = I.width - (margin + margin) := by
      unfold Interval.Bounds.width
      ring1
    rw [heq]
    exact (Basic.lt_iff_zero_lt_sub _ _).mp hfit
  · apply (Basic.lt_iff_zero_lt_sub _ _).mpr
    have heq : I.upper - (I.upper - margin) = margin := by ring1
    rw [heq]
    exact hpos

/-- The middle half `[lower + width/4, upper - width/4]` of a proper interval. -/
def middleHalf (I : Interval.Bounds) (hpos : 0 < I.width) : Interval.Bounds :=
  shrinkInterval I (I.width / 4)
    (Field.div_pos_direct hpos (by decide))
    (by
      have heq : I.width / 4 + I.width / 4 = I.width / 2 := by
        simp only [Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv]
        have hinv : (4 : Rational)⁻¹ + (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
        calc
          I.width * (4 : Rational)⁻¹ + I.width * (4 : Rational)⁻¹ =
              I.width * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) := by ring1
          _ = I.width * (2 : Rational)⁻¹ := by rw [hinv]
      rw [heq]
      exact Field.half_lt_self hpos)

/-- `middleHalf` is an interior subinterval of `I`. -/
theorem middleHalf_interior (I : Interval.Bounds) (hpos : 0 < I.width) :
    InteriorSub I (middleHalf I hpos) :=
  shrinkInterval_interior I (I.width / 4) _ _

/-! ### Oriented rational covering -/

/-- Oriented weak rational covering: `P` maps the endpoints of `source` across `target`. -/
@[expose] def RatCover (P : CoordinatePolynomial) (orient : Orientation)
    (source target : Interval.Bounds) : Prop :=
  match orient with
  | .inc => P.eval source.lower ≤ target.lower ∧ target.upper ≤ P.eval source.upper
  | .dec => P.eval source.upper ≤ target.lower ∧ target.upper ≤ P.eval source.lower

/-- Weakening the target to a subinterval preserves `RatCover`. -/
theorem RatCover.mono_target {P : CoordinatePolynomial} {orient : Orientation}
    {source target sub : Interval.Bounds} (hcov : RatCover P orient source target)
    (hsub : sub.Refines target) :
    RatCover P orient source sub := by
  cases orient with
  | inc => exact ⟨hcov.1.trans hsub.1, hsub.2.trans hcov.2⟩
  | dec => exact ⟨hcov.1.trans hsub.1, hsub.2.trans hcov.2⟩

/-! ### Elementary rational square-vs-Lipschitz helpers -/

/-- If `a^2 < b^2` with `0 < b`, then `a < b` and `-b < a`. -/
theorem abs_lt_of_sq_lt_sq {a b : Rational} (hb : 0 < b) (hsq : a ^ 2 < b ^ 2) :
    a < b ∧ -b < a := by
  constructor
  · by_cases hab : b ≤ a
    · exfalso
      have hmul1 : b * b ≤ a * b := Arithmetic.mul_le_mul_of_nonneg_right_direct hab hb.le
      have hmul2 : a * b ≤ a * a := Arithmetic.mul_le_mul_of_nonneg_left_direct hab (hb.le.trans hab)
      have hge : b ^ 2 ≤ a ^ 2 := by
        have h1 : b ^ 2 = b * b := by ring1
        have h2 : a ^ 2 = a * a := by ring1
        rw [h1, h2]
        exact hmul1.trans hmul2
      exact (lt_irrefl (a ^ 2)) (lt_of_lt_of_le hsq hge)
    · exact lt_of_not_ge hab
  · by_cases hba : a ≤ -b
    · exfalso
      have hneg : b ≤ -a := by
        have h1 := Arithmetic.add_le_add_right_direct hba (b - a)
        have hl : a + (b - a) = b := by ring1
        have hr : -b + (b - a) = -a := by ring1
        rw [hl, hr] at h1
        exact h1
      have hmul1 : b * b ≤ (-a) * b := Arithmetic.mul_le_mul_of_nonneg_right_direct hneg hb.le
      have hmul2 : (-a) * b ≤ (-a) * (-a) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct hneg (hb.le.trans hneg)
      have hge : b ^ 2 ≤ a ^ 2 := by
        have h1 : b ^ 2 = b * b := by ring1
        have h2 : a ^ 2 = (-a) * (-a) := by ring1
        rw [h1, h2]
        exact hmul1.trans hmul2
      exact (lt_irrefl (a ^ 2)) (lt_of_lt_of_le hsq hge)
    · exact lt_of_not_ge hba

/-- Binary search for a small integer `s` satisfying `m < s * s` in at most 64 steps. -/
private def sqrtGtAux (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
      if hi ≤ lo + 1 then hi
      else
        let mid := (lo + hi) / 2
        if m < mid * mid then sqrtGtAux m fuel lo mid
        else sqrtGtAux m fuel mid hi

private theorem sqrtGtAux_spec (m : Nat) :
    ∀ (fuel lo hi : Nat), m < hi * hi →
      m < sqrtGtAux m fuel lo hi * sqrtGtAux m fuel lo hi
  | 0, _, _, hhi => hhi
  | fuel + 1, lo, hi, hhi => by
      dsimp only [sqrtGtAux]
      split
      · exact hhi
      · split
        · rename_i hlt
          exact sqrtGtAux_spec m fuel lo ((lo + hi) / 2) hlt
        · exact sqrtGtAux_spec m fuel ((lo + hi) / 2) hi hhi

/-- Given `L ≥ 0`, `w > 0`, and `η > 0`, compute a compact integer grid size `N ≥ 2`
such that `L * (w / N)^2 < η^2`. -/
def gridCountForLipschitz (L w eta : Rational) : Nat :=
  let m := Rounding.Floor.ceilNat (L * w ^ 2 / eta ^ 2)
  sqrtGtAux m 64 0 (m + 1) + 2

/-- `gridCountForLipschitz` is always at least `2`. -/
theorem gridCountForLipschitz_ge_two (L w eta : Rational) :
    2 ≤ gridCountForLipschitz L w eta :=
  Nat.le_add_left 2 _

/-- The rational grid step `w / N` satisfies `L * (w / N)^2 < η^2`. -/
theorem gridCountForLipschitz_spec {L w eta : Rational}
    (hL : 0 ≤ L) (hw : 0 < w) (heta : 0 < eta) :
    L * (w / (gridCountForLipschitz L w eta : Rational)) ^ 2 < eta ^ 2 := by
  set m := Rounding.Floor.ceilNat (L * w ^ 2 / eta ^ 2) with hmdef
  set s := sqrtGtAux m 64 0 (m + 1) with hsdef
  set N := gridCountForLipschitz L w eta with hNdef
  have hNge2 : 2 ≤ N := gridCountForLipschitz_ge_two L w eta
  have hNpos : 0 < N := Nat.lt_of_lt_of_le (Nat.zero_lt_two) hNge2
  have hNrat : (0 : Rational) < (N : Rational) := Fraction.Cast.Order.natCast_pos_direct hNpos
  have hmLtSuccSq : m < (m + 1) * (m + 1) := by
    have h1 : m < m + 1 := Nat.lt_succ_self m
    have h2 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_of_pos_right (m + 1) (Nat.succ_pos m)
    exact Nat.lt_of_lt_of_le h1 h2
  have hmLtSSq : m < s * s := sqrtGtAux_spec m 64 0 (m + 1) hmLtSuccSq
  have hsLeN : s ≤ N := Nat.le_add_right s 2
  have hmLtNSqNat : m < N * N :=
    Nat.lt_of_lt_of_le hmLtSSq (Nat.mul_le_mul hsLeN hsLeN)
  have hetaSq : 0 < eta ^ 2 := Arithmetic.pow_pos_direct heta 2
  have hwSq : 0 ≤ w ^ 2 := (Arithmetic.pow_pos_direct hw 2).le
  have hnumNonneg : 0 ≤ L * w ^ 2 := Arithmetic.mul_nonneg_direct hL hwSq
  have hratioNonneg : 0 ≤ L * w ^ 2 / eta ^ 2 := Field.div_nonneg_direct hnumNonneg hetaSq.le
  have hceil : L * w ^ 2 / eta ^ 2 ≤ (m : Rational) :=
    Rounding.Floor.le_natCast_ceilNat_of_nonneg hratioNonneg
  have hltNsq : L * w ^ 2 / eta ^ 2 < (N : Rational) ^ 2 := by
    have hcast := Fraction.Cast.Order.natCast_lt_direct hmLtNSqNat
    rw [Purelib.Algebra.NatCast.mul] at hcast
    have hsq : (N : Rational) * (N : Rational) = (N : Rational) ^ 2 := by ring1
    rw [hsq] at hcast
    exact lt_of_le_of_lt hceil hcast
  have hNsqPos : (0 : Rational) < (N : Rational) ^ 2 := Arithmetic.pow_pos_direct hNrat 2
  have hclear : L * w ^ 2 < (N : Rational) ^ 2 * eta ^ 2 :=
    (Field.div_lt_iff_pos hetaSq).mp hltNsq
  have hdiv : L * w ^ 2 / (N : Rational) ^ 2 < eta ^ 2 := by
    apply (Field.div_lt_iff_pos hNsqPos).mpr
    have hcomm : eta ^ 2 * (N : Rational) ^ 2 = (N : Rational) ^ 2 * eta ^ 2 := by ring1
    rw [hcomm]
    exact hclear
  have heq : L * (w / (N : Rational)) ^ 2 = L * w ^ 2 / (N : Rational) ^ 2 := by
    simp only [Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv]
    rw [Fraction.Field.inv_pow_direct]
    ring1
  rw [heq]
  exact hdiv

/-! ### Uniform rational grid and discrete crossing indices -/

/-- The `k`-th point of a uniform `N`-subdivision of `I` (using `O(1)` `fromInt` casts). -/
@[expose] def gridPoint (I : Interval.Bounds) (N k : Nat) : Rational :=
  I.lower + Fraction.Cast.fromInt (k : Int) * (I.width / Fraction.Cast.fromInt (N : Int))

/-- Index `0` of the grid is `I.lower`. -/
@[simp] theorem gridPoint_zero (I : Interval.Bounds) (N : Nat) : gridPoint I N 0 = I.lower := by
  unfold gridPoint
  rw [← Fraction.Cast.natCast_eq_fromInt 0, ← Fraction.Cast.natCast_eq_fromInt N]
  change I.lower + 0 * (I.width / (N : Rational)) = I.lower
  ring1

/-- Index `N` (`N > 0`) of the grid is `I.upper`. -/
theorem gridPoint_last (I : Interval.Bounds) {N : Nat} (hN : 0 < N) : gridPoint I N N = I.upper := by
  unfold gridPoint Interval.Bounds.width
  rw [← Fraction.Cast.natCast_eq_fromInt N]
  have hNpos : (0 : Rational) < (N : Rational) := Fraction.Cast.Order.natCast_pos_direct hN
  have hNne : (N : Rational) ≠ 0 := hNpos.ne'
  have hcancel : (N : Rational) * ((I.upper - I.lower) / (N : Rational)) = I.upper - I.lower := by
    rw [Fraction.Field.mul_comm, Fraction.Field.div_mul_cancel_of_ne _ _ hNne]
  rw [hcancel]
  ring1

/-- Difference between consecutive grid points is the uniform step `I.width / N`. -/
theorem gridPoint_succ_sub (I : Interval.Bounds) (N k : Nat) :
    gridPoint I N (k + 1) - gridPoint I N k = I.width / (N : Rational) := by
  unfold gridPoint
  rw [← Fraction.Cast.natCast_eq_fromInt (k + 1), ← Fraction.Cast.natCast_eq_fromInt k,
    ← Fraction.Cast.natCast_eq_fromInt N]
  have hcast : ((k + 1 : Nat) : Rational) = (k : Rational) + 1 :=
    Purelib.Algebra.NatCast.add k 1
  rw [hcast]
  ring1

/-- Grid points are strictly increasing in `k` when `I.width > 0` and `N > 0`. -/
theorem gridPoint_lt_of_lt {I : Interval.Bounds} {N j k : Nat}
    (hw : 0 < I.width) (hN : 0 < N) (hjk : j < k) :
    gridPoint I N j < gridPoint I N k := by
  unfold gridPoint
  rw [← Fraction.Cast.natCast_eq_fromInt j, ← Fraction.Cast.natCast_eq_fromInt k,
    ← Fraction.Cast.natCast_eq_fromInt N]
  have hstep : 0 < I.width / (N : Rational) :=
    Field.div_pos_direct hw (Fraction.Cast.Order.natCast_pos_direct hN)
  have hcast : (j : Rational) < (k : Rational) := Fraction.Cast.Order.natCast_lt_direct hjk
  have hmul := Arithmetic.mul_lt_mul_of_pos_right_direct hcast hstep
  exact Arithmetic.add_lt_add_left_direct hmul I.lower

/-- Grid points are weakly monotone in `k`. -/
theorem gridPoint_le_of_le {I : Interval.Bounds} {N j k : Nat}
    (hN : 0 < N) (hjk : j ≤ k) :
    gridPoint I N j ≤ gridPoint I N k := by
  unfold gridPoint
  rw [← Fraction.Cast.natCast_eq_fromInt j, ← Fraction.Cast.natCast_eq_fromInt k,
    ← Fraction.Cast.natCast_eq_fromInt N]
  have hstep : 0 ≤ I.width / (N : Rational) :=
    Field.div_nonneg_direct I.width_nonneg (Fraction.Cast.Order.natCast_pos_direct hN).le
  have hcast : (j : Rational) ≤ (k : Rational) := Fraction.Cast.Order.natCast_le_direct hjk
  have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct hcast hstep
  have hadd := Arithmetic.add_le_add_right_direct hmul I.lower
  rw [show (j : Rational) * (I.width / (N : Rational)) + I.lower =
        I.lower + (j : Rational) * (I.width / (N : Rational)) by ring1,
      show (k : Rational) * (I.width / (N : Rational)) + I.lower =
        I.lower + (k : Rational) * (I.width / (N : Rational)) by ring1] at hadd
  exact hadd

/-- Every grid point `k ≤ N` lies inside `I`. -/
theorem gridPoint_contains (I : Interval.Bounds) {N k : Nat} (hN : 0 < N) (hk : k ≤ N) :
    I.Contains (gridPoint I N k) := by
  refine ⟨?_, ?_⟩
  · rw [← gridPoint_zero I N]
    exact gridPoint_le_of_le hN (Nat.zero_le k)
  · rw [← gridPoint_last I hN]
    exact gridPoint_le_of_le hN hk

/-- Locate a grid cell `[g_j, g_{j+1}]` containing `x` inside `[g_a, g_b]` (`a < b`). -/
private def locateCell (I : Interval.Bounds) (N : Nat) (x : Rational) :
    (a b : Nat) → a < b → gridPoint I N a ≤ x → x ≤ gridPoint I N b →
    { j : Nat // a ≤ j ∧ j < b ∧ gridPoint I N j ≤ x ∧ x ≤ gridPoint I N (j + 1) } :=
  fun a b hab hax hxb =>
    let rec go (a : Nat) : (fuel : Nat) → b = a + fuel + 1 →
        gridPoint I N a ≤ x → x ≤ gridPoint I N b →
        { j : Nat // a ≤ j ∧ j < b ∧ gridPoint I N j ≤ x ∧ x ≤ gridPoint I N (j + 1) }
      | 0, hb, hax', hxb' =>
          ⟨a, Nat.le_refl a, by omega, hax', by rw [← hb]; exact hxb'⟩
      | fuel + 1, hb, hax', hxb' =>
          if hmid : x ≤ gridPoint I N (a + 1) then
            ⟨a, Nat.le_refl a, by omega, hax', hmid⟩
          else
            let hgt : gridPoint I N (a + 1) ≤ x := (lt_of_not_ge hmid).le
            let res := go (a + 1) fuel (by omega) hgt hxb'
            ⟨res.1, Nat.le_trans (Nat.le_succ a) res.2.1, res.2.2⟩
    go a (b - a - 1) (by omega) hax hxb

/-- Tail-recursive scan for the first index `curr + i` (`i ≤ fuel`) satisfying `pred`. -/
private def findFirstIdx (pred : Nat → Bool) : Nat → Nat → Nat
  | curr, 0 => curr
  | curr, fuel + 1 => if pred curr then curr else findFirstIdx pred (curr + 1) fuel

private theorem findFirstIdx_spec (pred : Nat → Bool) (limit : Nat) (hlim : pred limit = true) :
    ∀ (fuel curr : Nat), limit = curr + fuel →
      let k := findFirstIdx pred curr fuel
      curr ≤ k ∧ k ≤ limit ∧ pred k = true ∧ ∀ j, curr ≤ j → j < k → pred j = false
  | 0, curr, hEq =>
      ⟨Nat.le_refl curr, by dsimp only [findFirstIdx]; rw [hEq, Nat.add_zero],
       by rw [Nat.add_zero] at hEq; rw [← hEq]; exact hlim,
       fun _ h1 h2 => (Nat.not_lt_of_ge h1 h2).elim⟩
  | fuel + 1, curr, hEq => by
      dsimp only [findFirstIdx]
      cases hc : pred curr with
      | true =>
          change curr ≤ curr ∧ curr ≤ limit ∧ pred curr = true ∧ _
          exact ⟨Nat.le_refl curr, by rw [hEq]; exact Nat.le_add_right curr (fuel + 1),
            hc, fun _ h1 h2 => (Nat.not_lt_of_ge h1 h2).elim⟩
      | false =>
          have ih := findFirstIdx_spec pred limit hlim fuel (curr + 1)
            (by rw [hEq, Nat.add_assoc, Nat.add_comm 1 fuel])
          exact ⟨Nat.le_trans (Nat.le_succ curr) ih.1, ih.2.1, ih.2.2.1,
            fun j h1 h2 =>
              if hjeq : j = curr then by rw [hjeq]; exact hc
              else ih.2.2.2 j
                (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 (fun h => hjeq h.symm))) h2⟩

/-- Find the first index `k ∈ [start, limit]` satisfying a decidable predicate `pred`,
given that `pred limit` holds. -/
private def findFirst (pred : Nat → Bool)
    (start limit : Nat) (hle : start ≤ limit) (hlim : pred limit = true) :
    { k : Nat // start ≤ k ∧ k ≤ limit ∧ pred k = true ∧
        ∀ j, start ≤ j → j < k → pred j = false } :=
  ⟨findFirstIdx pred start (limit - start),
   findFirstIdx_spec pred limit hlim (limit - start) start (Nat.add_sub_of_le hle).symm⟩

/-- Tail-recursive scan for the last index `≤ upper` satisfying `pred`. -/
private def findLastIdx (pred : Nat → Bool) : Nat → Nat
  | 0 => 0
  | upper + 1 => if pred (upper + 1) then upper + 1 else findLastIdx pred upper

private theorem findLastIdx_spec (pred : Nat → Bool) (h0 : pred 0 = true) :
    ∀ upper : Nat,
      let j := findLastIdx pred upper
      j ≤ upper ∧ pred j = true ∧ ∀ m, j < m → m ≤ upper → pred m = false
  | 0 => ⟨Nat.le_refl 0, h0, fun _ h1 h2 => by change 0 < _ at h1; omega0⟩
  | upper + 1 => by
      dsimp only [findLastIdx]
      cases hu : pred (upper + 1) with
      | true =>
          change upper + 1 ≤ upper + 1 ∧ pred (upper + 1) = true ∧
            ∀ m, upper + 1 < m → m ≤ upper + 1 → pred m = false
          exact ⟨Nat.le_refl _, hu, fun _ h1 h2 => (Nat.not_lt_of_ge h2 h1).elim⟩
      | false =>
          have ih := findLastIdx_spec pred h0 upper
          change findLastIdx pred upper ≤ upper + 1 ∧ pred (findLastIdx pred upper) = true ∧
            ∀ m, findLastIdx pred upper < m → m ≤ upper + 1 → pred m = false
          exact ⟨Nat.le_trans ih.1 (Nat.le_succ upper), ih.2.1,
            fun m h1 h2 =>
              if hmeq : m = upper + 1 then by rw [hmeq]; exact hu
              else ih.2.2 m h1 (by omega0)⟩

/-- Find the last index `j ∈ [0, upper]` satisfying `pred`, given `pred 0 = true`. -/
private def findLast (pred : Nat → Bool) (upper : Nat) (h0 : pred 0 = true) :
    { j : Nat // j ≤ upper ∧ pred j = true ∧
        ∀ m, j < m → m ≤ upper → pred m = false } :=
  ⟨findLastIdx pred upper, findLastIdx_spec pred h0 upper⟩

/-! ### One-step rational grid pullback -/

set_option genInjectivity false in
/-- Certified output of pulling an interior target `K ⊂ int(J)` back one step
along `RatCover P orient I J`. -/
structure PullbackStep (P : CoordinatePolynomial) (orient : Orientation)
    (I J K : Interval.Bounds) where
  /-- The pulled-back rational subinterval of `I`. -/
  sub : Interval.Bounds
  /-- `sub` lies strictly inside `I` with positive width. -/
  interior : InteriorSub I sub
  /-- `P` covers `K` from `sub` with the same orientation. -/
  cover : RatCover P orient sub K
  /-- Every rational point of `sub` maps strictly into the open interior of `J`. -/
  mapsInto : ∀ x : Rational, sub.Contains x → J.lower < P.eval x ∧ P.eval x < J.upper

constructive_injectivity PullbackStep

/-- Bound `|P(x) - P(y)| < eta` on a grid cell `[g_j, g_{j+1}]` of width `I.width / N`. -/
private theorem cell_diff_lt {P : CoordinatePolynomial} {I : Interval.Bounds} {N : Nat}
    {eta x y : Rational}
    (heta : 0 < eta)
    (hN : 0 < N)
    (hstep : denseEvalSqLipschitzBound P I * (I.width / (N : Rational)) ^ 2 < eta ^ 2)
    (hxI : I.Contains x) (hyI : I.Contains y)
    {j : Nat} (hxj : gridPoint I N j ≤ x) (hxj1 : x ≤ gridPoint I N (j + 1))
    (hyj : gridPoint I N j ≤ y) (hyj1 : y ≤ gridPoint I N (j + 1)) :
    P.eval x - P.eval y < eta ∧ -eta < P.eval x - P.eval y := by
  have hL : 0 ≤ denseEvalSqLipschitzBound P I := (denseHornerSqBounds_nonneg P I).2
  have hstepNonneg : 0 ≤ I.width / (N : Rational) :=
    Field.div_nonneg_direct I.width_nonneg (Fraction.Cast.Order.natCast_pos_direct hN).le
  have hxy_le : x - y ≤ I.width / (N : Rational) := by
    have h1 := Arithmetic.add_le_add_direct hxj1 (Arithmetic.neg_le_neg_direct hyj)
    have hl : x + -y = x - y := by ring1
    have hr : gridPoint I N (j + 1) + -gridPoint I N j = I.width / (N : Rational) := by
      have hs := gridPoint_succ_sub I N j
      calc
        gridPoint I N (j + 1) + -gridPoint I N j =
            gridPoint I N (j + 1) - gridPoint I N j := by ring1
        _ = I.width / (N : Rational) := hs
    rw [hl, hr] at h1
    exact h1
  have hyx_le : y - x ≤ I.width / (N : Rational) := by
    have h1 := Arithmetic.add_le_add_direct hyj1 (Arithmetic.neg_le_neg_direct hxj)
    have hl : y + -x = y - x := by ring1
    have hr : gridPoint I N (j + 1) + -gridPoint I N j = I.width / (N : Rational) := by
      have hs := gridPoint_succ_sub I N j
      calc
        gridPoint I N (j + 1) + -gridPoint I N j =
            gridPoint I N (j + 1) - gridPoint I N j := by ring1
        _ = I.width / (N : Rational) := hs
    rw [hl, hr] at h1
    exact h1
  have hsq_le : (x - y) ^ 2 ≤ (I.width / (N : Rational)) ^ 2 := by
    by_cases hsign : 0 ≤ x - y
    · have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hxy_le hsign
      have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hxy_le hstepNonneg
      have hsq1 : (x - y) ^ 2 = (x - y) * (x - y) := by ring1
      have hsq2 : (I.width / (N : Rational)) ^ 2 =
          (I.width / (N : Rational)) * (I.width / (N : Rational)) := by ring1
      rw [hsq1, hsq2]
      exact h1.trans h2
    · have hpos : 0 ≤ y - x := by
        have hlt := lt_of_not_ge hsign
        have h0 := (Basic.lt_iff_zero_lt_sub _ _).mp hlt
        have heq : y - x = 0 - (x - y) := by ring1
        rw [heq]
        exact h0.le
      have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hyx_le hpos
      have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hyx_le hstepNonneg
      have hsq1 : (x - y) ^ 2 = (y - x) * (y - x) := by ring1
      have hsq2 : (I.width / (N : Rational)) ^ 2 =
          (I.width / (N : Rational)) * (I.width / (N : Rational)) := by ring1
      rw [hsq1, hsq2]
      exact h1.trans h2
  have hlip := eval_sub_sq_le P I hxI hyI
  have hbound : (P.eval x - P.eval y) ^ 2 < eta ^ 2 :=
    lt_of_le_of_lt
      (hlip.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hsq_le hL))
      hstep
  exact abs_lt_of_sq_lt_sq heta hbound

/-- Constructive one-step grid pullback for increasing orientation. -/
private def pullbackStepInc (P : CoordinatePolynomial) (I J K : Interval.Bounds)
    (hI : 0 < I.width)
    (hcov : RatCover P .inc I J) (hJK : InteriorSub J K) :
    PullbackStep P .inc I J K := by
  let etaL := K.lower - J.lower
  let etaR := J.upper - K.upper
  have hetaL : 0 < etaL := (Basic.lt_iff_zero_lt_sub _ _).mp hJK.1
  have hetaR : 0 < etaR := (Basic.lt_iff_zero_lt_sub _ _).mp hJK.2.2
  let eta := min etaL etaR
  have heta : 0 < eta := Basic.lt_min hetaL hetaR
  let L := denseEvalSqLipschitzBound P I
  have hL : 0 ≤ L := (denseHornerSqBounds_nonneg P I).2
  let N := gridCountForLipschitz L I.width eta
  have hNge2 : 2 ≤ N := gridCountForLipschitz_ge_two L I.width eta
  have hN : 0 < N := by omega
  have hstep : L * (I.width / (N : Rational)) ^ 2 < eta ^ 2 :=
    gridCountForLipschitz_spec hL hI heta
  let predR : Nat → Bool := fun k => decide (K.upper ≤ P.eval (gridPoint I N k))
  have hpredRN : predR N = true := by
    dsimp only [predR]
    rw [gridPoint_last I hN]
    exact decide_eq_true (hJK.2.2.le.trans hcov.2)
  let rRes := findFirst predR 0 N (Nat.zero_le N) hpredRN
  let iR := rRes.1
  have hiR_le : iR ≤ N := rRes.2.2.1
  have hiR_ge_Ku : K.upper ≤ P.eval (gridPoint I N iR) :=
    of_decide_eq_true rRes.2.2.2.1
  have hiR_min : ∀ j, j < iR → P.eval (gridPoint I N j) < K.upper := by
    intro j hj
    have hf := rRes.2.2.2.2 j (Nat.zero_le j) hj
    dsimp only [predR] at hf
    exact lt_of_not_ge (of_decide_eq_false hf)
  have hg1_lt : P.eval (gridPoint I N 1) < K.lower := by
    have hd := cell_diff_lt heta hN hstep
      (gridPoint_contains I hN (by omega : 1 ≤ N))
      (gridPoint_contains I hN (Nat.zero_le N))
      (j := 0) (gridPoint_le_of_le hN (Nat.zero_le 1)) le_rfl
      le_rfl (gridPoint_le_of_le hN (Nat.zero_le 1))
    rw [gridPoint_zero] at hd
    have heta_le : eta ≤ K.lower - J.lower := Basic.min_le_left _ _
    have hdiff : P.eval (gridPoint I N 1) - P.eval I.lower < K.lower - J.lower :=
      lt_of_lt_of_le hd.1 heta_le
    have h1 := Arithmetic.add_lt_add_right_direct hdiff (P.eval I.lower)
    have hl : P.eval (gridPoint I N 1) - P.eval I.lower + P.eval I.lower =
        P.eval (gridPoint I N 1) := by ring1
    rw [hl] at h1
    have h2 : K.lower - J.lower + P.eval I.lower ≤ K.lower := by
      have ha := Arithmetic.add_le_add_right_direct hcov.1 (K.lower - J.lower)
      have hl2 : P.eval I.lower + (K.lower - J.lower) = K.lower - J.lower + P.eval I.lower := by ring1
      have hr2 : J.lower + (K.lower - J.lower) = K.lower := by ring1
      rw [hl2, hr2] at ha
      exact ha
    exact lt_of_lt_of_le h1 h2
  have hgN1_gt : K.upper < P.eval (gridPoint I N (N - 1)) := by
    have hN1_succ : N - 1 + 1 = N := by omega
    have hd := cell_diff_lt heta hN hstep
      (gridPoint_contains I hN (Nat.le_refl N))
      (gridPoint_contains I hN (by omega : N - 1 ≤ N))
      (j := N - 1) (gridPoint_le_of_le hN (by omega)) (by rw [hN1_succ])
      le_rfl (gridPoint_le_of_le hN (by omega))
    rw [gridPoint_last I hN] at hd
    have heta_le : eta ≤ J.upper - K.upper := Basic.min_le_right _ _
    have hdiff : P.eval I.upper - P.eval (gridPoint I N (N - 1)) < J.upper - K.upper :=
      lt_of_lt_of_le hd.1 heta_le
    have h1 := Arithmetic.add_lt_add_right_direct hdiff
      (P.eval (gridPoint I N (N - 1)) + K.upper - J.upper)
    have hl : P.eval I.upper - P.eval (gridPoint I N (N - 1)) +
        (P.eval (gridPoint I N (N - 1)) + K.upper - J.upper) =
        P.eval I.upper - J.upper + K.upper := by ring1
    have hr : J.upper - K.upper + (P.eval (gridPoint I N (N - 1)) + K.upper - J.upper) =
        P.eval (gridPoint I N (N - 1)) := by ring1
    rw [hl, hr] at h1
    have h2 : K.upper ≤ P.eval I.upper - J.upper + K.upper := by
      have ha := Arithmetic.add_le_add_right_direct
        (Arithmetic.sub_nonneg_direct hcov.2) K.upper
      simpa only [zero_add] using ha
    exact lt_of_le_of_lt h2 h1
  have hiR_lt_N : iR < N := by
    by_cases hN_eq : iR = N
    · exfalso
      have hbad := hiR_min (N - 1) (by omega)
      exact (lt_irrefl K.upper) (hgN1_gt.trans hbad)
    · omega
  have hiR_ge2 : 2 ≤ iR := by
    by_cases h0 : iR = 0
    · exfalso
      have hbad := hiR_ge_Ku
      rw [h0, gridPoint_zero] at hbad
      have hlt : P.eval I.lower < K.upper := lt_of_le_of_lt hcov.1 (hJK.1.trans hJK.2.1)
      exact (lt_irrefl K.upper) (lt_of_le_of_lt hbad hlt)
    · by_cases h1 : iR = 1
      · exfalso
        have hbad := hiR_ge_Ku
        rw [h1] at hbad
        exact (lt_irrefl K.upper) (lt_of_le_of_lt hbad (hg1_lt.trans hJK.2.1))
      · omega
  let predL : Nat → Bool := fun j => decide (P.eval (gridPoint I N j) ≤ K.lower)
  have hpredL0 : predL 0 = true := by
    dsimp only [predL]
    rw [gridPoint_zero]
    exact decide_eq_true (hcov.1.trans hJK.1.le)
  let lRes := findLast predL (iR - 1) hpredL0
  let iL := lRes.1
  have hiL_lt_iR : iL < iR := by have := lRes.2.1; omega
  have hiL_le_Kl : P.eval (gridPoint I N iL) ≤ K.lower :=
    of_decide_eq_true lRes.2.2.1
  have hiL_pos : 0 < iL := by
    by_cases h0 : iL = 0
    · exfalso
      have hf := lRes.2.2.2 1 (by omega) (by omega)
      dsimp only [predL] at hf
      exact (of_decide_eq_false hf) hg1_lt.le
    · omega
  have hiL_max : ∀ m, iL < m → m < iR → K.lower < P.eval (gridPoint I N m) := by
    intro m h1 h2
    have hf := lRes.2.2.2 m h1 (by omega)
    dsimp only [predL] at hf
    exact lt_of_not_ge (of_decide_eq_false hf)
  let sub : Interval.Bounds :=
    ⟨gridPoint I N iL, gridPoint I N iR, gridPoint_le_of_le hN hiL_lt_iR.le⟩
  refine ⟨sub, ?_, ⟨hiL_le_Kl, hiR_ge_Ku⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [← gridPoint_zero I N]
      exact gridPoint_lt_of_lt hI hN hiL_pos
    · exact gridPoint_lt_of_lt hI hN hiL_lt_iR
    · rw [← gridPoint_last I hN]
      exact gridPoint_lt_of_lt hI hN hiR_lt_N
  · intro x hx
    let cell := locateCell I N x iL iR hiL_lt_iR hx.1 hx.2
    let j := cell.1
    have hj_ge : iL ≤ j := cell.2.1
    have hj_lt : j < iR := cell.2.2.1
    have hxj : gridPoint I N j ≤ x := cell.2.2.2.1
    have hxj1 : x ≤ gridPoint I N (j + 1) := cell.2.2.2.2
    have hxI : I.Contains x :=
      ⟨(gridPoint_contains I hN (by omega : iL ≤ N)).1.trans hx.1,
       hx.2.trans (gridPoint_contains I hN hiR_le).2⟩
    have hgj1_gt : K.lower < P.eval (gridPoint I N (j + 1)) := by
      by_cases heq : j + 1 = iR
      · rw [heq]
        exact lt_of_lt_of_le hJK.2.1 hiR_ge_Ku
      · exact hiL_max (j + 1) (by omega) (by omega)
    have hd1 := cell_diff_lt heta hN hstep
      (gridPoint_contains I hN (by omega : j + 1 ≤ N)) hxI
      (j := j) (gridPoint_le_of_le hN (Nat.le_succ j)) le_rfl hxj hxj1
    have hlow : J.lower < P.eval x := by
      have hdiff : P.eval (gridPoint I N (j + 1)) - P.eval x < K.lower - J.lower :=
        lt_of_lt_of_le hd1.1 (Basic.min_le_left _ _)
      have h1 := Arithmetic.add_lt_add_right_direct hdiff (P.eval x + J.lower - K.lower)
      have hl : P.eval (gridPoint I N (j + 1)) - P.eval x + (P.eval x + J.lower - K.lower) =
          P.eval (gridPoint I N (j + 1)) - K.lower + J.lower := by ring1
      have hr : K.lower - J.lower + (P.eval x + J.lower - K.lower) = P.eval x := by ring1
      rw [hl, hr] at h1
      have h2 : J.lower < P.eval (gridPoint I N (j + 1)) - K.lower + J.lower := by
        have ha := Arithmetic.add_lt_add_right_direct
          ((Basic.lt_iff_zero_lt_sub _ _).mp hgj1_gt) J.lower
        simpa only [zero_add] using ha
      exact h2.trans h1
    have hgj_lt : P.eval (gridPoint I N j) < K.upper := hiR_min j hj_lt
    have hd0 := cell_diff_lt heta hN hstep
      hxI (gridPoint_contains I hN (by omega : j ≤ N))
      (j := j) hxj hxj1 le_rfl (gridPoint_le_of_le hN (Nat.le_succ j))
    have hhigh : P.eval x < J.upper := by
      have hdiff : P.eval x - P.eval (gridPoint I N j) < J.upper - K.upper :=
        lt_of_lt_of_le hd0.1 (Basic.min_le_right _ _)
      have h1 := Arithmetic.add_lt_add_right_direct hdiff (P.eval (gridPoint I N j))
      have hl : P.eval x - P.eval (gridPoint I N j) + P.eval (gridPoint I N j) = P.eval x := by ring1
      rw [hl] at h1
      have h2 : J.upper - K.upper + P.eval (gridPoint I N j) < J.upper := by
        have ha := Arithmetic.add_lt_add_right_direct hgj_lt (J.upper - K.upper)
        have hl2 : P.eval (gridPoint I N j) + (J.upper - K.upper) =
            J.upper - K.upper + P.eval (gridPoint I N j) := by ring1
        have hr2 : K.upper + (J.upper - K.upper) = J.upper := by ring1
        rw [hl2, hr2] at ha
        exact ha
      exact h1.trans h2
    exact ⟨hlow, hhigh⟩

/-- Constructive one-step grid pullback for decreasing orientation. -/
private def pullbackStepDec (P : CoordinatePolynomial) (I J K : Interval.Bounds)
    (hI : 0 < I.width)
    (hcov : RatCover P .dec I J) (hJK : InteriorSub J K) :
    PullbackStep P .dec I J K := by
  let etaL := K.lower - J.lower
  let etaR := J.upper - K.upper
  have hetaL : 0 < etaL := (Basic.lt_iff_zero_lt_sub _ _).mp hJK.1
  have hetaR : 0 < etaR := (Basic.lt_iff_zero_lt_sub _ _).mp hJK.2.2
  let eta := min etaL etaR
  have heta : 0 < eta := Basic.lt_min hetaL hetaR
  let L := denseEvalSqLipschitzBound P I
  have hL : 0 ≤ L := (denseHornerSqBounds_nonneg P I).2
  let N := gridCountForLipschitz L I.width eta
  have hNge2 : 2 ≤ N := gridCountForLipschitz_ge_two L I.width eta
  have hN : 0 < N := by omega
  have hstep : L * (I.width / (N : Rational)) ^ 2 < eta ^ 2 :=
    gridCountForLipschitz_spec hL hI heta
  let predR : Nat → Bool := fun k => decide (P.eval (gridPoint I N k) ≤ K.lower)
  have hpredRN : predR N = true := by
    dsimp only [predR]
    rw [gridPoint_last I hN]
    exact decide_eq_true (hcov.1.trans hJK.1.le)
  let rRes := findFirst predR 0 N (Nat.zero_le N) hpredRN
  let iR := rRes.1
  have hiR_le : iR ≤ N := rRes.2.2.1
  have hiR_le_Kl : P.eval (gridPoint I N iR) ≤ K.lower :=
    of_decide_eq_true rRes.2.2.2.1
  have hiR_min : ∀ j, j < iR → K.lower < P.eval (gridPoint I N j) := by
    intro j hj
    have hf := rRes.2.2.2.2 j (Nat.zero_le j) hj
    dsimp only [predR] at hf
    exact lt_of_not_ge (of_decide_eq_false hf)
  have hg1_gt : K.upper < P.eval (gridPoint I N 1) := by
    have hd := cell_diff_lt heta hN hstep
      (gridPoint_contains I hN (Nat.zero_le N))
      (gridPoint_contains I hN (by omega : 1 ≤ N))
      (j := 0) le_rfl (gridPoint_le_of_le hN (Nat.zero_le 1))
      (gridPoint_le_of_le hN (Nat.zero_le 1)) le_rfl
    rw [gridPoint_zero] at hd
    have hdiff : P.eval I.lower - P.eval (gridPoint I N 1) < J.upper - K.upper :=
      lt_of_lt_of_le hd.1 (Basic.min_le_right _ _)
    have h1 := Arithmetic.add_lt_add_right_direct hdiff
      (P.eval (gridPoint I N 1) + K.upper - J.upper)
    have hl : P.eval I.lower - P.eval (gridPoint I N 1) +
        (P.eval (gridPoint I N 1) + K.upper - J.upper) =
        P.eval I.lower - J.upper + K.upper := by ring1
    have hr : J.upper - K.upper + (P.eval (gridPoint I N 1) + K.upper - J.upper) =
        P.eval (gridPoint I N 1) := by ring1
    rw [hl, hr] at h1
    have h2 : K.upper ≤ P.eval I.lower - J.upper + K.upper := by
      have ha := Arithmetic.add_le_add_right_direct
        (Arithmetic.sub_nonneg_direct hcov.2) K.upper
      simpa only [zero_add] using ha
    exact lt_of_le_of_lt h2 h1
  have hgN1_lt : P.eval (gridPoint I N (N - 1)) < K.lower := by
    have hN1_succ : N - 1 + 1 = N := by omega
    have hd := cell_diff_lt heta hN hstep
      (gridPoint_contains I hN (by omega : N - 1 ≤ N))
      (gridPoint_contains I hN (Nat.le_refl N))
      (j := N - 1) le_rfl (gridPoint_le_of_le hN (by omega))
      (gridPoint_le_of_le hN (by omega)) (by rw [hN1_succ])
    rw [gridPoint_last I hN] at hd
    have hdiff : P.eval (gridPoint I N (N - 1)) - P.eval I.upper < K.lower - J.lower :=
      lt_of_lt_of_le hd.1 (Basic.min_le_left _ _)
    have h1 := Arithmetic.add_lt_add_right_direct hdiff (P.eval I.upper)
    have hl : P.eval (gridPoint I N (N - 1)) - P.eval I.upper + P.eval I.upper =
        P.eval (gridPoint I N (N - 1)) := by ring1
    rw [hl] at h1
    have h2 : K.lower - J.lower + P.eval I.upper ≤ K.lower := by
      have ha := Arithmetic.add_le_add_right_direct hcov.1 (K.lower - J.lower)
      have hl2 : P.eval I.upper + (K.lower - J.lower) = K.lower - J.lower + P.eval I.upper := by ring1
      have hr2 : J.lower + (K.lower - J.lower) = K.lower := by ring1
      rw [hl2, hr2] at ha
      exact ha
    exact lt_of_lt_of_le h1 h2
  have hiR_lt_N : iR < N := by
    by_cases hN_eq : iR = N
    · exfalso
      have hbad := hiR_min (N - 1) (by omega)
      exact (lt_irrefl K.lower) (hbad.trans hgN1_lt)
    · omega
  have hiR_ge2 : 2 ≤ iR := by
    by_cases h0 : iR = 0
    · exfalso
      have hbad := hiR_le_Kl
      rw [h0, gridPoint_zero] at hbad
      have hlt : K.lower < P.eval I.lower := lt_of_lt_of_le (hJK.2.1.trans hJK.2.2) hcov.2
      exact (lt_irrefl K.lower) (lt_of_lt_of_le hlt hbad)
    · by_cases h1 : iR = 1
      · exfalso
        have hbad := hiR_le_Kl
        rw [h1] at hbad
        exact (lt_irrefl K.lower) (lt_of_lt_of_le (hJK.2.1.trans hg1_gt) hbad)
      · omega
  let predL : Nat → Bool := fun j => decide (K.upper ≤ P.eval (gridPoint I N j))
  have hpredL0 : predL 0 = true := by
    dsimp only [predL]
    rw [gridPoint_zero]
    exact decide_eq_true (hJK.2.2.le.trans hcov.2)
  let lRes := findLast predL (iR - 1) hpredL0
  let iL := lRes.1
  have hiL_lt_iR : iL < iR := by have := lRes.2.1; omega
  have hiL_ge_Ku : K.upper ≤ P.eval (gridPoint I N iL) :=
    of_decide_eq_true lRes.2.2.1
  have hiL_pos : 0 < iL := by
    by_cases h0 : iL = 0
    · exfalso
      have hf := lRes.2.2.2 1 (by omega) (by omega)
      dsimp only [predL] at hf
      exact (of_decide_eq_false hf) hg1_gt.le
    · omega
  have hiL_max : ∀ m, iL < m → m < iR → P.eval (gridPoint I N m) < K.upper := by
    intro m h1 h2
    have hf := lRes.2.2.2 m h1 (by omega)
    dsimp only [predL] at hf
    exact lt_of_not_ge (of_decide_eq_false hf)
  let sub : Interval.Bounds :=
    ⟨gridPoint I N iL, gridPoint I N iR, gridPoint_le_of_le hN hiL_lt_iR.le⟩
  refine ⟨sub, ?_, ⟨hiR_le_Kl, hiL_ge_Ku⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [← gridPoint_zero I N]
      exact gridPoint_lt_of_lt hI hN hiL_pos
    · exact gridPoint_lt_of_lt hI hN hiL_lt_iR
    · rw [← gridPoint_last I hN]
      exact gridPoint_lt_of_lt hI hN hiR_lt_N
  · intro x hx
    let cell := locateCell I N x iL iR hiL_lt_iR hx.1 hx.2
    let j := cell.1
    have hj_ge : iL ≤ j := cell.2.1
    have hj_lt : j < iR := cell.2.2.1
    have hxj : gridPoint I N j ≤ x := cell.2.2.2.1
    have hxj1 : x ≤ gridPoint I N (j + 1) := cell.2.2.2.2
    have hxI : I.Contains x :=
      ⟨(gridPoint_contains I hN (by omega : iL ≤ N)).1.trans hx.1,
       hx.2.trans (gridPoint_contains I hN hiR_le).2⟩
    have hgj_gt : K.lower < P.eval (gridPoint I N j) := hiR_min j hj_lt
    have hd0 := cell_diff_lt heta hN hstep
      (gridPoint_contains I hN (by omega : j ≤ N)) hxI
      (j := j) le_rfl (gridPoint_le_of_le hN (Nat.le_succ j)) hxj hxj1
    have hlow : J.lower < P.eval x := by
      have hdiff : P.eval (gridPoint I N j) - P.eval x < K.lower - J.lower :=
        lt_of_lt_of_le hd0.1 (Basic.min_le_left _ _)
      have h1 := Arithmetic.add_lt_add_right_direct hdiff (P.eval x + J.lower - K.lower)
      have hl : P.eval (gridPoint I N j) - P.eval x + (P.eval x + J.lower - K.lower) =
          P.eval (gridPoint I N j) - K.lower + J.lower := by ring1
      have hr : K.lower - J.lower + (P.eval x + J.lower - K.lower) = P.eval x := by ring1
      rw [hl, hr] at h1
      have h2 : J.lower < P.eval (gridPoint I N j) - K.lower + J.lower := by
        have ha := Arithmetic.add_lt_add_right_direct
          ((Basic.lt_iff_zero_lt_sub _ _).mp hgj_gt) J.lower
        simpa only [zero_add] using ha
      exact h2.trans h1
    have hgj1_lt : P.eval (gridPoint I N (j + 1)) < K.upper := by
      by_cases heq : j + 1 = iR
      · rw [heq]
        exact lt_of_le_of_lt hiR_le_Kl hJK.2.1
      · exact hiL_max (j + 1) (by omega) (by omega)
    have hd1 := cell_diff_lt heta hN hstep
      hxI (gridPoint_contains I hN (by omega : j + 1 ≤ N))
      (j := j) hxj hxj1 (gridPoint_le_of_le hN (Nat.le_succ j)) le_rfl
    have hhigh : P.eval x < J.upper := by
      have hdiff : P.eval x - P.eval (gridPoint I N (j + 1)) < J.upper - K.upper :=
        lt_of_lt_of_le hd1.1 (Basic.min_le_right _ _)
      have h1 := Arithmetic.add_lt_add_right_direct hdiff (P.eval (gridPoint I N (j + 1)))
      have hl : P.eval x - P.eval (gridPoint I N (j + 1)) + P.eval (gridPoint I N (j + 1)) =
          P.eval x := by ring1
      rw [hl] at h1
      have h2 : J.upper - K.upper + P.eval (gridPoint I N (j + 1)) < J.upper := by
        have ha := Arithmetic.add_lt_add_right_direct hgj1_lt (J.upper - K.upper)
        have hl2 : P.eval (gridPoint I N (j + 1)) + (J.upper - K.upper) =
            J.upper - K.upper + P.eval (gridPoint I N (j + 1)) := by ring1
        have hr2 : K.upper + (J.upper - K.upper) = J.upper := by ring1
        rw [hl2, hr2] at ha
        exact ha
      exact h1.trans h2
    exact ⟨hlow, hhigh⟩

private def polyInOpenWorklist (P : CoordinatePolynomial) (loB hiB : Rational) :
    Nat → List (Rational × Rational) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, (a, b) :: rest =>
      if h : a ≤ b then
        let enc := evaluate P ⟨a, b, h⟩
        if loB < enc.lower ∧ enc.upper < hiB then
          polyInOpenWorklist P loB hiB fuel rest
        else
          let mid := (a + b) / 2
          let vm := P.eval mid
          if loB < vm ∧ vm < hiB then
            polyInOpenWorklist P loB hiB fuel ((a, mid) :: (mid, b) :: rest)
          else false
      else false

private theorem polyInOpenWorklist_spec (P : CoordinatePolynomial) (loB hiB : Rational) :
    ∀ (fuel : Nat) (work : List (Rational × Rational)),
      polyInOpenWorklist P loB hiB fuel work = true →
      ∀ ab ∈ work, ∀ x : Rational, ab.1 ≤ x → x ≤ ab.2 → loB < P.eval x ∧ P.eval x < hiB
  | _, [], _, _, hMem, _, _, _ => nomatch hMem
  | 0, _ :: _, hRes, _, _, _, _, _ => by cases hRes
  | fuel + 1, (a, b) :: rest, hRes, ab, hMem, x, hax, hxb => by
      dsimp only [polyInOpenWorklist] at hRes
      by_cases hab : a ≤ b
      · rw [dite_eq_left hab] at hRes
        by_cases hEnc : loB < (evaluate P ⟨a, b, hab⟩).lower ∧ (evaluate P ⟨a, b, hab⟩).upper < hiB
        · rw [ite_eq_left hEnc] at hRes
          cases hMem with
          | head =>
              have hmem := evaluate_contains P ⟨a, b, hab⟩ ⟨hax, hxb⟩
              exact ⟨lt_of_lt_of_le hEnc.1 hmem.1, lt_of_le_of_lt hmem.2 hEnc.2⟩
          | tail _ hTail =>
              exact polyInOpenWorklist_spec P loB hiB fuel rest hRes ab hTail x hax hxb
        · rw [ite_eq_right hEnc] at hRes
          let mid := (a + b) / 2
          by_cases hMid : loB < P.eval mid ∧ P.eval mid < hiB
          · rw [ite_eq_left hMid] at hRes
            have ih := polyInOpenWorklist_spec P loB hiB fuel ((a, mid) :: (mid, b) :: rest) hRes
            cases hMem with
            | head =>
                by_cases hxm : x ≤ mid
                · exact ih (a, mid) (List.Mem.head _) x hax hxm
                · exact ih (mid, b) (List.Mem.tail _ (List.Mem.head _)) x (le_of_not_ge hxm) hxb
            | tail _ hTail =>
                exact ih ab (List.Mem.tail _ (List.Mem.tail _ hTail)) x hax hxb
          · rw [ite_eq_right hMid] at hRes; cases hRes
      · rw [dite_eq_right hab] at hRes; cases hRes

private def narrowBracketInc (P : CoordinatePolynomial) (Klo Khi : Rational) :
    Nat → Rational → Rational → Rational × Rational × Option Rational
  | 0, lo, hi => (lo, hi, none)
  | fuel + 1, lo, hi =>
      let mid := (lo + hi) / 2
      let vm := P.eval mid
      if vm ≤ Klo then narrowBracketInc P Klo Khi fuel mid hi
      else if Khi ≤ vm then narrowBracketInc P Klo Khi fuel lo mid
      else (lo, hi, some mid)

private def refineEndpointsInc (P : CoordinatePolynomial) (I J K : Interval.Bounds) :
    Nat → Rational → Rational → Rational → Rational → Option (Rational × Rational)
  | 0, _, _, _, _ => none
  | fuel + 1, lo, midL, midR, hi =>
      let mL := (lo + midL) / 2
      let (lo', midL') := if P.eval mL ≤ K.lower then (mL, midL) else (lo, mL)
      let mR := (midR + hi) / 2
      let (midR', hi') := if K.upper ≤ P.eval mR then (midR, mR) else (mR, hi)
      let hit : Bool :=
        if I.lower < lo' then
          if lo' < hi' then
            if hi' < I.upper then
              let vlo := P.eval lo'
              let vhi := P.eval hi'
              if J.lower < vlo then
                if vlo ≤ K.lower then
                  if K.upper ≤ vhi then
                    if vhi < J.upper then
                      polyInOpenWorklist P J.lower J.upper 1024 [(lo', hi')]
                    else false
                  else false
                else false
              else false
            else false
          else false
        else false
      if hit then some (lo', hi')
      else refineEndpointsInc P I J K fuel lo' midL' midR' hi'

private def fastDyadicPullbackInc (P : CoordinatePolynomial) (I J K : Interval.Bounds) :
    Option (PullbackStep P .inc I J K) :=
  let (lo0, hi0, omid) := narrowBracketInc P K.lower K.upper 1024 I.lower I.upper
  let cand :=
    match omid with
    | some mid => refineEndpointsInc P I J K 1024 lo0 mid mid hi0
    | none => none
  match cand with
  | none => none
  | some (lo, hi) =>
      if h1 : I.lower < lo then
        if h2 : lo < hi then
          if h3 : hi < I.upper then
            if h4 : P.eval lo ≤ K.lower then
              if h5 : K.upper ≤ P.eval hi then
                if h6 : polyInOpenWorklist P J.lower J.upper 1024 [(lo, hi)] = true then
                  let sub : Interval.Bounds := ⟨lo, hi, h2.le⟩
                  some
                    { sub := sub
                      interior := ⟨h1, h2, h3⟩
                      cover := ⟨h4, h5⟩
                      mapsInto := fun x hx =>
                        polyInOpenWorklist_spec P J.lower J.upper 1024 [(lo, hi)] h6
                          (lo, hi) (List.Mem.head _) x hx.1 hx.2 }
                else none
              else none
            else none
          else none
        else none
      else none

private def narrowBracketDec (P : CoordinatePolynomial) (Klo Khi : Rational) :
    Nat → Rational → Rational → Rational × Rational × Option Rational
  | 0, lo, hi => (lo, hi, none)
  | fuel + 1, lo, hi =>
      let mid := (lo + hi) / 2
      let vm := P.eval mid
      if Khi ≤ vm then narrowBracketDec P Klo Khi fuel mid hi
      else if vm ≤ Klo then narrowBracketDec P Klo Khi fuel lo mid
      else (lo, hi, some mid)

private def refineEndpointsDec (P : CoordinatePolynomial) (I J K : Interval.Bounds) :
    Nat → Rational → Rational → Rational → Rational → Option (Rational × Rational)
  | 0, _, _, _, _ => none
  | fuel + 1, lo, midL, midR, hi =>
      let mL := (lo + midL) / 2
      let (lo', midL') := if K.upper ≤ P.eval mL then (mL, midL) else (lo, mL)
      let mR := (midR + hi) / 2
      let (midR', hi') := if P.eval mR ≤ K.lower then (midR, mR) else (mR, hi)
      let hit : Bool :=
        if I.lower < lo' then
          if lo' < hi' then
            if hi' < I.upper then
              let vlo := P.eval lo'
              let vhi := P.eval hi'
              if J.lower < vhi then
                if vhi ≤ K.lower then
                  if K.upper ≤ vlo then
                    if vlo < J.upper then
                      polyInOpenWorklist P J.lower J.upper 1024 [(lo', hi')]
                    else false
                  else false
                else false
              else false
            else false
          else false
        else false
      if hit then some (lo', hi')
      else refineEndpointsDec P I J K fuel lo' midL' midR' hi'

private def fastDyadicPullbackDec (P : CoordinatePolynomial) (I J K : Interval.Bounds) :
    Option (PullbackStep P .dec I J K) :=
  let (lo0, hi0, omid) := narrowBracketDec P K.lower K.upper 1024 I.lower I.upper
  let cand :=
    match omid with
    | some mid => refineEndpointsDec P I J K 1024 lo0 mid mid hi0
    | none => none
  match cand with
  | none => none
  | some (lo, hi) =>
      if h1 : I.lower < lo then
        if h2 : lo < hi then
          if h3 : hi < I.upper then
            if h4 : P.eval hi ≤ K.lower then
              if h5 : K.upper ≤ P.eval lo then
                if h6 : polyInOpenWorklist P J.lower J.upper 1024 [(lo, hi)] = true then
                  let sub : Interval.Bounds := ⟨lo, hi, h2.le⟩
                  some
                    { sub := sub
                      interior := ⟨h1, h2, h3⟩
                      cover := ⟨h4, h5⟩
                      mapsInto := fun x hx =>
                        polyInOpenWorklist_spec P J.lower J.upper 1024 [(lo, hi)] h6
                          (lo, hi) (List.Mem.head _) x hx.1 hx.2 }
                else none
              else none
            else none
          else none
        else none
      else none

/-- Constructive one-step rational pullback for either orientation (trying a fast
dyadic enclosure narrowing first, falling back to the uniform Lipschitz grid). -/
def pullbackStep (P : CoordinatePolynomial) (orient : Orientation)
    (I J K : Interval.Bounds) (hI : 0 < I.width)
    (hcov : RatCover P orient I J) (hJK : InteriorSub J K) :
    PullbackStep P orient I J K :=
  match orient with
  | .inc =>
      match fastDyadicPullbackInc P I J K with
      | some step => step
      | none => pullbackStepInc P I J K hI hcov hJK
  | .dec =>
      match fastDyadicPullbackDec P I J K with
      | some step => step
      | none => pullbackStepDec P I J K hI hcov hJK

/-! ### Multi-step covering chains and pullback walks -/

set_option genInjectivity false in
/-- A finite chain of `k ≥ 1` oriented rational covering steps `I₀ → I₁ → … → I_k`. -/
inductive CoverChain (P : CoordinatePolynomial) :
    Nat → Interval.Bounds → Interval.Bounds → Orientation → Type where
  /-- A single covering step `source → target`. -/
  | single {orient : Orientation} {source target : Interval.Bounds}
      (hsrc : 0 < source.width) (hcov : RatCover P orient source target) :
      CoverChain P 1 source target orient
  /-- Prepend a covering step `source → mid` to a chain `mid → … → target`. -/
  | cons {k : Nat} {o1 o2 : Orientation} {source mid target : Interval.Bounds}
      (hsrc : 0 < source.width) (hcov : RatCover P o1 source mid)
      (rest : CoverChain P (k + 1) mid target o2) :
      CoverChain P (k + 2) source target (o1.mul o2)

/-- The `s`-th interval along a covering chain (`s ≤ k`). -/
@[expose] def CoverChain.region {P : CoordinatePolynomial} :
    {k : Nat} → {src tgt : Interval.Bounds} → {o : Orientation} →
    CoverChain P k src tgt o → (s : Nat) → Interval.Bounds
  | _, src, _tgt, _, .single _ _, 0 => src
  | _, _, tgt, _, .single _ _, _ + 1 => tgt
  | _, src, _, _, .cons _ _ _, 0 => src
  | _, _, _, _, .cons _ _ rest, s + 1 => rest.region s

/-- Region `0` of a covering chain is its source interval. -/
@[simp] theorem CoverChain.region_zero {P : CoordinatePolynomial} {k : Nat}
    {src tgt : Interval.Bounds} {o : Orientation} (chain : CoverChain P k src tgt o) :
    chain.region 0 = src := by
  cases chain <;> rfl

set_option genInjectivity false in
/-- Certified output of pulling an interior target `K ⊂ int(target)` back along
a `k`-step rational covering chain `I₀ → … → I_k`. -/
structure PullbackWalk {P : CoordinatePolynomial} {k : Nat} {src tgt : Interval.Bounds}
    {o : Orientation} (chain : CoverChain P k src tgt o) (K : Interval.Bounds) where
  /-- The pulled-back rational subinterval of `src`. -/
  sub : Interval.Bounds
  /-- `sub` lies strictly inside `src` with positive width. -/
  interior : InteriorSub src sub
  /-- `P^[k]` covers `K` from `sub` with the product orientation `o`. -/
  cover : RatCover (iterPoly P k) o sub K
  /-- Every rational point of `sub` stays strictly inside every intermediate region `I_s` (`s ≤ k`). -/
  mapsInto : ∀ x : Rational, sub.Contains x →
    ∀ s : Nat, s ≤ k →
      (chain.region s).lower < (iterPoly P s).eval x ∧
        (iterPoly P s).eval x < (chain.region s).upper

constructive_injectivity PullbackWalk

/-- Compute an endpoint cushion `ε > 0` inside `J` with `2 * ε < J.width` and `L * ε^2 < η^2`. -/
private def endpointCushion (L w eta : Rational) (hw : 0 < w) (heta : 0 < eta) :
    { eps : Rational // 0 < eps ∧ eps + eps < w ∧ L * eps ^ 2 < eta ^ 2 } := by
  let N := gridCountForLipschitz L w eta + 1
  have hGge2 : 2 ≤ gridCountForLipschitz L w eta := gridCountForLipschitz_ge_two L w eta
  have hNge3 : 3 ≤ N := Nat.succ_le_succ hGge2
  have hNgeG : gridCountForLipschitz L w eta ≤ N := Nat.le_succ _
  have hNpos : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 3) hNge3
  have hNrat : (0 : Rational) < (N : Rational) := Fraction.Cast.Order.natCast_pos_direct hNpos
  let eps : Rational := w / Fraction.Cast.fromInt (N : Int)
  have hepsEq : eps = w / (N : Rational) := by
    dsimp only [eps]
    rw [← Fraction.Cast.natCast_eq_fromInt N]
  refine ⟨eps, hepsEq.symm ▸ Field.div_pos_direct hw hNrat, ?_, ?_⟩
  · rw [hepsEq]
    have hsum : w / (N : Rational) + w / (N : Rational) = (2 * w) / (N : Rational) := by
      simp only [Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv]
      ring1
    rw [hsum]
    apply (Field.div_lt_iff_pos hNrat).mpr
    have h2ltN : (2 : Rational) < (N : Rational) :=
      Fraction.Cast.Order.natCast_lt_direct (by omega : 2 < N)
    have hmul := Arithmetic.mul_lt_mul_of_pos_right_direct h2ltN hw
    have hr : (N : Rational) * w = w * (N : Rational) := by ring1
    rw [hr] at hmul
    exact hmul
  · rw [hepsEq]
    have hGpos : 0 < gridCountForLipschitz L w eta := by
      have := gridCountForLipschitz_ge_two L w eta
      omega
    have hGrat : (0 : Rational) < (gridCountForLipschitz L w eta : Rational) :=
      Fraction.Cast.Order.natCast_pos_direct hGpos
    have hle : w / (N : Rational) ≤ w / (gridCountForLipschitz L w eta : Rational) :=
      Field.div_le_div_of_nonneg_left_direct hw.le hGrat
        (Fraction.Cast.Order.natCast_le_direct hNgeG)
    have hpos1 : 0 ≤ w / (N : Rational) := (Field.div_pos_direct hw hNrat).le
    have hpos2 : 0 ≤ w / (gridCountForLipschitz L w eta : Rational) :=
      (Field.div_pos_direct hw hGrat).le
    have hsq : (w / (N : Rational)) ^ 2 ≤ (w / (gridCountForLipschitz L w eta : Rational)) ^ 2 := by
      have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hle hpos1
      have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hle hpos2
      have s1 : (w / (N : Rational)) ^ 2 = (w / (N : Rational)) * (w / (N : Rational)) := by ring1
      have s2 : (w / (gridCountForLipschitz L w eta : Rational)) ^ 2 =
          (w / (gridCountForLipschitz L w eta : Rational)) *
            (w / (gridCountForLipschitz L w eta : Rational)) := by ring1
      rw [s1, s2]
      exact h1.trans h2
    by_cases hL : 0 ≤ L
    · exact lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_left_direct hsq hL)
        (gridCountForLipschitz_spec hL hw heta)
    · have hLneg : L < 0 := lt_of_not_ge hL
      have hsqPos : 0 < (w / (N : Rational)) ^ 2 :=
        Arithmetic.pow_pos_direct (Field.div_pos_direct hw hNrat) 2
      have hmulNeg : L * (w / (N : Rational)) ^ 2 < 0 := by
        have h := Arithmetic.mul_lt_mul_of_pos_right_direct hLneg hsqPos
        simpa only [zero_mul] using h
      exact hmulNeg.trans (Arithmetic.pow_pos_direct heta 2)

/-- Constructive multi-step rational pullback along any covering chain `I₀ → … → I_k`
for any interior target `K ⊂ int(I_k)`, preserving the exact target interval `K` across
all `k` steps. -/
def pullbackWalk {P : CoordinatePolynomial} :
    {k : Nat} → {src tgt : Interval.Bounds} → {o : Orientation} →
    (chain : CoverChain P k src tgt o) → (K : Interval.Bounds) → InteriorSub tgt K →
    PullbackWalk chain K
  | _, src, tgt, o, .single hsrc hcov, K, hK =>
      let st := pullbackStep P o src tgt K hsrc hcov hK
      ⟨st.sub, st.interior,
        by
          cases o with
          | inc =>
              refine ⟨?_, ?_⟩
              · rw [eval_iterPoly]; exact st.cover.1
              · rw [eval_iterPoly]; exact st.cover.2
          | dec =>
              refine ⟨?_, ?_⟩
              · rw [eval_iterPoly]; exact st.cover.1
              · rw [eval_iterPoly]; exact st.cover.2,
        fun x hx s hs => by
          cases s with
          | zero =>
              rw [eval_iterPoly]
              exact st.interior.contains_strict hx
          | succ s' =>
              have hs0 : s' = 0 := by omega
              subst hs0
              rw [eval_iterPoly]
              exact st.mapsInto x hx⟩
  | _, src, tgt, _, .cons (k := k) (o1 := o1) (o2 := o2) (mid := mid) hsrc hcov rest, K, hK => by
      let c' := (tgt.lower + K.lower) / 2
      let d' := (K.upper + tgt.upper) / 2
      have hc' := midpoint_strict (I := ⟨tgt.lower, K.lower, hK.1.le⟩) hK.1
      have hd' := midpoint_strict (I := ⟨K.upper, tgt.upper, hK.2.2.le⟩) hK.2.2
      have hK'valid : c' ≤ d' := (hc'.2.trans (hK.2.1.trans hd'.1)).le
      let K' : Interval.Bounds := ⟨c', d', hK'valid⟩
      have hK'int : InteriorSub tgt K' :=
        ⟨hc'.1, hc'.2.trans (hK.2.1.trans hd'.1), hd'.2⟩
      let tail := pullbackWalk rest K' hK'int
      let J1 := tail.sub
      have hJ1w : 0 < J1.width := tail.interior.width_pos
      let eta := min (K.lower - c') (d' - K.upper)
      have heta : 0 < eta :=
        Basic.lt_min
          ((Basic.lt_iff_zero_lt_sub _ _).mp hc'.2)
          ((Basic.lt_iff_zero_lt_sub _ _).mp hd'.1)
      let Pk := iterPoly P (k + 1)
      let Lk := denseEvalSqLipschitzBound Pk J1
      have hLk : 0 ≤ Lk := (denseHornerSqBounds_nonneg Pk J1).2
      let cush := endpointCushion Lk J1.width eta hJ1w heta
      let eps := cush.1
      let K1 := shrinkInterval J1 eps cush.2.1 cush.2.2.1
      have hK1int : InteriorSub J1 K1 := shrinkInterval_interior J1 eps cush.2.1 cush.2.2.1
      have hcovJ1 : RatCover P o1 src J1 := hcov.mono_target tail.interior.refines
      let st := pullbackStep P o1 src J1 K1 hsrc hcovJ1 hK1int
      have near_bound : ∀ y z : Rational, J1.Contains y → J1.Contains z →
          y - z ≤ eps → z - y ≤ eps →
          Pk.eval y - Pk.eval z < eta ∧ -eta < Pk.eval y - Pk.eval z := by
        intro y z hy hz hyz hzy
        have hsq : (y - z) ^ 2 ≤ eps ^ 2 := by
          by_cases hs : 0 ≤ y - z
          · have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hyz hs
            have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hyz cush.2.1.le
            have s1 : (y - z) ^ 2 = (y - z) * (y - z) := by ring1
            have s2 : eps ^ 2 = eps * eps := by ring1
            rw [s1, s2]
            exact h1.trans h2
          · have hpos : 0 ≤ z - y := by
              have hlt := lt_of_not_ge hs
              have h0 := (Basic.lt_iff_zero_lt_sub _ _).mp hlt
              have heq : z - y = 0 - (y - z) := by ring1
              rw [heq]; exact h0.le
            have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hzy hpos
            have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hzy cush.2.1.le
            have s1 : (y - z) ^ 2 = (z - y) * (z - y) := by ring1
            have s2 : eps ^ 2 = eps * eps := by ring1
            rw [s1, s2]
            exact h1.trans h2
        have hlip := eval_sub_sq_le Pk J1 hy hz
        exact abs_lt_of_sq_lt_sq heta
          (lt_of_le_of_lt (hlip.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hsq hLk))
            cush.2.2.2)
      have sub_nonpos_of_le : ∀ {a b : Rational}, a ≤ b → a - b ≤ 0 := by
        intro a b hab
        have h := Arithmetic.add_le_add_right_direct hab (-b)
        have hl : a + -b = a - b := by ring1
        have hr : b + -b = 0 := by ring1
        rw [hl, hr] at h
        exact h
      have left_img_le : ∀ {y : Rational}, J1.Contains y → y ≤ J1.lower + eps →
          Pk.eval J1.lower ≤ c' → Pk.eval y ≤ K.lower := by
        intro y hy hyEps hbase
        have hyz : y - J1.lower ≤ eps := by
          have h := Arithmetic.add_le_add_right_direct hyEps (-J1.lower)
          have hl : y + -J1.lower = y - J1.lower := by ring1
          have hr : J1.lower + eps + -J1.lower = eps := by ring1
          rw [hl, hr] at h; exact h
        have hzy : J1.lower - y ≤ eps :=
          (sub_nonpos_of_le hy.1).trans cush.2.1.le
        have hd := near_bound y J1.lower hy ⟨le_rfl, J1.valid⟩ hyz hzy
        have hdiff : Pk.eval y - Pk.eval J1.lower < K.lower - c' :=
          lt_of_lt_of_le hd.1 (Basic.min_le_left _ _)
        have h1 := Arithmetic.add_lt_add_right_direct hdiff (Pk.eval J1.lower)
        have hl : Pk.eval y - Pk.eval J1.lower + Pk.eval J1.lower = Pk.eval y := by ring1
        rw [hl] at h1
        have h2 : K.lower - c' + Pk.eval J1.lower ≤ K.lower := by
          have ha := Arithmetic.add_le_add_right_direct hbase (K.lower - c')
          have hl2 : Pk.eval J1.lower + (K.lower - c') = K.lower - c' + Pk.eval J1.lower := by ring1
          have hr2 : c' + (K.lower - c') = K.lower := by ring1
          rw [hl2, hr2] at ha; exact ha
        exact (lt_of_lt_of_le h1 h2).le
      have left_img_ge : ∀ {y : Rational}, J1.Contains y → y ≤ J1.lower + eps →
          d' ≤ Pk.eval J1.lower → K.upper ≤ Pk.eval y := by
        intro y hy hyEps hbase
        have hyz : y - J1.lower ≤ eps := by
          have h := Arithmetic.add_le_add_right_direct hyEps (-J1.lower)
          have hl : y + -J1.lower = y - J1.lower := by ring1
          have hr : J1.lower + eps + -J1.lower = eps := by ring1
          rw [hl, hr] at h; exact h
        have hzy : J1.lower - y ≤ eps :=
          (sub_nonpos_of_le hy.1).trans cush.2.1.le
        have hd := near_bound J1.lower y ⟨le_rfl, J1.valid⟩ hy hzy hyz
        have hdiff : Pk.eval J1.lower - Pk.eval y < d' - K.upper :=
          lt_of_lt_of_le hd.1 (Basic.min_le_right _ _)
        have h1 := Arithmetic.add_lt_add_right_direct hdiff (Pk.eval y + K.upper - d')
        have hl : Pk.eval J1.lower - Pk.eval y + (Pk.eval y + K.upper - d') =
            Pk.eval J1.lower - d' + K.upper := by ring1
        have hr : d' - K.upper + (Pk.eval y + K.upper - d') = Pk.eval y := by ring1
        rw [hl, hr] at h1
        have h2 : K.upper ≤ Pk.eval J1.lower - d' + K.upper := by
          have ha := Arithmetic.add_le_add_right_direct
            (Arithmetic.sub_nonneg_direct hbase) K.upper
          simpa only [zero_add] using ha
        exact (lt_of_le_of_lt h2 h1).le
      have right_img_ge : ∀ {y : Rational}, J1.Contains y → J1.upper - eps ≤ y →
          d' ≤ Pk.eval J1.upper → K.upper ≤ Pk.eval y := by
        intro y hy hyEps hbase
        have hzy : J1.upper - y ≤ eps := by
          have h := Arithmetic.add_le_add_right_direct hyEps (eps - y)
          have hl : J1.upper - eps + (eps - y) = J1.upper - y := by ring1
          have hr : y + (eps - y) = eps := by ring1
          rw [hl, hr] at h; exact h
        have hyz : y - J1.upper ≤ eps :=
          (sub_nonpos_of_le hy.2).trans cush.2.1.le
        have hd := near_bound J1.upper y ⟨J1.valid, le_rfl⟩ hy hzy hyz
        have hdiff : Pk.eval J1.upper - Pk.eval y < d' - K.upper :=
          lt_of_lt_of_le hd.1 (Basic.min_le_right _ _)
        have h1 := Arithmetic.add_lt_add_right_direct hdiff (Pk.eval y + K.upper - d')
        have hl : Pk.eval J1.upper - Pk.eval y + (Pk.eval y + K.upper - d') =
            Pk.eval J1.upper - d' + K.upper := by ring1
        have hr : d' - K.upper + (Pk.eval y + K.upper - d') = Pk.eval y := by ring1
        rw [hl, hr] at h1
        have h2 : K.upper ≤ Pk.eval J1.upper - d' + K.upper := by
          have ha := Arithmetic.add_le_add_right_direct
            (Arithmetic.sub_nonneg_direct hbase) K.upper
          simpa only [zero_add] using ha
        exact (lt_of_le_of_lt h2 h1).le
      have right_img_le : ∀ {y : Rational}, J1.Contains y → J1.upper - eps ≤ y →
          Pk.eval J1.upper ≤ c' → Pk.eval y ≤ K.lower := by
        intro y hy hyEps hbase
        have hzy : J1.upper - y ≤ eps := by
          have h := Arithmetic.add_le_add_right_direct hyEps (eps - y)
          have hl : J1.upper - eps + (eps - y) = J1.upper - y := by ring1
          have hr : y + (eps - y) = eps := by ring1
          rw [hl, hr] at h; exact h
        have hyz : y - J1.upper ≤ eps :=
          (sub_nonpos_of_le hy.2).trans cush.2.1.le
        have hd := near_bound y J1.upper hy ⟨J1.valid, le_rfl⟩ hyz hzy
        have hdiff : Pk.eval y - Pk.eval J1.upper < K.lower - c' :=
          lt_of_lt_of_le hd.1 (Basic.min_le_left _ _)
        have h1 := Arithmetic.add_lt_add_right_direct hdiff (Pk.eval J1.upper)
        have hl : Pk.eval y - Pk.eval J1.upper + Pk.eval J1.upper = Pk.eval y := by ring1
        rw [hl] at h1
        have h2 : K.lower - c' + Pk.eval J1.upper ≤ K.lower := by
          have ha := Arithmetic.add_le_add_right_direct hbase (K.lower - c')
          have hl2 : Pk.eval J1.upper + (K.lower - c') = K.lower - c' + Pk.eval J1.upper := by ring1
          have hr2 : c' + (K.lower - c') = K.lower := by ring1
          rw [hl2, hr2] at ha; exact ha
        exact (lt_of_lt_of_le h1 h2).le
      have hPl_in : J1.Contains (P.eval st.sub.lower) := by
        have h := st.mapsInto st.sub.lower ⟨le_rfl, st.sub.valid⟩
        exact ⟨h.1.le, h.2.le⟩
      have hPu_in : J1.Contains (P.eval st.sub.upper) := by
        have h := st.mapsInto st.sub.upper ⟨st.sub.valid, le_rfl⟩
        exact ⟨h.1.le, h.2.le⟩
      have heval_step : ∀ x : Rational, (iterPoly P (k + 2)).eval x = Pk.eval (P.eval x) := by
        intro x
        rw [eval_iterPoly_add P (k + 1) 1 x, eval_iterPoly P 1 x]
        rfl
      refine ⟨st.sub, st.interior, ?_, ?_⟩
      · cases o1 with
        | inc =>
            cases o2 with
            | inc =>
                refine ⟨?_, ?_⟩
                · rw [heval_step]; exact left_img_le hPl_in st.cover.1 tail.cover.1
                · rw [heval_step]; exact right_img_ge hPu_in st.cover.2 tail.cover.2
            | dec =>
                refine ⟨?_, ?_⟩
                · rw [heval_step]; exact right_img_le hPu_in st.cover.2 tail.cover.1
                · rw [heval_step]; exact left_img_ge hPl_in st.cover.1 tail.cover.2
        | dec =>
            cases o2 with
            | inc =>
                refine ⟨?_, ?_⟩
                · rw [heval_step]; exact left_img_le hPu_in st.cover.1 tail.cover.1
                · rw [heval_step]; exact right_img_ge hPl_in st.cover.2 tail.cover.2
            | dec =>
                refine ⟨?_, ?_⟩
                · rw [heval_step]; exact right_img_le hPl_in st.cover.2 tail.cover.1
                · rw [heval_step]; exact left_img_ge hPu_in st.cover.1 tail.cover.2
      · intro x hx s hs
        cases s with
        | zero =>
            rw [eval_iterPoly]
            exact st.interior.contains_strict hx
        | succ s' =>
            have hPx := st.mapsInto x hx
            have hPxIn : J1.Contains (P.eval x) := ⟨hPx.1.le, hPx.2.le⟩
            have htail := tail.mapsInto (P.eval x) hPxIn s' (by omega)
            have heq : (iterPoly P (s' + 1)).eval x = (iterPoly P s').eval (P.eval x) := by
              rw [eval_iterPoly_add P s' 1 x, eval_iterPoly P 1 x]
              rfl
            rw [heq]
            exact htail

end Purelib.Dynamics.Rational.Covering

end
