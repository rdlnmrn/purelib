module

import Purelib.Data.Function.Iterate
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Width
public import Purelib.Dynamics.Interval.Sharkovsky.PermGraph
public import Purelib.Dynamics.Rational.BracketCycle
public import Purelib.Dynamics.Rational.Covering
public import Purelib.Dynamics.Rational.OrbitBracket
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Rational.Enclosure.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Covering-graph pullbacks and cycle closing on rational bracket cycles

Provides multi-step rational pullbacks on the covering graph `permAdj bc.perm`
of a `RatBracketCycle P m`, proves unconditional strict disjointness of
interior gap intervals across all refinement depths, and closes short cycles,
full-length Stefan long cycles, and clean-swap period-2 cycles into
`FlooredPeriodicBracket P n` (carrying explicit positive lower-period floors).
-/

public section

namespace Purelib.Dynamics.Rational.WalkClose

open Purelib.Algebra.Field
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Dynamics.Interval.Sharkovsky (permAdj bounds_of_permAdj)
open Purelib.Dynamics.Rational.BracketCycle
open Purelib.Dynamics.Rational.Covering
open Purelib.Dynamics.Rational.OrbitBracket
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Enclosure.Basic (evaluate evaluate_contains)

/-! ### Floored periodic brackets and basic scalar helpers -/

set_option genInjectivity false in
/-- A `RatPeriodicBracket P n` augmented with explicit positive lower-period floors `η_d > 0`
on `orb.bracket` for every `0 < d < n`. -/
structure FlooredPeriodicBracket (P : CoordinatePolynomial) (n : Nat) where
  /-- The underlying purely rational periodic-orbit bracket. -/
  orb : RatPeriodicBracket P n
  /-- Explicit positive distance floor for every lower iterate `0 < d < n`. -/
  floors : (d : Nat) → 0 < d → d < n →
    { eta : Rational // 0 < eta ∧
        ∀ x : Rational, orb.bracket.Contains x → eta ≤ absDiff ((iterPoly P d).eval x) x }

constructive_injectivity FlooredPeriodicBracket

/-- Build a `FlooredPeriodicBracket P 1` from any `RatPeriodicBracket P 1`. -/
def FlooredPeriodicBracket.ofPeriodOne {P : CoordinatePolynomial}
    (orb : RatPeriodicBracket P 1) : FlooredPeriodicBracket P 1 where
  orb := orb
  floors := fun _ hd hlt => (Nat.not_lt_of_ge hd hlt).elim

/-- Scalar helper: `a ≤ a + b` when `0 ≤ b`. -/
private theorem le_add_nn {a b : Rational} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Arithmetic.add_le_add_direct (le_refl a) hb
  simpa only [add_zero] using h

/-- Scalar helper: `a + c < b` from `a < b - c`. -/
private theorem add_lt_of_lt_sub {a b c : Rational} (h : a < b - c) : a + c < b := by
  have h1 := Arithmetic.add_lt_add_right_direct h c
  have hr : b - c + c = b := by ring1
  rw [hr] at h1; exact h1

/-- Scalar helper: `a - b ≤ c` from `a ≤ b + c`. -/
private theorem sub_le_of_le_add {a b c : Rational} (h : a ≤ b + c) : a - b ≤ c := by
  have h1 := Arithmetic.add_le_add_right_direct h (-b)
  have hl : a + -b = a - b := by ring1
  have hr : b + c + -b = c := by ring1
  rw [hl, hr] at h1; exact h1

/-- Scalar helper: `a ≤ b + c` from `a - b ≤ c`. -/
private theorem le_add_of_sub_le {a b c : Rational} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := Arithmetic.add_le_add_right_direct h b
  have hl : a - b + b = a := by ring1
  have hr : c + b = b + c := by ring1
  rw [hl, hr] at h1; exact h1

/-- Scalar helper: `a - b < c` from `a < b + c`. -/
private theorem sub_lt_of_lt_add {a b c : Rational} (h : a < b + c) : a - b < c := by
  have h1 := Arithmetic.add_lt_add_right_direct h (-b)
  have hl : a + -b = a - b := by ring1
  have hr : b + c + -b = c := by ring1
  rw [hl, hr] at h1; exact h1

/-- Scalar helper: `(a + b) / 2` lies strictly between `a` and `b` when `a < b`. -/
private theorem mid_between {a b : Rational} (hab : a < b) :
    a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  have hpos : 0 < b - a := (Basic.lt_iff_zero_lt_sub a b).mp hab
  have hhalf : 0 < (b - a) / 2 := Field.div_pos_direct hpos (by decide)
  have h1 : (a + b) / 2 - a = (b - a) / 2 := by
    simp only [ExplicitField.div_eq_mul_inv]
    have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
    calc
      (a + b) * (2 : Rational)⁻¹ - a
          = (b - a) * (2 : Rational)⁻¹ + a * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) - a := by ring1
      _ = (b - a) * (2 : Rational)⁻¹ + a * 1 - a := by rw [h2]
      _ = (b - a) * (2 : Rational)⁻¹ := by ring1
  have h2 : b - (a + b) / 2 = (b - a) / 2 := by
    simp only [ExplicitField.div_eq_mul_inv]
    have h2' : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
    calc
      b - (a + b) * (2 : Rational)⁻¹
          = (b - a) * (2 : Rational)⁻¹ + b - b * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
      _ = (b - a) * (2 : Rational)⁻¹ + b - b * 1 := by rw [h2']
      _ = (b - a) * (2 : Rational)⁻¹ := by ring1
  exact ⟨(Basic.lt_iff_zero_lt_sub _ _).mpr (by rw [h1]; exact hhalf),
         (Basic.lt_iff_zero_lt_sub _ _).mpr (by rw [h2]; exact hhalf)⟩

/-- For any two refinement depths `k1, k2` and any index `r`,
`(bc.level k1 r).lower ≤ (bc.level k2 r).upper`. -/
theorem level_lower_le_upper_any {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (k1 k2 : Nat) (r : Fin ((m - 1) + 1)) :
    (bc.level k1 r).lower ≤ (bc.level k2 r).upper := by
  by_cases h : k1 ≤ k2
  · have ref := bc.level_refines_of_le h r
    exact ref.1.trans (bc.level k2 r).valid
  · have ref := bc.level_refines_of_le (by omega0 : k2 ≤ k1) r
    exact (bc.level k1 r).valid.trans ref.2

/-- **Unconditional gap-interior disjointness:** for any `u ≠ v` and any depths `k1, k2`,
the open interiors of `bc.gapInterval k1 u` and `bc.gapInterval k2 v` are disjoint. -/
theorem gapInterval_int_disjoint {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (k1 k2 : Nat) {u v : Fin (m - 1)} (hne : u ≠ v)
    {x : Rational}
    (hx1 : (bc.gapInterval k1 u).lower < x ∧ x < (bc.gapInterval k1 u).upper)
    (hx2 : (bc.gapInterval k2 v).lower < x ∧ x < (bc.gapInterval k2 v).upper) :
    False := by
  have hneV : u.val ≠ v.val := fun h => hne (Fin.ext h)
  by_cases hlt : u.val < v.val
  · have hbound : (bc.gapInterval k1 u).upper ≤ (bc.gapInterval k2 v).lower := by
      change (bc.level k1 u.succ).lower ≤ (bc.level k2 v.castSucc).upper
      by_cases hadj : u.val + 1 = v.val
      · have hEq : u.succ = v.castSucc := Fin.ext hadj
        rw [hEq]
        exact level_lower_le_upper_any bc k1 k2 v.castSucc
      · have hlt2 : u.succ.val < v.castSucc.val := by
          change u.val + 1 < v.val; omega0
        have hs := bc.level_strict_of_lt 0 hlt2
        have r1 := bc.level_refines_of_le (Nat.zero_le k1) u.succ
        have r2 := bc.level_refines_of_le (Nat.zero_le k2) v.castSucc
        exact (((bc.level k1 u.succ).valid.trans r1.2).trans hs.le).trans
          (r2.1.trans (bc.level k2 v.castSucc).valid)
    exact lt_irrefl x ((hx1.2.trans (lt_of_le_of_lt hbound hx2.1)))
  · have hgt : v.val < u.val := by omega0
    have hbound : (bc.gapInterval k2 v).upper ≤ (bc.gapInterval k1 u).lower := by
      change (bc.level k2 v.succ).lower ≤ (bc.level k1 u.castSucc).upper
      by_cases hadj : v.val + 1 = u.val
      · have hEq : v.succ = u.castSucc := Fin.ext hadj
        rw [hEq]
        exact level_lower_le_upper_any bc k2 k1 u.castSucc
      · have hlt2 : v.succ.val < u.castSucc.val := by
          change v.val + 1 < u.val; omega0
        have hs := bc.level_strict_of_lt 0 hlt2
        have r1 := bc.level_refines_of_le (Nat.zero_le k2) v.succ
        have r2 := bc.level_refines_of_le (Nat.zero_le k1) u.castSucc
        exact (((bc.level k2 v.succ).valid.trans r1.2).trans hs.le).trans
          (r2.1.trans (bc.level k1 u.castSucc).valid)
    exact lt_irrefl x (hx2.2.trans (lt_of_le_of_lt hbound hx1.1))

/-- Upper bound comparing `(bc.level k2 r).upper` against `(bc.level k1 r).upper` using width at `k2`. -/
private theorem level_upper_le_add_width {P : CoordinatePolynomial} {m : Nat}
    (bc : RatBracketCycle P m) (k1 k2 : Nat) (r : Fin ((m - 1) + 1)) :
    (bc.level k2 r).upper ≤ (bc.level k1 r).upper + (bc.level k2 r).width := by
  have h1 := level_lower_le_upper_any bc k2 k1 r
  have h2 := Arithmetic.add_le_add_right_direct h1 (bc.level k2 r).width
  have hl : (bc.level k2 r).lower + (bc.level k2 r).width = (bc.level k2 r).upper := by
    unfold Interval.Bounds.width; ring1
  rw [hl] at h2; exact h2

/-- Lower bound comparing `(bc.level k1 r).lower - width` against `(bc.level k2 r).lower`. -/
private theorem level_lower_sub_width_le {P : CoordinatePolynomial} {m : Nat}
    (bc : RatBracketCycle P m) (k1 k2 : Nat) (r : Fin ((m - 1) + 1)) :
    (bc.level k1 r).lower - (bc.level k2 r).width ≤ (bc.level k2 r).lower := by
  have h1 := level_lower_le_upper_any bc k1 k2 r
  have h2 := Arithmetic.add_le_add_right_direct h1 (-(bc.level k2 r).width)
  have hl : (bc.level k1 r).lower + -(bc.level k2 r).width =
      (bc.level k1 r).lower - (bc.level k2 r).width := by ring1
  have hr : (bc.level k2 r).upper + -(bc.level k2 r).width = (bc.level k2 r).lower := by
    unfold Interval.Bounds.width; ring1
  rw [hl, hr] at h2; exact h2

/-! ### One-step and multi-step pullbacks on `bc`'s covering graph -/

/-- Orientation of a covering edge `u → v` in `permAdj bc.perm`. -/
def edgeOrientation {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    {u v : Fin (m - 1)} (_hadj : permAdj bc.perm u v = true) : Orientation :=
  if (bc.perm u.castSucc).val ≤ v.val ∧ v.val + 1 ≤ (bc.perm u.succ).val then .inc else .dec

set_option genInjectivity false in
/-- Output of a single-step pullback across edge `u → v` of `bc`'s covering graph. -/
structure GraphStepResult {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (u v : Fin (m - 1)) (k1 : Nat) (K : Interval.Bounds) (orient : Orientation) where
  /-- Refinement depth for the source gap interval `bc.gapInterval k0 u`. -/
  k0 : Nat
  /-- Pulled-back rational subinterval strictly inside `bc.gapInterval k0 u`. -/
  sub : Interval.Bounds
  /-- Strict interior containment inside `bc.gapInterval k0 u`. -/
  interior : InteriorSub (bc.gapInterval k0 u) sub
  /-- `P` covers `K` from `sub` with orientation `orient`. -/
  cover : RatCover P orient sub K
  /-- Every rational point in `sub` maps strictly into `bc.gapInterval k1 v`. -/
  mapsInto : ∀ x : Rational, sub.Contains x →
    (bc.gapInterval k1 v).lower < P.eval x ∧ P.eval x < (bc.gapInterval k1 v).upper

constructive_injectivity GraphStepResult

/-- Pull an interior target `K ⊂ int(bc.gapInterval k1 v)` back one step across `permAdj bc.perm u v = true`. -/
def stepPullback {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    {u v : Fin (m - 1)} (hadj : permAdj bc.perm u v = true)
    (k1 : Nat) (K : Interval.Bounds) (hK : InteriorSub (bc.gapInterval k1 v) K) :
    GraphStepResult bc u v k1 K (edgeOrientation bc hadj) := by
  let G1 := bc.gapInterval k1 v
  have hmL : 0 < K.lower - G1.lower := (Basic.lt_iff_zero_lt_sub _ _).mp hK.1
  have hmR : 0 < G1.upper - K.upper := (Basic.lt_iff_zero_lt_sub _ _).mp hK.2.2
  let m1 := min (K.lower - G1.lower) (G1.upper - K.upper)
  have hm1Pos : 0 < m1 := Basic.lt_min hmL hmR
  let MP := linearLipschitz P bc.hull
  have hMP1 : 1 ≤ MP := one_le_linearLipschitz P bc.hull
  have hMPpos : 0 < MP := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hMP1
  let denom : Rational := 4 * (MP + 2)
  have hMP2pos : 0 < MP + 2 := lt_of_lt_of_le (by decide : (0 : Rational) < 1)
    (hMP1.trans (le_add_nn (by decide : (0 : Rational) ≤ 2)))
  have hdenomPos : 0 < denom := Arithmetic.mul_pos_direct (by decide) hMP2pos
  let eps := m1 / denom
  have hepsPos : 0 < eps := Field.div_pos_direct hm1Pos hdenomPos
  let ⟨k0, hk0Err, hk0W⟩ := bc.depthFor eps hepsPos
  -- Inner target `G_inner := [G1.lower + m1 / 2, G1.upper - m1 / 2]` strictly surrounds `K` inside `G1`.
  have hm1HalfPos : 0 < m1 / 2 := Field.div_pos_direct hm1Pos (by decide)
  have hm1HalfLtL : G1.lower + m1 / 2 < K.lower := by
    have h1 : m1 / 2 < m1 := Field.half_lt_self hm1Pos
    have h2 : m1 ≤ K.lower - G1.lower := Basic.min_le_left _ _
    have h3 := Arithmetic.add_lt_add_left_direct (lt_of_lt_of_le h1 h2) G1.lower
    have hr : G1.lower + (K.lower - G1.lower) = K.lower := by ring1
    rw [hr] at h3; exact h3
  have hm1HalfLtR : K.upper < G1.upper - m1 / 2 := by
    have h1 : m1 / 2 < m1 := Field.half_lt_self hm1Pos
    have h2 : m1 ≤ G1.upper - K.upper := Basic.min_le_right _ _
    have h3 : m1 / 2 < G1.upper - K.upper := lt_of_lt_of_le h1 h2
    have h4 := Arithmetic.add_lt_add_right_direct h3 (K.upper - m1 / 2)
    have hl : m1 / 2 + (K.upper - m1 / 2) = K.upper := by ring1
    have hr : G1.upper - K.upper + (K.upper - m1 / 2) = G1.upper - m1 / 2 := by ring1
    rw [hl, hr] at h4; exact h4
  let G_inner : Interval.Bounds := ⟨G1.lower + m1 / 2, G1.upper - m1 / 2,
    (hm1HalfLtL.trans (lt_of_le_of_lt K.valid hm1HalfLtR)).le⟩
  have hK_in_Ginner : InteriorSub G_inner K := ⟨hm1HalfLtL, hK.2.1, hm1HalfLtR⟩
  -- Key slack: `(MP + 2) * eps < m1 / 2` (in fact `= m1 / 4 < m1 / 2`).
  have hSlack : (MP + 2) * eps < m1 / 2 := by
    have hEq : (MP + 2) * eps = m1 / 4 := by
      dsimp only [eps, denom]
      simp only [ExplicitField.div_eq_mul_inv]
      have hne4 : (4 : Rational) ≠ 0 := by decide
      have hneM : MP + 2 ≠ 0 := hMP2pos.ne'
      have hinv : (4 * (MP + 2))⁻¹ = (4 : Rational)⁻¹ * (MP + 2)⁻¹ := by
        have h1 : (4 * (MP + 2)) * ((4 : Rational)⁻¹ * (MP + 2)⁻¹) = 1 := by
          calc
            (4 * (MP + 2)) * ((4 : Rational)⁻¹ * (MP + 2)⁻¹)
                = (4 * (4 : Rational)⁻¹) * ((MP + 2) * (MP + 2)⁻¹) := by ring1
            _ = 1 * 1 := by
                  rw [ExplicitField.mul_inv_cancel 4 hne4, ExplicitField.mul_inv_cancel (MP + 2) hneM]
            _ = 1 := by ring1
        have hmul := congrArg (fun z => (4 * (MP + 2))⁻¹ * z) h1
        have hl : (4 * (MP + 2))⁻¹ * ((4 * (MP + 2)) * ((4 : Rational)⁻¹ * (MP + 2)⁻¹)) =
            ((4 * (MP + 2))⁻¹ * (4 * (MP + 2))) * ((4 : Rational)⁻¹ * (MP + 2)⁻¹) := by ring1
        rw [hl, Fraction.Field.mul_comm (4 * (MP + 2))⁻¹,
            ExplicitField.mul_inv_cancel (4 * (MP + 2)) (Arithmetic.mul_pos_direct (by decide) hMP2pos).ne'] at hmul
        simpa only [one_mul, mul_one] using hmul.symm
      rw [hinv]
      calc
        (MP + 2) * (m1 * ((4 : Rational)⁻¹ * (MP + 2)⁻¹))
            = ((MP + 2) * (MP + 2)⁻¹) * (m1 * (4 : Rational)⁻¹) := by ring1
        _ = 1 * (m1 * (4 : Rational)⁻¹) := by rw [ExplicitField.mul_inv_cancel (MP + 2) hneM]
        _ = m1 * (4 : Rational)⁻¹ := by ring1
    rw [hEq]
    have h4lt2 : m1 / 4 < m1 / 2 := by
      have h2 := Field.half_lt_self hm1HalfPos
      have heq4 : (m1 / 2) / 2 = m1 / 4 := by
        simp only [ExplicitField.div_eq_mul_inv]
        have hc : (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide
        calc
          m1 * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = m1 * ((2 : Rational)⁻¹ * (2 : Rational)⁻¹) := by ring1
          _ = m1 * (4 : Rational)⁻¹ := by rw [hc]
      rw [heq4] at h2; exact h2
    exact h4lt2
  -- Helper: any `r` with `perm r ≤ v` has `P(x) < G_inner.lower` for ALL `x ∈ bc.level k0 r`!
  have hMapBelow : ∀ (r : Fin ((m - 1) + 1)), (bc.perm r).val ≤ v.val →
      ∀ x : Rational, (bc.level k0 r).Contains x → P.eval x < G_inner.lower := fun r hr x hx => by
    have hpr_le : bc.sample k0 (bc.perm r) ≤ (bc.level k0 v.castSucc).upper := by
      by_cases heq : (bc.perm r).val = v.val
      · have hE : bc.perm r = v.castSucc := Fin.ext heq
        rw [hE]; exact (bc.laws.sample_mem k0 v.castSucc).2
      · have hlt := bc.level_strict_of_lt k0 (i := bc.perm r) (j := v.castSucc)
          (by change (bc.perm r).val < v.val; omega0)
        exact ((bc.laws.sample_mem k0 _).2.trans hlt.le).trans (bc.level k0 v.castSucc).valid
    have hup : (bc.level k0 v.castSucc).upper ≤ G1.lower + (bc.level k0 v.castSucc).width :=
      level_upper_le_add_width bc k1 k0 v.castSucc
    have hPx_samp : P.eval (bc.sample k0 r) ≤ bc.sample k0 (bc.perm r) + bc.err k0 :=
      le_add_of_sub_le ((sub_le_absDiff _ _).trans (bc.laws.sample_step k0 r))
    have hx_hull : bc.hull.Contains x :=
      ⟨(bc.level_refines_hull k0 r).1.trans hx.1, hx.2.trans (bc.level_refines_hull k0 r).2⟩
    have hs_hull : bc.hull.Contains (bc.sample k0 r) :=
      ⟨(bc.level_refines_hull k0 r).1.trans (bc.laws.sample_mem k0 r).1,
       (bc.laws.sample_mem k0 r).2.trans (bc.level_refines_hull k0 r).2⟩
    have hlip : P.eval x - P.eval (bc.sample k0 r) ≤ MP * (bc.level k0 r).width :=
      (sub_le_absDiff _ _).trans ((absDiff_eval_le P bc.hull hx_hull hs_hull).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (absDiff_le_width hx (bc.laws.sample_mem k0 r)) hMPpos.le))
    have h1 : P.eval x ≤ G1.lower + ((bc.level k0 v.castSucc).width + bc.err k0 + MP * (bc.level k0 r).width) := by
      have ha := le_add_of_sub_le hlip
      have hb : P.eval (bc.sample k0 r) + MP * (bc.level k0 r).width ≤
          (G1.lower + (bc.level k0 v.castSucc).width + bc.err k0) + MP * (bc.level k0 r).width :=
        Arithmetic.add_le_add_right_direct
          (hPx_samp.trans (Arithmetic.add_le_add_right_direct (hpr_le.trans hup) (bc.err k0))) _
      have hr : G1.lower + (bc.level k0 v.castSucc).width + bc.err k0 + MP * (bc.level k0 r).width =
          G1.lower + ((bc.level k0 v.castSucc).width + bc.err k0 + MP * (bc.level k0 r).width) := by ring1
      rw [hr] at hb
      exact ha.trans hb
    have hsum_lt : (bc.level k0 v.castSucc).width + bc.err k0 + MP * (bc.level k0 r).width < m1 / 2 := by
      have hw1 := hk0W v.castSucc
      have hw2 := hk0Err
      have hw3 := Arithmetic.mul_lt_mul_of_pos_left_direct hMPpos (hk0W r)
      have htot := Arithmetic.add_lt_add_direct (Arithmetic.add_lt_add_direct hw1 hw2) hw3
      have hr : eps + eps + MP * eps = (MP + 2) * eps := by ring1
      rw [hr] at htot
      exact htot.trans hSlack
    exact lt_of_le_of_lt h1 (Arithmetic.add_lt_add_left_direct hsum_lt G1.lower)
  -- Symmetric helper: any `r` with `v + 1 ≤ perm r` has `G_inner.upper < P(x)` for ALL `x ∈ bc.level k0 r`!
  have hMapAbove : ∀ (r : Fin ((m - 1) + 1)), v.val + 1 ≤ (bc.perm r).val →
      ∀ x : Rational, (bc.level k0 r).Contains x → G_inner.upper < P.eval x := fun r hr x hx => by
    have hpr_ge : (bc.level k0 v.succ).lower ≤ bc.sample k0 (bc.perm r) := by
      by_cases heq : (bc.perm r).val = v.val + 1
      · have hE : bc.perm r = v.succ := Fin.ext heq
        rw [hE]; exact (bc.laws.sample_mem k0 v.succ).1
      · have hlt := bc.level_strict_of_lt k0 (i := v.succ) (j := bc.perm r)
          (by change v.val + 1 < (bc.perm r).val; omega0)
        exact ((bc.level k0 v.succ).valid.trans hlt.le).trans (bc.laws.sample_mem k0 _).1
    have hlo : G1.upper - (bc.level k0 v.succ).width ≤ (bc.level k0 v.succ).lower :=
      level_lower_sub_width_le bc k1 k0 v.succ
    have hPx_samp : bc.sample k0 (bc.perm r) - bc.err k0 ≤ P.eval (bc.sample k0 r) := by
      have h :=
        (sub_le_absDiff_rev (P.eval (bc.sample k0 r)) (bc.sample k0 (bc.perm r))).trans (bc.laws.sample_step k0 r)
      have h1 := Arithmetic.add_le_add_right_direct h (P.eval (bc.sample k0 r) - bc.err k0)
      have hl : bc.sample k0 (bc.perm r) - P.eval (bc.sample k0 r) + (P.eval (bc.sample k0 r) - bc.err k0) =
          bc.sample k0 (bc.perm r) - bc.err k0 := by ring1
      have hr2 : bc.err k0 + (P.eval (bc.sample k0 r) - bc.err k0) = P.eval (bc.sample k0 r) := by ring1
      rw [hl, hr2] at h1; exact h1
    have hx_hull : bc.hull.Contains x :=
      ⟨(bc.level_refines_hull k0 r).1.trans hx.1, hx.2.trans (bc.level_refines_hull k0 r).2⟩
    have hs_hull : bc.hull.Contains (bc.sample k0 r) :=
      ⟨(bc.level_refines_hull k0 r).1.trans (bc.laws.sample_mem k0 r).1,
       (bc.laws.sample_mem k0 r).2.trans (bc.level_refines_hull k0 r).2⟩
    have hlip : P.eval (bc.sample k0 r) - P.eval x ≤ MP * (bc.level k0 r).width :=
      (sub_le_absDiff_rev _ _).trans ((absDiff_eval_le P bc.hull hx_hull hs_hull).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (absDiff_le_width hx (bc.laws.sample_mem k0 r)) hMPpos.le))
    have h1 : G1.upper - ((bc.level k0 v.succ).width + bc.err k0 + MP * (bc.level k0 r).width) ≤ P.eval x := by
      have hA : G1.upper - (bc.level k0 v.succ).width - bc.err k0 ≤ P.eval (bc.sample k0 r) :=
        (Arithmetic.add_le_add_right_direct (hlo.trans hpr_ge) (-bc.err k0)).trans hPx_samp
      have hB := Arithmetic.add_le_add_right_direct hlip (P.eval x - MP * (bc.level k0 r).width)
      have hl : P.eval (bc.sample k0 r) - P.eval x + (P.eval x - MP * (bc.level k0 r).width) =
          P.eval (bc.sample k0 r) - MP * (bc.level k0 r).width := by ring1
      have hr2 : MP * (bc.level k0 r).width + (P.eval x - MP * (bc.level k0 r).width) = P.eval x := by ring1
      rw [hl, hr2] at hB
      have hC := (Arithmetic.add_le_add_right_direct hA (-(MP * (bc.level k0 r).width))).trans hB
      have hrearr : G1.upper - (bc.level k0 v.succ).width - bc.err k0 + -(MP * (bc.level k0 r).width) =
          G1.upper - ((bc.level k0 v.succ).width + bc.err k0 + MP * (bc.level k0 r).width) := by ring1
      rw [hrearr] at hC; exact hC
    have hsum_lt : (bc.level k0 v.succ).width + bc.err k0 + MP * (bc.level k0 r).width < m1 / 2 := by
      have hw1 := hk0W v.succ
      have hw2 := hk0Err
      have hw3 := Arithmetic.mul_lt_mul_of_pos_left_direct hMPpos (hk0W r)
      have htot := Arithmetic.add_lt_add_direct (Arithmetic.add_lt_add_direct hw1 hw2) hw3
      have hr : eps + eps + MP * eps = (MP + 2) * eps := by ring1
      rw [hr] at htot
      exact htot.trans hSlack
    have hltG : G_inner.upper < G1.upper - ((bc.level k0 v.succ).width + bc.err k0 + MP * (bc.level k0 r).width) := by
      change G1.upper - m1 / 2 < G1.upper - _
      have h := Arithmetic.add_lt_add_left_direct (Arithmetic.neg_lt_neg_direct hsum_lt) G1.upper
      have hl : G1.upper + -(m1 / 2) = G1.upper - m1 / 2 := by ring1
      have hr : G1.upper + -((bc.level k0 v.succ).width + bc.err k0 + MP * (bc.level k0 r).width) =
          G1.upper - ((bc.level k0 v.succ).width + bc.err k0 + MP * (bc.level k0 r).width) := by ring1
      rw [hl, hr] at h; exact h
    exact lt_of_lt_of_le hltG h1
  have hSpanPos : 0 < (bc.spanInterval k0 u).width :=
    (Basic.lt_iff_zero_lt_sub _ _).mp
      (lt_of_le_of_lt (bc.laws.sample_mem k0 u.castSucc).2
        (lt_of_lt_of_le (bc.level_strict_of_lt k0 (i := u.castSucc) (j := u.succ) (Nat.lt_succ_self _))
          (bc.laws.sample_mem k0 u.succ).1))
  have hBnd := bounds_of_permAdj bc.perm hadj
  unfold edgeOrientation
  by_cases hInc : (bc.perm u.castSucc).val ≤ v.val ∧ v.val + 1 ≤ (bc.perm u.succ).val
  · rw [ite_eq_left hInc]
    have hCov : RatCover P .inc (bc.spanInterval k0 u) G_inner :=
      ⟨(hMapBelow u.castSucc hInc.1 (bc.sample k0 u.castSucc) (bc.laws.sample_mem k0 u.castSucc)).le,
       (hMapAbove u.succ hInc.2 (bc.sample k0 u.succ) (bc.laws.sample_mem k0 u.succ)).le⟩
    let st := pullbackStep P .inc (bc.spanInterval k0 u) G_inner K hSpanPos hCov hK_in_Ginner
    have hInGap : InteriorSub (bc.gapInterval k0 u) st.sub := by
      refine ⟨?_, st.interior.2.1, ?_⟩
      · by_cases hle : st.sub.lower ≤ (bc.level k0 u.castSucc).upper
        · exfalso
          have hmem : (bc.level k0 u.castSucc).Contains st.sub.lower :=
            ⟨(bc.laws.sample_mem k0 u.castSucc).1.trans st.interior.1.le, hle⟩
          have hlt := hMapBelow u.castSucc hInc.1 st.sub.lower hmem
          have hgt := (st.mapsInto st.sub.lower ⟨le_rfl, st.sub.valid⟩).1
          exact lt_irrefl _ (hlt.trans hgt)
        · exact lt_of_not_ge hle
      · by_cases hge : (bc.level k0 u.succ).lower ≤ st.sub.upper
        · exfalso
          have hmem : (bc.level k0 u.succ).Contains st.sub.upper :=
            ⟨hge, st.interior.2.2.le.trans (bc.laws.sample_mem k0 u.succ).2⟩
          have hgt := hMapAbove u.succ hInc.2 st.sub.upper hmem
          have hlt := (st.mapsInto st.sub.upper ⟨st.sub.valid, le_rfl⟩).2
          exact lt_irrefl _ (hgt.trans hlt)
        · exact lt_of_not_ge hge
    refine ⟨k0, st.sub, hInGap, st.cover, fun x hx => ?_⟩
    have hm := st.mapsInto x hx
    have hLoG1 : G1.lower < G1.lower + m1 / 2 := by
      have h := Arithmetic.add_lt_add_left_direct hm1HalfPos G1.lower
      rw [add_zero] at h; exact h
    have hHiG1 : G1.upper - m1 / 2 < G1.upper := by
      have h := Arithmetic.add_lt_add_left_direct (Arithmetic.neg_lt_neg_direct hm1HalfPos) G1.upper
      have hl : G1.upper + -(m1 / 2) = G1.upper - m1 / 2 := by ring1
      rw [hl, neg_zero, add_zero] at h; exact h
    exact ⟨hLoG1.trans hm.1, hm.2.trans hHiG1⟩
  · rw [ite_eq_right hInc]
    have hDec : (bc.perm u.succ).val ≤ v.val ∧ v.val + 1 ≤ (bc.perm u.castSucc).val := by
      rcases hBnd with h1 | h2
      · exact False.elim (hInc h1)
      · exact h2
    have hCov : RatCover P .dec (bc.spanInterval k0 u) G_inner :=
      ⟨(hMapBelow u.succ hDec.1 (bc.sample k0 u.succ) (bc.laws.sample_mem k0 u.succ)).le,
       (hMapAbove u.castSucc hDec.2 (bc.sample k0 u.castSucc) (bc.laws.sample_mem k0 u.castSucc)).le⟩
    let st := pullbackStep P .dec (bc.spanInterval k0 u) G_inner K hSpanPos hCov hK_in_Ginner
    have hInGap : InteriorSub (bc.gapInterval k0 u) st.sub := by
      refine ⟨?_, st.interior.2.1, ?_⟩
      · by_cases hle : st.sub.lower ≤ (bc.level k0 u.castSucc).upper
        · exfalso
          have hmem : (bc.level k0 u.castSucc).Contains st.sub.lower :=
            ⟨(bc.laws.sample_mem k0 u.castSucc).1.trans st.interior.1.le, hle⟩
          have hgt := hMapAbove u.castSucc hDec.2 st.sub.lower hmem
          have hlt := (st.mapsInto st.sub.lower ⟨le_rfl, st.sub.valid⟩).2
          exact lt_irrefl _ (hgt.trans hlt)
        · exact lt_of_not_ge hle
      · by_cases hge : (bc.level k0 u.succ).lower ≤ st.sub.upper
        · exfalso
          have hmem : (bc.level k0 u.succ).Contains st.sub.upper :=
            ⟨hge, st.interior.2.2.le.trans (bc.laws.sample_mem k0 u.succ).2⟩
          have hlt := hMapBelow u.succ hDec.1 st.sub.upper hmem
          have hgt := (st.mapsInto st.sub.upper ⟨st.sub.valid, le_rfl⟩).1
          exact lt_irrefl _ (hlt.trans hgt)
        · exact lt_of_not_ge hge
    refine ⟨k0, st.sub, hInGap, st.cover, fun x hx => ?_⟩
    have hm := st.mapsInto x hx
    have hLoG1 : G1.lower < G1.lower + m1 / 2 := by
      have h := Arithmetic.add_lt_add_left_direct hm1HalfPos G1.lower
      rw [add_zero] at h; exact h
    have hHiG1 : G1.upper - m1 / 2 < G1.upper := by
      have h := Arithmetic.add_lt_add_left_direct (Arithmetic.neg_lt_neg_direct hm1HalfPos) G1.upper
      have hl : G1.upper + -(m1 / 2) = G1.upper - m1 / 2 := by ring1
      rw [hl, neg_zero, add_zero] at h; exact h
    exact ⟨hLoG1.trans hm.1, hm.2.trans hHiG1⟩

set_option genInjectivity false in
/-- Valid `n`-step walk in `permAdj bc.perm` with precomputed composite orientation. -/
structure GraphWalk {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m) (n : Nat) where
  /-- Sequence of `n + 1` vertices `w_0, …, w_n : Fin (m - 1)`. -/
  vert : Fin (n + 1) → Fin (m - 1)
  /-- Adjacency certificate for each step `s < n`. -/
  stepAdj : (s : Nat) → (hs : s < n) →
    permAdj bc.perm (vert ⟨s, by omega0⟩) (vert ⟨s + 1, by omega0⟩) = true

constructive_injectivity GraphWalk

/-- Composite orientation of a `GraphWalk bc n`. -/
def GraphWalk.orientation {P : CoordinatePolynomial} {m : Nat} {bc : RatBracketCycle P m} :
    {n : Nat} → GraphWalk bc n → Orientation
  | 0, _ => .inc
  | n + 1, w =>
      let o0 := edgeOrientation bc (w.stepAdj 0 (Nat.zero_lt_succ n))
      let tail : GraphWalk bc n :=
        ⟨fun i => w.vert ⟨i.val + 1, by have := i.isLt; omega0⟩,
         fun s hs => w.stepAdj (s + 1) (Nat.succ_lt_succ hs)⟩
      o0.mul tail.orientation

set_option genInjectivity false in
/-- Output of pulling an interior target `K ⊂ int(bc.gapInterval kEnd (w.vert n))` back along `w`. -/
structure GraphWalkPullback {P : CoordinatePolynomial} {m : Nat} {bc : RatBracketCycle P m}
    {n : Nat} (w : GraphWalk bc n) (kEnd : Nat) (K : Interval.Bounds) where
  /-- Refinement depth at each step `s ≤ n`. -/
  depthAt : Fin (n + 1) → Nat
  /-- Closed rational subinterval strictly inside `bc.gapInterval (depthAt s) (w.vert s)`
  containing `P^[s](sub)` at every step `s ≤ n`. -/
  imgBox : Fin (n + 1) → Interval.Bounds
  /-- Each `imgBox s` lies strictly inside its gap interval. -/
  imgBox_interior : ∀ s : Fin (n + 1),
    InteriorSub (bc.gapInterval (depthAt s) (w.vert s)) (imgBox s)
  /-- Pulled-back rational subinterval strictly inside `bc.gapInterval (depthAt 0) (w.vert 0)`. -/
  sub : Interval.Bounds
  /-- Strict interior containment inside the starting gap interval. -/
  interior : InteriorSub (bc.gapInterval (depthAt ⟨0, Nat.zero_lt_succ n⟩) (w.vert ⟨0, Nat.zero_lt_succ n⟩)) sub
  /-- `P^[n]` covers `K` from `sub` with orientation `w.orientation`. -/
  cover : RatCover (iterPoly P n) w.orientation sub K
  /-- Every `x ∈ sub` lands inside `imgBox s` at every step `s ≤ n`. -/
  mapsIntoBox : ∀ x : Rational, sub.Contains x →
    ∀ (s : Fin (n + 1)), (imgBox s).Contains ((iterPoly P s.val).eval x)

constructive_injectivity GraphWalkPullback

/-- Cushion helper: given `J1`, `K`, `c' < K.lower`, `K.upper < d'`, pick `eps > 0`
so `2 * eps < J1.width` and `M * eps < min(K.lower - c', d' - K.upper)`. -/
private def walkCushion (M wJ gapL gapR : Rational)
    (hMpos : 0 < M) (hwJ : 0 < wJ) (hL : 0 < gapL) (hR : 0 < gapR) :
    { eps : Rational // 0 < eps ∧ eps + eps < wJ ∧ M * eps < gapL ∧ M * eps < gapR } := by
  let g := min gapL gapR
  have hgPos : 0 < g := Basic.lt_min hL hR
  let e1 := wJ / 4
  have he1Pos : 0 < e1 := Field.div_pos_direct hwJ (by decide)
  let e2 := g / (2 * M)
  have h2Mpos : 0 < 2 * M := Arithmetic.mul_pos_direct (by decide) hMpos
  have he2Pos : 0 < e2 := Field.div_pos_direct hgPos h2Mpos
  let eps := min e1 e2
  have hepsPos : 0 < eps := Basic.lt_min he1Pos he2Pos
  have h2eps : eps + eps < wJ := by
    have hle : eps + eps ≤ e1 + e1 := Arithmetic.add_le_add_direct (Basic.min_le_left _ _) (Basic.min_le_left _ _)
    have heq : e1 + e1 = wJ / 2 := by
      dsimp only [e1]; simp only [ExplicitField.div_eq_mul_inv]
      have h4 : (4 : Rational)⁻¹ + (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
      calc
        wJ * (4 : Rational)⁻¹ + wJ * (4 : Rational)⁻¹ = wJ * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) := by ring1
        _ = wJ * (2 : Rational)⁻¹ := by rw [h4]
    rw [heq] at hle
    exact lt_of_le_of_lt hle (Field.half_lt_self hwJ)
  have hMeps : M * eps < g := by
    have hle : M * eps ≤ M * e2 := Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _) hMpos.le
    have heq : M * e2 = g / 2 := by
      dsimp only [e2]; simp only [ExplicitField.div_eq_mul_inv]
      have hne2 : (2 : Rational) ≠ 0 := by decide
      have hneM : M ≠ 0 := hMpos.ne'
      have hinv : (2 * M)⁻¹ = (2 : Rational)⁻¹ * M⁻¹ := by
        have h1 : (2 * M) * ((2 : Rational)⁻¹ * M⁻¹) = 1 := by
          calc
            (2 * M) * ((2 : Rational)⁻¹ * M⁻¹) = (2 * (2 : Rational)⁻¹) * (M * M⁻¹) := by ring1
            _ = 1 * 1 := by rw [ExplicitField.mul_inv_cancel 2 hne2, ExplicitField.mul_inv_cancel M hneM]
            _ = 1 := by ring1
        have hmul := congrArg (fun z => (2 * M)⁻¹ * z) h1
        have hl : (2 * M)⁻¹ * ((2 * M) * ((2 : Rational)⁻¹ * M⁻¹)) =
            ((2 * M)⁻¹ * (2 * M)) * ((2 : Rational)⁻¹ * M⁻¹) := by ring1
        rw [hl, Fraction.Field.mul_comm (2 * M)⁻¹, ExplicitField.mul_inv_cancel (2 * M) h2Mpos.ne'] at hmul
        simpa only [one_mul, mul_one] using hmul.symm
      rw [hinv]
      calc
        M * (g * ((2 : Rational)⁻¹ * M⁻¹)) = (M * M⁻¹) * (g * (2 : Rational)⁻¹) := by ring1
        _ = 1 * (g * (2 : Rational)⁻¹) := by rw [ExplicitField.mul_inv_cancel M hneM]
        _ = g * (2 : Rational)⁻¹ := by ring1
    rw [heq] at hle
    exact lt_of_le_of_lt hle (Field.half_lt_self hgPos)
  exact ⟨eps, hepsPos, h2eps, lt_of_lt_of_le hMeps (Basic.min_le_left _ _),
         lt_of_lt_of_le hMeps (Basic.min_le_right _ _)⟩

/-- Multi-step rational pullback along any `GraphWalk bc n` preserving exact interior target `K`. -/
def walkPullback {P : CoordinatePolynomial} {m : Nat} {bc : RatBracketCycle P m} :
    {n : Nat} → (w : GraphWalk bc n) → (kEnd : Nat) → (K : Interval.Bounds) →
    InteriorSub (bc.gapInterval kEnd (w.vert ⟨n, Nat.lt_succ_self n⟩)) K →
    GraphWalkPullback w kEnd K
  | 0, w, kEnd, K, hK =>
      { depthAt := fun _ => kEnd
        imgBox := fun _ => K
        imgBox_interior := fun s => by
          have hs0 : s = ⟨0, by decide⟩ := Fin.ext (by have := s.isLt; omega0)
          subst hs0; exact hK
        sub := K
        interior := hK
        cover := by
          change (iterPoly P 0).eval K.lower ≤ K.lower ∧ K.upper ≤ (iterPoly P 0).eval K.upper
          rw [eval_iterPoly, eval_iterPoly]
          exact ⟨le_rfl, le_rfl⟩
        mapsIntoBox := fun x hx s => by
          have hs0 : s = ⟨0, by decide⟩ := Fin.ext (by have := s.isLt; omega0)
          subst hs0
          rw [eval_iterPoly]
          exact hx }
  | n + 1, w, kEnd, K, hK => by
      let GEnd := bc.gapInterval kEnd (w.vert ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
      -- Widen `K` slightly to `K' = [c', d']` still strictly inside `GEnd`.
      let c' := (GEnd.lower + K.lower) / 2
      let d' := (K.upper + GEnd.upper) / 2
      have hc' := mid_between hK.1
      have hd' := mid_between hK.2.2
      let K' : Interval.Bounds := ⟨c', d', (hc'.2.trans (lt_of_le_of_lt K.valid hd'.1)).le⟩
      have hK'_in : InteriorSub GEnd K' := ⟨hc'.1, hc'.2.trans (lt_of_le_of_lt K.valid hd'.1), hd'.2⟩
      let tail : GraphWalk bc n :=
        ⟨fun i => w.vert ⟨i.val + 1, by have := i.isLt; omega0⟩,
         fun s hs => w.stepAdj (s + 1) (Nat.succ_lt_succ hs)⟩
      let resTail := walkPullback tail kEnd K' hK'_in
      let J1 := resTail.sub
      let k1 := resTail.depthAt ⟨0, Nat.zero_lt_succ n⟩
      let Pn := iterPoly P n
      let Mn := linearLipschitz Pn J1
      have hMnPos : 0 < Mn := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz Pn J1)
      have hGapL : 0 < K.lower - c' := (Basic.lt_iff_zero_lt_sub _ _).mp hc'.2
      have hGapR : 0 < d' - K.upper := (Basic.lt_iff_zero_lt_sub _ _).mp hd'.1
      let cush := walkCushion Mn J1.width (K.lower - c') (d' - K.upper)
        hMnPos resTail.interior.width_pos hGapL hGapR
      let eps := cush.1
      let J1_in := shrinkInterval J1 eps cush.2.1 cush.2.2.1
      have hJ1_in_J1 : InteriorSub J1 J1_in := shrinkInterval_interior J1 eps cush.2.1 cush.2.2.1
      let stJ1 := stepPullback bc (w.stepAdj 0 (Nat.zero_lt_succ n)) k1 J1 resTail.interior
      let st2 := pullbackStep P (edgeOrientation bc (w.stepAdj 0 (Nat.zero_lt_succ n)))
        stJ1.sub J1 J1_in stJ1.interior.width_pos stJ1.cover hJ1_in_J1
      have hSub_in_G0 : InteriorSub (bc.gapInterval stJ1.k0 (w.vert ⟨0, Nat.zero_lt_succ (n + 1)⟩)) st2.sub :=
        stJ1.interior.trans st2.interior
      -- Now EVERY `x ∈ st2.sub` has `P(x) ∈ int(J1)`, AND `st2.cover : RatCover P o0 st2.sub J1_in`!
      have hPl_in : J1.Contains (P.eval st2.sub.lower) := by
        have h := st2.mapsInto st2.sub.lower ⟨le_rfl, st2.sub.valid⟩
        exact ⟨h.1.le, h.2.le⟩
      have hPu_in : J1.Contains (P.eval st2.sub.upper) := by
        have h := st2.mapsInto st2.sub.upper ⟨st2.sub.valid, le_rfl⟩
        exact ⟨h.1.le, h.2.le⟩
      have hClose_le : ∀ {y : Rational}, J1.Contains y →
          (y ≤ J1.lower + eps → Pn.eval J1.lower ≤ c' → Pn.eval y ≤ K.lower) ∧
          (y ≤ J1.lower + eps → d' ≤ Pn.eval J1.lower → K.upper ≤ Pn.eval y) ∧
          (J1.upper - eps ≤ y → Pn.eval J1.upper ≤ c' → Pn.eval y ≤ K.lower) ∧
          (J1.upper - eps ≤ y → d' ≤ Pn.eval J1.upper → K.upper ≤ Pn.eval y) := fun {y} hy => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hyE hbase
          have hdy : absDiff y J1.lower ≤ eps := by
            rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hy.1]; exact sub_le_of_le_add hyE
          have hlip := (sub_le_absDiff _ _).trans
            ((absDiff_eval_le Pn J1 hy ⟨le_rfl, J1.valid⟩).trans
              (Arithmetic.mul_le_mul_of_nonneg_left_direct hdy hMnPos.le))
          have h1 := le_add_of_sub_le (hlip.trans cush.2.2.2.1.le)
          have h2 := h1.trans (Arithmetic.add_le_add_right_direct hbase (K.lower - c'))
          have hr : c' + (K.lower - c') = K.lower := by ring1
          rw [hr] at h2; exact h2
        · intro hyE hbase
          have hdy : absDiff y J1.lower ≤ eps := by
            rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hy.1]; exact sub_le_of_le_add hyE
          have hlip := (sub_le_absDiff_rev _ _).trans
            ((absDiff_eval_le Pn J1 hy ⟨le_rfl, J1.valid⟩).trans
              (Arithmetic.mul_le_mul_of_nonneg_left_direct hdy hMnPos.le))
          have h1 := Arithmetic.add_le_add_direct hbase (Arithmetic.neg_le_neg_direct (hlip.trans cush.2.2.2.2.le))
          have hl : d' + -(d' - K.upper) = K.upper := by ring1
          have hr : Pn.eval J1.lower + -(Pn.eval J1.lower - Pn.eval y) = Pn.eval y := by ring1
          rw [hl, hr] at h1; exact h1
        · intro hyE hbase
          have hdy : absDiff y J1.upper ≤ eps := by
            unfold absDiff; rw [ite_eq_left hy.2]
            have h := Arithmetic.add_le_add_right_direct hyE (eps - y)
            have hl : J1.upper - eps + (eps - y) = J1.upper - y := by ring1
            have hr : y + (eps - y) = eps := by ring1
            rw [hl, hr] at h; exact h
          have hlip := (sub_le_absDiff _ _).trans
            ((absDiff_eval_le Pn J1 hy ⟨J1.valid, le_rfl⟩).trans
              (Arithmetic.mul_le_mul_of_nonneg_left_direct hdy hMnPos.le))
          have h1 := le_add_of_sub_le (hlip.trans cush.2.2.2.1.le)
          have h2 := h1.trans (Arithmetic.add_le_add_right_direct hbase (K.lower - c'))
          have hr : c' + (K.lower - c') = K.lower := by ring1
          rw [hr] at h2; exact h2
        · intro hyE hbase
          have hdy : absDiff y J1.upper ≤ eps := by
            unfold absDiff; rw [ite_eq_left hy.2]
            have h := Arithmetic.add_le_add_right_direct hyE (eps - y)
            have hl : J1.upper - eps + (eps - y) = J1.upper - y := by ring1
            have hr : y + (eps - y) = eps := by ring1
            rw [hl, hr] at h; exact h
          have hlip := (sub_le_absDiff_rev _ _).trans
            ((absDiff_eval_le Pn J1 hy ⟨J1.valid, le_rfl⟩).trans
              (Arithmetic.mul_le_mul_of_nonneg_left_direct hdy hMnPos.le))
          have h1 := Arithmetic.add_le_add_direct hbase (Arithmetic.neg_le_neg_direct (hlip.trans cush.2.2.2.2.le))
          have hl : d' + -(d' - K.upper) = K.upper := by ring1
          have hr : Pn.eval J1.upper + -(Pn.eval J1.upper - Pn.eval y) = Pn.eval y := by ring1
          rw [hl, hr] at h1; exact h1
      have heval_step : ∀ x : Rational, (iterPoly P (n + 1)).eval x = Pn.eval (P.eval x) := fun x => by
        rw [eval_iterPoly_add P n 1 x, eval_iterPoly P 1]; rfl
      let depthAt : Fin (n + 2) → Nat := fun s =>
        if h0 : s.val = 0 then stJ1.k0 else resTail.depthAt ⟨s.val - 1, by have := s.isLt; omega0⟩
      let imgBox : Fin (n + 2) → Interval.Bounds := fun s =>
        if h0 : s.val = 0 then st2.sub else resTail.imgBox ⟨s.val - 1, by have := s.isLt; omega0⟩
      refine ⟨depthAt, imgBox, ?_, st2.sub, ?_, ?_, ?_⟩
      · intro s
        by_cases hs0 : s.val = 0
        · have hsEq : s = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext hs0
          subst hsEq
          dsimp only [depthAt, imgBox]; rw [dite_eq_left rfl, dite_eq_left rfl]
          exact hSub_in_G0
        · dsimp only [depthAt, imgBox]; rw [dite_eq_right hs0, dite_eq_right hs0]
          have hwEq : tail.vert ⟨s.val - 1, by have := s.isLt; omega0⟩ = w.vert s := by
            dsimp only [tail]; exact congrArg w.vert (Fin.ext (by change (s.val - 1) + 1 = s.val; omega0))
          rw [← hwEq]
          exact resTail.imgBox_interior ⟨s.val - 1, by have := s.isLt; omega0⟩
      · dsimp only [depthAt]; rw [dite_eq_left rfl]; exact hSub_in_G0
      · have hNeToDec : ∀ {o : Orientation}, o ≠ .inc → o = .dec := by
          intro o ho; cases o with | inc => exact absurd rfl ho | dec => rfl
        let o1 := edgeOrientation bc (w.stepAdj 0 (Nat.zero_lt_succ n))
        let o2 := tail.orientation
        have hCov1 : RatCover P o1 st2.sub J1_in := st2.cover
        have hCov2 : RatCover (iterPoly P n) o2 resTail.sub K' := resTail.cover
        change RatCover (iterPoly P (n + 1)) (o1.mul o2) st2.sub K
        by_cases h1 : o1 = .inc
        · rw [h1] at hCov1 ⊢
          by_cases h2 : o2 = .inc
          · rw [h2] at hCov2 ⊢
            exact ⟨by rw [heval_step]; exact (hClose_le hPl_in).1 hCov1.1 hCov2.1,
                   by rw [heval_step]; exact (hClose_le hPu_in).2.2.2 hCov1.2 hCov2.2⟩
          · have h2' : o2 = .dec := hNeToDec h2
            rw [h2'] at hCov2 ⊢
            exact ⟨by rw [heval_step]; exact (hClose_le hPu_in).2.2.1 hCov1.2 hCov2.1,
                   by rw [heval_step]; exact (hClose_le hPl_in).2.1 hCov1.1 hCov2.2⟩
        · have h1' : o1 = .dec := hNeToDec h1
          rw [h1'] at hCov1 ⊢
          by_cases h2 : o2 = .inc
          · rw [h2] at hCov2 ⊢
            exact ⟨by rw [heval_step]; exact (hClose_le hPu_in).1 hCov1.1 hCov2.1,
                   by rw [heval_step]; exact (hClose_le hPl_in).2.2.2 hCov1.2 hCov2.2⟩
          · have h2' : o2 = .dec := hNeToDec h2
            rw [h2'] at hCov2 ⊢
            exact ⟨by rw [heval_step]; exact (hClose_le hPl_in).2.2.1 hCov1.2 hCov2.1,
                   by rw [heval_step]; exact (hClose_le hPu_in).2.1 hCov1.1 hCov2.2⟩
      · intro x hx s
        by_cases hs0 : s.val = 0
        · have hsEq : s = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext hs0
          subst hsEq
          dsimp only [imgBox]; rw [dite_eq_left rfl, eval_iterPoly]
          exact hx
        · dsimp only [imgBox]; rw [dite_eq_right hs0]
          have hPx := st2.mapsInto x hx
          have hPxIn : J1.Contains (P.eval x) := ⟨hPx.1.le, hPx.2.le⟩
          have htail := resTail.mapsIntoBox (P.eval x) hPxIn ⟨s.val - 1, by have := s.isLt; omega0⟩
          have hsEq : s.val = (s.val - 1) + 1 := by omega0
          have heval : (iterPoly P s.val).eval x = (iterPoly P (s.val - 1)).eval (P.eval x) := by
            rw [hsEq, eval_iterPoly_add P (s.val - 1) 1 x, eval_iterPoly P 1]; rfl
          rw [heval]
          exact htail

/-! ### Cycle closing on `RatBracketCycle P m` -/

/-- Pure scalar helper: compute a small margin `delta > 0` for closing a cycle on `G`. -/
private def cycleMargin (M wG cap : Rational) (hMpos : 0 < M) (hwG : 0 < wG) (hcap : 0 < cap) :
    { delta : Rational // 0 < delta ∧ delta + delta < wG ∧ 4 * delta ≤ wG ∧
        delta < cap ∧ M * (2 * delta) < wG / 2 } := by
  let d1 := wG / (4 * (M + 1))
  have hM1pos : 0 < M + 1 := lt_of_lt_of_le hMpos (le_add_nn (by decide : (0 : Rational) ≤ 1))
  have h4M1pos : 0 < 4 * (M + 1) := Arithmetic.mul_pos_direct (by decide) hM1pos
  have hd1Pos : 0 < d1 := Field.div_pos_direct hwG h4M1pos
  let d2 := cap / 2
  have hd2Pos : 0 < d2 := Field.div_pos_direct hcap (by decide)
  let delta := min d1 d2
  have hdeltaPos : 0 < delta := Basic.lt_min hd1Pos hd2Pos
  have h4delta : 4 * delta ≤ wG := by
    have hle : delta ≤ d1 := Basic.min_le_left _ _
    have h4 : 4 * delta ≤ 4 * d1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hle (by decide)
    have h4d1 : 4 * d1 ≤ wG := by
      dsimp only [d1]
      have heq : 4 * (wG / (4 * (M + 1))) = (4 * wG) / (4 * (M + 1)) := by
        simp only [ExplicitField.div_eq_mul_inv]; ring1
      rw [heq]
      apply (Field.div_le_iff_pos h4M1pos).mpr
      have h1le : (1 : Rational) ≤ M + 1 := by
        have h := Arithmetic.add_le_add_right_direct hMpos.le (1 : Rational)
        rw [zero_add] at h; exact h
      have h4le : (4 : Rational) ≤ 4 * (M + 1) := by
        have h := Arithmetic.mul_le_mul_of_nonneg_left_direct h1le (by decide : (0 : Rational) ≤ 4)
        have hl : (4 : Rational) * 1 = 4 := by ring1
        rw [hl] at h; exact h
      have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct h4le hwG.le
      have hr : 4 * (M + 1) * wG = wG * (4 * (M + 1)) := by ring1
      rw [hr] at hm; exact hm
    exact h4.trans h4d1
  have h2delta : delta + delta < wG := by
    have hle : delta + delta < 4 * delta := by
      have h := Arithmetic.mul_lt_mul_of_pos_right_direct (by decide : (2 : Rational) < 4) hdeltaPos
      have hl : 2 * delta = delta + delta := by ring1
      rw [hl] at h; exact h
    exact lt_of_lt_of_le hle h4delta
  have hM2d : M * (2 * delta) < wG / 2 := by
    have hle : M * (2 * delta) ≤ M * (2 * d1) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left _ _) (by decide)) hMpos.le
    have hlt : M * (2 * d1) < wG / 2 := by
      apply (Field.lt_div_iff_pos (by decide : (0 : Rational) < 2)).mpr
      dsimp only [d1]
      have heq : M * (2 * (wG / (4 * (M + 1)))) * 2 = (4 * M * wG) / (4 * (M + 1)) := by
        simp only [ExplicitField.div_eq_mul_inv]; ring1
      rw [heq]
      apply (Field.div_lt_iff_pos h4M1pos).mpr
      have hMlt : 4 * M < 4 * (M + 1) := by
        have h1 : M < M + 1 := by
          have h := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) M
          simpa only [add_zero] using h
        exact Arithmetic.mul_lt_mul_of_pos_left_direct (by decide) h1
      have hm := Arithmetic.mul_lt_mul_of_pos_right_direct hMlt hwG
      have hr : 4 * (M + 1) * wG = wG * (4 * (M + 1)) := by ring1
      rw [hr] at hm; exact hm
    exact lt_of_le_of_lt hle hlt
  exact ⟨delta, hdeltaPos, h2delta, h4delta,
         lt_of_le_of_lt (Basic.min_le_right _ _) (Field.half_lt_self hcap), hM2d⟩

set_option genInjectivity false in
/-- Certified closed cycle on `bc`'s covering graph carrying a `SignChange (returnPoly P n) sub`
and closed interior image boxes `imgBox s` at every step `s ≤ n`. -/
structure ClosedGraphCycle {P : CoordinatePolynomial} {m n : Nat} (bc : RatBracketCycle P m)
    (w : GraphWalk bc n) where
  /-- Refinement depth at each step `s ≤ n`. -/
  depthAt : Fin (n + 1) → Nat
  /-- Closed image boxes strictly inside `bc.gapInterval (depthAt s) (w.vert s)`. -/
  imgBox : Fin (n + 1) → Interval.Bounds
  /-- Strict interior containment of each `imgBox s`. -/
  imgBox_interior : ∀ s : Fin (n + 1),
    InteriorSub (bc.gapInterval (depthAt s) (w.vert s)) (imgBox s)
  /-- Isolating closed rational subinterval `sub ⊆ bc.hull`. -/
  sub : Interval.Bounds
  /-- `sub` refines `bc.hull`. -/
  subRefHull : sub.Refines bc.hull
  /-- Certified sign change of `P^[n](X) - X` on `sub`. -/
  signChange : SignChange (returnPoly P n) sub
  /-- Every `x ∈ sub` lands inside `imgBox s` at every step `s ≤ n`. -/
  mapsIntoBox : ∀ x : Rational, sub.Contains x →
    ∀ (s : Fin (n + 1)), (imgBox s).Contains ((iterPoly P s.val).eval x)

constructive_injectivity ClosedGraphCycle

/-- Pure scalar helper: if `4 * delta ≤ wG`, then `wG / 2 ≤ (G.upper - delta) - (G.lower + delta)`. -/
private theorem dec_gap_half {a b delta : Rational} (h4 : 4 * delta ≤ b - a) :
    (b - a) / 2 ≤ (b - delta) - (a + delta) := by
  apply (Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
  have h1 := Arithmetic.add_le_add_right_direct (Arithmetic.neg_le_neg_direct h4) (2 * (b - a))
  have hl : -(4 * delta) + 2 * (b - a) = ((b - delta) - (a + delta)) * 2 := by ring1
  have hr : -(b - a) + 2 * (b - a) = b - a := by ring1
  rw [hl, hr] at h1; exact h1

/-- Close a closed covering cycle `w` with orientation `.dec` unconditionally. -/
def closeGraphCycleDec {P : CoordinatePolynomial} {m n : Nat} (bc : RatBracketCycle P m)
    (w : GraphWalk bc n)
    (hClosed : w.vert ⟨0, Nat.zero_lt_succ n⟩ = w.vert ⟨n, Nat.lt_succ_self n⟩)
    (hDec : w.orientation = .dec) :
    ClosedGraphCycle bc w := by
  let v0 := w.vert ⟨0, Nat.zero_lt_succ n⟩
  let vn := w.vert ⟨n, Nat.lt_succ_self n⟩
  let G0 := bc.gapInterval 0 vn
  let Mn := linearLipschitz (iterPoly P n) bc.hull
  have hMnPos : 0 < Mn := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz _ _)
  let cm := cycleMargin Mn G0.width 1 hMnPos (bc.gapInterval_width_pos 0 vn) (by decide)
  let delta := cm.1
  let ⟨kEnd, _, hkEndW⟩ := bc.depthFor delta cm.2.1
  let G := bc.gapInterval kEnd vn
  have hGrow : G0.width ≤ G.width := by
    have hg := bc.gapInterval_grow (Nat.zero_le kEnd) vn
    unfold Interval.Bounds.width
    exact Arithmetic.add_le_add_direct hg.2 (Arithmetic.neg_le_neg_direct hg.1)
  have h4deltaG : 4 * delta ≤ G.width := cm.2.2.2.1.trans hGrow
  have h2deltaG : delta + delta < G.width := lt_of_lt_of_le cm.2.2.1 hGrow
  let K := shrinkInterval G delta cm.2.1 h2deltaG
  have hK : InteriorSub G K := shrinkInterval_interior G delta cm.2.1 h2deltaG
  let pw := walkPullback w kEnd K hK
  have hSubHull : pw.sub.Refines bc.hull := by
    have r1 := pw.interior.refines
    have r2 := bc.gapInterval_refines_hull (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) v0
    exact ⟨r2.1.trans r1.1, r1.2.trans r2.2⟩
  have hCovDec : (iterPoly P n).eval pw.sub.upper ≤ G.lower + delta ∧
      G.upper - delta ≤ (iterPoly P n).eval pw.sub.lower := by
    have hc := pw.cover
    rw [hDec] at hc
    exact hc
  have hSubLoGt : G.lower - delta < pw.sub.lower := by
    have h1 : (bc.level kEnd vn.castSucc).lower ≤
        (bc.level (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) v0.castSucc).upper := by
      dsimp only [vn]; rw [← hClosed]
      exact level_lower_le_upper_any bc kEnd (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) v0.castSucc
    have h2 : (bc.level kEnd vn.castSucc).upper - delta < (bc.level kEnd vn.castSucc).lower := by
      have hw := hkEndW vn.castSucc
      unfold Interval.Bounds.width at hw
      have h := Arithmetic.add_lt_add_right_direct hw ((bc.level kEnd vn.castSucc).lower - delta)
      have hl : (bc.level kEnd vn.castSucc).upper - (bc.level kEnd vn.castSucc).lower +
          ((bc.level kEnd vn.castSucc).lower - delta) = (bc.level kEnd vn.castSucc).upper - delta := by ring1
      have hr : delta + ((bc.level kEnd vn.castSucc).lower - delta) = (bc.level kEnd vn.castSucc).lower := by ring1
      rw [hl, hr] at h; exact h
    exact (lt_of_lt_of_le h2 h1).trans pw.interior.1
  have hSubHiLt : pw.sub.upper < G.upper + delta := by
    have h1 : (bc.level (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) v0.succ).lower ≤ (bc.level kEnd vn.succ).upper := by
      dsimp only [vn]; rw [← hClosed]
      exact level_lower_le_upper_any bc (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) kEnd v0.succ
    have h2 : (bc.level kEnd vn.succ).upper < (bc.level kEnd vn.succ).lower + delta := by
      have hw := hkEndW vn.succ
      unfold Interval.Bounds.width at hw
      have h := Arithmetic.add_lt_add_right_direct hw (bc.level kEnd vn.succ).lower
      have hl : (bc.level kEnd vn.succ).upper - (bc.level kEnd vn.succ).lower + (bc.level kEnd vn.succ).lower =
          (bc.level kEnd vn.succ).upper := by ring1
      have hr : delta + (bc.level kEnd vn.succ).lower = (bc.level kEnd vn.succ).lower + delta := by ring1
      rw [hl, hr] at h; exact h
    exact pw.interior.2.2.trans (lt_of_le_of_lt h1 h2)
  have hWidthGe : 2 * delta ≤ pw.sub.width := by
    by_cases hlt : pw.sub.width < 2 * delta
    · exfalso
      have hgap : G.width / 2 ≤ (iterPoly P n).eval pw.sub.lower - (iterPoly P n).eval pw.sub.upper := by
        have h1 := dec_gap_half h4deltaG
        have h2 := Arithmetic.add_le_add_direct hCovDec.2 (Arithmetic.neg_le_neg_direct hCovDec.1)
        have hl : G.upper - delta + -(G.lower + delta) = (G.upper - delta) - (G.lower + delta) := by ring1
        have hr : (iterPoly P n).eval pw.sub.lower + -(iterPoly P n).eval pw.sub.upper =
            (iterPoly P n).eval pw.sub.lower - (iterPoly P n).eval pw.sub.upper := by ring1
        rw [hl, hr] at h2
        exact h1.trans h2
      have hlip := (sub_le_absDiff _ _).trans
        (absDiff_eval_le (iterPoly P n) bc.hull
          ⟨hSubHull.1, pw.sub.valid.trans hSubHull.2⟩ ⟨hSubHull.1.trans pw.sub.valid, hSubHull.2⟩)
      have hw : absDiff pw.sub.lower pw.sub.upper = pw.sub.width := by
        unfold absDiff Interval.Bounds.width; rw [ite_eq_left pw.sub.valid]
      rw [hw] at hlip
      have hMlt : Mn * pw.sub.width < G0.width / 2 :=
        (Arithmetic.mul_lt_mul_of_pos_left_direct hMnPos hlt).trans cm.2.2.2.2.2
      have hG0half : G0.width / 2 ≤ G.width / 2 := by
        simp only [ExplicitField.div_eq_mul_inv]
        have h2inv : (0 : Rational) ≤ (2 : Rational)⁻¹ :=
          (Field.inv_pos_direct (by decide : (0 : Rational) < 2)).le
        exact Arithmetic.mul_le_mul_of_nonneg_right_direct hGrow h2inv
      exact lt_irrefl _ (lt_of_le_of_lt (hG0half.trans (hgap.trans hlip)) hMlt)
    · exact le_of_not_gt hlt
  have hLoLe : pw.sub.lower ≤ G.upper - delta := by
    have h1 : pw.sub.lower + 2 * delta ≤ pw.sub.lower + pw.sub.width :=
      Arithmetic.add_le_add_direct (le_refl pw.sub.lower) hWidthGe
    have hsum : pw.sub.lower + pw.sub.width = pw.sub.upper := by unfold Interval.Bounds.width; ring1
    rw [hsum] at h1
    have h2 : pw.sub.lower + 2 * delta < G.upper + delta := lt_of_le_of_lt h1 hSubHiLt
    have h3 := Arithmetic.add_lt_add_right_direct h2 (-(2 * delta))
    have hl : pw.sub.lower + 2 * delta + -(2 * delta) = pw.sub.lower := by ring1
    have hr : G.upper + delta + -(2 * delta) = G.upper - delta := by ring1
    rw [hl, hr] at h3; exact h3.le
  have hHiGe : G.lower + delta ≤ pw.sub.upper := by
    have h1 : G.lower - delta + 2 * delta < pw.sub.lower + pw.sub.width :=
      lt_of_lt_of_le (Arithmetic.add_lt_add_right_direct hSubLoGt (2 * delta))
        (Arithmetic.add_le_add_direct (le_refl pw.sub.lower) hWidthGe)
    have hl : G.lower - delta + 2 * delta = G.lower + delta := by ring1
    have hr : pw.sub.lower + pw.sub.width = pw.sub.upper := by unfold Interval.Bounds.width; ring1
    rw [hl, hr] at h1; exact h1.le
  refine ⟨pw.depthAt, pw.imgBox, pw.imgBox_interior, pw.sub, hSubHull, .down ?_ ?_, pw.mapsIntoBox⟩
  · rw [eval_returnPoly]
    exact Arithmetic.sub_nonneg_direct (hLoLe.trans hCovDec.2)
  · rw [eval_returnPoly]
    have h := Arithmetic.add_le_add_right_direct (hCovDec.1.trans hHiGe) (-pw.sub.upper)
    have hl : (iterPoly P n).eval pw.sub.upper + -pw.sub.upper =
        (iterPoly P n).eval pw.sub.upper - pw.sub.upper := by ring1
    have hr : pw.sub.upper + -pw.sub.upper = 0 := by ring1
    rw [hl, hr] at h; exact h

/-- Close a closed covering cycle `w` with orientation `.inc` given a uniform positive
non-fixed floor `eta > 0` on both depth-`0` endpoint brackets of `w.vert 0`. -/
def closeGraphCycleIncNonFixed {P : CoordinatePolynomial} {m n : Nat} (bc : RatBracketCycle P m)
    (w : GraphWalk bc n)
    (hClosed : w.vert ⟨0, Nat.zero_lt_succ n⟩ = w.vert ⟨n, Nat.lt_succ_self n⟩)
    (hInc : w.orientation = .inc)
    (eta : Rational) (hetaPos : 0 < eta)
    (hFloor : ∀ (r : Fin ((m - 1) + 1)) (x : Rational),
      (bc.level 0 r).Contains x → eta ≤ absDiff ((iterPoly P n).eval x) x) :
    ClosedGraphCycle bc w := by
  let v0 := w.vert ⟨0, Nat.zero_lt_succ n⟩
  let vn := w.vert ⟨n, Nat.lt_succ_self n⟩
  let G0 := bc.gapInterval 0 vn
  let Mn := linearLipschitz (iterPoly P n) bc.hull
  have hMnPos : 0 < Mn := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz _ _)
  let cap := eta / (2 * (Mn + 2))
  have hM2pos : 0 < Mn + 2 := lt_of_lt_of_le (by decide : (0 : Rational) < 1)
    ((one_le_linearLipschitz _ _).trans (le_add_nn (by decide : (0 : Rational) ≤ 2)))
  have hcapPos : 0 < cap := Field.div_pos_direct hetaPos (Arithmetic.mul_pos_direct (by decide) hM2pos)
  let cm := cycleMargin Mn G0.width cap hMnPos (bc.gapInterval_width_pos 0 vn) hcapPos
  let delta := cm.1
  let ⟨kEnd, _, hkEndW⟩ := bc.depthFor delta cm.2.1
  let G := bc.gapInterval kEnd vn
  have hGrow : G0.width ≤ G.width := by
    have hg := bc.gapInterval_grow (Nat.zero_le kEnd) vn
    unfold Interval.Bounds.width
    exact Arithmetic.add_le_add_direct hg.2 (Arithmetic.neg_le_neg_direct hg.1)
  have h2deltaG : delta + delta < G.width := lt_of_lt_of_le cm.2.2.1 hGrow
  let K := shrinkInterval G delta cm.2.1 h2deltaG
  have hK : InteriorSub G K := shrinkInterval_interior G delta cm.2.1 h2deltaG
  let pw := walkPullback w kEnd K hK
  have hSubHull : pw.sub.Refines bc.hull := by
    have r1 := pw.interior.refines
    have r2 := bc.gapInterval_refines_hull (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) v0
    exact ⟨r2.1.trans r1.1, r1.2.trans r2.2⟩
  have hCovInc : (iterPoly P n).eval pw.sub.lower ≤ G.lower + delta ∧
      G.upper - delta ≤ (iterPoly P n).eval pw.sub.upper := by
    have hc := pw.cover
    rw [hInc] at hc
    exact hc
  have hMdelta_lt : (Mn + 2) * delta < eta := by
    have h1 : delta < cap := cm.2.2.2.2.1
    have h2 := (Field.lt_div_iff_pos (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) hM2pos)).mp h1
    have hle : (Mn + 2) * delta ≤ delta * (2 * (Mn + 2)) := by
      have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 2)
        (Arithmetic.mul_pos_direct hM2pos cm.2.1).le
      have hl : 1 * ((Mn + 2) * delta) = (Mn + 2) * delta := by ring1
      have hr : 2 * ((Mn + 2) * delta) = delta * (2 * (Mn + 2)) := by ring1
      rw [hl, hr] at h; exact h
    exact lt_of_le_of_lt hle h2
  have hSubLoGt : G.lower - delta < pw.sub.lower := by
    have h1 : (bc.level kEnd vn.castSucc).lower ≤
        (bc.level (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) v0.castSucc).upper := by
      dsimp only [vn]; rw [← hClosed]
      exact level_lower_le_upper_any bc kEnd (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) v0.castSucc
    have h2 : (bc.level kEnd vn.castSucc).upper - delta < (bc.level kEnd vn.castSucc).lower := by
      have hw := hkEndW vn.castSucc; unfold Interval.Bounds.width at hw
      have h := Arithmetic.add_lt_add_right_direct hw ((bc.level kEnd vn.castSucc).lower - delta)
      have hl : (bc.level kEnd vn.castSucc).upper - (bc.level kEnd vn.castSucc).lower +
          ((bc.level kEnd vn.castSucc).lower - delta) = (bc.level kEnd vn.castSucc).upper - delta := by ring1
      have hr : delta + ((bc.level kEnd vn.castSucc).lower - delta) = (bc.level kEnd vn.castSucc).lower := by ring1
      rw [hl, hr] at h; exact h
    exact (lt_of_lt_of_le h2 h1).trans pw.interior.1
  have hSubHiLt : pw.sub.upper < G.upper + delta := by
    have h1 : (bc.level (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) v0.succ).lower ≤ (bc.level kEnd vn.succ).upper := by
      dsimp only [vn]; rw [← hClosed]
      exact level_lower_le_upper_any bc (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) kEnd v0.succ
    have h2 : (bc.level kEnd vn.succ).upper < (bc.level kEnd vn.succ).lower + delta := by
      have hw := hkEndW vn.succ; unfold Interval.Bounds.width at hw
      have h := Arithmetic.add_lt_add_right_direct hw (bc.level kEnd vn.succ).lower
      have hl : (bc.level kEnd vn.succ).upper - (bc.level kEnd vn.succ).lower + (bc.level kEnd vn.succ).lower =
          (bc.level kEnd vn.succ).upper := by ring1
      have hr : delta + (bc.level kEnd vn.succ).lower = (bc.level kEnd vn.succ).lower + delta := by ring1
      rw [hl, hr] at h; exact h
    exact pw.interior.2.2.trans (lt_of_le_of_lt h1 h2)
  have hSignL : (iterPoly P n).eval pw.sub.lower ≤ pw.sub.lower := by
    by_cases hge : G.lower + delta ≤ pw.sub.lower
    · exact hCovInc.1.trans hge
    · have hlt : pw.sub.lower < G.lower + delta := lt_of_not_ge hge
      have hdy : absDiff pw.sub.lower G.lower ≤ delta := by
        apply absDiff_le_of_bounds
        · exact (sub_lt_of_lt_add hlt).le
        · have h := Arithmetic.add_lt_add_right_direct hSubLoGt (delta - pw.sub.lower)
          have hl : G.lower - delta + (delta - pw.sub.lower) = G.lower - pw.sub.lower := by ring1
          have hr : pw.sub.lower + (delta - pw.sub.lower) = delta := by ring1
          rw [hl, hr] at h; exact h.le
      have he_mem : (bc.level 0 vn.castSucc).Contains G.lower := by
        have r := bc.level_refines_of_le (Nat.zero_le kEnd) vn.castSucc
        exact ⟨r.1.trans (bc.level kEnd vn.castSucc).valid, r.2⟩
      have he_hull : bc.hull.Contains G.lower :=
        ⟨(bc.level_refines_hull 0 vn.castSucc).1.trans he_mem.1,
         he_mem.2.trans (bc.level_refines_hull 0 vn.castSucc).2⟩
      have hfl := hFloor vn.castSucc G.lower he_mem
      have hlip := (absDiff_eval_le (iterPoly P n) bc.hull
        ⟨hSubHull.1, pw.sub.valid.trans hSubHull.2⟩ he_hull).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hdy hMnPos.le)
      by_cases hPeGe : G.lower ≤ (iterPoly P n).eval G.lower
      · exfalso
        unfold absDiff at hfl; rw [ite_eq_right (fun h => by
          have heq := Basic.le_antisymm _ _ h hPeGe
          rw [heq] at hfl
          have h0 : G.lower - G.lower = 0 := by ring1
          -- Simpler: use `absDiff_comm`!
          exact lt_irrefl 0 (lt_of_lt_of_le hetaPos (by
            have h' := hfl; rw [ite_eq_left le_rfl, h0] at h'; exact h')))] at hfl
        -- Wait: simpler via `absDiff_comm` directly!
        have hstep : eta ≤ (iterPoly P n).eval G.lower - G.lower := hfl
        have hdiff : (iterPoly P n).eval G.lower - (iterPoly P n).eval pw.sub.lower ≤ Mn * delta :=
          (sub_le_absDiff_rev _ _).trans hlip
        have hsum := Arithmetic.add_le_add_direct hstep (Arithmetic.neg_le_neg_direct hdiff)
        have hr : (iterPoly P n).eval G.lower - G.lower +
            -((iterPoly P n).eval G.lower - (iterPoly P n).eval pw.sub.lower) =
            (iterPoly P n).eval pw.sub.lower - G.lower := by ring1
        rw [hr] at hsum
        have hgt : delta < (iterPoly P n).eval pw.sub.lower - G.lower := by
          have h1 : delta < eta + -(Mn * delta) := by
            have h := Arithmetic.add_lt_add_right_direct hMdelta_lt (-(Mn * delta) - delta)
            have hl : (Mn + 2) * delta + (-(Mn * delta) - delta) = delta := by ring1
            have hr2 : eta + (-(Mn * delta) - delta) = eta + -(Mn * delta) - delta := by ring1
            rw [hl, hr2] at h
            exact lt_of_le_of_lt (le_add_nn cm.2.1.le) (add_lt_of_lt_sub h)
          exact lt_of_lt_of_le h1 hsum
        exact lt_irrefl _ (lt_of_lt_of_le hgt (sub_le_of_le_add hCovInc.1))
      · have hPeLt : (iterPoly P n).eval G.lower < G.lower := lt_of_not_ge hPeGe
        unfold absDiff at hfl; rw [ite_eq_left hPeLt.le] at hfl
        have hdiff : (iterPoly P n).eval pw.sub.lower - (iterPoly P n).eval G.lower ≤ Mn * delta :=
          (sub_le_absDiff _ _).trans hlip
        have h1 : (iterPoly P n).eval pw.sub.lower ≤ G.lower - eta + Mn * delta := by
          have ha := le_add_of_sub_le hdiff
          have hb : (iterPoly P n).eval G.lower ≤ G.lower - eta := by
            have h := Arithmetic.add_le_add_right_direct hfl ((iterPoly P n).eval G.lower - eta)
            have hl : eta + ((iterPoly P n).eval G.lower - eta) = (iterPoly P n).eval G.lower := by ring1
            have hr2 : G.lower - (iterPoly P n).eval G.lower + ((iterPoly P n).eval G.lower - eta) =
                G.lower - eta := by ring1
            rw [hl, hr2] at h; exact h
          exact ha.trans (Arithmetic.add_le_add_right_direct hb (Mn * delta))
        have hlt2 : G.lower - eta + Mn * delta < G.lower - delta := by
          have h := Arithmetic.add_lt_add_right_direct hMdelta_lt (G.lower - eta - 2 * delta)
          have hl : (Mn + 2) * delta + (G.lower - eta - 2 * delta) = G.lower - eta + Mn * delta := by ring1
          have hr2 : eta + (G.lower - eta - 2 * delta) = G.lower - 2 * delta := by ring1
          rw [hl, hr2] at h
          have h21 : G.lower - 2 * delta < G.lower - delta := by
            have hd := Arithmetic.add_lt_add_left_direct (Arithmetic.neg_lt_neg_direct
              (by
                have h' := Arithmetic.add_lt_add_left_direct cm.2.1 delta
                have hl' : delta + 0 = delta := by ring1
                have hr' : delta + delta = 2 * delta := by ring1
                rw [hl', hr'] at h'; exact h')) G.lower
            have hl' : G.lower + -(2 * delta) = G.lower - 2 * delta := by ring1
            have hr' : G.lower + -delta = G.lower - delta := by ring1
            rw [hl', hr'] at hd; exact hd
          exact h.trans h21
        exact (lt_of_le_of_lt h1 (hlt2.trans hSubLoGt)).le
  have hSignU : pw.sub.upper ≤ (iterPoly P n).eval pw.sub.upper := by
    by_cases hle : pw.sub.upper ≤ G.upper - delta
    · exact hle.trans hCovInc.2
    · have hgt : G.upper - delta < pw.sub.upper := lt_of_not_ge hle
      have hdy : absDiff pw.sub.upper G.upper ≤ delta := by
        apply absDiff_le_of_bounds
        · exact (sub_lt_of_lt_add hSubHiLt).le
        · have h := Arithmetic.add_lt_add_right_direct hgt (delta - pw.sub.upper)
          have hl : G.upper - delta + (delta - pw.sub.upper) = G.upper - pw.sub.upper := by ring1
          have hr : pw.sub.upper + (delta - pw.sub.upper) = delta := by ring1
          rw [hl, hr] at h; exact h.le
      have he_mem : (bc.level 0 vn.succ).Contains G.upper := by
        have r := bc.level_refines_of_le (Nat.zero_le kEnd) vn.succ
        exact ⟨r.1, (bc.level kEnd vn.succ).valid.trans r.2⟩
      have he_hull : bc.hull.Contains G.upper :=
        ⟨(bc.level_refines_hull 0 vn.succ).1.trans he_mem.1,
         he_mem.2.trans (bc.level_refines_hull 0 vn.succ).2⟩
      have hfl := hFloor vn.succ G.upper he_mem
      have hlip := (absDiff_eval_le (iterPoly P n) bc.hull
        ⟨hSubHull.1.trans pw.sub.valid, hSubHull.2⟩ he_hull).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hdy hMnPos.le)
      by_cases hPeLe : (iterPoly P n).eval G.upper ≤ G.upper
      · exfalso
        unfold absDiff at hfl; rw [ite_eq_left hPeLe] at hfl
        have hdiff : (iterPoly P n).eval pw.sub.upper - (iterPoly P n).eval G.upper ≤ Mn * delta :=
          (sub_le_absDiff _ _).trans hlip
        have hsum := Arithmetic.add_le_add_direct hfl (Arithmetic.neg_le_neg_direct hdiff)
        have hr : G.upper - (iterPoly P n).eval G.upper +
            -((iterPoly P n).eval pw.sub.upper - (iterPoly P n).eval G.upper) =
            G.upper - (iterPoly P n).eval pw.sub.upper := by ring1
        rw [hr] at hsum
        have hgt2 : delta < G.upper - (iterPoly P n).eval pw.sub.upper := by
          have h1 : delta < eta + -(Mn * delta) := by
            have h := Arithmetic.add_lt_add_right_direct hMdelta_lt (-(Mn * delta) - delta)
            have hl : (Mn + 2) * delta + (-(Mn * delta) - delta) = delta := by ring1
            have hr2 : eta + (-(Mn * delta) - delta) = eta + -(Mn * delta) - delta := by ring1
            rw [hl, hr2] at h
            exact lt_of_le_of_lt (le_add_nn cm.2.1.le) (add_lt_of_lt_sub h)
          exact lt_of_lt_of_le h1 hsum
        have hle2 : G.upper - (iterPoly P n).eval pw.sub.upper ≤ delta := by
          have h := Arithmetic.add_le_add_right_direct hCovInc.2 (delta - (iterPoly P n).eval pw.sub.upper)
          have hl : G.upper - delta + (delta - (iterPoly P n).eval pw.sub.upper) =
              G.upper - (iterPoly P n).eval pw.sub.upper := by ring1
          have hr2 : (iterPoly P n).eval pw.sub.upper + (delta - (iterPoly P n).eval pw.sub.upper) = delta := by ring1
          rw [hl, hr2] at h; exact h
        exact lt_irrefl _ (lt_of_lt_of_le hgt2 hle2)
      · have hPeGt : G.upper < (iterPoly P n).eval G.upper := lt_of_not_ge hPeLe
        rw [absDiff_comm] at hfl
        unfold absDiff at hfl; rw [ite_eq_left hPeGt.le] at hfl
        have hdiff : (iterPoly P n).eval G.upper - (iterPoly P n).eval pw.sub.upper ≤ Mn * delta :=
          (sub_le_absDiff_rev _ _).trans hlip
        have h1 : G.upper + eta - Mn * delta ≤ (iterPoly P n).eval pw.sub.upper := by
          have hA : G.upper + eta ≤ (iterPoly P n).eval G.upper := by
            have h := Arithmetic.add_le_add_right_direct hfl G.upper
            have hl : eta + G.upper = G.upper + eta := by ring1
            have hr2 : (iterPoly P n).eval G.upper - G.upper + G.upper = (iterPoly P n).eval G.upper := by ring1
            rw [hl, hr2] at h; exact h
          have hB := Arithmetic.add_le_add_right_direct hdiff ((iterPoly P n).eval pw.sub.upper - Mn * delta)
          have hl : (iterPoly P n).eval G.upper - (iterPoly P n).eval pw.sub.upper +
              ((iterPoly P n).eval pw.sub.upper - Mn * delta) = (iterPoly P n).eval G.upper - Mn * delta := by ring1
          have hr2 : Mn * delta + ((iterPoly P n).eval pw.sub.upper - Mn * delta) =
              (iterPoly P n).eval pw.sub.upper := by ring1
          rw [hl, hr2] at hB
          have hC := (Arithmetic.add_le_add_right_direct hA (-(Mn * delta))).trans hB
          have hrearr : G.upper + eta + -(Mn * delta) = G.upper + eta - Mn * delta := by ring1
          rw [hrearr] at hC; exact hC
        have hgt2 : G.upper + delta < G.upper + eta - Mn * delta := by
          have h := Arithmetic.add_lt_add_right_direct hMdelta_lt (G.upper - Mn * delta - delta)
          have hl : (Mn + 2) * delta + (G.upper - Mn * delta - delta) = G.upper + delta := by ring1
          have hr2 : eta + (G.upper - Mn * delta - delta) = G.upper + eta - Mn * delta - delta := by ring1
          rw [hl, hr2] at h
          have hsubLt : G.upper + eta - Mn * delta - delta < G.upper + eta - Mn * delta := by
            have h' := Arithmetic.add_lt_add_left_direct cm.2.1 (G.upper + eta - Mn * delta - delta)
            rw [add_zero] at h'
            have h'' : G.upper + eta - Mn * delta - delta + delta = G.upper + eta - Mn * delta := by ring1
            rw [h''] at h'; exact h'
          exact h.trans hsubLt
        exact (hSubHiLt.trans (lt_of_lt_of_le hgt2 h1)).le
  refine ⟨pw.depthAt, pw.imgBox, pw.imgBox_interior, pw.sub, hSubHull, .up ?_ ?_, pw.mapsIntoBox⟩
  · rw [eval_returnPoly]
    have h := Arithmetic.add_le_add_right_direct hSignL (-pw.sub.lower)
    have hl : (iterPoly P n).eval pw.sub.lower + -pw.sub.lower =
        (iterPoly P n).eval pw.sub.lower - pw.sub.lower := by ring1
    have hr : pw.sub.lower + -pw.sub.lower = 0 := by ring1
    rw [hl, hr] at h; exact h
  · rw [eval_returnPoly]
    exact Arithmetic.sub_nonneg_direct hSignU

/-- Build a `FlooredPeriodicBracket P n` from any `ClosedGraphCycle bc w` (`n ≥ 1`)
whose word separates every shift `0 < d < n` at two indices `s1, s2` with `s2.val = s1.val + d`. -/
def flooredOfClosedGraphCycle {P : CoordinatePolynomial} {m n : Nat} (hn : 0 < n)
    {bc : RatBracketCycle P m} {w : GraphWalk bc n}
    (cyc : ClosedGraphCycle bc w)
    (hSep : (d : Nat) → 0 < d → d < n →
      { p : Fin (n + 1) × Fin (n + 1) // p.2.val = p.1.val + d ∧ w.vert p.1 ≠ w.vert p.2 }) :
    FlooredPeriodicBracket P n := by
  -- Helper computing positive separation floor for a given `0 < d < n`.
  let mkFloor : (d : Nat) → 0 < d → d < n →
      { eta : Rational // 0 < eta ∧
          ∀ x : Rational, cyc.sub.Contains x → eta ≤ absDiff ((iterPoly P d).eval x) x } :=
    fun d hd1 hd2 => by
      let ⟨⟨s1, s2⟩, hstep, hneV⟩ := hSep d hd1 hd2
      let u := w.vert s1
      let v := w.vert s2
      let B1 := cyc.imgBox s1
      let B2 := cyc.imgBox s2
      have hInt1 := cyc.imgBox_interior s1
      have hInt2 := cyc.imgBox_interior s2
      have hneVal : u.val ≠ v.val := fun h => hneV (Fin.ext h)
      -- Explicit positive gap `g > 0` between `B1` and `B2`!
      have hDisj : B1.upper < B2.lower ∨ B2.upper < B1.lower := by
        by_cases hlt : u.val < v.val
        · left
          have hmid : (bc.gapInterval (cyc.depthAt s1) u).upper ≤ (bc.gapInterval (cyc.depthAt s2) v).lower := by
            change (bc.level (cyc.depthAt s1) u.succ).lower ≤ (bc.level (cyc.depthAt s2) v.castSucc).upper
            by_cases hadj : u.val + 1 = v.val
            · have hEq : u.succ = v.castSucc := Fin.ext hadj
              rw [hEq]; exact level_lower_le_upper_any bc _ _ _
            · have hs := bc.level_strict_of_lt 0 (i := u.succ) (j := v.castSucc)
                (by change u.val + 1 < v.val; omega0)
              have r1 := bc.level_refines_of_le (Nat.zero_le (cyc.depthAt s1)) u.succ
              have r2 := bc.level_refines_of_le (Nat.zero_le (cyc.depthAt s2)) v.castSucc
              exact (((bc.level _ u.succ).valid.trans r1.2).trans hs.le).trans
                (r2.1.trans (bc.level _ v.castSucc).valid)
          exact hInt1.2.2.trans (lt_of_le_of_lt hmid hInt2.1)
        · right
          have hgt : v.val < u.val := by omega0
          have hmid : (bc.gapInterval (cyc.depthAt s2) v).upper ≤ (bc.gapInterval (cyc.depthAt s1) u).lower := by
            change (bc.level (cyc.depthAt s2) v.succ).lower ≤ (bc.level (cyc.depthAt s1) u.castSucc).upper
            by_cases hadj : v.val + 1 = u.val
            · have hEq : v.succ = u.castSucc := Fin.ext hadj
              rw [hEq]; exact level_lower_le_upper_any bc _ _ _
            · have hs := bc.level_strict_of_lt 0 (i := v.succ) (j := u.castSucc)
                (by change v.val + 1 < u.val; omega0)
              have r1 := bc.level_refines_of_le (Nat.zero_le (cyc.depthAt s2)) v.succ
              have r2 := bc.level_refines_of_le (Nat.zero_le (cyc.depthAt s1)) u.castSucc
              exact (((bc.level _ v.succ).valid.trans r1.2).trans hs.le).trans
                (r2.1.trans (bc.level _ u.castSucc).valid)
          exact hInt2.2.2.trans (lt_of_le_of_lt hmid hInt1.1)
      let g : Rational := if B1.upper < B2.lower then B2.lower - B1.upper else B1.lower - B2.upper
      have hgPos : 0 < g := by
        dsimp only [g]
        by_cases h1 : B1.upper < B2.lower
        · rw [ite_eq_left h1]; exact (Basic.lt_iff_zero_lt_sub _ _).mp h1
        · rw [ite_eq_right h1]
          rcases hDisj with hA | hB
          · exact False.elim (h1 hA)
          · exact (Basic.lt_iff_zero_lt_sub _ _).mp hB
      -- Box containing `cyc.sub` and `P^[d](cyc.sub)` for linear Lipschitz of `P^[s1]`:
      -- Note `P^[d](x) ∈ cyc.imgBox ⟨d, _⟩ ⊆ bc.hull`!
      let Ms1 := linearLipschitz (iterPoly P s1.val) bc.hull
      have hMs1Pos : 0 < Ms1 := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz _ _)
      refine ⟨g / Ms1, Field.div_pos_direct hgPos hMs1Pos, fun x hx => ?_⟩
      have hm1 : B1.Contains ((iterPoly P s1.val).eval x) := cyc.mapsIntoBox x hx s1
      have hm2 : B2.Contains ((iterPoly P s2.val).eval x) := cyc.mapsIntoBox x hx s2
      have hgap_ge : g ≤ absDiff ((iterPoly P s2.val).eval x) ((iterPoly P s1.val).eval x) := by
        dsimp only [g]
        by_cases h1 : B1.upper < B2.lower
        · rw [ite_eq_left h1]
          have hsub := Arithmetic.add_le_add_direct hm2.1 (Arithmetic.neg_le_neg_direct hm1.2)
          have hl : B2.lower + -B1.upper = B2.lower - B1.upper := by ring1
          have hr : (iterPoly P s2.val).eval x + -(iterPoly P s1.val).eval x =
              (iterPoly P s2.val).eval x - (iterPoly P s1.val).eval x := by ring1
          rw [hl, hr] at hsub
          exact hsub.trans (sub_le_absDiff _ _)
        · rw [ite_eq_right h1]
          rcases hDisj with hA | hB
          · exact False.elim (h1 hA)
          · have hsub := Arithmetic.add_le_add_direct hm1.1 (Arithmetic.neg_le_neg_direct hm2.2)
            have hl : B1.lower + -B2.upper = B1.lower - B2.upper := by ring1
            have hr : (iterPoly P s1.val).eval x + -(iterPoly P s2.val).eval x =
                (iterPoly P s1.val).eval x - (iterPoly P s2.val).eval x := by ring1
            rw [hl, hr] at hsub
            exact hsub.trans (sub_le_absDiff_rev _ _)
      have hcomp : (iterPoly P s2.val).eval x = (iterPoly P s1.val).eval ((iterPoly P d).eval x) := by
        rw [hstep, eval_iterPoly_add P s1.val d x]
      rw [hcomp] at hgap_ge
      have hPd_hull : bc.hull.Contains ((iterPoly P d).eval x) := by
        have hm := cyc.mapsIntoBox x hx ⟨d, by omega0⟩
        have r1 := (cyc.imgBox_interior ⟨d, by omega0⟩).refines
        have r2 := bc.gapInterval_refines_hull (cyc.depthAt ⟨d, by omega0⟩) (w.vert ⟨d, by omega0⟩)
        exact ⟨(r2.1.trans r1.1).trans hm.1, hm.2.trans (r1.2.trans r2.2)⟩
      have hx_hull : bc.hull.Contains x := ⟨cyc.subRefHull.1.trans hx.1, hx.2.trans cyc.subRefHull.2⟩
      have hlip := absDiff_eval_le (iterPoly P s1.val) bc.hull hPd_hull hx_hull
      apply (Field.div_le_iff_pos hMs1Pos).mpr
      have hmul := hgap_ge.trans hlip
      have hr : Ms1 * absDiff ((iterPoly P d).eval x) x = absDiff ((iterPoly P d).eval x) x * Ms1 := by ring1
      rw [hr] at hmul; exact hmul
  exact
    { orb :=
        { nPos := hn
          bracket := cyc.sub
          signChange := cyc.signChange
          minimalPeriod := fun d hd1 hd2 x hx => by
            let ⟨eta, hetaPos, hfl⟩ := mkFloor d hd1 hd2
            exact ne_of_absDiff_pos (lt_of_lt_of_le hetaPos (hfl x hx)) }
      floors := mkFloor }

/-- Close ANY short cycle (`1 ≤ n < m`) in `bc`'s covering graph with shift-separation witnesses
into a `FlooredPeriodicBracket P n`. -/
def closeShortCycle {P : CoordinatePolynomial} {m n : Nat} (hn : 0 < n) (hnLt : n < m)
    (bc : RatBracketCycle P m) (w : GraphWalk bc n)
    (hClosed : w.vert ⟨0, Nat.zero_lt_succ n⟩ = w.vert ⟨n, Nat.lt_succ_self n⟩)
    (hSep : (d : Nat) → 0 < d → d < n →
      { p : Fin (n + 1) × Fin (n + 1) // p.2.val = p.1.val + d ∧ w.vert p.1 ≠ w.vert p.2 }) :
    FlooredPeriodicBracket P n :=
  match hO : w.orientation with
  | .dec =>
      flooredOfClosedGraphCycle hn (closeGraphCycleDec bc w hClosed hO) hSep
  | .inc =>
      let ⟨eta, hetaPos, hfl⟩ := bc.nonFixedFloor n hn hnLt
      flooredOfClosedGraphCycle hn (closeGraphCycleIncNonFixed bc w hClosed hO eta hetaPos hfl) hSep

/-- Minimum consecutive gap width `g_min > 0` across all `i : Fin (m - 1)`. -/
private def minGapWidth {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m) :
    { g : Rational // 0 < g ∧ ∀ i : Fin (m - 1), g ≤ (bc.gapInterval 0 i).width } := by
  let rec go : (k : Nat) → (hk : k < m - 1) →
      { g : Rational // 0 < g ∧ ∀ i : Fin (m - 1), i.val ≤ k → g ≤ (bc.gapInterval 0 i).width }
    | 0, hk =>
        ⟨(bc.gapInterval 0 ⟨0, hk⟩).width, bc.gapInterval_width_pos 0 ⟨0, hk⟩, fun i hi => by
          have hi0 : i = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hi)
          rw [hi0]⟩
    | k + 1, hk =>
        let prev := go k (by omega0)
        let cur := (bc.gapInterval 0 ⟨k + 1, hk⟩).width
        have hcur : 0 < cur := bc.gapInterval_width_pos 0 ⟨k + 1, hk⟩
        ⟨min prev.1 cur, Basic.lt_min prev.2.1 hcur, fun i hi => by
          by_cases heq : i.val = k + 1
          · have hiE : i = ⟨k + 1, hk⟩ := Fin.ext heq
            rw [hiE]; exact Basic.min_le_right _ _
          · exact (Basic.min_le_left _ _).trans (prev.2.2 i (by omega0))⟩
  let res := go (m - 2) (by have := bc.twoLe; omega0)
  exact ⟨res.1, res.2.1, fun i => res.2.2 i (by have := i.isLt; omega0)⟩

/-- If `q ∉ {c.castSucc, c.succ}`, then `bc.level kEnd q` is separated from `bc.gapInterval k c`
by at least `minGapWidth bc` on the appropriate side. -/
private theorem out_of_center_gap {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (c : Fin (m - 1)) {q : Fin ((m - 1) + 1)} (hq0 : q ≠ c.castSucc) (hq1 : q ≠ c.succ)
    (kEnd k : Nat) {z : Rational} (hz : (bc.level kEnd q).Contains z)
    {g : Rational} (hg : ∀ i : Fin (m - 1), g ≤ (bc.gapInterval 0 i).width) :
    z + g ≤ (bc.gapInterval k c).lower ∨ (bc.gapInterval k c).upper + g ≤ z := by
  have hne0 : q.val ≠ c.val := fun h => hq0 (Fin.ext h)
  have hne1 : q.val ≠ c.val + 1 := fun h => hq1 (Fin.ext h)
  by_cases hlt : q.val < c.val
  · left
    let j : Fin (m - 1) := ⟨c.val - 1, by have := c.isLt; omega0⟩
    have hgj : g ≤ (bc.level 0 c.castSucc).lower - (bc.level 0 j.castSucc).upper := by
      have h : g ≤ (bc.level 0 j.succ).lower - (bc.level 0 j.castSucc).upper := hg j
      have hj1 : j.succ = c.castSucc := Fin.ext (by change (c.val - 1) + 1 = c.val; omega0)
      rw [hj1] at h; exact h
    have hzLe : z ≤ (bc.level 0 j.castSucc).upper := by
      have r0 := bc.level_refines_of_le (Nat.zero_le kEnd) q
      by_cases hqj : q.val = j.val
      · have hEq : q = j.castSucc := Fin.ext hqj
        rw [← hEq]; exact hz.2.trans r0.2
      · have hs := bc.level_strict_of_lt 0 (i := q) (j := j.castSucc)
          (by change q.val < c.val - 1; change q.val ≠ c.val - 1 at hqj; omega0)
        exact ((hz.2.trans r0.2).trans hs.le).trans (bc.level 0 j.castSucc).valid
    have hcLe : (bc.level 0 c.castSucc).lower ≤ (bc.gapInterval k c).lower := by
      change (bc.level 0 c.castSucc).lower ≤ (bc.level k c.castSucc).upper
      have rk := bc.level_refines_of_le (Nat.zero_le k) c.castSucc
      exact rk.1.trans (bc.level k c.castSucc).valid
    have h1 := Arithmetic.add_le_add_direct hzLe hgj
    have hr : (bc.level 0 j.castSucc).upper + ((bc.level 0 c.castSucc).lower - (bc.level 0 j.castSucc).upper) =
        (bc.level 0 c.castSucc).lower := by ring1
    rw [hr] at h1
    exact h1.trans hcLe
  · right
    have hgt : c.val + 1 < q.val := by omega0
    let j : Fin (m - 1) := ⟨c.val + 1, by have := q.isLt; omega0⟩
    have hgj : g ≤ (bc.level 0 j.succ).lower - (bc.level 0 c.succ).upper := by
      have h : g ≤ (bc.level 0 j.succ).lower - (bc.level 0 j.castSucc).upper := hg j
      have hj0 : j.castSucc = c.succ := Fin.ext rfl
      rw [hj0] at h; exact h
    have hzGe : (bc.level 0 j.succ).lower ≤ z := by
      have r0 := bc.level_refines_of_le (Nat.zero_le kEnd) q
      by_cases hqj : q.val = j.val + 1
      · have hEq : j.succ = q := Fin.ext hqj.symm
        rw [hEq]; exact r0.1.trans hz.1
      · have hs := bc.level_strict_of_lt 0 (i := j.succ) (j := q)
          (by change (c.val + 1) + 1 < q.val; change q.val ≠ (c.val + 1) + 1 at hqj; omega0)
        exact ((bc.level 0 j.succ).valid.trans hs.le).trans (r0.1.trans hz.1)
    have hcGe : (bc.gapInterval k c).upper ≤ (bc.level 0 c.succ).upper := by
      change (bc.level k c.succ).lower ≤ (bc.level 0 c.succ).upper
      have rk := bc.level_refines_of_le (Nat.zero_le k) c.succ
      exact (bc.level k c.succ).valid.trans rk.2
    have h1 := Arithmetic.add_le_add_direct hcGe hgj
    have hr : (bc.level 0 c.succ).upper + ((bc.level 0 j.succ).lower - (bc.level 0 c.succ).upper) =
        (bc.level 0 j.succ).lower := by ring1
    rw [hr] at h1
    exact h1.trans hzGe

/-- Pure scalar helper: `v ∈ (a, b)`, `absDiff v z < g`, and `z + g ≤ a ∨ b + g ≤ z` is impossible. -/
private theorem contradict_of_out_gap {a b z v g : Rational}
    (hv : a < v ∧ v < b) (hdist : absDiff v z < g)
    (hout : z + g ≤ a ∨ b + g ≤ z) : False := by
  rcases hout with hLo | hHi
  · have hsub := lt_of_le_of_lt (sub_le_absDiff v z) hdist
    have hlt1 := Arithmetic.add_lt_add_left_direct hsub z
    have hl : z + (v - z) = v := by ring1
    rw [hl] at hlt1
    exact lt_irrefl a (hv.1.trans (lt_of_lt_of_le hlt1 hLo))
  · have hsub := lt_of_le_of_lt (sub_le_absDiff_rev v z) hdist
    have hA := Arithmetic.add_lt_add_right_direct hsub (v - g)
    have hl : z - v + (v - g) = z - g := by ring1
    have hr : g + (v - g) = v := by ring1
    rw [hl, hr] at hA
    have hB : b ≤ z - g := by
      have h := Arithmetic.add_le_add_right_direct hHi (-g)
      have hl2 : b + g + -g = b := by ring1
      have hr2 : z + -g = z - g := by ring1
      rw [hl2, hr2] at h; exact h
    exact lt_irrefl v (hv.2.trans (lt_of_le_of_lt hB hA))

/-- Close a full-length Stefan long cycle (`n > m`, `m ≥ 3`) starting with three consecutive
visits `w_0 = w_1 = w_2 = c` (`c` the center index) into a `FlooredPeriodicBracket P n`. -/
def closeLongCycle {P : CoordinatePolynomial} {m n : Nat} (hm3 : 3 ≤ m) (hnGt : m < n)
    (bc : RatBracketCycle P m)
    (c : Fin (m - 1))
    (w : GraphWalk bc n)
    (hClosed : w.vert ⟨0, Nat.zero_lt_succ n⟩ = w.vert ⟨n, Nat.lt_succ_self n⟩)
    (hW0 : w.vert ⟨0, Nat.zero_lt_succ n⟩ = c)
    (hW1 : w.vert ⟨1, by omega0⟩ = c)
    (hW2 : w.vert ⟨2, by omega0⟩ = c)
    (hSep : (d : Nat) → 0 < d → d < n →
      { p : Fin (n + 1) × Fin (n + 1) // p.2.val = p.1.val + d ∧ w.vert p.1 ≠ w.vert p.2 }) :
    FlooredPeriodicBracket P n := by
  have hnPos : 0 < n := by omega0
  match hO : w.orientation with
  | .dec =>
      exact flooredOfClosedGraphCycle hnPos (closeGraphCycleDec bc w hClosed hO) hSep
  | .inc =>
      have hEscapeIdx : ∀ r : Fin ((m - 1) + 1), (r = c.castSucc ∨ r = c.succ) →
          (bc.perm r ≠ c.castSucc ∧ bc.perm r ≠ c.succ) ∨
          (bc.perm (bc.perm r) ≠ c.castSucc ∧ bc.perm (bc.perm r) ≠ c.succ) := fun r hr => by
        have hNe1 : bc.perm r ≠ r := bc.perm_iterate_ne r 1 (by decide) (by omega0)
        have hNe2 : bc.perm (bc.perm r) ≠ r := bc.perm_iterate_ne r 2 (by decide) (by omega0)
        have hNe12 : bc.perm (bc.perm r) ≠ bc.perm r := fun h => hNe1 (bc.perm_inj _ _ h)
        by_cases h1 : bc.perm r = c.castSucc
        · right
          rcases hr with rfl | rfl
          · exact False.elim (hNe1 h1)
          · exact ⟨fun h2 => hNe12 (h2.trans h1.symm), hNe2⟩
        · by_cases h2 : bc.perm r = c.succ
          · right
            rcases hr with rfl | rfl
            · exact ⟨hNe2, fun h3 => hNe12 (h3.trans h2.symm)⟩
            · exact False.elim (hNe1 h2)
          · left; exact ⟨h1, h2⟩
      let ⟨gMin, hgMinPos, hgMinLe⟩ := minGapWidth bc
      let encP := evaluate P bc.hull
      let B : Interval.Bounds :=
        ⟨min bc.hull.lower encP.lower, max bc.hull.upper encP.upper,
         (Basic.min_le_left _ _).trans (bc.hull.valid.trans (Basic.le_max_left _ _))⟩
      let M1 := linearLipschitz P B
      let M2 := linearLipschitz (iterPoly P 2) bc.hull
      let Mn := linearLipschitz (iterPoly P n) bc.hull
      let Mmax := max (max M1 M2) Mn
      have hM1ge1 : 1 ≤ M1 := one_le_linearLipschitz P B
      have hM2ge1 : 1 ≤ M2 := one_le_linearLipschitz (iterPoly P 2) bc.hull
      have hMmax1 : 1 ≤ Mmax :=
        (hM1ge1.trans (Basic.le_max_left _ _)).trans (Basic.le_max_left _ _)
      have hMmaxPos : 0 < Mmax := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hMmax1
      have hM1le : M1 ≤ Mmax := (Basic.le_max_left _ _).trans (Basic.le_max_left _ _)
      have hM2le : M2 ≤ Mmax := (Basic.le_max_right _ _).trans (Basic.le_max_left _ _)
      let denom : Rational := 8 * (Mmax + 1)
      have hMmax1pos : 0 < Mmax + 1 := lt_of_lt_of_le (by decide : (0 : Rational) < 1)
        (hMmax1.trans (le_add_nn (by decide : (0 : Rational) ≤ 1)))
      have hdenomPos : 0 < denom := Arithmetic.mul_pos_direct (by decide) hMmax1pos
      let cap := gMin / denom
      have hcapPos : 0 < cap := Field.div_pos_direct hgMinPos hdenomPos
      let vn := w.vert ⟨n, Nat.lt_succ_self n⟩
      have hvnC : vn = c := hClosed.symm.trans hW0
      let G0 := bc.gapInterval 0 vn
      have hMnPos : 0 < Mn := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz _ _)
      let cm := cycleMargin Mn G0.width cap hMnPos (bc.gapInterval_width_pos 0 vn) hcapPos
      let delta := cm.1
      let ⟨kEnd, hkEndErr, hkEndW⟩ := bc.depthFor delta cm.2.1
      let G := bc.gapInterval kEnd vn
      have hGrow : G0.width ≤ G.width := by
        have hg := bc.gapInterval_grow (Nat.zero_le kEnd) vn
        unfold Interval.Bounds.width
        exact Arithmetic.add_le_add_direct hg.2 (Arithmetic.neg_le_neg_direct hg.1)
      have h2deltaG : delta + delta < G.width := lt_of_lt_of_le cm.2.2.1 hGrow
      let K := shrinkInterval G delta cm.2.1 h2deltaG
      have hK : InteriorSub G K := shrinkInterval_interior G delta cm.2.1 h2deltaG
      let pw := walkPullback w kEnd K hK
      have hSubHull : pw.sub.Refines bc.hull := by
        have r1 := pw.interior.refines
        have r2 := bc.gapInterval_refines_hull (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) (w.vert ⟨0, Nat.zero_lt_succ n⟩)
        exact ⟨r2.1.trans r1.1, r1.2.trans r2.2⟩
      have hCovInc : (iterPoly P n).eval pw.sub.lower ≤ G.lower + delta ∧
          G.upper - delta ≤ (iterPoly P n).eval pw.sub.upper := by
        have hc := pw.cover; rw [hO] at hc; exact hc
      have hDeltaSmall : (4 * Mmax + 2) * delta < gMin := by
        have h1 : delta < cap := cm.2.2.2.2.1
        have h2 := (Field.lt_div_iff_pos hdenomPos).mp h1
        have hle : 4 * Mmax + 2 ≤ denom := by
          dsimp only [denom]
          have hA := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (4 : Rational) ≤ 8) hMmaxPos.le
          have hB := Arithmetic.add_le_add_direct hA (by decide : (2 : Rational) ≤ 8)
          have hr : 8 * Mmax + 8 = 8 * (Mmax + 1) := by ring1
          rw [hr] at hB; exact hB
        have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hle cm.2.1.le
        have hr : denom * delta = delta * denom := by ring1
        rw [hr] at hm
        exact lt_of_le_of_lt hm h2
      have hNotNear : ∀ (y : Rational), pw.sub.Contains y →
          ∀ (r : Fin ((m - 1) + 1)), (r = c.castSucc ∨ r = c.succ) →
          ¬ (absDiff y (bc.sample kEnd r) ≤ 2 * delta) := fun y hy r hr hnear => by
        have hyHull : bc.hull.Contains y := ⟨hSubHull.1.trans hy.1, hy.2.trans hSubHull.2⟩
        have hsHull : bc.hull.Contains (bc.sample kEnd r) :=
          ⟨(bc.level_refines_hull kEnd r).1.trans (bc.laws.sample_mem kEnd r).1,
           (bc.laws.sample_mem kEnd r).2.trans (bc.level_refines_hull kEnd r).2⟩
        have hyB : B.Contains y :=
          ⟨(Basic.min_le_left _ _).trans hyHull.1, hyHull.2.trans (Basic.le_max_left _ _)⟩
        have hsB : B.Contains (bc.sample kEnd r) :=
          ⟨(Basic.min_le_left _ _).trans hsHull.1, hsHull.2.trans (Basic.le_max_left _ _)⟩
        rcases hEscapeIdx r hr with ⟨hq0, hq1⟩ | ⟨hq0, hq1⟩
        · have hm1 : (bc.gapInterval (pw.depthAt ⟨1, by omega0⟩) c).lower < P.eval y ∧
              P.eval y < (bc.gapInterval (pw.depthAt ⟨1, by omega0⟩) c).upper := by
            have hbox := pw.mapsIntoBox y hy ⟨1, by omega0⟩
            have hint := (pw.imgBox_interior ⟨1, by omega0⟩).contains_strict hbox
            rw [hW1, eval_iterPoly P 1] at hint
            exact hint
          have hdist : absDiff (P.eval y) (bc.sample kEnd (bc.perm r)) < gMin := by
            have htri := absDiff_triangle (P.eval y) (P.eval (bc.sample kEnd r)) (bc.sample kEnd (bc.perm r))
            have h1 : absDiff (P.eval y) (P.eval (bc.sample kEnd r)) ≤ Mmax * (2 * delta) :=
              ((absDiff_eval_le P B hyB hsB).trans
                (Arithmetic.mul_le_mul_of_nonneg_left_direct hnear
                  (lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1ge1).le)).trans
                (Arithmetic.mul_le_mul_of_nonneg_right_direct hM1le (Arithmetic.mul_pos_direct (by decide) cm.2.1).le)
            have h2 : absDiff (P.eval (bc.sample kEnd r)) (bc.sample kEnd (bc.perm r)) ≤ delta :=
              (bc.laws.sample_step kEnd r).trans hkEndErr.le
            have hle : Mmax * (2 * delta) + delta ≤ (4 * Mmax + 2) * delta := by
              have hA : 2 * Mmax + 1 ≤ 4 * Mmax + 2 :=
                Arithmetic.add_le_add_direct
                  (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (2 : Rational) ≤ 4) hMmaxPos.le)
                  (by decide : (1 : Rational) ≤ 2)
              have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hA cm.2.1.le
              have hl : (2 * Mmax + 1) * delta = Mmax * (2 * delta) + delta := by ring1
              rw [hl] at hm; exact hm
            exact lt_of_le_of_lt ((htri.trans (Arithmetic.add_le_add_direct h1 h2)).trans hle) hDeltaSmall
          exact contradict_of_out_gap hm1 hdist
            (out_of_center_gap bc c hq0 hq1 kEnd (pw.depthAt ⟨1, by omega0⟩)
              (bc.laws.sample_mem kEnd (bc.perm r)) hgMinLe)
        · have hm2 : (bc.gapInterval (pw.depthAt ⟨2, by omega0⟩) c).lower < (iterPoly P 2).eval y ∧
              (iterPoly P 2).eval y < (bc.gapInterval (pw.depthAt ⟨2, by omega0⟩) c).upper := by
            have hbox := pw.mapsIntoBox y hy ⟨2, by omega0⟩
            have hint := (pw.imgBox_interior ⟨2, by omega0⟩).contains_strict hbox
            rw [hW2] at hint
            exact hint
          have hdist : absDiff ((iterPoly P 2).eval y) (bc.sample kEnd (bc.perm (bc.perm r))) < gMin := by
            have htri := absDiff_triangle ((iterPoly P 2).eval y)
              ((iterPoly P 2).eval (bc.sample kEnd r)) (bc.sample kEnd (bc.perm (bc.perm r)))
            have h1 : absDiff ((iterPoly P 2).eval y) ((iterPoly P 2).eval (bc.sample kEnd r)) ≤ Mmax * (2 * delta) :=
              ((absDiff_eval_le (iterPoly P 2) bc.hull hyHull hsHull).trans
                (Arithmetic.mul_le_mul_of_nonneg_left_direct hnear
                  (lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM2ge1).le)).trans
                (Arithmetic.mul_le_mul_of_nonneg_right_direct hM2le (Arithmetic.mul_pos_direct (by decide) cm.2.1).le)
            have h2 : absDiff ((iterPoly P 2).eval (bc.sample kEnd r)) (bc.sample kEnd (bc.perm (bc.perm r))) ≤
                (Mmax + 1) * delta := by
              have hP2 : (iterPoly P 2).eval (bc.sample kEnd r) = P.eval (P.eval (bc.sample kEnd r)) := by
                rw [eval_iterPoly]; rfl
              rw [hP2]
              have hPsB : B.Contains (P.eval (bc.sample kEnd r)) := by
                have hm := evaluate_contains P bc.hull hsHull
                exact ⟨(Basic.min_le_right _ _).trans hm.1, hm.2.trans (Basic.le_max_right _ _)⟩
              have hPmB : B.Contains (bc.sample kEnd (bc.perm r)) := by
                have r1 := bc.level_refines_hull kEnd (bc.perm r)
                have m1 := bc.laws.sample_mem kEnd (bc.perm r)
                exact ⟨(Basic.min_le_left _ _).trans (r1.1.trans m1.1),
                       (m1.2.trans r1.2).trans (Basic.le_max_left _ _)⟩
              have ht2 := absDiff_triangle
                (P.eval (P.eval (bc.sample kEnd r)))
                (P.eval (bc.sample kEnd (bc.perm r)))
                (bc.sample kEnd (bc.perm (bc.perm r)))
              have hA : absDiff (P.eval (P.eval (bc.sample kEnd r))) (P.eval (bc.sample kEnd (bc.perm r))) ≤
                  Mmax * delta :=
                ((absDiff_eval_le P B hPsB hPmB).trans
                  (Arithmetic.mul_le_mul_of_nonneg_left_direct
                    ((bc.laws.sample_step kEnd r).trans hkEndErr.le)
                    (lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1ge1).le)).trans
                  (Arithmetic.mul_le_mul_of_nonneg_right_direct hM1le cm.2.1.le)
              have hB : absDiff (P.eval (bc.sample kEnd (bc.perm r))) (bc.sample kEnd (bc.perm (bc.perm r))) ≤ delta :=
                (bc.laws.sample_step kEnd (bc.perm r)).trans hkEndErr.le
              have hs := ht2.trans (Arithmetic.add_le_add_direct hA hB)
              have hr : Mmax * delta + delta = (Mmax + 1) * delta := by ring1
              rw [hr] at hs; exact hs
            have hle : Mmax * (2 * delta) + (Mmax + 1) * delta ≤ (4 * Mmax + 2) * delta := by
              have hA : 3 * Mmax + 1 ≤ 4 * Mmax + 2 :=
                Arithmetic.add_le_add_direct
                  (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (3 : Rational) ≤ 4) hMmaxPos.le)
                  (by decide : (1 : Rational) ≤ 2)
              have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hA cm.2.1.le
              have hl : (3 * Mmax + 1) * delta = Mmax * (2 * delta) + (Mmax + 1) * delta := by ring1
              rw [hl] at hm; exact hm
            exact lt_of_le_of_lt ((htri.trans (Arithmetic.add_le_add_direct h1 h2)).trans hle) hDeltaSmall
          exact contradict_of_out_gap hm2 hdist
            (out_of_center_gap bc c hq0 hq1 kEnd (pw.depthAt ⟨2, by omega0⟩)
              (bc.laws.sample_mem kEnd (bc.perm (bc.perm r))) hgMinLe)
      have hSubLoGt : G.lower - delta < pw.sub.lower := by
        have h1 : (bc.level kEnd vn.castSucc).lower ≤
            (bc.level (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) (w.vert ⟨0, Nat.zero_lt_succ n⟩).castSucc).upper := by
          dsimp only [vn]; rw [← hClosed]; exact level_lower_le_upper_any bc kEnd (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) _
        have h2 : (bc.level kEnd vn.castSucc).upper - delta < (bc.level kEnd vn.castSucc).lower := by
          have hw := hkEndW vn.castSucc; unfold Interval.Bounds.width at hw
          have h := Arithmetic.add_lt_add_right_direct hw ((bc.level kEnd vn.castSucc).lower - delta)
          have hl : (bc.level kEnd vn.castSucc).upper - (bc.level kEnd vn.castSucc).lower +
              ((bc.level kEnd vn.castSucc).lower - delta) = (bc.level kEnd vn.castSucc).upper - delta := by ring1
          have hr : delta + ((bc.level kEnd vn.castSucc).lower - delta) = (bc.level kEnd vn.castSucc).lower := by ring1
          rw [hl, hr] at h; exact h
        exact (lt_of_lt_of_le h2 h1).trans pw.interior.1
      have hSubHiLt : pw.sub.upper < G.upper + delta := by
        have h1 : (bc.level (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) (w.vert ⟨0, Nat.zero_lt_succ n⟩).succ).lower ≤
            (bc.level kEnd vn.succ).upper := by
          dsimp only [vn]; rw [← hClosed]; exact level_lower_le_upper_any bc (pw.depthAt ⟨0, Nat.zero_lt_succ n⟩) kEnd _
        have h2 : (bc.level kEnd vn.succ).upper < (bc.level kEnd vn.succ).lower + delta := by
          have hw := hkEndW vn.succ; unfold Interval.Bounds.width at hw
          have h := Arithmetic.add_lt_add_right_direct hw (bc.level kEnd vn.succ).lower
          have hl : (bc.level kEnd vn.succ).upper - (bc.level kEnd vn.succ).lower + (bc.level kEnd vn.succ).lower =
              (bc.level kEnd vn.succ).upper := by ring1
          have hr : delta + (bc.level kEnd vn.succ).lower = (bc.level kEnd vn.succ).lower + delta := by ring1
          rw [hl, hr] at h; exact h
        exact pw.interior.2.2.trans (lt_of_le_of_lt h1 h2)
      have hLoGe : G.lower + delta ≤ pw.sub.lower := by
        by_cases hge : G.lower + delta ≤ pw.sub.lower
        · exact hge
        · exfalso
          have hlt : pw.sub.lower < G.lower + delta := lt_of_not_ge hge
          apply hNotNear pw.sub.lower ⟨le_rfl, pw.sub.valid⟩ c.castSucc (Or.inl rfl)
          have htri := absDiff_triangle pw.sub.lower G.lower (bc.sample kEnd c.castSucc)
          have h1 : absDiff pw.sub.lower G.lower ≤ delta := by
            apply absDiff_le_of_bounds
            · exact (sub_lt_of_lt_add hlt).le
            · have h := Arithmetic.add_lt_add_right_direct hSubLoGt (delta - pw.sub.lower)
              have hl : G.lower - delta + (delta - pw.sub.lower) = G.lower - pw.sub.lower := by ring1
              have hr : pw.sub.lower + (delta - pw.sub.lower) = delta := by ring1
              rw [hl, hr] at h; exact h.le
          have h2 : absDiff G.lower (bc.sample kEnd c.castSucc) ≤ delta := by
            have heqG : G.lower = (bc.level kEnd c.castSucc).upper := by
              change (bc.level kEnd vn.castSucc).upper = _; rw [hvnC]
            rw [heqG]
            exact (absDiff_le_width ⟨(bc.level kEnd c.castSucc).valid, le_rfl⟩
              (bc.laws.sample_mem kEnd c.castSucc)).trans (hkEndW c.castSucc).le
          have hsum := htri.trans (Arithmetic.add_le_add_direct h1 h2)
          have hr : delta + delta = 2 * delta := by ring1
          rw [hr] at hsum; exact hsum
      have hHiLe : pw.sub.upper ≤ G.upper - delta := by
        by_cases hle : pw.sub.upper ≤ G.upper - delta
        · exact hle
        · exfalso
          have hgt : G.upper - delta < pw.sub.upper := lt_of_not_ge hle
          apply hNotNear pw.sub.upper ⟨pw.sub.valid, le_rfl⟩ c.succ (Or.inr rfl)
          have htri := absDiff_triangle pw.sub.upper G.upper (bc.sample kEnd c.succ)
          have h1 : absDiff pw.sub.upper G.upper ≤ delta := by
            apply absDiff_le_of_bounds
            · exact (sub_lt_of_lt_add hSubHiLt).le
            · have h := Arithmetic.add_lt_add_right_direct hgt (delta - pw.sub.upper)
              have hl : G.upper - delta + (delta - pw.sub.upper) = G.upper - pw.sub.upper := by ring1
              have hr : pw.sub.upper + (delta - pw.sub.upper) = delta := by ring1
              rw [hl, hr] at h; exact h.le
          have h2 : absDiff G.upper (bc.sample kEnd c.succ) ≤ delta := by
            have heqG : G.upper = (bc.level kEnd c.succ).lower := by
              change (bc.level kEnd vn.succ).lower = _; rw [hvnC]
            rw [heqG]
            exact (absDiff_le_width ⟨le_rfl, (bc.level kEnd c.succ).valid⟩
              (bc.laws.sample_mem kEnd c.succ)).trans (hkEndW c.succ).le
          have hsum := htri.trans (Arithmetic.add_le_add_direct h1 h2)
          have hr : delta + delta = 2 * delta := by ring1
          rw [hr] at hsum; exact hsum
      let closed : ClosedGraphCycle bc w :=
        ⟨pw.depthAt, pw.imgBox, pw.imgBox_interior, pw.sub, hSubHull,
         .up
           (by
             rw [eval_returnPoly]
             have h := Arithmetic.add_le_add_right_direct (hCovInc.1.trans hLoGe) (-pw.sub.lower)
             have hl : (iterPoly P n).eval pw.sub.lower + -pw.sub.lower =
                 (iterPoly P n).eval pw.sub.lower - pw.sub.lower := by ring1
             have hr : pw.sub.lower + -pw.sub.lower = 0 := by ring1
             rw [hl, hr] at h; exact h)
           (by
             rw [eval_returnPoly]
             exact Arithmetic.sub_nonneg_direct (hHiLe.trans hCovInc.2)),
         pw.mapsIntoBox⟩
      exact flooredOfClosedGraphCycle hnPos closed hSep

/-- Scan downward in `{0, …, c - 1}` for an index `a` with `a + 1 ≤ f a` and `f (a + 1) ≤ a`. -/
private def scanLeftCenter (f : Nat → Nat) (c : Nat) (h0 : 0 < f 0) :
    (k : Nat) → k < c → f (k + 1) ≤ k → (∀ u ≤ c, f u ≠ u) →
    { a : Nat // a < c ∧ a + 1 ≤ f a ∧ f (a + 1) ≤ a }
  | 0, hk, hNext, _ => ⟨0, hk, by omega0, hNext⟩
  | k + 1, hk, hNext, hNoFix =>
      if hGt : k + 1 < f (k + 1) then
        ⟨k + 1, hk, by omega0, hNext⟩
      else
        have hNe := hNoFix (k + 1) (by omega0)
        scanLeftCenter f c h0 k (by omega0) (by omega0) hNoFix

set_option genInjectivity false in
/-- Output of discrete upward crossing search on a permutation. -/
private structure CrossUpResult {k : Nat} (perm : Fin k → Fin k) (a u d : Nat) (hu : u + d < k) where
  idx : Nat
  geU : u ≤ idx
  ltEnd : idx < u + d
  loLe : (perm ⟨idx, by omega0⟩).val ≤ a
  hiGe : a + 1 ≤ (perm ⟨idx + 1, by omega0⟩).val

/-- Discrete upward crossing search on a permutation `perm : Fin k → Fin k`. -/
private def findCrossUp {k : Nat} (perm : Fin k → Fin k) (a : Nat) :
    (d u : Nat) → (hu : u + d < k) →
    (perm ⟨u, by omega0⟩).val ≤ a → a + 1 ≤ (perm ⟨u + d, hu⟩).val →
    CrossUpResult perm a u d hu
  | 0, u, hu, hLo, hHi => by
      have hEq : (⟨u + 0, hu⟩ : Fin k) = ⟨u, by omega0⟩ := Fin.ext (Nat.add_zero u)
      rw [hEq] at hHi
      exact False.elim (by omega0)
  | d + 1, u, hu, hLo, hHi =>
      if hMid : (perm ⟨u + 1, by omega0⟩).val ≤ a then
        let res := findCrossUp perm a d (u + 1) (by omega0) hMid (by
          have hEq : (⟨(u + 1) + d, by omega0⟩ : Fin k) = ⟨u + (d + 1), hu⟩ :=
            Fin.ext (by change (u + 1) + d = u + (d + 1); omega0)
          rw [hEq]; exact hHi)
        ⟨res.idx, by have := res.geU; omega0, by have := res.ltEnd; omega0, res.loLe, res.hiGe⟩
      else
        ⟨u, Nat.le_refl u, by omega0, hLo, by omega0⟩

set_option genInjectivity false in
/-- Output of discrete downward crossing search on a permutation. -/
private structure CrossDownResult {k : Nat} (perm : Fin k → Fin k) (a u d : Nat) (hu : u + d < k) where
  idx : Nat
  geU : u ≤ idx
  ltEnd : idx < u + d
  hiGe : a + 1 ≤ (perm ⟨idx, by omega0⟩).val
  loLe : (perm ⟨idx + 1, by omega0⟩).val ≤ a

/-- Discrete downward crossing search on a permutation `perm : Fin k → Fin k`. -/
private def findCrossDown {k : Nat} (perm : Fin k → Fin k) (a : Nat) :
    (d u : Nat) → (hu : u + d < k) →
    a + 1 ≤ (perm ⟨u, by omega0⟩).val → (perm ⟨u + d, hu⟩).val ≤ a →
    CrossDownResult perm a u d hu
  | 0, u, hu, hHi, hLo => by
      have hEq : (⟨u + 0, hu⟩ : Fin k) = ⟨u, by omega0⟩ := Fin.ext (Nat.add_zero u)
      rw [hEq] at hLo
      exact False.elim (by omega0)
  | d + 1, u, hu, hHi, hLo =>
      if hMid : a + 1 ≤ (perm ⟨u + 1, by omega0⟩).val then
        let res := findCrossDown perm a d (u + 1) (by omega0) hMid (by
          have hEq : (⟨(u + 1) + d, by omega0⟩ : Fin k) = ⟨u + (d + 1), hu⟩ :=
            Fin.ext (by change (u + 1) + d = u + (d + 1); omega0)
          rw [hEq]; exact hLo)
        ⟨res.idx, by have := res.geU; omega0, by have := res.ltEnd; omega0, res.hiGe, res.loLe⟩
      else
        ⟨u, Nat.le_refl u, by omega0, hHi, by omega0⟩

/-- For a clean `Left ↔ Right` swapping even `RatBracketCycle P (2 * m')` (`m' ≥ 2`),
construct a `FlooredPeriodicBracket P 2` directly via a 2-cycle `a → v → a` in `permAdj bc.perm`. -/
def realizePeriodTwoOfCleanSwap {P : CoordinatePolynomial} {m' : Nat} (hm'2 : 2 ≤ m')
    (bc : RatBracketCycle P (2 * m'))
    (hLtoR : ∀ r : Fin ((2 * m' - 1) + 1), r.val < m' → m' ≤ (bc.perm r).val)
    (hRtoL : ∀ r : Fin ((2 * m' - 1) + 1), m' ≤ r.val → (bc.perm r).val < m') :
    FlooredPeriodicBracket P 2 := by
  let cVal := m' - 1
  have hcPos : 1 ≤ cVal := by omega0
  let fSq : Nat → Nat := fun u =>
    if h : u < (2 * m' - 1) + 1 then (bc.perm (bc.perm ⟨u, h⟩)).val else 0
  have hSqNoFix : ∀ u ≤ cVal, fSq u ≠ u := fun u hu hEq => by
    dsimp only [fSq] at hEq
    rw [dite_eq_left (by omega0)] at hEq
    exact bc.perm_iterate_ne ⟨u, by omega0⟩ 2 (by decide) (by omega0) (Fin.ext hEq)
  have hSq0 : 0 < fSq 0 := by
    have hNe := hSqNoFix 0 (Nat.zero_le cVal); omega0
  have hSqC : fSq cVal ≤ cVal - 1 := by
    have hLe : fSq cVal ≤ cVal := by
      dsimp only [fSq]; rw [dite_eq_left (by omega0)]
      have h1 := hLtoR ⟨cVal, by omega0⟩ (by change cVal < m'; omega0)
      have h2 := hRtoL (bc.perm ⟨cVal, by omega0⟩) h1
      omega0
    have hNe := hSqNoFix cVal (Nat.le_refl _); omega0
  have hSqLast : fSq ((cVal - 1) + 1) ≤ cVal - 1 := by
    have hEq : (cVal - 1) + 1 = cVal := by omega0
    rw [hEq]; exact hSqC
  let ⟨a, haLt, haUp, haDown⟩ := scanLeftCenter fSq cVal hSq0 (cVal - 1) (by omega0) hSqLast hSqNoFix
  let rA : Fin ((2 * m' - 1) + 1) := ⟨a, by omega0⟩
  let rA1 : Fin ((2 * m' - 1) + 1) := ⟨a + 1, by omega0⟩
  let b1 := bc.perm rA
  let b2 := bc.perm rA1
  have hb1Ge : m' ≤ b1.val := hLtoR rA (by change a < m'; omega0)
  have hb2Ge : m' ≤ b2.val := hLtoR rA1 (by change a + 1 < m'; omega0)
  have hbNeVal : b1.val ≠ b2.val := fun h => by
    have hR := bc.perm_inj _ _ (Fin.ext h)
    have hV : a = a + 1 := congrArg Fin.val hR
    omega0
  have hPb1Ge : a + 1 ≤ (bc.perm b1).val := by
    dsimp only [fSq] at haUp; rw [dite_eq_left (by omega0)] at haUp; exact haUp
  have hPb2Le : (bc.perm b2).val ≤ a := by
    dsimp only [fSq] at haDown; rw [dite_eq_left (by omega0)] at haDown; exact haDown
  let loR := if b1.val < b2.val then b1 else b2
  let hiR := if b1.val < b2.val then b2 else b1
  have hLoLtHi : loR.val < hiR.val := by dsimp only [loR, hiR]; split <;> omega0
  have hA1LtLo : rA1.val < loR.val := by
    change a + 1 < loR.val; dsimp only [loR]; split <;> omega0
  let vFin : { v : Fin (2 * m' - 1) // loR.val ≤ v.val ∧ v.val < hiR.val ∧
      permAdj bc.perm v ⟨a, by omega0⟩ = true } := by
    by_cases hOrd : b1.val < b2.val
    · have hLoEq : loR.val = b1.val := congrArg Fin.val (ite_eq_left hOrd)
      have hHiEq : hiR.val = b2.val := congrArg Fin.val (ite_eq_left hOrd)
      have hsum : loR.val + (hiR.val - loR.val) = hiR.val := by omega0
      let res := findCrossDown bc.perm a (hiR.val - loR.val) loR.val (by have := hiR.isLt; omega0)
        (by
          have hE : (⟨loR.val, by have := loR.isLt; omega0⟩ : Fin ((2 * m' - 1) + 1)) = b1 :=
            Fin.ext hLoEq
          rw [hE]; exact hPb1Ge)
        (by
          have hE : (⟨loR.val + (hiR.val - loR.val), by have := hiR.isLt; omega0⟩ : Fin ((2 * m' - 1) + 1)) = b2 :=
            Fin.ext (by change loR.val + (hiR.val - loR.val) = b2.val; omega0)
          rw [hE]; exact hPb2Le)
      refine ⟨⟨res.idx, by have := res.ltEnd; have := hiR.isLt; omega0⟩,
        res.geU, by change res.idx < hiR.val; have := res.ltEnd; omega0, ?_⟩
      exact Purelib.Dynamics.Interval.Sharkovsky.permAdj_of_bounds bc.perm (Or.inr ⟨res.loLe, res.hiGe⟩)
    · have hLoEq : loR.val = b2.val := congrArg Fin.val (ite_eq_right hOrd)
      have hHiEq : hiR.val = b1.val := congrArg Fin.val (ite_eq_right hOrd)
      have hsum : loR.val + (hiR.val - loR.val) = hiR.val := by omega0
      let res := findCrossUp bc.perm a (hiR.val - loR.val) loR.val (by have := hiR.isLt; omega0)
        (by
          have hE : (⟨loR.val, by have := loR.isLt; omega0⟩ : Fin ((2 * m' - 1) + 1)) = b2 :=
            Fin.ext hLoEq
          rw [hE]; exact hPb2Le)
        (by
          have hE : (⟨loR.val + (hiR.val - loR.val), by have := hiR.isLt; omega0⟩ : Fin ((2 * m' - 1) + 1)) = b1 :=
            Fin.ext (by change loR.val + (hiR.val - loR.val) = b1.val; omega0)
          rw [hE]; exact hPb1Ge)
      refine ⟨⟨res.idx, by have := res.ltEnd; have := hiR.isLt; omega0⟩,
        res.geU, by change res.idx < hiR.val; have := res.ltEnd; omega0, ?_⟩
      exact Purelib.Dynamics.Interval.Sharkovsky.permAdj_of_bounds bc.perm (Or.inl ⟨res.loLe, res.hiGe⟩)
  let aFin : Fin (2 * m' - 1) := ⟨a, by omega0⟩
  let v := vFin.1
  have hvLo : loR.val ≤ v.val := vFin.2.1
  have hvHi : v.val < hiR.val := vFin.2.2.1
  have hAdjAV : permAdj bc.perm aFin v = true := by
    by_cases hOrd : b1.val < b2.val
    · have hLoEq : loR.val = b1.val := congrArg Fin.val (ite_eq_left hOrd)
      have hHiEq : hiR.val = b2.val := congrArg Fin.val (ite_eq_left hOrd)
      exact Purelib.Dynamics.Interval.Sharkovsky.permAdj_of_bounds bc.perm
        (Or.inl ⟨by change b1.val ≤ v.val; omega0,
                 by change v.val + 1 ≤ b2.val; omega0⟩)
    · have hLoEq : loR.val = b2.val := congrArg Fin.val (ite_eq_right hOrd)
      have hHiEq : hiR.val = b1.val := congrArg Fin.val (ite_eq_right hOrd)
      exact Purelib.Dynamics.Interval.Sharkovsky.permAdj_of_bounds bc.perm
        (Or.inr ⟨by change b2.val ≤ v.val; omega0,
                 by change v.val + 1 ≤ b1.val; omega0⟩)
  let w2 : GraphWalk bc 2 :=
    { vert := fun s => if s.val = 1 then v else aFin
      stepAdj := fun s hs => by
        by_cases h0 : s = 0
        · subst h0; exact hAdjAV
        · have h1 : s = 1 := by omega0
          subst h1; exact vFin.2.2.2 }
  exact closeShortCycle (by decide : 0 < 2) (by omega0 : 2 < 2 * m') bc w2 rfl
    (fun d hd1 hd2 => by
      have hd : d = 1 := by omega0
      subst hd
      refine ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), rfl, ?_⟩
      intro hEq
      have hV : a = vFin.1.val := congrArg Fin.val hEq
      have h1 := vFin.2.1
      have h2 := hA1LtLo
      change a + 1 < loR.val at h2
      omega0)

end Purelib.Dynamics.Rational.WalkClose
end
