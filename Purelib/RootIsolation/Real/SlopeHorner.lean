module

public import Purelib.Data.Rat.Interval.SignBracket
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Slope-Horner interval enclosures and real-axis isolation

Computes exact rational value and divided-difference slope enclosures for a
dense rational polynomial over rational intervals using Horner's recurrence.
Monotonicity and zero-exclusion certificates follow directly from the finite
algebraic identity `p(x) - p(y) = (x - y) * s`, without calculus or 2D
elimination.
-/

public section

namespace Purelib.RootIsolation.Real.SlopeHorner

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.SignBracket (Bracket)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

private theorem min_self_rat (a : Rational) : min a a = a :=
  Fraction.Order.Basic.le_antisymm _ _ (Fraction.Order.Basic.min_le_left a a)
    (Fraction.Order.Basic.le_min le_rfl le_rfl)

private theorem max_self_rat (a : Rational) : max a a = a :=
  Fraction.Order.Basic.le_antisymm _ _ (Fraction.Order.Basic.max_le le_rfl le_rfl)
    (Fraction.Order.Basic.le_max_left a a)

private theorem mul_le_mul_of_nonpos_right_rat {a b c : Rational} (hab : a ≤ b) (hc : c ≤ 0) :
    b * c ≤ a * c := by
  have hNeg : 0 ≤ -c := by
    have h := neg_le_neg_direct hc
    have e : -(0 : Rational) = 0 := by decide
    rwa [e] at h
  have h1 := mul_le_mul_of_nonneg_right_direct hab hNeg
  have h2 := neg_le_neg_direct h1
  have e1 : -(b * -c) = b * c := by ring1
  have e2 : -(a * -c) = a * c := by ring1
  rwa [e1, e2] at h2

private theorem mul_le_mul_of_nonpos_left_rat {a b c : Rational} (hab : a ≤ b) (hc : c ≤ 0) :
    c * b ≤ c * a := by
  have h := mul_le_mul_of_nonpos_right_rat hab hc
  have e1 : b * c = c * b := by ring1
  have e2 : a * c = c * a := by ring1
  rwa [e1, e2] at h

/-- Exact singleton rational interval `[a, a]`. -/
@[expose] def pointInterval (a : Rational) : Bounds :=
  ⟨a, a, le_rfl⟩

/-- Every rational number belongs to its singleton interval. -/
theorem mem_pointInterval (a : Rational) : (pointInterval a).Contains a :=
  ⟨le_rfl, le_rfl⟩

/-- Exact rational interval addition. -/
@[expose] def ivAdd (a b : Bounds) : Bounds :=
  ⟨a.lower + b.lower, a.upper + b.upper, add_le_add_direct a.valid b.valid⟩

/-- Interval addition encloses the sum of any two enclosed points. -/
theorem ivAdd_contains {a b : Bounds} {x y : Rational}
    (hx : a.Contains x) (hy : b.Contains y) :
    (ivAdd a b).Contains (x + y) :=
  ⟨add_le_add_direct hx.1 hy.1, add_le_add_direct hx.2 hy.2⟩

/-- Product of two rational numbers bounded by the four endpoint products. -/
private theorem mul_bounds_four {aL aU bL bU x y : Rational}
    (hxL : aL ≤ x) (hxU : x ≤ aU) (hyL : bL ≤ y) (hyU : y ≤ bU) :
    min (min (aL * bL) (aL * bU)) (min (aU * bL) (aU * bU)) ≤ x * y ∧
    x * y ≤ max (max (aL * bL) (aL * bU)) (max (aU * bL) (aU * bU)) := by
  have step1 (u : Rational) (huL : aL ≤ u) (huU : u ≤ aU) (v : Rational) :
      min (aL * v) (aU * v) ≤ u * v ∧ u * v ≤ max (aL * v) (aU * v) := by
    if hv : 0 ≤ v then
      exact ⟨(Fraction.Order.Basic.min_le_left _ _).trans (mul_le_mul_of_nonneg_right_direct huL hv),
        (mul_le_mul_of_nonneg_right_direct huU hv).trans (Fraction.Order.Basic.le_max_right _ _)⟩
    else
      have hvNeg : v ≤ 0 := (lt_of_not_ge_direct hv).le
      have h1 : u * v ≤ aL * v := mul_le_mul_of_nonpos_right_rat huL hvNeg
      have h2 : aU * v ≤ u * v := mul_le_mul_of_nonpos_right_rat huU hvNeg
      exact ⟨(Fraction.Order.Basic.min_le_right _ _).trans h2,
        h1.trans (Fraction.Order.Basic.le_max_left _ _)⟩
  have step2 (u vL vU w : Rational) (hwL : vL ≤ w) (hwU : w ≤ vU) :
      min (u * vL) (u * vU) ≤ u * w ∧ u * w ≤ max (u * vL) (u * vU) := by
    if hu : 0 ≤ u then
      exact ⟨(Fraction.Order.Basic.min_le_left _ _).trans (mul_le_mul_of_nonneg_left_direct hwL hu),
        (mul_le_mul_of_nonneg_left_direct hwU hu).trans (Fraction.Order.Basic.le_max_right _ _)⟩
    else
      have huNeg : u ≤ 0 := (lt_of_not_ge_direct hu).le
      have h1 : u * w ≤ u * vL := mul_le_mul_of_nonpos_left_rat hwL huNeg
      have h2 : u * vU ≤ u * w := mul_le_mul_of_nonpos_left_rat hwU huNeg
      exact ⟨(Fraction.Order.Basic.min_le_right _ _).trans h2,
        h1.trans (Fraction.Order.Basic.le_max_left _ _)⟩
  have sx := step1 x hxL hxU y
  have sL := step2 aL bL bU y hyL hyU
  have sU := step2 aU bL bU y hyL hyU
  constructor
  · have lowL : min (min (aL * bL) (aL * bU)) (min (aU * bL) (aU * bU)) ≤ aL * y :=
      (Fraction.Order.Basic.min_le_left _ _).trans sL.1
    have lowU : min (min (aL * bL) (aL * bU)) (min (aU * bL) (aU * bU)) ≤ aU * y :=
      (Fraction.Order.Basic.min_le_right _ _).trans sU.1
    exact (Fraction.Order.Basic.le_min lowL lowU).trans sx.1
  · have hiL : aL * y ≤ max (max (aL * bL) (aL * bU)) (max (aU * bL) (aU * bU)) :=
      sL.2.trans (Fraction.Order.Basic.le_max_left _ _)
    have hiU : aU * y ≤ max (max (aL * bL) (aL * bU)) (max (aU * bL) (aU * bU)) :=
      sU.2.trans (Fraction.Order.Basic.le_max_right _ _)
    exact sx.2.trans (Fraction.Order.Basic.max_le hiL hiU)

/-- Exact rational interval multiplication. -/
@[expose] def ivMul (a b : Bounds) : Bounds :=
  let p1 := a.lower * b.lower
  let p2 := a.lower * b.upper
  let p3 := a.upper * b.lower
  let p4 := a.upper * b.upper
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  ⟨lo, hi,
    (Fraction.Order.Basic.min_le_left _ _).trans
      ((Fraction.Order.Basic.min_le_left _ _).trans
        ((Fraction.Order.Basic.le_max_left _ _).trans (Fraction.Order.Basic.le_max_left _ _)))⟩

/-- Interval multiplication encloses the product of any two enclosed points. -/
theorem ivMul_contains {a b : Bounds} {x y : Rational}
    (hx : a.Contains x) (hy : b.Contains y) :
    (ivMul a b).Contains (x * y) :=
  mul_bounds_four hx.1 hx.2 hy.1 hy.2

/-- Exact rational Horner evaluation and divided-difference slope step on a descending coefficient list. -/
private def slopeFoldAux (X Y : Bounds) :
    List Rational → Bounds × Bounds → Bounds × Bounds
  | [], state => state
  | c :: rest, (acc, slope) =>
    let slope' := ivAdd (ivMul slope X) acc
    let acc' := ivAdd (ivMul acc Y) (pointInterval c)
    slopeFoldAux X Y rest (acc', slope')

/-- Exact scalar divided-difference recurrence matching `slopeFoldAux`. -/
private def exactSlopeAux (x y : Rational) :
    List Rational → Rational × Rational → Rational × Rational
  | [], state => state
  | c :: rest, (accY, s) =>
    exactSlopeAux x y rest (accY * y + c, s * x + accY)

/-- Exact algebraic identity: `foldl horner x - foldl horner y = (x - y) * exactSlope`. -/
private theorem exactSlopeAux_spec (x y : Rational) :
    ∀ (cs : List Rational) (accX accY s : Rational),
      accX - accY = (x - y) * s →
      (exactSlopeAux x y cs (accY, s)).1 = cs.foldl (fun a c => a * y + c) accY ∧
      cs.foldl (fun a c => a * x + c) accX - cs.foldl (fun a c => a * y + c) accY =
        (x - y) * (exactSlopeAux x y cs (accY, s)).2
  | [], accX, accY, s, h => ⟨rfl, h⟩
  | c :: rest, accX, accY, s, h => by
    have step : (accX * x + c) - (accY * y + c) = (x - y) * (s * x + accY) := by
      calc (accX * x + c) - (accY * y + c)
          = (accX - accY) * x + accY * (x - y) := by ring1
        _ = (x - y) * s * x + accY * (x - y) := by rw [h]
        _ = (x - y) * (s * x + accY) := by ring1
    exact exactSlopeAux_spec x y rest (accX * x + c) (accY * y + c) (s * x + accY) step

/-- Interval inclusion invariant for `slopeFoldAux` against `exactSlopeAux`. -/
private theorem slopeFoldAux_contains {X Y : Bounds} {x y : Rational}
    (hx : X.Contains x) (hy : Y.Contains y) :
    ∀ (cs : List Rational) (accI slopeI : Bounds) (accY s : Rational),
      accI.Contains accY → slopeI.Contains s →
      (slopeFoldAux X Y cs (accI, slopeI)).1.Contains (exactSlopeAux x y cs (accY, s)).1 ∧
      (slopeFoldAux X Y cs (accI, slopeI)).2.Contains (exactSlopeAux x y cs (accY, s)).2
  | [], _, _, _, _, hAcc, hSlope => ⟨hAcc, hSlope⟩
  | c :: rest, accI, slopeI, accY, s, hAcc, hSlope =>
    slopeFoldAux_contains hx hy rest
      (ivAdd (ivMul accI Y) (pointInterval c))
      (ivAdd (ivMul slopeI X) accI)
      (accY * y + c) (s * x + accY)
      (ivAdd_contains (ivMul_contains hAcc hy) (mem_pointInterval c))
      (ivAdd_contains (ivMul_contains hSlope hx) hAcc)

/-- Compute `(valY, slopeXY)` where `p(y) ∈ valY` and `p(x) - p(y) = (x - y) * s` with `s ∈ slopeXY`. -/
def slopeHorner (p : CoordinatePolynomial) (X Y : Bounds) : Bounds × Bounds :=
  slopeFoldAux X Y p.coeffs (pointInterval 0, pointInterval 0)

/-- Exact slope-Horner enclosure theorem for all `x ∈ X` and `y ∈ Y`. -/
theorem slopeHorner_spec (p : CoordinatePolynomial) {X Y : Bounds} {x y : Rational}
    (hx : X.Contains x) (hy : Y.Contains y) :
    (slopeHorner p X Y).1.Contains (p.eval y) ∧
    ∃ s : Rational, (slopeHorner p X Y).2.Contains s ∧ p.eval x - p.eval y = (x - y) * s := by
  have hExact := exactSlopeAux_spec x y p.coeffs 0 0 0 (by ring1)
  have hCont := slopeFoldAux_contains hx hy p.coeffs (pointInterval 0) (pointInterval 0) 0 0
    (mem_pointInterval 0) (mem_pointInterval 0)
  have hVal : (slopeHorner p X Y).1.Contains (p.eval y) := by
    have h1 := hCont.1
    rw [hExact.1] at h1
    exact h1
  refine ⟨hVal, (exactSlopeAux x y p.coeffs (0, 0)).2, hCont.2, hExact.2⟩

/-- Centered value enclosure of `p` on `I` using `p(m) + slope(I, m) * (x - m)`. -/
def centeredEnclosure (p : CoordinatePolynomial) (I : Bounds) : Bounds :=
  let m := (I.lower + I.upper) / 2
  let r := (I.upper - I.lower) / 2
  let res := slopeHorner p I (pointInterval m)
  let sMax := max (max res.2.upper (-res.2.lower)) 0
  let rad := sMax * r
  let pm := res.1.lower
  have radNonneg : 0 ≤ rad := by
    have sNonneg : 0 ≤ sMax := Fraction.Order.Basic.le_max_right _ _
    have rNonneg : 0 ≤ r := by
      have wNonneg : 0 ≤ I.upper - I.lower := by
        have h := sub_le_sub_right_direct I.valid I.lower
        have e : I.lower - I.lower = 0 := by ring1
        rwa [e] at h
      exact Fraction.Order.Field.div_nonneg_direct wNonneg (by decide : (0 : Rational) ≤ 2)
    exact mul_nonneg_direct sNonneg rNonneg
  ⟨pm - rad, pm + rad, by
    have h1 := sub_le_sub_left_direct radNonneg pm
    have h2 := add_le_add_direct (le_refl pm) radNonneg
    have e1 : pm - 0 = pm := by ring1
    have e2 : pm + 0 = pm := by ring1
    rw [e1] at h1
    rw [e2] at h2
    exact h1.trans h2⟩

/-- Midpoint belongs to its closed interval. -/
theorem midpoint_mem (I : Bounds) : I.Contains ((I.lower + I.upper) / 2) := by
  have twoPos : (0 : Rational) < 2 := by decide
  constructor
  · apply (Fraction.Order.Field.le_div_iff_pos twoPos).mpr
    have h := add_le_add_direct (le_refl I.lower) I.valid
    have e : I.lower * 2 = I.lower + I.lower := by ring1
    rwa [e]
  · apply (Fraction.Order.Field.div_le_iff_pos twoPos).mpr
    have h := add_le_add_direct I.valid (le_refl I.upper)
    have e : I.upper * 2 = I.upper + I.upper := by ring1
    rwa [e]

/-- Every point `x ∈ I` has `|x - m| ≤ (I.upper - I.lower) / 2`. -/
private theorem abs_sub_midpoint_le {I : Bounds} {x : Rational} (hx : I.Contains x) :
    -((I.upper - I.lower) / 2) ≤ x - (I.lower + I.upper) / 2 ∧
    x - (I.lower + I.upper) / 2 ≤ (I.upper - I.lower) / 2 := by
  have eLow : I.lower - (I.lower + I.upper) / 2 = -((I.upper - I.lower) / 2) := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have h2 : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
    calc I.lower - (I.lower + I.upper) * (2 : Rational)⁻¹
        = I.lower * (1 - (2 : Rational)⁻¹) - I.upper * (2 : Rational)⁻¹ := by ring1
      _ = I.lower * (2 : Rational)⁻¹ - I.upper * (2 : Rational)⁻¹ := by rw [h2]
      _ = -((I.upper - I.lower) * (2 : Rational)⁻¹) := by ring1
  have eHi : I.upper - (I.lower + I.upper) / 2 = (I.upper - I.lower) / 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have h2 : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
    calc I.upper - (I.lower + I.upper) * (2 : Rational)⁻¹
        = I.upper * (1 - (2 : Rational)⁻¹) - I.lower * (2 : Rational)⁻¹ := by ring1
      _ = I.upper * (2 : Rational)⁻¹ - I.lower * (2 : Rational)⁻¹ := by rw [h2]
      _ = (I.upper - I.lower) * (2 : Rational)⁻¹ := by ring1
  constructor
  · have h := sub_le_sub_right_direct hx.1 ((I.lower + I.upper) / 2)
    rwa [eLow] at h
  · have h := sub_le_sub_right_direct hx.2 ((I.lower + I.upper) / 2)
    rwa [eHi] at h

/-- Centered value enclosure contains `p.eval x` for every `x ∈ I`. -/
theorem centeredEnclosure_contains (p : CoordinatePolynomial) {I : Bounds} {x : Rational}
    (hx : I.Contains x) : (centeredEnclosure p I).Contains (p.eval x) := by
  let m := (I.lower + I.upper) / 2
  let r := (I.upper - I.lower) / 2
  have hSpec := slopeHorner_spec p hx (mem_pointInterval m)
  obtain ⟨s, hs, hDiff⟩ := hSpec.2
  have hPoint : ∀ (cs : List Rational) (a : Rational) (sl : Bounds),
      (slopeFoldAux I (pointInterval m) cs (pointInterval a, sl)).1 =
        pointInterval (cs.foldl (fun acc c => acc * m + c) a) := by
    intro cs
    induction cs with
    | nil => intro a sl; rfl
    | cons c rest ih =>
      intro a sl
      change (slopeFoldAux I (pointInterval m) rest
        (ivAdd (ivMul (pointInterval a) (pointInterval m)) (pointInterval c), _)).1 = _
      have eqP : ivAdd (ivMul (pointInterval a) (pointInterval m)) (pointInterval c) =
          pointInterval (a * m + c) := by
        have mkEq : ∀ {b1 b2 : Bounds}, b1.lower = b2.lower → b1.upper = b2.upper → b1 = b2 := by
          intro b1 b2 hL hU
          cases b1; cases b2
          dsimp only at hL hU
          cases hL; cases hU; rfl
        apply mkEq
        · change min (min (a * m) (a * m)) (min (a * m) (a * m)) + c = a * m + c
          rw [min_self_rat, min_self_rat]
        · change max (max (a * m) (a * m)) (max (a * m) (a * m)) + c = a * m + c
          rw [max_self_rat, max_self_rat]
      rw [eqP]
      exact ih (a * m + c) _
  have hPmEq : (slopeHorner p I (pointInterval m)).1.lower = p.eval m := by
    have hEq := congrArg Bounds.lower (hPoint p.coeffs 0 (pointInterval 0))
    exact hEq
  let sMax := max (max (slopeHorner p I (pointInterval m)).2.upper
    (-(slopeHorner p I (pointInterval m)).2.lower)) 0
  have sLe : s ≤ sMax := hs.2.trans ((Fraction.Order.Basic.le_max_left _ _).trans
    (Fraction.Order.Basic.le_max_left _ _))
  have negSLe : -s ≤ sMax := by
    have hNeg := neg_le_neg_direct hs.1
    exact hNeg.trans ((Fraction.Order.Basic.le_max_right _ _).trans (Fraction.Order.Basic.le_max_left _ _))
  have dBounds := abs_sub_midpoint_le hx
  have rNonneg : 0 ≤ r := by
    have wNonneg : 0 ≤ I.upper - I.lower := by
      have h := sub_le_sub_right_direct I.valid I.lower
      have e : I.lower - I.lower = 0 := by ring1
      rwa [e] at h
    exact Fraction.Order.Field.div_nonneg_direct wNonneg (by decide : (0 : Rational) ≤ 2)
  have prodBound : -(sMax * r) ≤ (x - m) * s ∧ (x - m) * s ≤ sMax * r := by
    if hS : 0 ≤ s then
      have p1 := mul_le_mul_of_nonneg_right_direct dBounds.1 hS
      have p2 := mul_le_mul_of_nonneg_right_direct dBounds.2 hS
      have q2 := mul_le_mul_of_nonneg_left_direct sLe rNonneg
      have e1 : -r * s = -(r * s) := by ring1
      have e2 : sMax * r = r * sMax := by ring1
      rw [e1] at p1
      rw [e2]
      exact ⟨(neg_le_neg_direct q2).trans p1, p2.trans q2⟩
    else
      have hSNeg : 0 ≤ -s := by
        have h := neg_le_neg_direct (lt_of_not_ge_direct hS).le
        have e : -(0 : Rational) = 0 := by decide
        rwa [e] at h
      have dNeg : -r ≤ -(x - m) ∧ -(x - m) ≤ r := by
        constructor
        · exact neg_le_neg_direct dBounds.2
        · have h := neg_le_neg_direct dBounds.1
          have e : - -r = r := by ring1
          rwa [e] at h
      have p1 := mul_le_mul_of_nonneg_right_direct dNeg.1 hSNeg
      have p2 := mul_le_mul_of_nonneg_right_direct dNeg.2 hSNeg
      have q2 := mul_le_mul_of_nonneg_left_direct negSLe rNonneg
      have eProd : -(x - m) * -s = (x - m) * s := by ring1
      have e1 : -r * -s = -(r * -s) := by ring1
      have e2 : sMax * r = r * sMax := by ring1
      rw [eProd, e1] at p1
      rw [eProd] at p2
      rw [e2]
      exact ⟨(neg_le_neg_direct q2).trans p1, p2.trans q2⟩
  have hEval : p.eval x = p.eval m + (x - m) * s := by
    calc p.eval x = p.eval m + (p.eval x - p.eval m) := by ring1
      _ = p.eval m + (x - m) * s := by rw [hDiff]
  have hLo : p.eval m - sMax * r ≤ p.eval x := by
    have h := add_le_add_direct (le_refl (p.eval m)) prodBound.1
    have e : p.eval m + -(sMax * r) = p.eval m - sMax * r := by ring1
    rw [e, ← hEval] at h
    exact h
  have hHi : p.eval x ≤ p.eval m + sMax * r := by
    have h := add_le_add_direct (le_refl (p.eval m)) prodBound.2
    rw [← hEval] at h
    exact h
  change (slopeHorner p I (pointInterval m)).1.lower - sMax * r ≤ p.eval x ∧
      p.eval x ≤ (slopeHorner p I (pointInterval m)).1.lower + sMax * r
  rw [hPmEq]
  exact ⟨hLo, hHi⟩

set_option genInjectivity false in
/-- Weak or strict monotonicity certificate on one rational interval via `slopeHorner`. -/
structure MonotoneCert (p : CoordinatePolynomial) (I : Bounds) where
  /-- `true` for nondecreasing (`slope ≥ 0`), `false` for nonincreasing (`slope ≤ 0`). -/
  increasing : Bool
  /-- Nonnegative slope lower bound (when increasing) or nonpositive slope upper bound (when decreasing). -/
  slopeBound : if increasing then 0 ≤ (slopeHorner p I I).2.lower else (slopeHorner p I I).2.upper ≤ 0

constructive_injectivity MonotoneCert

/-- Weak monotonicity of `p.eval` on `I` certified by `MonotoneCert`. -/
theorem MonotoneCert.eval_mono {p : CoordinatePolynomial} {I : Bounds}
    (cert : MonotoneCert p I) {x y : Rational} (hx : I.Contains x) (hy : I.Contains y) (hxy : x ≤ y) :
    if cert.increasing then p.eval x ≤ p.eval y else p.eval y ≤ p.eval x := by
  obtain ⟨s, hs, hDiff⟩ := (slopeHorner_spec p hy hx).2
  have dyNonneg : 0 ≤ y - x := by
    have h := sub_le_sub_right_direct hxy x
    have e : x - x = 0 := by ring1
    rwa [e] at h
  cases hInc : cert.increasing with
  | true =>
    have hb := cert.slopeBound
    rw [hInc] at hb
    have sNonneg : 0 ≤ s := hb.trans hs.1
    have diffNonneg : 0 ≤ p.eval y - p.eval x := hDiff.symm ▸ mul_nonneg_direct dyNonneg sNonneg
    have h := add_le_add_direct (le_refl (p.eval x)) diffNonneg
    have eL : p.eval x + 0 = p.eval x := by ring1
    have eR : p.eval x + (p.eval y - p.eval x) = p.eval y := by ring1
    rwa [eL, eR] at h
  | false =>
    have hb := cert.slopeBound
    rw [hInc] at hb
    have sNonpos : s ≤ 0 := hs.2.trans hb
    have diffNonpos : p.eval y - p.eval x ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left_direct sNonpos dyNonneg
      have e : (y - x) * 0 = 0 := by ring1
      rw [e] at h
      exact hDiff.symm ▸ h
    have h := add_le_add_direct (le_refl (p.eval x)) diffNonpos
    have eL : p.eval x + (p.eval y - p.eval x) = p.eval y := by ring1
    have eR : p.eval x + 0 = p.eval x := by ring1
    rwa [eL, eR] at h

set_option genInjectivity false in
/-- Weak monotonicity certificate covering `[lo, hi]` by finite subdivision into monotone subintervals. -/
inductive MonotoneTree (p : CoordinatePolynomial) (increasing : Bool) : Bounds → Type where
  /-- One leaf certified directly by `slopeHorner`. -/
  | leaf {I : Bounds} (cert : MonotoneCert p I) (dirEq : cert.increasing = increasing) :
      MonotoneTree p increasing I
  /-- Two adjacent monotone subtrees glued at an interior split point `mid`. -/
  | split {lo mid hi : Rational} (hLo : lo ≤ mid) (hHi : mid ≤ hi)
      (left : MonotoneTree p increasing ⟨lo, mid, hLo⟩)
      (right : MonotoneTree p increasing ⟨mid, hi, hHi⟩) :
      MonotoneTree p increasing ⟨lo, hi, hLo.trans hHi⟩

constructive_injectivity MonotoneTree

/-- Weak monotonicity across the entire interval covered by a `MonotoneTree`. -/
theorem MonotoneTree.eval_mono {p : CoordinatePolynomial} {increasing : Bool} :
    ∀ {I : Bounds}, MonotoneTree p increasing I →
      ∀ {x y : Rational}, I.Contains x → I.Contains y → x ≤ y →
        if increasing then p.eval x ≤ p.eval y else p.eval y ≤ p.eval x
  | _, .leaf cert dirEq, x, y, hx, hy, hxy => dirEq ▸ cert.eval_mono hx hy hxy
  | _, @MonotoneTree.split _ _ _ mid _ hLo hHi left right, x, y, hx, hy, hxy => by
    if hYLe : y ≤ mid then
      exact left.eval_mono ⟨hx.1, hxy.trans hYLe⟩ ⟨hx.1.trans hxy, hYLe⟩ hxy
    else if hMidLe : mid ≤ x then
      exact right.eval_mono ⟨hMidLe, hx.2⟩ ⟨hMidLe.trans hxy, hy.2⟩ hxy
    else
      have hXLe : x ≤ mid := (lt_of_not_ge_direct hMidLe).le
      have hMidLeY : mid ≤ y := (lt_of_not_ge_direct hYLe).le
      have s1 := left.eval_mono ⟨hx.1, hXLe⟩ ⟨hLo, le_rfl⟩ hXLe
      have s2 := right.eval_mono ⟨le_rfl, hHi⟩ ⟨hMidLeY, hy.2⟩ hMidLeY
      cases increasing with
      | true => exact s1.trans s2
      | false => exact s2.trans s1

/-- Try certifying a single-leaf weak monotonicity certificate of `p` on `I`. -/
private def tryMonotoneLeaf (p : CoordinatePolynomial) (increasing : Bool) (I : Bounds) :
    Option (MonotoneTree p increasing I) :=
  match increasing with
  | true =>
    if h : 0 ≤ (slopeHorner p I I).2.lower then some (.leaf ⟨true, h⟩ rfl) else none
  | false =>
    if h : (slopeHorner p I I).2.upper ≤ 0 then some (.leaf ⟨false, h⟩ rfl) else none

/-- Try certifying weak monotonicity of `p` on `I` with up to `depth` bisections. -/
def tryMonotoneTree (p : CoordinatePolynomial) (increasing : Bool) :
    Nat → (I : Bounds) → Option (MonotoneTree p increasing I)
  | 0, I => tryMonotoneLeaf p increasing I
  | depth + 1, I =>
    match tryMonotoneLeaf p increasing I with
    | some leaf => some leaf
    | none =>
      let m := (I.lower + I.upper) / 2
      have hm := midpoint_mem I
      match tryMonotoneTree p increasing depth ⟨I.lower, m, hm.1⟩,
          tryMonotoneTree p increasing depth ⟨m, I.upper, hm.2⟩ with
      | some lt, some rt => some (.split hm.1 hm.2 lt rt)
      | _, _ => none

set_option genInjectivity false in
/-- One real root candidate isolated on a rational subinterval via slope-Horner bisection. -/
inductive RealRootItem (p : CoordinatePolynomial) : Type where
  /-- Exact rational root `value` with `p.eval value = 0`. -/
  | exact (value : Rational) (isRoot : p.eval value = 0) : RealRootItem p
  /-- Strict sign-change bracket on a subinterval where `p` is strictly monotone. -/
  | bracket (sub : Bounds) (slopeStrict : 0 < (slopeHorner p sub sub).2.lower ∨
      (slopeHorner p sub sub).2.upper < 0)
      (signBracket : Bracket p.eval ⊕ Bracket (-p).eval)
      (intervalEq : (match signBracket with | .inl b => b.interval | .inr b => b.interval) = sub) :
      RealRootItem p

constructive_injectivity RealRootItem

/-- Bounded-fuel slope-Horner real-root search inside a rational interval `I`. -/
private def isolateAux (p : CoordinatePolynomial) :
    Nat → List Bounds → List (RealRootItem p) → Option (List (RealRootItem p))
  | _, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | fuel + 1, I :: stack, acc =>
    let enc := centeredEnclosure p I
    if 0 < enc.lower || enc.upper < 0 then
      isolateAux p fuel stack acc
    else
      let sl := (slopeHorner p I I).2
      if hPos : 0 < sl.lower then
        let fa := p.eval I.lower
        let fb := p.eval I.upper
        if ha : fa = 0 then
          isolateAux p fuel stack (.exact I.lower ha :: acc)
        else if _hb : fb = 0 then
          isolateAux p fuel stack acc
        else if hSign : fa < 0 ∧ 0 < fb then
          let b : Bracket p.eval := ⟨I, hSign.1.le, hSign.2.le⟩
          isolateAux p fuel stack (.bracket I (Or.inl hPos) (.inl b) rfl :: acc)
        else
          isolateAux p fuel stack acc
      else if hNeg : sl.upper < 0 then
        let fa := p.eval I.lower
        let fb := p.eval I.upper
        if ha : fa = 0 then
          isolateAux p fuel stack (.exact I.lower ha :: acc)
        else if _hb : fb = 0 then
          isolateAux p fuel stack acc
        else if hSign : 0 < fa ∧ fb < 0 then
          have eq0 : -(0 : Rational) = 0 := by decide
          have lLe : (-p).eval I.lower ≤ 0 := by
            rw [DensePolynomial.eval_neg]
            have h := neg_le_neg_direct hSign.1.le
            rwa [eq0] at h
          have rGe : 0 ≤ (-p).eval I.upper := by
            rw [DensePolynomial.eval_neg]
            have h := neg_le_neg_direct hSign.2.le
            rwa [eq0] at h
          let b : Bracket (-p).eval := ⟨I, lLe, rGe⟩
          isolateAux p fuel stack (.bracket I (Or.inr hNeg) (.inr b) rfl :: acc)
        else
          isolateAux p fuel stack acc
      else
        let m := (I.lower + I.upper) / 2
        have hm := midpoint_mem I
        let leftI : Bounds := ⟨I.lower, m, hm.1⟩
        let rightI : Bounds := ⟨m, I.upper, hm.2⟩
        isolateAux p fuel (leftI :: rightI :: stack) acc

/-- Try isolating all real roots of `p` on `I` using bounded slope-Horner bisection. -/
def tryIsolate (p : CoordinatePolynomial) (I : Bounds) (fuel : Nat := 2000) :
    Option (List (RealRootItem p)) :=
  match isolateAux p fuel [I] [] with
  | none => none
  | some items =>
    if hb : p.eval I.upper = 0 then
      some (items ++ [.exact I.upper hb])
    else
      some items

/-- Positive slope magnitude witness extracted from a strict slope certificate. -/
@[expose] def strictSlopeLower {p : CoordinatePolynomial} {sub : Bounds}
    (_h : 0 < (slopeHorner p sub sub).2.lower ∨ (slopeHorner p sub sub).2.upper < 0) : Rational :=
  if 0 < (slopeHorner p sub sub).2.lower then (slopeHorner p sub sub).2.lower
  else -(slopeHorner p sub sub).2.upper

/-- The extracted slope lower bound is strictly positive. -/
theorem strictSlopeLower_pos {p : CoordinatePolynomial} {sub : Bounds}
    (h : 0 < (slopeHorner p sub sub).2.lower ∨ (slopeHorner p sub sub).2.upper < 0) :
    0 < strictSlopeLower h := by
  unfold strictSlopeLower
  split
  · assumption
  · cases h with
    | inl hPos => exact False.elim (by contradiction)
    | inr hNeg =>
      have h1 := neg_lt_neg_direct hNeg
      have e0 : -(0 : Rational) = 0 := by decide
      rwa [e0] at h1

/-- Predicate stating that `x` is separated by at least `g` from an isolated `RealRootItem`.

For an exact root `r`, `|x - r| ≥ g`. For a monotone sign-bracket subinterval
`sub`, whenever `x ∈ sub`, there exists a rational point `y ∈ sub` with
`|x - y| ≥ g` and `|p.eval y| ≤ s0 * g / 2`, where `s0` is the strict slope
lower bound on `sub`.
-/
@[expose] def AwayFromItem (p : CoordinatePolynomial) (g x : Rational) : RealRootItem p → Prop
  | .exact r _ => r + g ≤ x ∨ x + g ≤ r
  | .bracket sub slopeStrict _ _ =>
    sub.Contains x →
      let s0 := strictSlopeLower slopeStrict
      ∃ y : Rational, sub.Contains y ∧ (y + g ≤ x ∨ x + g ≤ y) ∧
        -(s0 * g / 2) ≤ p.eval y ∧ p.eval y ≤ s0 * g / 2

private theorem mem_reverseAux_right {α : Type _} {a : α} :
    ∀ (l acc : List α), a ∈ acc → a ∈ l.reverseAux acc
  | [], _, h => h
  | x :: xs, acc, h => mem_reverseAux_right xs (x :: acc) (List.Mem.tail _ h)

private theorem mem_reverseAux_left {α : Type _} {a : α} :
    ∀ (l acc : List α), a ∈ l → a ∈ l.reverseAux acc
  | [], _, h => by cases h
  | x :: xs, acc, h => by
    cases h with
    | head => exact mem_reverseAux_right xs (a :: acc) (List.Mem.head _)
    | tail _ hm => exact mem_reverseAux_left xs (x :: acc) hm

private theorem mem_append_left_direct {α : Type _} {a : α} :
    ∀ (l1 l2 : List α), a ∈ l1 → a ∈ l1 ++ l2
  | [], _, h => by cases h
  | _ :: xs, l2, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ hm => exact List.Mem.tail _ (mem_append_left_direct xs l2 hm)

private theorem mem_append_right_direct {α : Type _} {a : α} :
    ∀ (l1 l2 : List α), a ∈ l2 → a ∈ l1 ++ l2
  | [], _, h => h
  | _ :: xs, l2, h => List.Mem.tail _ (mem_append_right_direct xs l2 h)

private theorem decide_or_elim {p q : Prop} [dp : Decidable p] [dq : Decidable q]
    (h : (decide p || decide q) = true) : p ∨ q :=
  match dp, dq, h with
  | isTrue hp, _, _ => Or.inl hp
  | isFalse _, isTrue hq, _ => Or.inr hq
  | isFalse _, isFalse _, h => by cases h

/-- Every accumulator item survives in the final output of `isolateAux`. -/
private theorem isolateAux_acc_mem (p : CoordinatePolynomial) :
    ∀ (fuel : Nat) (stack : List Bounds) (acc final : List (RealRootItem p)),
      isolateAux p fuel stack acc = some final →
      ∀ item, item ∈ acc → item ∈ final
  | _, [], acc, final, hEq, item, hMem => by
    unfold isolateAux at hEq
    cases Option.some.inj hEq
    exact mem_reverseAux_left acc [] hMem
  | 0, _ :: _, _, _, hEq, _, _ => by
    unfold isolateAux at hEq
    cases hEq
  | fuel + 1, I :: stack, acc, final, hEq, item, hMem => by
    unfold isolateAux at hEq
    dsimp only at hEq
    split at hEq
    · exact isolateAux_acc_mem p fuel stack acc final hEq item hMem
    · split at hEq
      · split at hEq
        · exact isolateAux_acc_mem p fuel stack _ final hEq item (List.Mem.tail _ hMem)
        · split at hEq
          · exact isolateAux_acc_mem p fuel stack acc final hEq item hMem
          · split at hEq
            · exact isolateAux_acc_mem p fuel stack _ final hEq item (List.Mem.tail _ hMem)
            · exact isolateAux_acc_mem p fuel stack acc final hEq item hMem
      · split at hEq
        · split at hEq
          · exact isolateAux_acc_mem p fuel stack _ final hEq item (List.Mem.tail _ hMem)
          · split at hEq
            · exact isolateAux_acc_mem p fuel stack acc final hEq item hMem
            · split at hEq
              · exact isolateAux_acc_mem p fuel stack _ final hEq item (List.Mem.tail _ hMem)
              · exact isolateAux_acc_mem p fuel stack acc final hEq item hMem
        · exact isolateAux_acc_mem p fuel _ acc final hEq item hMem

/-- If `p` vanishes at the lower endpoint of any stack interval, `isolateAux` emits `.exact K.lower`. -/
private theorem isolateAux_lower_root_mem (p : CoordinatePolynomial) :
    ∀ (fuel : Nat) (stack : List Bounds) (acc final : List (RealRootItem p)),
      isolateAux p fuel stack acc = some final →
      ∀ K ∈ stack, (hRoot : p.eval K.lower = 0) →
      RealRootItem.exact K.lower hRoot ∈ final
  | _, [], _, _, _, _, hMem, _ => by cases hMem
  | 0, _ :: _, _, _, hEq, _, _, _ => by unfold isolateAux at hEq; cases hEq
  | fuel + 1, I :: stack, acc, final, hEq, K, hMem, hRoot => by
    unfold isolateAux at hEq
    dsimp only at hEq
    cases hMem with
    | head =>
      split at hEq
      · rename_i hZeroFree
        have hEnc := centeredEnclosure_contains p (I := I) ⟨le_rfl, I.valid⟩
        rw [hRoot] at hEnc
        cases decide_or_elim hZeroFree with
        | inl hLt =>
          exact False.elim (lt_irrefl _ (hLt.trans_le hEnc.1))
        | inr hLt =>
          exact False.elim (lt_irrefl _ (hEnc.2.trans_lt hLt))
      · split at hEq
        · exact isolateAux_acc_mem p fuel stack _ final hEq _ (List.Mem.head _)
        · split at hEq
          · exact isolateAux_acc_mem p fuel stack _ final hEq _ (List.Mem.head _)
          · exact isolateAux_lower_root_mem p fuel
              (⟨I.lower, (I.lower + I.upper) / 2, (midpoint_mem I).1⟩ ::
                ⟨(I.lower + I.upper) / 2, I.upper, (midpoint_mem I).2⟩ :: stack)
              acc final hEq _ (List.Mem.head _) hRoot
    | tail _ hTail =>
      split at hEq
      · exact isolateAux_lower_root_mem p fuel stack acc final hEq K hTail hRoot
      · split at hEq
        · split at hEq
          · exact isolateAux_lower_root_mem p fuel stack _ final hEq K hTail hRoot
          · split at hEq
            · exact isolateAux_lower_root_mem p fuel stack acc final hEq K hTail hRoot
            · split at hEq
              · exact isolateAux_lower_root_mem p fuel stack _ final hEq K hTail hRoot
              · exact isolateAux_lower_root_mem p fuel stack acc final hEq K hTail hRoot
        · split at hEq
          · split at hEq
            · exact isolateAux_lower_root_mem p fuel stack _ final hEq K hTail hRoot
            · split at hEq
              · exact isolateAux_lower_root_mem p fuel stack acc final hEq K hTail hRoot
              · split at hEq
                · exact isolateAux_lower_root_mem p fuel stack _ final hEq K hTail hRoot
                · exact isolateAux_lower_root_mem p fuel stack acc final hEq K hTail hRoot
          · exact isolateAux_lower_root_mem p fuel _ acc final hEq K (List.Mem.tail _ (List.Mem.tail _ hTail)) hRoot

/-- Positive lower bound `|p.eval x| ≥ δ` on a strictly increasing subinterval away from emitted roots. -/
private theorem mono_pos_lower {p : CoordinatePolynomial} {I : Bounds}
    (hPos : 0 < (slopeHorner p I I).2.lower) {g : Rational} (gPos : 0 < g)
    {final : List (RealRootItem p)}
    (hLower : (h : p.eval I.lower = 0) → RealRootItem.exact I.lower h ∈ final)
    (hUpper : (h : p.eval I.upper = 0) → RealRootItem.exact I.upper h ∈ final)
    (hBracket : (hSign : p.eval I.lower < 0 ∧ 0 < p.eval I.upper) →
      RealRootItem.bracket I (Or.inl hPos) (.inl ⟨I, hSign.1.le, hSign.2.le⟩) rfl ∈ final) :
    ∃ δ : Rational, 0 < δ ∧ ∀ x : Rational, I.Contains x →
      (∀ item ∈ final, AwayFromItem p g x item) → δ ≤ p.eval x ∨ p.eval x ≤ -δ := by
  let s0 := (slopeHorner p I I).2.lower
  have s0Pos : 0 < s0 := hPos
  have stepMono : ∀ {u v : Rational}, I.Contains u → I.Contains v → u ≤ v →
      s0 * (v - u) ≤ p.eval v - p.eval u := by
    intro u v hu hv huv
    obtain ⟨s, hs, hDiff⟩ := (slopeHorner_spec p hv hu).2
    have dvNonneg : 0 ≤ v - u := by
      have h := sub_le_sub_right_direct huv u
      have e : u - u = 0 := by ring1
      rwa [e] at h
    have h1 := mul_le_mul_of_nonneg_left_direct hs.1 dvNonneg
    have e : (v - u) * s0 = s0 * (v - u) := by ring1
    rw [e] at h1
    exact h1.trans (hDiff.symm ▸ le_refl _)
  if ha : p.eval I.lower = 0 then
    refine ⟨s0 * g, mul_pos_direct s0Pos gPos, fun x hx hAway => Or.inl ?_⟩
    have hA := hAway _ (hLower ha)
    have hGe : I.lower + g ≤ x := by
      cases hA with
      | inl h => exact h
      | inr h =>
        have hLt : x < x + g := by
          have h2 := add_lt_add_left_direct gPos x
          have e : x + 0 = x := by ring1
          rwa [e] at h2
        exact False.elim (lt_irrefl _ (hLt.trans_le (h.trans hx.1)))
    have hDiff : g ≤ x - I.lower := by
      have h := sub_le_sub_right_direct hGe I.lower
      have e : I.lower + g - I.lower = g := by ring1
      rwa [e] at h
    have hM := stepMono ⟨le_rfl, I.valid⟩ hx hx.1
    rw [ha] at hM
    have e : p.eval x - 0 = p.eval x := by ring1
    rw [e] at hM
    exact (mul_le_mul_of_nonneg_left_direct hDiff s0Pos.le).trans hM
  else if hb : p.eval I.upper = 0 then
    refine ⟨s0 * g, mul_pos_direct s0Pos gPos, fun x hx hAway => Or.inr ?_⟩
    have hA := hAway _ (hUpper hb)
    have hLe : x + g ≤ I.upper := by
      cases hA with
      | inr h => exact h
      | inl h =>
        have hLt : I.upper < I.upper + g := by
          have h2 := add_lt_add_left_direct gPos I.upper
          have e : I.upper + 0 = I.upper := by ring1
          rwa [e] at h2
        exact False.elim (lt_irrefl _ (hLt.trans_le (h.trans hx.2)))
    have hDiff : g ≤ I.upper - x := by
      have h := sub_le_sub_right_direct hLe x
      have e : x + g - x = g := by ring1
      rwa [e] at h
    have hM := stepMono hx ⟨I.valid, le_rfl⟩ hx.2
    rw [hb] at hM
    have h1 := (mul_le_mul_of_nonneg_left_direct hDiff s0Pos.le).trans hM
    have h2 := neg_le_neg_direct h1
    have e : -(0 - p.eval x) = p.eval x := by ring1
    rwa [e] at h2
  else if hSign : p.eval I.lower < 0 ∧ 0 < p.eval I.upper then
    have halfPos : 0 < s0 * g / 2 := Fraction.Order.Field.div_pos_direct (mul_pos_direct s0Pos gPos) (by decide)
    refine ⟨s0 * g / 2, halfPos, fun x hx hAway => ?_⟩
    have hA := hAway _ (hBracket hSign) hx
    have hS0Eq : strictSlopeLower (p := p) (sub := I) (Or.inl hPos) = s0 := by
      unfold strictSlopeLower; exact ite_eq_left hPos
    dsimp only at hA
    rw [hS0Eq] at hA
    obtain ⟨y, hy, hSep, hyLo, hyHi⟩ := hA
    cases hSep with
    | inl hGe =>
      have hDiff : g ≤ x - y := by
        have h := sub_le_sub_right_direct hGe y
        have e : y + g - y = g := by ring1
        rwa [e] at h
      have hYX : y ≤ x := (le_of_lt (by
        have h := add_lt_add_left_direct gPos y
        have e : y + 0 = y := by ring1
        rwa [e] at h)).trans hGe
      have hM := (mul_le_mul_of_nonneg_left_direct hDiff s0Pos.le).trans (stepMono hy hx hYX)
      have hAdd := add_le_add_direct hyLo hM
      have eL : -(s0 * g / 2) + s0 * g = s0 * g / 2 := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h2 : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
        calc -(s0 * g * (2 : Rational)⁻¹) + s0 * g
            = s0 * g * (1 - (2 : Rational)⁻¹) := by ring1
          _ = s0 * g * (2 : Rational)⁻¹ := by rw [h2]
      have eR : p.eval y + (p.eval x - p.eval y) = p.eval x := by ring1
      rw [eL, eR] at hAdd
      exact Or.inl hAdd
    | inr hLe =>
      have hDiff : g ≤ y - x := by
        have h := sub_le_sub_right_direct hLe x
        have e : x + g - x = g := by ring1
        rwa [e] at h
      have hXY : x ≤ y := (le_of_lt (by
        have h := add_lt_add_left_direct gPos x
        have e : x + 0 = x := by ring1
        rwa [e] at h)).trans hLe
      have hM := (mul_le_mul_of_nonneg_left_direct hDiff s0Pos.le).trans (stepMono hx hy hXY)
      have hSub := sub_le_sub_direct hyHi hM
      have eL : p.eval y - (p.eval y - p.eval x) = p.eval x := by ring1
      have eR : s0 * g / 2 - s0 * g = -(s0 * g / 2) := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h2 : (2 : Rational)⁻¹ - (1 : Rational) = -(2 : Rational)⁻¹ := by decide
        calc s0 * g * (2 : Rational)⁻¹ - s0 * g
            = s0 * g * ((2 : Rational)⁻¹ - 1) := by ring1
          _ = s0 * g * -(2 : Rational)⁻¹ := by rw [h2]
          _ = -(s0 * g * (2 : Rational)⁻¹) := by ring1
      rw [eL, eR] at hSub
      exact Or.inr hSub
  else
    if hLoPos : 0 < p.eval I.lower then
      refine ⟨p.eval I.lower, hLoPos, fun x hx _ => Or.inl ?_⟩
      have hM := stepMono ⟨le_rfl, I.valid⟩ hx hx.1
      have hNn : 0 ≤ s0 * (x - I.lower) := mul_nonneg_direct s0Pos.le (sub_nonneg_direct hx.1)
      exact le_of_sub_nonneg_direct (hNn.trans hM)
    else
      have hLoNeg : p.eval I.lower < 0 := lt_of_le_of_ne (le_of_not_gt_direct hLoPos) ha
      have hHiNonpos : p.eval I.upper ≤ 0 := le_of_not_gt_direct (fun h => hSign ⟨hLoNeg, h⟩)
      have hHiNeg : p.eval I.upper < 0 := lt_of_le_of_ne hHiNonpos hb
      have hNegPos : 0 < -p.eval I.upper := by
        have h := neg_lt_neg_direct hHiNeg
        have e0 : -(0 : Rational) = 0 := by decide
        rwa [e0] at h
      refine ⟨-p.eval I.upper, hNegPos, fun x hx _ => Or.inr ?_⟩
      have hM := stepMono hx ⟨I.valid, le_rfl⟩ hx.2
      have hNn : 0 ≤ s0 * (I.upper - x) := mul_nonneg_direct s0Pos.le (sub_nonneg_direct hx.2)
      have hLe : p.eval x ≤ p.eval I.upper := le_of_sub_nonneg_direct (hNn.trans hM)
      have e : - -p.eval I.upper = p.eval I.upper := by ring1
      rwa [e]

/-- Positive lower bound `|p.eval x| ≥ δ` on a strictly decreasing subinterval away from emitted roots. -/
private theorem mono_neg_lower {p : CoordinatePolynomial} {I : Bounds}
    (hNeg : (slopeHorner p I I).2.upper < 0) {g : Rational} (gPos : 0 < g)
    {final : List (RealRootItem p)}
    (hLower : (h : p.eval I.lower = 0) → RealRootItem.exact I.lower h ∈ final)
    (hUpper : (h : p.eval I.upper = 0) → RealRootItem.exact I.upper h ∈ final)
    (hBracket : (hSign : 0 < p.eval I.lower ∧ p.eval I.upper < 0) →
      ∃ (br : Bracket (-p).eval) (hEq : br.interval = I),
        RealRootItem.bracket I (Or.inr hNeg) (.inr br) hEq ∈ final) :
    ∃ δ : Rational, 0 < δ ∧ ∀ x : Rational, I.Contains x →
      (∀ item ∈ final, AwayFromItem p g x item) → δ ≤ p.eval x ∨ p.eval x ≤ -δ := by
  let s0 := -(slopeHorner p I I).2.upper
  have s0Pos : 0 < s0 := by
    have h := neg_lt_neg_direct hNeg
    have e0 : -(0 : Rational) = 0 := by decide
    rwa [e0] at h
  have stepMono : ∀ {u v : Rational}, I.Contains u → I.Contains v → u ≤ v →
      s0 * (v - u) ≤ p.eval u - p.eval v := by
    intro u v hu hv huv
    obtain ⟨s, hs, hDiff⟩ := (slopeHorner_spec p hv hu).2
    have dvNonneg : 0 ≤ v - u := sub_nonneg_direct huv
    have hNegS : s0 ≤ -s := neg_le_neg_direct hs.2
    have h1 := mul_le_mul_of_nonneg_left_direct hNegS dvNonneg
    have e1 : (v - u) * s0 = s0 * (v - u) := by ring1
    have e2 : (v - u) * -s = -(p.eval v - p.eval u) := by
      calc (v - u) * -s = -((v - u) * s) := by ring1
        _ = -(p.eval v - p.eval u) := by rw [← hDiff]
    have e3 : -(p.eval v - p.eval u) = p.eval u - p.eval v := by ring1
    rw [e1, e2, e3] at h1
    exact h1
  if ha : p.eval I.lower = 0 then
    refine ⟨s0 * g, mul_pos_direct s0Pos gPos, fun x hx hAway => Or.inr ?_⟩
    have hA := hAway _ (hLower ha)
    have hGe : I.lower + g ≤ x := by
      cases hA with
      | inl h => exact h
      | inr h =>
        have hLt : x < x + g := by
          have h2 := add_lt_add_left_direct gPos x
          have e : x + 0 = x := by ring1
          rwa [e] at h2
        exact False.elim (lt_irrefl _ (hLt.trans_le (h.trans hx.1)))
    have hDiff : g ≤ x - I.lower := by
      have h := sub_le_sub_right_direct hGe I.lower
      have e : I.lower + g - I.lower = g := by ring1
      rwa [e] at h
    have hM := (mul_le_mul_of_nonneg_left_direct hDiff s0Pos.le).trans (stepMono ⟨le_rfl, I.valid⟩ hx hx.1)
    rw [ha] at hM
    have h2 := neg_le_neg_direct hM
    have e : -(0 - p.eval x) = p.eval x := by ring1
    rwa [e] at h2
  else if hb : p.eval I.upper = 0 then
    refine ⟨s0 * g, mul_pos_direct s0Pos gPos, fun x hx hAway => Or.inl ?_⟩
    have hA := hAway _ (hUpper hb)
    have hLe : x + g ≤ I.upper := by
      cases hA with
      | inr h => exact h
      | inl h =>
        have hLt : I.upper < I.upper + g := by
          have h2 := add_lt_add_left_direct gPos I.upper
          have e : I.upper + 0 = I.upper := by ring1
          rwa [e] at h2
        exact False.elim (lt_irrefl _ (hLt.trans_le (h.trans hx.2)))
    have hDiff : g ≤ I.upper - x := by
      have h := sub_le_sub_right_direct hLe x
      have e : x + g - x = g := by ring1
      rwa [e] at h
    have hM := (mul_le_mul_of_nonneg_left_direct hDiff s0Pos.le).trans (stepMono hx ⟨I.valid, le_rfl⟩ hx.2)
    rw [hb] at hM
    have e : p.eval x - 0 = p.eval x := by ring1
    rwa [e] at hM
  else if hSign : 0 < p.eval I.lower ∧ p.eval I.upper < 0 then
    have halfPos : 0 < s0 * g / 2 := Fraction.Order.Field.div_pos_direct (mul_pos_direct s0Pos gPos) (by decide)
    refine ⟨s0 * g / 2, halfPos, fun x hx hAway => ?_⟩
    obtain ⟨br, hEq, hBrMem⟩ := hBracket hSign
    have hA := hAway _ hBrMem hx
    have hNotPos : ¬ (0 < (slopeHorner p I I).2.lower) := fun hL =>
      lt_irrefl _ (hL.trans ((slopeHorner p I I).2.valid.trans_lt hNeg))
    have hS0Eq : strictSlopeLower (p := p) (sub := I) (Or.inr hNeg) = s0 := by
      unfold strictSlopeLower; exact ite_eq_right hNotPos
    dsimp only at hA
    rw [hS0Eq] at hA
    obtain ⟨y, hy, hSep, hyLo, hyHi⟩ := hA
    cases hSep with
    | inl hGe =>
      have hDiff : g ≤ x - y := by
        have h := sub_le_sub_right_direct hGe y
        have e : y + g - y = g := by ring1
        rwa [e] at h
      have hYX : y ≤ x := (le_of_lt (by
        have h := add_lt_add_left_direct gPos y
        have e : y + 0 = y := by ring1
        rwa [e] at h)).trans hGe
      have hM := (mul_le_mul_of_nonneg_left_direct hDiff s0Pos.le).trans (stepMono hy hx hYX)
      have hSub := sub_le_sub_direct hyHi hM
      have eL : p.eval y - (p.eval y - p.eval x) = p.eval x := by ring1
      have eR : s0 * g / 2 - s0 * g = -(s0 * g / 2) := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h2 : (2 : Rational)⁻¹ - (1 : Rational) = -(2 : Rational)⁻¹ := by decide
        calc s0 * g * (2 : Rational)⁻¹ - s0 * g
            = s0 * g * ((2 : Rational)⁻¹ - 1) := by ring1
          _ = s0 * g * -(2 : Rational)⁻¹ := by rw [h2]
          _ = -(s0 * g * (2 : Rational)⁻¹) := by ring1
      rw [eL, eR] at hSub
      exact Or.inr hSub
    | inr hLe =>
      have hDiff : g ≤ y - x := by
        have h := sub_le_sub_right_direct hLe x
        have e : x + g - x = g := by ring1
        rwa [e] at h
      have hXY : x ≤ y := (le_of_lt (by
        have h := add_lt_add_left_direct gPos x
        have e : x + 0 = x := by ring1
        rwa [e] at h)).trans hLe
      have hM := (mul_le_mul_of_nonneg_left_direct hDiff s0Pos.le).trans (stepMono hx hy hXY)
      have hAdd := add_le_add_direct hyLo hM
      have eL : -(s0 * g / 2) + s0 * g = s0 * g / 2 := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h2 : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
        calc -(s0 * g * (2 : Rational)⁻¹) + s0 * g
            = s0 * g * (1 - (2 : Rational)⁻¹) := by ring1
          _ = s0 * g * (2 : Rational)⁻¹ := by rw [h2]
      have eR : p.eval y + (p.eval x - p.eval y) = p.eval x := by ring1
      rw [eL, eR] at hAdd
      exact Or.inl hAdd
  else
    if hLoNeg : p.eval I.lower < 0 then
      have hNegPos : 0 < -p.eval I.lower := by
        have h := neg_lt_neg_direct hLoNeg
        have e0 : -(0 : Rational) = 0 := by decide
        rwa [e0] at h
      refine ⟨-p.eval I.lower, hNegPos, fun x hx _ => Or.inr ?_⟩
      have hM := stepMono ⟨le_rfl, I.valid⟩ hx hx.1
      have hNn : 0 ≤ s0 * (x - I.lower) := mul_nonneg_direct s0Pos.le (sub_nonneg_direct hx.1)
      have hLe : p.eval x ≤ p.eval I.lower := le_of_sub_nonneg_direct (hNn.trans hM)
      have e : - -p.eval I.lower = p.eval I.lower := by ring1
      rwa [e]
    else
      have hLoPos : 0 < p.eval I.lower :=
        lt_of_le_of_ne (le_of_not_gt_direct hLoNeg) (fun h => ha h.symm)
      have hHiNonneg : 0 ≤ p.eval I.upper := le_of_not_gt_direct (fun h => hSign ⟨hLoPos, h⟩)
      have hHiPos : 0 < p.eval I.upper :=
        lt_of_le_of_ne hHiNonneg (fun h => hb h.symm)
      refine ⟨p.eval I.upper, hHiPos, fun x hx _ => Or.inl ?_⟩
      have hM := stepMono hx ⟨I.valid, le_rfl⟩ hx.2
      have hNn : 0 ≤ s0 * (I.upper - x) := mul_nonneg_direct s0Pos.le (sub_nonneg_direct hx.2)
      exact le_of_sub_nonneg_direct (hNn.trans hM)

/-- Uniform positive lower bound for `|p.eval x|` across every stack interval covered by `isolateAux`. -/
private theorem isolateAux_lower (p : CoordinatePolynomial) {g : Rational} (gPos : 0 < g)
    (allItems : List (RealRootItem p)) :
    ∀ (fuel : Nat) (stack : List Bounds) (acc final : List (RealRootItem p)),
      isolateAux p fuel stack acc = some final →
      (∀ item ∈ final, item ∈ allItems) →
      (∀ J ∈ stack, (h : p.eval J.upper = 0) → RealRootItem.exact J.upper h ∈ allItems) →
      ∃ δ : Rational, 0 < δ ∧ ∀ J ∈ stack, ∀ x : Rational, J.Contains x →
        (∀ item ∈ allItems, AwayFromItem p g x item) → δ ≤ p.eval x ∨ p.eval x ≤ -δ
  | _, [], _, _, _, _, _ => ⟨1, by decide, fun _ hMem => by cases hMem⟩
  | 0, _ :: _, _, _, hEq, _, _ => by unfold isolateAux at hEq; cases hEq
  | fuel + 1, I :: stack, acc, final, hEq, hSub, hUpperAll => by
    have hTailUpper : ∀ J ∈ stack, (h : p.eval J.upper = 0) → RealRootItem.exact J.upper h ∈ allItems :=
      fun J hJ => hUpperAll J (List.Mem.tail _ hJ)
    have hIUpper : (h : p.eval I.upper = 0) → RealRootItem.exact I.upper h ∈ allItems :=
      hUpperAll I (List.Mem.head _)
    have combine : ∀ (d1 d2 : Rational), 0 < d1 → 0 < d2 →
      (∀ x : Rational, I.Contains x → (∀ item ∈ allItems, AwayFromItem p g x item) →
        d1 ≤ p.eval x ∨ p.eval x ≤ -d1) →
      (∀ J ∈ stack, ∀ x : Rational, J.Contains x → (∀ item ∈ allItems, AwayFromItem p g x item) →
        d2 ≤ p.eval x ∨ p.eval x ≤ -d2) →
      ∃ δ : Rational, 0 < δ ∧ ∀ J ∈ I :: stack, ∀ x : Rational, J.Contains x →
        (∀ item ∈ allItems, AwayFromItem p g x item) → δ ≤ p.eval x ∨ p.eval x ≤ -δ := by
      intro d1 d2 hd1 hd2 h1 h2
      refine ⟨min d1 d2, Fraction.Order.Basic.lt_min hd1 hd2, fun J hJ x hx hAway => ?_⟩
      cases hJ with
      | head =>
        cases h1 x hx hAway with
        | inl h => exact Or.inl ((Fraction.Order.Basic.min_le_left d1 d2).trans h)
        | inr h => exact Or.inr (h.trans (neg_le_neg_direct (Fraction.Order.Basic.min_le_left d1 d2)))
      | tail _ hMem =>
        cases h2 J hMem x hx hAway with
        | inl h => exact Or.inl ((Fraction.Order.Basic.min_le_right d1 d2).trans h)
        | inr h => exact Or.inr (h.trans (neg_le_neg_direct (Fraction.Order.Basic.min_le_right d1 d2)))
    unfold isolateAux at hEq
    dsimp only at hEq
    split at hEq
    · rename_i hZeroFree
      obtain ⟨d2, hd2, h2⟩ := isolateAux_lower p gPos allItems fuel stack acc final hEq hSub hTailUpper
      cases decide_or_elim hZeroFree with
      | inl hd1 =>
        exact combine _ d2 hd1 hd2
          (fun x hx _ => Or.inl (centeredEnclosure_contains p hx).1) h2
      | inr hLt =>
        have hd1 : 0 < -(centeredEnclosure p I).upper := by
          have h := neg_lt_neg_direct hLt
          have e0 : -(0 : Rational) = 0 := by decide
          rwa [e0] at h
        exact combine _ d2 hd1 hd2 (fun x hx _ => Or.inr (by
          have h := (centeredEnclosure_contains p hx).2
          have e : - -(centeredEnclosure p I).upper = (centeredEnclosure p I).upper := by ring1
          rwa [e])) h2
    · split at hEq
      · rename_i hPos
        split at hEq
        · rename_i ha
          obtain ⟨d2, hd2, h2⟩ := isolateAux_lower p gPos allItems fuel stack _ final hEq hSub hTailUpper
          obtain ⟨d1, hd1, h1⟩ := mono_pos_lower hPos gPos
            (fun _ => hSub _ (isolateAux_acc_mem p fuel stack _ final hEq _ (List.Mem.head _)))
            hIUpper (fun hS => False.elim (lt_irrefl _ (ha ▸ hS.1)))
          exact combine d1 d2 hd1 hd2 h1 h2
        · rename_i ha
          split at hEq
          · rename_i hb
            obtain ⟨d2, hd2, h2⟩ := isolateAux_lower p gPos allItems fuel stack acc final hEq hSub hTailUpper
            obtain ⟨d1, hd1, h1⟩ := mono_pos_lower hPos gPos
              (fun h => False.elim (ha h)) hIUpper
              (fun hS => False.elim (lt_irrefl _ (hb ▸ hS.2)))
            exact combine d1 d2 hd1 hd2 h1 h2
          · rename_i hb
            split at hEq
            · rename_i hSign
              obtain ⟨d2, hd2, h2⟩ := isolateAux_lower p gPos allItems fuel stack _ final hEq hSub hTailUpper
              obtain ⟨d1, hd1, h1⟩ := mono_pos_lower hPos gPos
                (fun h => False.elim (ha h)) hIUpper
                (fun _ => hSub _ (isolateAux_acc_mem p fuel stack _ final hEq _ (List.Mem.head _)))
              exact combine d1 d2 hd1 hd2 h1 h2
            · rename_i hNoSign
              obtain ⟨d2, hd2, h2⟩ := isolateAux_lower p gPos allItems fuel stack acc final hEq hSub hTailUpper
              obtain ⟨d1, hd1, h1⟩ := mono_pos_lower hPos gPos
                (fun h => False.elim (ha h)) hIUpper (fun hS => False.elim (hNoSign hS))
              exact combine d1 d2 hd1 hd2 h1 h2
      · split at hEq
        · rename_i hNeg
          split at hEq
          · rename_i ha
            obtain ⟨d2, hd2, h2⟩ := isolateAux_lower p gPos allItems fuel stack _ final hEq hSub hTailUpper
            obtain ⟨d1, hd1, h1⟩ := mono_neg_lower hNeg gPos
              (fun _ => hSub _ (isolateAux_acc_mem p fuel stack _ final hEq _ (List.Mem.head _)))
              hIUpper (fun hS => False.elim (lt_irrefl _ (ha ▸ hS.1)))
            exact combine d1 d2 hd1 hd2 h1 h2
          · rename_i ha
            split at hEq
            · rename_i hb
              obtain ⟨d2, hd2, h2⟩ := isolateAux_lower p gPos allItems fuel stack acc final hEq hSub hTailUpper
              obtain ⟨d1, hd1, h1⟩ := mono_neg_lower hNeg gPos
                (fun h => False.elim (ha h)) hIUpper
                (fun hS => False.elim (lt_irrefl _ (hb ▸ hS.2)))
              exact combine d1 d2 hd1 hd2 h1 h2
            · rename_i hb
              split at hEq
              · rename_i hSign
                obtain ⟨d2, hd2, h2⟩ := isolateAux_lower p gPos allItems fuel stack _ final hEq hSub hTailUpper
                obtain ⟨d1, hd1, h1⟩ := mono_neg_lower hNeg gPos
                  (fun h => False.elim (ha h)) hIUpper
                  (fun _ => ⟨_, rfl, hSub _ (isolateAux_acc_mem p fuel stack _ final hEq _ (List.Mem.head _))⟩)
                exact combine d1 d2 hd1 hd2 h1 h2
              · rename_i hNoSign
                obtain ⟨d2, hd2, h2⟩ := isolateAux_lower p gPos allItems fuel stack acc final hEq hSub hTailUpper
                obtain ⟨d1, hd1, h1⟩ := mono_neg_lower hNeg gPos
                  (fun h => False.elim (ha h)) hIUpper (fun hS => False.elim (hNoSign hS))
                exact combine d1 d2 hd1 hd2 h1 h2
        · let m := (I.lower + I.upper) / 2
          have hm := midpoint_mem I
          let leftI : Bounds := ⟨I.lower, m, hm.1⟩
          let rightI : Bounds := ⟨m, I.upper, hm.2⟩
          have hSplitUpper : ∀ J ∈ leftI :: rightI :: stack, (h : p.eval J.upper = 0) →
              RealRootItem.exact J.upper h ∈ allItems := by
            intro J hJ hRoot
            cases hJ with
            | head =>
              exact hSub _ (isolateAux_lower_root_mem p fuel (leftI :: rightI :: stack) acc final hEq
                rightI (List.Mem.tail _ (List.Mem.head _)) hRoot)
            | tail _ hJ2 =>
              cases hJ2 with
              | head => exact hIUpper hRoot
              | tail _ hMem => exact hTailUpper J hMem hRoot
          obtain ⟨d, hd, hBound⟩ := isolateAux_lower p gPos allItems fuel (leftI :: rightI :: stack) acc final
            hEq hSub hSplitUpper
          refine ⟨d, hd, fun J hJ x hx hAway => ?_⟩
          cases hJ with
          | head =>
            if hLeM : x ≤ m then
              exact hBound leftI (List.Mem.head _) x ⟨hx.1, hLeM⟩ hAway
            else
              exact hBound rightI (List.Mem.tail _ (List.Mem.head _)) x ⟨(lt_of_not_ge_direct hLeM).le, hx.2⟩ hAway
          | tail _ hMem =>
            exact hBound J (List.Mem.tail _ (List.Mem.tail _ hMem)) x hx hAway

/-- Completeness of `tryIsolate`: every point `x ∈ I` separated by `g > 0` from all isolated items
satisfies a uniform positive lower bound `|p.eval x| ≥ δ > 0`. -/
theorem tryIsolate_lower (p : CoordinatePolynomial) (I : Bounds) (fuel : Nat)
    {items : List (RealRootItem p)} (hIso : tryIsolate p I fuel = some items)
    {g : Rational} (gPos : 0 < g) :
    ∃ δ : Rational, 0 < δ ∧ ∀ x : Rational, I.Contains x →
      (∀ item ∈ items, AwayFromItem p g x item) → δ ≤ p.eval x ∨ p.eval x ≤ -δ := by
  unfold tryIsolate at hIso
  cases hAux : isolateAux p fuel [I] [] with
  | none => rw [hAux] at hIso; cases hIso
  | some base =>
    rw [hAux] at hIso
    dsimp only at hIso
    split at hIso
    · rename_i hb
      have hItems := Option.some.inj hIso
      subst hItems
      obtain ⟨δ, hδ, hB⟩ := isolateAux_lower p gPos (base ++ [.exact I.upper hb]) fuel [I] [] base hAux
        (fun _ hm => mem_append_left_direct _ _ hm)
        (fun J hJ hRoot => by
          cases hJ with
          | head => exact mem_append_right_direct _ _ (List.Mem.head _)
          | tail _ hNil => cases hNil)
      exact ⟨δ, hδ, fun x hx hAway => hB I (List.Mem.head _) x hx hAway⟩
    · rename_i hb
      have hItems := Option.some.inj hIso
      subst hItems
      obtain ⟨δ, hδ, hB⟩ := isolateAux_lower p gPos base fuel [I] [] base hAux
        (fun _ hm => hm)
        (fun J hJ hRoot => by
          cases hJ with
          | head => exact False.elim (hb hRoot)
          | tail _ hNil => cases hNil)
      exact ⟨δ, hδ, fun x hx hAway => hB I (List.Mem.head _) x hx hAway⟩

end Purelib.RootIsolation.Real.SlopeHorner
end
