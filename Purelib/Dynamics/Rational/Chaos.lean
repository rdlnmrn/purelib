module

public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Dynamics.Rational.BracketCycle
public import Purelib.Dynamics.Rational.Covering
public import Purelib.Dynamics.Rational.Entropy
public import Purelib.Dynamics.Rational.OrbitBracket
public import Purelib.Dynamics.Rational.PeriodThree
public import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Enclosure.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Literal-rational finite-horizon Li–Yorke chaos and rational cylinder streams

Constructs both:
1. A computable **rational cylinder stream** `k ↦ (I_k, J_k)` of nested
   contracting rational brackets (`width = W_0 / 2 ^ k`) exhibiting infinite
   alternation of rational proximity (`≤ W_0 / 2 ^ (k + 1)`) and uniform
   separation (`≥ δ`) plus scheduled separation from every period `p ≥ 1`,
   without any Cauchy completion or real-channel infrastructure.
2. The **finite-horizon literal-`ℚ` Li–Yorke theorem**: for any strict
   rational Fibonacci cover, any tolerance `ε > 0`, any alternation count `M`,
   and any finite list of periodic brackets to avoid, produces explicit
   rational numbers `x, y ∈ ℚ` and strictly increasing times
   `n_0 < m_0 < … < n_{M-1} < m_{M-1}` with `< ε` proximity at `n_r`,
   `≥ δ` separation at `m_r`, and certified separation from every avoided
   periodic bracket.
-/

public section

namespace Purelib.Dynamics.Rational.Chaos

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Function (iterateMap iterateMap_add)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Rational.Enclosure.Basic (evaluate evaluate_contains)
open Purelib.Dynamics.Rational.BracketCycle
  (absDiff absDiff_comm absDiff_nonneg absDiff_triangle sub_le_absDiff absDiff_le_width
   linearLipschitz absDiff_eval_le one_le_linearLipschitz
   bisectionDepth)
open Purelib.Dynamics.Rational.Covering
open Purelib.Dynamics.Rational.Entropy
  (RatFibonacciCover intervalMidpoint intervalMidpoint_contains)
open Purelib.Dynamics.Rational.OrbitBracket
  (RatPeriodicBracket returnPoly eval_returnPoly)
open Purelib.Dynamics.Rational.PeriodThree (quad29Over16)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-! ### Rational halving and division helpers -/

private theorem div_four_add_div_four_lt {w : Rational} (hw : 0 < w) : w / 4 + w / 4 < w := by
  have h4pos : (0 : Rational) < 4 := by decide
  have h4ne : (4 : Rational) ≠ 0 := by decide
  have hmul : (w / 4 + w / 4) * 4 < w * 4 := by
    have hl : (w / 4 + w / 4) * 4 = 2 * w := by
      calc
        (w / 4 + w / 4) * 4 = (w / 4) * 4 + (w / 4) * 4 := by ring1
        _ = w + w := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h4ne]
        _ = 2 * w := by ring1
    rw [hl]
    have h24 : (2 : Rational) < 4 := by decide
    have h := Arithmetic.mul_lt_mul_of_pos_right_direct h24 hw
    have hr : 4 * w = w * 4 := by ring1
    rw [hr] at h; exact h
  exact Arithmetic.lt_of_mul_lt_mul_right_direct hmul h4pos

private theorem div_two_pow_succ (w : Rational) (k : Nat) :
    (w / (2 : Rational) ^ k) / 2 = w / (2 : Rational) ^ (k + 1) := by
  have h2ne : (2 : Rational) ≠ 0 := by decide
  have hpne : (2 : Rational) ^ k ≠ 0 := ne_of_gt (Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) k)
  have hp1ne : (2 : Rational) ^ (k + 1) ≠ 0 :=
    ne_of_gt (Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) (k + 1))
  have hmul : ((w / (2 : Rational) ^ k) / 2) * (2 : Rational) ^ (k + 1) =
      (w / (2 : Rational) ^ (k + 1)) * (2 : Rational) ^ (k + 1) := by
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ hp1ne]
    have hp : (2 : Rational) ^ (k + 1) = 2 * (2 : Rational) ^ k := by ring1
    rw [hp]
    calc
      ((w / (2 : Rational) ^ k) / 2) * (2 * (2 : Rational) ^ k)
          = (((w / (2 : Rational) ^ k) / 2) * 2) * (2 : Rational) ^ k := by ring1
      _ = (w / (2 : Rational) ^ k) * (2 : Rational) ^ k := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h2ne]
      _ = w := Fraction.Field.div_mul_cancel_of_ne _ _ hpne
  have hinv := congrArg (fun z => z * ((2 : Rational) ^ (k + 1))⁻¹) hmul
  have hl : ((w / (2 : Rational) ^ k) / 2) * (2 : Rational) ^ (k + 1) * ((2 : Rational) ^ (k + 1))⁻¹ =
      (w / (2 : Rational) ^ k) / 2 := by
    calc
      ((w / (2 : Rational) ^ k) / 2) * (2 : Rational) ^ (k + 1) * ((2 : Rational) ^ (k + 1))⁻¹
          = ((w / (2 : Rational) ^ k) / 2) * ((2 : Rational) ^ (k + 1) * ((2 : Rational) ^ (k + 1))⁻¹) := by ring1
      _ = ((w / (2 : Rational) ^ k) / 2) * 1 := by
            rw [ExplicitField.mul_inv_cancel _ hp1ne]
      _ = (w / (2 : Rational) ^ k) / 2 := by ring1
  have hr : (w / (2 : Rational) ^ (k + 1)) * (2 : Rational) ^ (k + 1) * ((2 : Rational) ^ (k + 1))⁻¹ =
      w / (2 : Rational) ^ (k + 1) := by
    calc
      (w / (2 : Rational) ^ (k + 1)) * (2 : Rational) ^ (k + 1) * ((2 : Rational) ^ (k + 1))⁻¹
          = (w / (2 : Rational) ^ (k + 1)) * ((2 : Rational) ^ (k + 1) * ((2 : Rational) ^ (k + 1))⁻¹) := by ring1
      _ = (w / (2 : Rational) ^ (k + 1)) * 1 := by
            rw [ExplicitField.mul_inv_cancel _ hp1ne]
      _ = w / (2 : Rational) ^ (k + 1) := by ring1
  rw [hl, hr] at hinv; exact hinv

/-- Left half `[lower, midpoint]` of a closed rational interval. -/
@[expose] def leftHalf (I : Interval.Bounds) : Interval.Bounds :=
  ⟨I.lower, intervalMidpoint I, (intervalMidpoint_contains I).1⟩

/-- Right half `[midpoint, upper]` of a closed rational interval. -/
@[expose] def rightHalf (I : Interval.Bounds) : Interval.Bounds :=
  ⟨intervalMidpoint I, I.upper, (intervalMidpoint_contains I).2⟩

private theorem leftHalf_refines (I : Interval.Bounds) : (leftHalf I).Refines I :=
  ⟨le_rfl, (intervalMidpoint_contains I).2⟩

private theorem rightHalf_refines (I : Interval.Bounds) : (rightHalf I).Refines I :=
  ⟨(intervalMidpoint_contains I).1, le_rfl⟩

private theorem leftHalf_width (I : Interval.Bounds) : (leftHalf I).width = I.width / 2 := by
  have h2ne : (2 : Rational) ≠ 0 := by decide
  unfold leftHalf Interval.Bounds.width intervalMidpoint
  have hmul : ((I.lower + I.upper) / 2 - I.lower) * 2 = ((I.upper - I.lower) / 2) * 2 := by
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ h2ne]
    calc
      ((I.lower + I.upper) / 2 - I.lower) * 2
          = ((I.lower + I.upper) / 2) * 2 - 2 * I.lower := by ring1
      _ = (I.lower + I.upper) - 2 * I.lower := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h2ne]
      _ = I.upper - I.lower := by ring1
  have h := congrArg (fun z => z * (2 : Rational)⁻¹) hmul
  have hcancel : ∀ z : Rational, z * 2 * (2 : Rational)⁻¹ = z := fun z => by
    calc
      z * 2 * (2 : Rational)⁻¹ = z * (2 * (2 : Rational)⁻¹) := by ring1
      _ = z * 1 := by rw [ExplicitField.mul_inv_cancel (2 : Rational) h2ne]
      _ = z := by ring1
  rw [hcancel, hcancel] at h; exact h

private theorem rightHalf_width (I : Interval.Bounds) : (rightHalf I).width = I.width / 2 := by
  have h2ne : (2 : Rational) ≠ 0 := by decide
  unfold rightHalf Interval.Bounds.width intervalMidpoint
  have hmul : (I.upper - (I.lower + I.upper) / 2) * 2 = ((I.upper - I.lower) / 2) * 2 := by
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ h2ne]
    calc
      (I.upper - (I.lower + I.upper) / 2) * 2
          = 2 * I.upper - ((I.lower + I.upper) / 2) * 2 := by ring1
      _ = 2 * I.upper - (I.lower + I.upper) := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h2ne]
      _ = I.upper - I.lower := by ring1
  have h := congrArg (fun z => z * (2 : Rational)⁻¹) hmul
  have hcancel : ∀ z : Rational, z * 2 * (2 : Rational)⁻¹ = z := fun z => by
    calc
      z * 2 * (2 : Rational)⁻¹ = z * (2 * (2 : Rational)⁻¹) := by ring1
      _ = z * 1 := by rw [ExplicitField.mul_inv_cancel (2 : Rational) h2ne]
      _ = z := by ring1
  rw [hcancel, hcancel] at h; exact h

private theorem absDiff_lt_half_of_le_div {L eta c : Rational}
    (hLpos : 0 < L) (hcPos : 0 < c) (hEta : eta ≤ c / (2 * L)) :
    L * eta < c := by
  have h2Lpos : 0 < 2 * L := Arithmetic.mul_pos_direct (by decide) hLpos
  have h2Lne : 2 * L ≠ 0 := ne_of_gt h2Lpos
  have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hEta hLpos.le
  have h2 : L * (c / (2 * L)) = c / 2 := by
    have hmul : (L * (c / (2 * L))) * (2 * L) = (c / 2) * (2 * L) := by
      have h2ne : (2 : Rational) ≠ 0 := by decide
      calc
        L * (c / (2 * L)) * (2 * L) = L * ((c / (2 * L)) * (2 * L)) := by ring1
        _ = L * c := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h2Lne]
        _ = (c / 2) * 2 * L := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h2ne]; ring1
        _ = (c / 2) * (2 * L) := by ring1
    have h := congrArg (fun z => z * (2 * L)⁻¹) hmul
    have hcancel : ∀ z : Rational, z * (2 * L) * (2 * L)⁻¹ = z := fun z => by
      calc
        z * (2 * L) * (2 * L)⁻¹ = z * ((2 * L) * (2 * L)⁻¹) := by ring1
        _ = z * 1 := by rw [ExplicitField.mul_inv_cancel (2 * L) h2Lne]
        _ = z := by ring1
    rw [hcancel, hcancel] at h; exact h
  rw [h2] at h1
  have hhalfLt : c / 2 < c := by
    have h2pos : (0 : Rational) < 2 := by decide
    have h2ne : (2 : Rational) ≠ 0 := by decide
    have hmul : (c / 2) * 2 < c * 2 := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ h2ne]
      have h12 : (1 : Rational) < 2 := by decide
      have h := Arithmetic.mul_lt_mul_of_pos_left_direct hcPos h12
      have hl : c * 1 = c := by ring1
      rw [hl] at h; exact h
    by_cases hle : c ≤ c / 2
    · exfalso
      exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hle h2pos.le) hmul)
    · exact lt_of_not_ge hle
  exact lt_of_le_of_lt h1 hhalfLt

/-! ### Strict rational covering and strict Fibonacci covers -/

/-- Strict oriented rational endpoint covering: endpoints map strictly past target endpoints. -/
@[expose] def StrictRatCover (P : CoordinatePolynomial) (orient : Orientation)
    (source target : Interval.Bounds) : Prop :=
  match orient with
  | .inc => P.eval source.lower < target.lower ∧ target.upper < P.eval source.upper
  | .dec => P.eval source.upper < target.lower ∧ target.upper < P.eval source.lower

/-- Every `StrictRatCover` induces a weak `RatCover`. -/
theorem StrictRatCover.toRatCover {P : CoordinatePolynomial} {orient : Orientation}
    {source target : Interval.Bounds} (h : StrictRatCover P orient source target) :
    RatCover P orient source target := by
  cases orient with
  | inc => exact ⟨h.1.le, h.2.le⟩
  | dec => exact ⟨h.1.le, h.2.le⟩

set_option genInjectivity false in
/-- A disjoint rational Fibonacci cover whose three endpoint coverings `A → B`, `B → A`,
and `B → B` are all strict. -/
structure StrictRatFibonacciCover (P : CoordinatePolynomial) where
  /-- Underlying disjoint Fibonacci cover. -/
  toFib : RatFibonacciCover P
  /-- Strict covering `A → B`. -/
  strictAB : StrictRatCover P toFib.edges.oAB toFib.regA toFib.regB
  /-- Strict covering `B → A`. -/
  strictBA : StrictRatCover P toFib.edges.oBA toFib.regB toFib.regA
  /-- Strict covering `B → B`. -/
  strictBB : StrictRatCover P toFib.edges.oBB toFib.regB toFib.regB

constructive_injectivity StrictRatFibonacciCover

/-- Build a `StrictRatFibonacciCover P` from a single-strict rational three-cycle covering
`a < b < c`, `P(a) ≤ b`, `c < P(b)`, `P(c) ≤ a` (weak `≤` at `a` and `c` suffices!). -/
def StrictRatFibonacciCover.ofStrictThree {P : CoordinatePolynomial}
    (a b c : Rational) (hab : a < b) (hbc : b < c)
    (hPa : P.eval a ≤ b) (hPb : c < P.eval b) (hPc : P.eval c ≤ a) :
    StrictRatFibonacciCover P := by
  let D : Interval.Bounds := ⟨a, c, (hab.trans hbc).le⟩
  let L := linearLipschitz P D
  have hLpos : 0 < L := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz P D)
  have hbaPos : 0 < b - a := Arithmetic.sub_pos_direct hab
  have hcbPos : 0 < c - b := Arithmetic.sub_pos_direct hbc
  have hPkPos : 0 < P.eval b - c := Arithmetic.sub_pos_direct hPb
  have h4pos : (0 : Rational) < 4 := by decide
  have h2Lpos : 0 < 2 * L := Arithmetic.mul_pos_direct (by decide) hLpos
  let eps : Rational := min (min ((b - a) / 4) ((c - b) / 4)) ((P.eval b - c) / (2 * L))
  have hEpsPos : 0 < eps := Basic.lt_min
    (Basic.lt_min (Field.div_pos_direct hbaPos h4pos) (Field.div_pos_direct hcbPos h4pos))
    (Field.div_pos_direct hPkPos h2Lpos)
  have hEpsLtBA : eps < b - a := by
    have h1 : eps ≤ (b - a) / 4 := (Basic.min_le_left _ _).trans (Basic.min_le_left _ _)
    have h2 : (b - a) / 4 < (b - a) / 4 + (b - a) / 4 := by
      have h := Arithmetic.add_lt_add_left_direct (Field.div_pos_direct hbaPos h4pos) ((b - a) / 4)
      have hl : (b - a) / 4 + 0 = (b - a) / 4 := by ring1
      rw [hl] at h; exact h
    exact lt_of_le_of_lt h1 (h2.trans (div_four_add_div_four_lt hbaPos))
  have hEpsLtCB : eps < c - b := by
    have h1 : eps ≤ (c - b) / 4 := (Basic.min_le_left _ _).trans (Basic.min_le_right _ _)
    have h2 : (c - b) / 4 < (c - b) / 4 + (c - b) / 4 := by
      have h := Arithmetic.add_lt_add_left_direct (Field.div_pos_direct hcbPos h4pos) ((c - b) / 4)
      have hl : (c - b) / 4 + 0 = (c - b) / 4 := by ring1
      rw [hl] at h; exact h
    exact lt_of_le_of_lt h1 (h2.trans (div_four_add_div_four_lt hcbPos))
  have haLtBm : a < b - eps := by
    have h := Arithmetic.add_lt_add_right_direct hEpsLtBA (a - eps)
    have hl : eps + (a - eps) = a := by ring1
    have hr : b - a + (a - eps) = b - eps := by ring1
    rw [hl, hr] at h; exact h
  have hBpLtC : b + eps < c := by
    have h := Arithmetic.add_lt_add_right_direct hEpsLtCB b
    have hl : eps + b = b + eps := by ring1
    have hr : c - b + b = c := by ring1
    rw [hl, hr] at h; exact h
  have hBmLtBp : b - eps < b + eps := by
    have h2e : 0 < 2 * eps := Arithmetic.mul_pos_direct (by decide) hEpsPos
    have h := Arithmetic.add_lt_add_left_direct h2e (b - eps)
    have hl : b - eps + 0 = b - eps := by ring1
    have hr : b - eps + 2 * eps = b + eps := by ring1
    rw [hl, hr] at h; exact h
  have hLEpsLt : L * eps < P.eval b - c :=
    absDiff_lt_half_of_le_div hLpos hPkPos (Basic.min_le_right _ _)
  have hBmInD : D.Contains (b - eps) := ⟨haLtBm.le, (hBmLtBp.trans hBpLtC).le⟩
  have hBpInD : D.Contains (b + eps) := ⟨(haLtBm.trans hBmLtBp).le, hBpLtC.le⟩
  have hBInD : D.Contains b := ⟨hab.le, hbc.le⟩
  have hPBmGtC : c < P.eval (b - eps) := by
    have hlip := absDiff_eval_le P D hBInD hBmInD
    have hAbs : absDiff b (b - eps) = eps := by
      rw [absDiff_comm]; unfold absDiff
      have hle : b - eps ≤ b := by
        have h := Arithmetic.add_le_add_direct (le_refl (b - eps)) hEpsPos.le
        have hl : b - eps + 0 = b - eps := by ring1
        have hr : b - eps + eps = b := by ring1
        rw [hl, hr] at h; exact h
      rw [ite_eq_left hle]; ring1
    rw [hAbs] at hlip
    have hdiff := lt_of_le_of_lt
      ((sub_le_absDiff (P.eval b) (P.eval (b - eps))).trans hlip) hLEpsLt
    have h := Arithmetic.add_lt_add_right_direct hdiff (P.eval (b - eps) + c - P.eval b)
    have hl : P.eval b - P.eval (b - eps) + (P.eval (b - eps) + c - P.eval b) = c := by ring1
    have hr : P.eval b - c + (P.eval (b - eps) + c - P.eval b) = P.eval (b - eps) := by ring1
    rw [hl, hr] at h; exact h
  have hPBpGtC : c < P.eval (b + eps) := by
    have hlip := absDiff_eval_le P D hBInD hBpInD
    have hAbs : absDiff b (b + eps) = eps := by
      unfold absDiff
      have hle : b ≤ b + eps := by
        have h := Arithmetic.add_le_add_direct (le_refl b) hEpsPos.le
        have hl : b + 0 = b := by ring1
        rw [hl] at h; exact h
      rw [ite_eq_left hle]; ring1
    rw [hAbs] at hlip
    have hdiff := lt_of_le_of_lt
      ((sub_le_absDiff (P.eval b) (P.eval (b + eps))).trans hlip) hLEpsLt
    have h := Arithmetic.add_lt_add_right_direct hdiff (P.eval (b + eps) + c - P.eval b)
    have hl : P.eval b - P.eval (b + eps) + (P.eval (b + eps) + c - P.eval b) = c := by ring1
    have hr : P.eval b - c + (P.eval (b + eps) + c - P.eval b) = P.eval (b + eps) := by ring1
    rw [hl, hr] at h; exact h
  have hBLtBp : b < b + eps := by
    have h := Arithmetic.add_lt_add_left_direct hEpsPos b
    have hl : b + 0 = b := by ring1
    rw [hl] at h; exact h
  -- Shrink `regA`'s left endpoint `a` inward to `a + epsA` so `P(c) ≤ a < a + epsA` and `P(a + epsA) < b + eps`.
  have hBmSubAPos : 0 < (b - eps) - a := Arithmetic.sub_pos_direct haLtBm
  let epsA : Rational := min (((b - eps) - a) / 4) (eps / (2 * L))
  have hEpsAPos : 0 < epsA := Basic.lt_min
    (Field.div_pos_direct hBmSubAPos h4pos) (Field.div_pos_direct hEpsPos h2Lpos)
  have hEpsALt : epsA < (b - eps) - a := by
    have h1 : epsA ≤ ((b - eps) - a) / 4 := Basic.min_le_left _ _
    have h2 : ((b - eps) - a) / 4 < ((b - eps) - a) / 4 + ((b - eps) - a) / 4 := by
      have h := Arithmetic.add_lt_add_left_direct
        (Field.div_pos_direct hBmSubAPos h4pos) (((b - eps) - a) / 4)
      have hl : ((b - eps) - a) / 4 + 0 = ((b - eps) - a) / 4 := by ring1
      rw [hl] at h; exact h
    exact lt_of_le_of_lt h1 (h2.trans (div_four_add_div_four_lt hBmSubAPos))
  have haLtAp : a < a + epsA := by
    have h := Arithmetic.add_lt_add_left_direct hEpsAPos a
    have hl : a + 0 = a := by ring1
    rw [hl] at h; exact h
  have hApLtBm : a + epsA < b - eps := by
    have h := Arithmetic.add_lt_add_left_direct hEpsALt a
    have hr : a + ((b - eps) - a) = b - eps := by ring1
    rw [hr] at h; exact h
  have hAInD : D.Contains a := ⟨le_rfl, (hab.trans hbc).le⟩
  have hApInD : D.Contains (a + epsA) := ⟨haLtAp.le, (hApLtBm.trans (hBmLtBp.trans hBpLtC)).le⟩
  have hLEpsALt : L * epsA < eps :=
    absDiff_lt_half_of_le_div hLpos hEpsPos (Basic.min_le_right _ _)
  have hPApLtBp : P.eval (a + epsA) < b + eps := by
    have hlip := absDiff_eval_le P D hApInD hAInD
    have hAbs : absDiff (a + epsA) a = epsA := by
      rw [absDiff_comm]; unfold absDiff
      rw [ite_eq_left haLtAp.le]; ring1
    rw [hAbs] at hlip
    have hdiff := lt_of_le_of_lt
      ((sub_le_absDiff (P.eval (a + epsA)) (P.eval a)).trans hlip) hLEpsALt
    have h1 := Arithmetic.add_lt_add_right_direct hdiff (P.eval a)
    have hl : P.eval (a + epsA) - P.eval a + P.eval a = P.eval (a + epsA) := by ring1
    rw [hl] at h1
    have h2 : eps + P.eval a ≤ b + eps := by
      have ha := Arithmetic.add_le_add_direct (le_refl eps) hPa
      have hr : eps + b = b + eps := by ring1
      rw [hr] at ha; exact ha
    exact lt_of_lt_of_le h1 h2
  let regA : Interval.Bounds := ⟨a + epsA, b - eps, hApLtBm.le⟩
  let regB : Interval.Bounds := ⟨b + eps, c, hBpLtC.le⟩
  have hsAB : StrictRatCover P .inc regA regB := ⟨hPApLtBp, hPBmGtC⟩
  have hsBA : StrictRatCover P .dec regB regA :=
    ⟨lt_of_le_of_lt hPc haLtAp, (hBmLtBp.trans hBpLtC).trans hPBpGtC⟩
  have hsBB : StrictRatCover P .dec regB regB :=
    ⟨lt_of_le_of_lt hPc (hab.trans hBLtBp), hPBpGtC⟩
  exact
    { toFib := RatFibonacciCover.ofLeftRight regA regB
        (Arithmetic.sub_pos_direct hApLtBm)
        (Arithmetic.sub_pos_direct hBpLtC)
        hBmLtBp
        hsAB.toRatCover hsBA.toRatCover hsBB.toRatCover
      strictAB := hsAB
      strictBA := hsBA
      strictBB := hsBB }

/-- Build a `StrictRatFibonacciCover P` directly from any `Entropy.StrictRatThreeCover P`. -/
def StrictRatFibonacciCover.ofStrictThreeCover {P : CoordinatePolynomial}
    (stc : Entropy.StrictRatThreeCover P) : StrictRatFibonacciCover P :=
  StrictRatFibonacciCover.ofStrictThree stc.a stc.b stc.c stc.hab stc.hbc stc.hPa stc.hPb stc.hPc

/-! ### Endpoint-boost pullback for strict covers -/

private theorem div_two_pow_antitone {w : Rational} (hw : 0 ≤ w) {a b : Nat} (hab : a ≤ b) :
    w / (2 : Rational) ^ b ≤ w / (2 : Rational) ^ a := by
  have hstep : ∀ d : Nat, w / (2 : Rational) ^ (a + d) ≤ w / (2 : Rational) ^ a := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
        rw [← Nat.add_assoc, ← div_two_pow_succ]
        have hnn : 0 ≤ w / (2 : Rational) ^ (a + d) :=
          Field.div_nonneg_direct hw (Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) (a + d)).le
        have hhalf : (w / (2 : Rational) ^ (a + d)) / 2 ≤ w / (2 : Rational) ^ (a + d) := by
          have h2pos : (0 : Rational) < 2 := by decide
          have h2ne : (2 : Rational) ≠ 0 := by decide
          have hmul : ((w / (2 : Rational) ^ (a + d)) / 2) * 2 ≤
              (w / (2 : Rational) ^ (a + d)) * 2 := by
            rw [Fraction.Field.div_mul_cancel_of_ne _ _ h2ne]
            have h12 : (1 : Rational) ≤ 2 := by decide
            have h := Arithmetic.mul_le_mul_of_nonneg_left_direct h12 hnn
            have hl : w / (2 : Rational) ^ (a + d) * 1 = w / (2 : Rational) ^ (a + d) := by ring1
            rw [hl] at h; exact h
          by_cases hgt : w / (2 : Rational) ^ (a + d) < (w / (2 : Rational) ^ (a + d)) / 2
          · exfalso
            exact lt_irrefl _ (lt_of_lt_of_le
              (Arithmetic.mul_lt_mul_of_pos_right_direct hgt h2pos) hmul)
          · exact le_of_not_gt hgt
        exact hhalf.trans ih
  have heq : a + (b - a) = b := Nat.add_sub_of_le hab
  have h := hstep (b - a)
  rw [heq] at h; exact h

private theorem strictRatCover_of_comp {Q Q1 Q2 : CoordinatePolynomial} {o : Orientation}
    {I K : Interval.Bounds}
    (heq : ∀ x, Q.eval x = Q2.eval (Q1.eval x))
    (h : match o with
      | .inc => Q2.eval (Q1.eval I.lower) < K.lower ∧ K.upper < Q2.eval (Q1.eval I.upper)
      | .dec => Q2.eval (Q1.eval I.upper) < K.lower ∧ K.upper < Q2.eval (Q1.eval I.lower)) :
    StrictRatCover Q o I K := by
  cases o with
  | inc => exact ⟨by rw [heq]; exact h.1, by rw [heq]; exact h.2⟩
  | dec => exact ⟨by rw [heq]; exact h.1, by rw [heq]; exact h.2⟩

private def roundScale : Rational := Fraction.Cast.fromInt (Int.ofNat (Nat.pow 2 128))

private theorem roundScale_pos : (0 : Rational) < roundScale := by
  unfold roundScale
  have hcast : Fraction.Cast.fromInt (Int.ofNat (Nat.pow 2 128)) = ((Nat.pow 2 128 : Nat) : Rational) :=
    (Fraction.Cast.natCast_eq_fromInt (Nat.pow 2 128)).symm
  rw [hcast]
  exact Fraction.Cast.Order.natCast_pos_direct (Nat.pow_pos (by decide : 0 < 2))

private def roundDown128 (x : Rational) : Rational :=
  Fraction.Cast.fromInt (Rounding.Floor.floor (x * roundScale)) / roundScale

private def roundUp128 (x : Rational) : Rational :=
  Fraction.Cast.fromInt (Rounding.Floor.ceil (x * roundScale)) / roundScale

private theorem roundDown128_le (x : Rational) : roundDown128 x ≤ x := by
  unfold roundDown128
  rw [← Fraction.Cast.intCast_eq_fromInt]
  exact (Field.div_le_iff_pos roundScale_pos).mpr (Rounding.Floor.intCast_floor_le _)

private theorem le_roundUp128 (x : Rational) : x ≤ roundUp128 x := by
  unfold roundUp128
  rw [← Fraction.Cast.intCast_eq_fromInt]
  exact (Field.le_div_iff_pos roundScale_pos).mpr (Rounding.Floor.le_intCast_ceil _)

private def roundOut128 (I : Interval.Bounds) : Interval.Bounds :=
  ⟨roundDown128 I.lower, roundUp128 I.upper,
    (roundDown128_le I.lower).trans (I.valid.trans (le_roundUp128 I.upper))⟩

private theorem roundOut128_contains {I : Interval.Bounds} {x : Rational} (hx : I.Contains x) :
    (roundOut128 I).Contains x :=
  ⟨(roundDown128_le I.lower).trans hx.1, hx.2.trans (le_roundUp128 I.upper)⟩

private def evalIterInterval (P : CoordinatePolynomial) : Nat → Interval.Bounds → Interval.Bounds
  | 0, I => roundOut128 I
  | n + 1, I => roundOut128 (evaluate P (evalIterInterval P n I))

private theorem evalIterInterval_contains (P : CoordinatePolynomial) :
    ∀ (n : Nat) (I : Interval.Bounds) {x : Rational},
      I.Contains x → (evalIterInterval P n I).Contains (iterateMap P.eval n x)
  | 0, _, _, hx => roundOut128_contains hx
  | n + 1, I, x, hx => by
      have hsucc : iterateMap P.eval (n + 1) x = P.eval (iterateMap P.eval n x) :=
        iterateMap_add P.eval n 1 x
      rw [hsucc]
      exact roundOut128_contains
        (evaluate_contains P (evalIterInterval P n I) (evalIterInterval_contains P n I hx))

private def evalIterPoint (P : CoordinatePolynomial) (len : Nat) (x : Rational) : Interval.Bounds :=
  evalIterInterval P len ⟨x, x, le_rfl⟩

private theorem evalIterPoint_contains (P : CoordinatePolynomial) (len : Nat) (x : Rational) :
    (evalIterPoint P len x).Contains ((iterPoly P len).eval x) := by
  rw [eval_iterPoly]
  exact evalIterInterval_contains P len ⟨x, x, le_rfl⟩ ⟨le_rfl, le_rfl⟩

private def iterInOpenWorklist (P : CoordinatePolynomial) (len : Nat) (loB hiB : Rational) :
    Nat → List (Rational × Rational) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, (a, b) :: rest =>
      if h : a ≤ b then
        let enc := evalIterInterval P len ⟨a, b, h⟩
        if loB < enc.lower ∧ enc.upper < hiB then
          iterInOpenWorklist P len loB hiB fuel rest
        else if enc.upper ≤ loB ∨ hiB ≤ enc.lower then
          false
        else
          let mid := (a + b) / 2
          iterInOpenWorklist P len loB hiB fuel ((a, mid) :: (mid, b) :: rest)
      else false

private theorem iterInOpenWorklist_spec (P : CoordinatePolynomial) (len : Nat) (loB hiB : Rational) :
    ∀ (fuel : Nat) (work : List (Rational × Rational)),
      iterInOpenWorklist P len loB hiB fuel work = true →
      ∀ ab ∈ work, ∀ x : Rational, ab.1 ≤ x → x ≤ ab.2 →
        loB < (iterPoly P len).eval x ∧ (iterPoly P len).eval x < hiB
  | _, [], _, _, hMem, _, _, _ => nomatch hMem
  | 0, _ :: _, hRes, _, _, _, _, _ => by cases hRes
  | fuel + 1, (a, b) :: rest, hRes, ab, hMem, x, hax, hxb => by
      dsimp only [iterInOpenWorklist] at hRes
      by_cases hab : a ≤ b
      · rw [dite_eq_left hab] at hRes
        by_cases hEnc : loB < (evalIterInterval P len ⟨a, b, hab⟩).lower ∧
            (evalIterInterval P len ⟨a, b, hab⟩).upper < hiB
        · rw [ite_eq_left hEnc] at hRes
          cases hMem with
          | head =>
              rw [eval_iterPoly]
              have hmem := evalIterInterval_contains P len ⟨a, b, hab⟩ ⟨hax, hxb⟩
              exact ⟨lt_of_lt_of_le hEnc.1 hmem.1, lt_of_le_of_lt hmem.2 hEnc.2⟩
          | tail _ hTail =>
              exact iterInOpenWorklist_spec P len loB hiB fuel rest hRes ab hTail x hax hxb
        · rw [ite_eq_right hEnc] at hRes
          by_cases hOut : (evalIterInterval P len ⟨a, b, hab⟩).upper ≤ loB ∨
              hiB ≤ (evalIterInterval P len ⟨a, b, hab⟩).lower
          · rw [ite_eq_left hOut] at hRes; cases hRes
          · rw [ite_eq_right hOut] at hRes
            let mid := (a + b) / 2
            have ih := iterInOpenWorklist_spec P len loB hiB fuel ((a, mid) :: (mid, b) :: rest) hRes
            cases hMem with
            | head =>
                by_cases hxm : x ≤ mid
                · exact ih (a, mid) (List.Mem.head _) x hax hxm
                · exact ih (mid, b) (List.Mem.tail _ (List.Mem.head _)) x (le_of_not_ge hxm) hxb
            | tail _ hTail =>
                exact ih ab (List.Mem.tail _ (List.Mem.tail _ hTail)) x hax hxb
      · rw [dite_eq_right hab] at hRes; cases hRes

private def narrowIterInc (P : CoordinatePolynomial) (len : Nat) (Klo Khi : Rational) :
    Nat → Rational → Rational → Rational × Rational × Option Rational
  | 0, lo, hi => (lo, hi, none)
  | fuel + 1, lo, hi =>
      let mid := (lo + hi) / 2
      let enc := evalIterPoint P len mid
      if enc.upper ≤ Klo then narrowIterInc P len Klo Khi fuel mid hi
      else if Khi ≤ enc.lower then narrowIterInc P len Klo Khi fuel lo mid
      else if Klo < enc.lower ∧ enc.upper < Khi then (lo, hi, some mid)
      else (lo, hi, none)

private def refineIterInc (P : CoordinatePolynomial) (len : Nat) (I J K : Interval.Bounds) :
    Nat → Rational → Rational → Rational → Rational → Option (Rational × Rational)
  | 0, _, _, _, _ => none
  | fuel + 1, lo, midL, midR, hi =>
      let mL := (lo + midL) / 2
      let eML := evalIterPoint P len mL
      let (lo', midL') := if eML.upper ≤ K.lower then (mL, midL) else (lo, mL)
      let mR := (midR + hi) / 2
      let eMR := evalIterPoint P len mR
      let (midR', hi') := if K.upper ≤ eMR.lower then (midR, mR) else (mR, hi)
      let hit : Bool :=
        if I.lower < lo' then
          if lo' < hi' then
            if hi' < I.upper then
              let elo := evalIterPoint P len lo'
              let ehi := evalIterPoint P len hi'
              if J.lower < elo.lower then
                if elo.upper ≤ K.lower then
                  if K.upper ≤ ehi.lower then
                    if ehi.upper < J.upper then
                      iterInOpenWorklist P len J.lower J.upper 1024 [(lo', hi')]
                    else false
                  else false
                else false
              else false
            else false
          else false
        else false
      if hit then some (lo', hi')
      else refineIterInc P len I J K fuel lo' midL' midR' hi'

private def fastDyadicIterPullbackInc (P : CoordinatePolynomial) (len : Nat)
    (I J K : Interval.Bounds) : Option (PullbackStep (iterPoly P len) .inc I J K) :=
  let (lo0, hi0, omid) := narrowIterInc P len K.lower K.upper 1024 I.lower I.upper
  let cand :=
    match omid with
    | some mid => refineIterInc P len I J K 1024 lo0 mid mid hi0
    | none => none
  match cand with
  | none => none
  | some (lo, hi) =>
      if h1 : I.lower < lo then
        if h2 : lo < hi then
          if h3 : hi < I.upper then
            if h4 : (evalIterPoint P len lo).upper ≤ K.lower then
              if h5 : K.upper ≤ (evalIterPoint P len hi).lower then
                if h6 : iterInOpenWorklist P len J.lower J.upper 1024 [(lo, hi)] = true then
                  let sub : Interval.Bounds := ⟨lo, hi, h2.le⟩
                  some
                    { sub := sub
                      interior := ⟨h1, h2, h3⟩
                      cover :=
                        ⟨(evalIterPoint_contains P len lo).2.trans h4,
                         h5.trans (evalIterPoint_contains P len hi).1⟩
                      mapsInto := fun x hx =>
                        iterInOpenWorklist_spec P len J.lower J.upper 1024 [(lo, hi)] h6
                          (lo, hi) (List.Mem.head _) x hx.1 hx.2 }
                else none
              else none
            else none
          else none
        else none
      else none

private def narrowIterDec (P : CoordinatePolynomial) (len : Nat) (Klo Khi : Rational) :
    Nat → Rational → Rational → Rational × Rational × Option Rational
  | 0, lo, hi => (lo, hi, none)
  | fuel + 1, lo, hi =>
      let mid := (lo + hi) / 2
      let enc := evalIterPoint P len mid
      if Khi ≤ enc.lower then narrowIterDec P len Klo Khi fuel mid hi
      else if enc.upper ≤ Klo then narrowIterDec P len Klo Khi fuel lo mid
      else if Klo < enc.lower ∧ enc.upper < Khi then (lo, hi, some mid)
      else (lo, hi, none)

private def refineIterDec (P : CoordinatePolynomial) (len : Nat) (I J K : Interval.Bounds) :
    Nat → Rational → Rational → Rational → Rational → Option (Rational × Rational)
  | 0, _, _, _, _ => none
  | fuel + 1, lo, midL, midR, hi =>
      let mL := (lo + midL) / 2
      let eML := evalIterPoint P len mL
      let (lo', midL') := if K.upper ≤ eML.lower then (mL, midL) else (lo, mL)
      let mR := (midR + hi) / 2
      let eMR := evalIterPoint P len mR
      let (midR', hi') := if eMR.upper ≤ K.lower then (midR, mR) else (mR, hi)
      let hit : Bool :=
        if I.lower < lo' then
          if lo' < hi' then
            if hi' < I.upper then
              let elo := evalIterPoint P len lo'
              let ehi := evalIterPoint P len hi'
              if J.lower < ehi.lower then
                if ehi.upper ≤ K.lower then
                  if K.upper ≤ elo.lower then
                    if elo.upper < J.upper then
                      iterInOpenWorklist P len J.lower J.upper 1024 [(lo', hi')]
                    else false
                  else false
                else false
              else false
            else false
          else false
        else false
      if hit then some (lo', hi')
      else refineIterDec P len I J K fuel lo' midL' midR' hi'

private def fastDyadicIterPullbackDec (P : CoordinatePolynomial) (len : Nat)
    (I J K : Interval.Bounds) : Option (PullbackStep (iterPoly P len) .dec I J K) :=
  let (lo0, hi0, omid) := narrowIterDec P len K.lower K.upper 1024 I.lower I.upper
  let cand :=
    match omid with
    | some mid => refineIterDec P len I J K 1024 lo0 mid mid hi0
    | none => none
  match cand with
  | none => none
  | some (lo, hi) =>
      if h1 : I.lower < lo then
        if h2 : lo < hi then
          if h3 : hi < I.upper then
            if h4 : (evalIterPoint P len hi).upper ≤ K.lower then
              if h5 : K.upper ≤ (evalIterPoint P len lo).lower then
                if h6 : iterInOpenWorklist P len J.lower J.upper 1024 [(lo, hi)] = true then
                  let sub : Interval.Bounds := ⟨lo, hi, h2.le⟩
                  some
                    { sub := sub
                      interior := ⟨h1, h2, h3⟩
                      cover :=
                        ⟨(evalIterPoint_contains P len hi).2.trans h4,
                         h5.trans (evalIterPoint_contains P len lo).1⟩
                      mapsInto := fun x hx =>
                        iterInOpenWorklist_spec P len J.lower J.upper 1024 [(lo, hi)] h6
                          (lo, hi) (List.Mem.head _) x hx.1 hx.2 }
                else none
              else none
            else none
          else none
        else none
      else none

private def pullbackStepIter (P : CoordinatePolynomial) (len : Nat) (orient : Orientation)
    (I J K : Interval.Bounds) (hI : 0 < I.width)
    (hcov : RatCover (iterPoly P len) orient I J) (hJK : InteriorSub J K) :
    PullbackStep (iterPoly P len) orient I J K :=
  match orient with
  | .inc =>
      match fastDyadicIterPullbackInc P len I J K with
      | some st => st
      | none => pullbackStep (iterPoly P len) .inc I J K hI hcov hJK
  | .dec =>
      match fastDyadicIterPullbackDec P len I J K with
      | some st => st
      | none => pullbackStep (iterPoly P len) .dec I J K hI hcov hJK

/-- Endpoint-boost composition with a custom pullback solver for `Q1`: given `Q1` covering `J`
on `I` and `Q2` strictly covering `K` on `J`, pull back a cushioned interior subinterval of `J`
to obtain `sub ⊂ int(I)` such that `Q1(sub) ⊂ int(J)` and `Q2 ∘ Q1` strictly covers `K`. -/
private def composeStrictStepWith (Q1 Q2 : CoordinatePolynomial) (o1 o2 : Orientation)
    (I J K : Interval.Bounds) (hJw : 0 < J.width)
    (hCov2 : StrictRatCover Q2 o2 J K)
    (pbFn : (J' : Interval.Bounds) → InteriorSub J J' → PullbackStep Q1 o1 I J J') :
    { sub : Interval.Bounds //
        InteriorSub I sub ∧
        (∀ x : Rational, sub.Contains x → J.lower < Q1.eval x ∧ Q1.eval x < J.upper) ∧
        (match o1.mul o2 with
         | .inc => Q2.eval (Q1.eval sub.lower) < K.lower ∧ K.upper < Q2.eval (Q1.eval sub.upper)
         | .dec => Q2.eval (Q1.eval sub.upper) < K.lower ∧ K.upper < Q2.eval (Q1.eval sub.lower)) } := by
  let L2 := linearLipschitz Q2 J
  have hL2pos : 0 < L2 := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz Q2 J)
  let clearLo : Rational := match o2 with
    | .inc => K.lower - Q2.eval J.lower
    | .dec => K.lower - Q2.eval J.upper
  let clearHi : Rational := match o2 with
    | .inc => Q2.eval J.upper - K.upper
    | .dec => Q2.eval J.lower - K.upper
  have hCLoPos : 0 < clearLo := by
    cases o2 with
    | inc => exact Arithmetic.sub_pos_direct hCov2.1
    | dec => exact Arithmetic.sub_pos_direct hCov2.1
  have hCHiPos : 0 < clearHi := by
    cases o2 with
    | inc => exact Arithmetic.sub_pos_direct hCov2.2
    | dec => exact Arithmetic.sub_pos_direct hCov2.2
  let clr := min clearLo clearHi
  have hClrPos : 0 < clr := Basic.lt_min hCLoPos hCHiPos
  have h4pos : (0 : Rational) < 4 := by decide
  have h2Lpos : 0 < 2 * L2 := Arithmetic.mul_pos_direct (by decide) hL2pos
  let eta := min (J.width / 4) (clr / (2 * L2))
  have hEtaPos : 0 < eta := Basic.lt_min
    (Field.div_pos_direct hJw h4pos) (Field.div_pos_direct hClrPos h2Lpos)
  have h2Eta : eta + eta < J.width := by
    have h1 : eta ≤ J.width / 4 := Basic.min_le_left _ _
    exact lt_of_le_of_lt (Arithmetic.add_le_add_direct h1 h1) (div_four_add_div_four_lt hJw)
  let J' := shrinkInterval J eta hEtaPos h2Eta
  have hJ'int : InteriorSub J J' := shrinkInterval_interior J eta hEtaPos h2Eta
  let st := pbFn J' hJ'int
  have hL2EtaLt : L2 * eta < clr :=
    absDiff_lt_half_of_le_div hL2pos hClrPos (Basic.min_le_right _ _)
  have hNearLo : ∀ y : Rational, J.Contains y → y ≤ J.lower + eta →
      absDiff (Q2.eval y) (Q2.eval J.lower) < clr := fun y hy hyLe => by
    have hlip := absDiff_eval_le Q2 J hy ⟨le_rfl, J.valid⟩
    have hdy : absDiff y J.lower ≤ eta := by
      rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hy.1]
      have h := Arithmetic.add_le_add_right_direct hyLe (-J.lower)
      have hl : y + -J.lower = y - J.lower := by ring1
      have hr : J.lower + eta + -J.lower = eta := by ring1
      rw [hl, hr] at h; exact h
    exact lt_of_le_of_lt
      (hlip.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hdy hL2pos.le)) hL2EtaLt
  have hNearHi : ∀ y : Rational, J.Contains y → J.upper - eta ≤ y →
      absDiff (Q2.eval y) (Q2.eval J.upper) < clr := fun y hy hyGe => by
    have hlip := absDiff_eval_le Q2 J hy ⟨J.valid, le_rfl⟩
    have hdy : absDiff y J.upper ≤ eta := by
      unfold absDiff; rw [ite_eq_left hy.2]
      have h := Arithmetic.add_le_add_right_direct hyGe (eta - y)
      have hl : J.upper - eta + (eta - y) = J.upper - y := by ring1
      have hr : y + (eta - y) = eta := by ring1
      rw [hl, hr] at h; exact h
    exact lt_of_le_of_lt
      (hlip.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hdy hL2pos.le)) hL2EtaLt
  have hLtKLo : ∀ {y c0 : Rational}, absDiff (Q2.eval y) c0 < K.lower - c0 → Q2.eval y < K.lower :=
    fun {y c0} h => by
      have h1 := lt_of_le_of_lt (sub_le_absDiff (Q2.eval y) c0) h
      have h2 := Arithmetic.add_lt_add_right_direct h1 c0
      have hl : Q2.eval y - c0 + c0 = Q2.eval y := by ring1
      have hr : K.lower - c0 + c0 = K.lower := by ring1
      rw [hl, hr] at h2; exact h2
  have hGtKHi : ∀ {y c0 : Rational}, absDiff (Q2.eval y) c0 < c0 - K.upper → K.upper < Q2.eval y :=
    fun {y c0} h => by
      rw [absDiff_comm] at h
      have h1 := lt_of_le_of_lt (sub_le_absDiff c0 (Q2.eval y)) h
      have h2 := Arithmetic.add_lt_add_right_direct h1 (Q2.eval y + K.upper - c0)
      have hl : c0 - Q2.eval y + (Q2.eval y + K.upper - c0) = K.upper := by ring1
      have hr : c0 - K.upper + (Q2.eval y + K.upper - c0) = Q2.eval y := by ring1
      rw [hl, hr] at h2; exact h2
  have hLoInJ : J.Contains (Q1.eval st.sub.lower) := by
    have h := st.mapsInto st.sub.lower ⟨le_rfl, st.sub.valid⟩; exact ⟨h.1.le, h.2.le⟩
  have hHiInJ : J.Contains (Q1.eval st.sub.upper) := by
    have h := st.mapsInto st.sub.upper ⟨st.sub.valid, le_rfl⟩; exact ⟨h.1.le, h.2.le⟩
  refine ⟨st.sub, st.interior, st.mapsInto, ?_⟩
  cases o1 with
  | inc =>
      cases o2 with
      | inc =>
          exact
            ⟨hLtKLo (lt_of_lt_of_le (hNearLo _ hLoInJ st.cover.1) (Basic.min_le_left _ _)),
             hGtKHi (lt_of_lt_of_le (hNearHi _ hHiInJ st.cover.2) (Basic.min_le_right _ _))⟩
      | dec =>
          exact
            ⟨hLtKLo (lt_of_lt_of_le (hNearHi _ hHiInJ st.cover.2) (Basic.min_le_left _ _)),
             hGtKHi (lt_of_lt_of_le (hNearLo _ hLoInJ st.cover.1) (Basic.min_le_right _ _))⟩
  | dec =>
      cases o2 with
      | inc =>
          exact
            ⟨hLtKLo (lt_of_lt_of_le (hNearLo _ hHiInJ st.cover.1) (Basic.min_le_left _ _)),
             hGtKHi (lt_of_lt_of_le (hNearHi _ hLoInJ st.cover.2) (Basic.min_le_right _ _))⟩
      | dec =>
          exact
            ⟨hLtKLo (lt_of_lt_of_le (hNearHi _ hLoInJ st.cover.2) (Basic.min_le_left _ _)),
             hGtKHi (lt_of_lt_of_le (hNearLo _ hHiInJ st.cover.1) (Basic.min_le_right _ _))⟩

/-! ### Composable strict rational boxes (`StrictBox`) -/

private def composeStrictStep (Q1 Q2 : CoordinatePolynomial) (o1 o2 : Orientation)
    (I J K : Interval.Bounds) (hIw : 0 < I.width) (hJw : 0 < J.width)
    (hCov1 : RatCover Q1 o1 I J) (hCov2 : StrictRatCover Q2 o2 J K) :=
  composeStrictStepWith Q1 Q2 o1 o2 I J K hJw hCov2
    (fun J' hJ' => pullbackStep Q1 o1 I J J' hIw hCov1 hJ')

set_option genInjectivity false in
/-- A strict rational covering box of length `len`: an interior subinterval `sub ⊂ int(regB)`
contained in a tracked rational `bracket` whose `len`-th iterate strictly covers full `regB`. -/
structure StrictBox {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P) (len : Nat) where
  /-- Interior subinterval `sub ⊂ int(regB)`. -/
  sub : Interval.Bounds
  /-- `sub` lies strictly in the interior of `regB`. -/
  interior : InteriorSub fc.toFib.regB sub
  /-- Tracked rational bracket enclosing `sub`. -/
  bracket : Interval.Bounds
  /-- `sub` refines `bracket`. -/
  inBracket : sub.Refines bracket
  /-- Covering orientation of `iterPoly P len` on `sub`. -/
  orient : Orientation
  /-- `iterPoly P len` strictly covers full `regB` on `sub`. -/
  cover : StrictRatCover (iterPoly P len) orient sub fc.toFib.regB

constructive_injectivity StrictBox

/-- Transport a `StrictBox` across a length equality without changing `sub` or `bracket`. -/
private def StrictBox.castLen {P : CoordinatePolynomial} {fc : StrictRatFibonacciCover P}
    {m n : Nat} (h : m = n) (b : StrictBox fc m) : StrictBox fc n :=
  h ▸ b

private theorem StrictBox.castLen_sub {P : CoordinatePolynomial} {fc : StrictRatFibonacciCover P}
    {m n : Nat} (h : m = n) (b : StrictBox fc m) : (b.castLen h).sub = b.sub := by
  subst h; rfl

private theorem StrictBox.castLen_bracket {P : CoordinatePolynomial} {fc : StrictRatFibonacciCover P}
    {m n : Nat} (h : m = n) (b : StrictBox fc m) : (b.castLen h).bracket = b.bracket := by
  subst h; rfl

/-- Compose two `StrictBox`es: the resulting box refines `b1.sub` strictly, preserves
`b1.bracket`, maps into `int(b2.sub)` at time `len1`, and strictly covers `regB` at `len1 + len2`. -/
def StrictBox.compose {P : CoordinatePolynomial} {fc : StrictRatFibonacciCover P}
    {len1 len2 : Nat} (b1 : StrictBox fc len1) (b2 : StrictBox fc len2) :
    { res : StrictBox fc (len1 + len2) //
        InteriorSub b1.sub res.sub ∧
        res.bracket = b1.bracket ∧
        ∀ x : Rational, res.sub.Contains x →
          b2.sub.lower < (iterPoly P len1).eval x ∧ (iterPoly P len1).eval x < b2.sub.upper } := by
  have hcov1 : RatCover (iterPoly P len1) b1.orient b1.sub b2.sub :=
    b1.cover.toRatCover.mono_target b2.interior.refines
  let st := composeStrictStepWith (iterPoly P len1) (iterPoly P len2) b1.orient b2.orient
    b1.sub b2.sub fc.toFib.regB b2.interior.width_pos b2.cover
    (fun J' hJ' => pullbackStepIter P len1 b1.orient b1.sub b2.sub J' b1.interior.width_pos hcov1 hJ')
  have hCompEval : ∀ x : Rational,
      (iterPoly P (len1 + len2)).eval x = (iterPoly P len2).eval ((iterPoly P len1).eval x) :=
    fun x => by rw [Nat.add_comm len1 len2, eval_iterPoly_add]
  have hStrictCov : StrictRatCover (iterPoly P (len1 + len2)) (b1.orient.mul b2.orient)
      st.1 fc.toFib.regB :=
    strictRatCover_of_comp hCompEval st.2.2.2
  exact
    ⟨{ sub := st.1
       interior := ⟨b1.interior.1.trans st.2.1.1, st.2.1.2.1, st.2.1.2.2.trans b1.interior.2.2⟩
       bracket := b1.bracket
       inBracket := ⟨b1.inBracket.1.trans st.2.1.1.le, st.2.1.2.2.le.trans b1.inBracket.2⟩
       orient := b1.orient.mul b2.orient
       cover := hStrictCov },
     st.2.1, rfl, st.2.2.1⟩

/-- Length-1 `StrictBox` staying in `regB`, obtained by shrinking `regB` strictly inward
within the endpoint clearance of `fc.strictBB`. -/
def stepBBox {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P) :
    StrictBox fc 1 := by
  let B := fc.toFib.regB
  let L := linearLipschitz P B
  have hLpos : 0 < L := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz P B)
  let clearLo : Rational := match fc.toFib.edges.oBB with
    | .inc => B.lower - P.eval B.lower
    | .dec => B.lower - P.eval B.upper
  let clearHi : Rational := match fc.toFib.edges.oBB with
    | .inc => P.eval B.upper - B.upper
    | .dec => P.eval B.lower - B.upper
  have hCLo : 0 < clearLo := by
    dsimp only [clearLo]
    cases h : fc.toFib.edges.oBB with
    | inc =>
        have hc := fc.strictBB; rw [h] at hc; exact Arithmetic.sub_pos_direct hc.1
    | dec =>
        have hc := fc.strictBB; rw [h] at hc; exact Arithmetic.sub_pos_direct hc.1
  have hCHi : 0 < clearHi := by
    dsimp only [clearHi]
    cases h : fc.toFib.edges.oBB with
    | inc =>
        have hc := fc.strictBB; rw [h] at hc; exact Arithmetic.sub_pos_direct hc.2
    | dec =>
        have hc := fc.strictBB; rw [h] at hc; exact Arithmetic.sub_pos_direct hc.2
  let clr := min clearLo clearHi
  have hClrPos : 0 < clr := Basic.lt_min hCLo hCHi
  have h4pos : (0 : Rational) < 4 := by decide
  have h2Lpos : 0 < 2 * L := Arithmetic.mul_pos_direct (by decide) hLpos
  let eta := min (B.width / 4) (clr / (2 * L))
  have hEtaPos : 0 < eta := Basic.lt_min
    (Field.div_pos_direct fc.toFib.geometry.widthB_pos h4pos) (Field.div_pos_direct hClrPos h2Lpos)
  have h2Eta : eta + eta < B.width := by
    have h1 : eta ≤ B.width / 4 := Basic.min_le_left _ _
    exact lt_of_le_of_lt (Arithmetic.add_le_add_direct h1 h1) (div_four_add_div_four_lt fc.toFib.geometry.widthB_pos)
  let sub := shrinkInterval B eta hEtaPos h2Eta
  have hSubInt : InteriorSub B sub := shrinkInterval_interior B eta hEtaPos h2Eta
  have hLEtaLt : L * eta < clr := absDiff_lt_half_of_le_div hLpos hClrPos (Basic.min_le_right _ _)
  have hNearLo : absDiff (P.eval sub.lower) (P.eval B.lower) < clr := by
    have hlip := absDiff_eval_le P B ⟨hSubInt.1.le, (hSubInt.2.1.trans hSubInt.2.2).le⟩
      ⟨le_rfl, B.valid⟩
    have hd : absDiff sub.lower B.lower = eta := by
      rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hSubInt.1.le]
      change B.lower + eta - B.lower = eta; ring1
    rw [hd] at hlip
    exact lt_of_le_of_lt hlip hLEtaLt
  have hNearHi : absDiff (P.eval sub.upper) (P.eval B.upper) < clr := by
    have hlip := absDiff_eval_le P B ⟨(hSubInt.1.trans hSubInt.2.1).le, hSubInt.2.2.le⟩
      ⟨B.valid, le_rfl⟩
    have hd : absDiff sub.upper B.upper = eta := by
      unfold absDiff; rw [ite_eq_left hSubInt.2.2.le]
      change B.upper - (B.upper - eta) = eta; ring1
    rw [hd] at hlip
    exact lt_of_le_of_lt hlip hLEtaLt
  have hP1 : ∀ x : Rational, (iterPoly P 1).eval x = P.eval x := fun x => by
    rw [eval_iterPoly]; rfl
  have hCov : StrictRatCover (iterPoly P 1) fc.toFib.edges.oBB sub B := by
    have hLt : ∀ {y c0 : Rational}, absDiff y c0 < B.lower - c0 → y < B.lower := fun {y c0} h => by
      have h1 := lt_of_le_of_lt (sub_le_absDiff y c0) h
      have h2 := Arithmetic.add_lt_add_right_direct h1 c0
      have hl : y - c0 + c0 = y := by ring1
      have hr : B.lower - c0 + c0 = B.lower := by ring1
      rw [hl, hr] at h2; exact h2
    have hGt : ∀ {y c0 : Rational}, absDiff y c0 < c0 - B.upper → B.upper < y := fun {y c0} h => by
      rw [absDiff_comm] at h
      have h1 := lt_of_le_of_lt (sub_le_absDiff c0 y) h
      have h2 := Arithmetic.add_lt_add_right_direct h1 (y + B.upper - c0)
      have hl : c0 - y + (y + B.upper - c0) = B.upper := by ring1
      have hr : c0 - B.upper + (y + B.upper - c0) = y := by ring1
      rw [hl, hr] at h2; exact h2
    cases h : fc.toFib.edges.oBB with
    | inc =>
        refine ⟨?_, ?_⟩
        · rw [hP1]
          exact hLt (lt_of_lt_of_le hNearLo
            (by dsimp only [clr, clearLo]; rw [h]; exact Basic.min_le_left _ _))
        · rw [hP1]
          exact hGt (lt_of_lt_of_le hNearHi
            (by dsimp only [clr, clearHi]; rw [h]; exact Basic.min_le_right _ _))
    | dec =>
        refine ⟨?_, ?_⟩
        · rw [hP1]
          exact hLt (lt_of_lt_of_le hNearHi
            (by dsimp only [clr, clearLo]; rw [h]; exact Basic.min_le_left _ _))
        · rw [hP1]
          exact hGt (lt_of_lt_of_le hNearLo
            (by dsimp only [clr, clearHi]; rw [h]; exact Basic.min_le_right _ _))
  exact
    { sub := sub
      interior := hSubInt
      bracket := B
      inBracket := hSubInt.refines
      orient := fc.toFib.edges.oBB
      cover := hCov }

/-- Length-2 `StrictBox` visiting `int(regA)` at time `1` (`B → A → B`). -/
def blockABox {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P) :
    { b : StrictBox fc 2 //
        b.bracket = fc.toFib.regB ∧
        ∀ x : Rational, b.sub.Contains x →
          fc.toFib.regA.lower < P.eval x ∧ P.eval x < fc.toFib.regA.upper } := by
  let st := composeStrictStep P P fc.toFib.edges.oBA fc.toFib.edges.oAB
    fc.toFib.regB fc.toFib.regA fc.toFib.regB
    fc.toFib.geometry.widthB_pos fc.toFib.geometry.widthA_pos
    fc.strictBA.toRatCover fc.strictAB
  have hP2 : ∀ x : Rational, (iterPoly P 2).eval x = P.eval (P.eval x) := fun x => by
    rw [eval_iterPoly]; rfl
  have hCov : StrictRatCover (iterPoly P 2) (fc.toFib.edges.oBA.mul fc.toFib.edges.oAB) st.1 fc.toFib.regB :=
    strictRatCover_of_comp hP2 st.2.2.2
  exact
    ⟨{ sub := st.1
       interior := st.2.1
       bracket := fc.toFib.regB
       inBracket := st.2.1.refines
       orient := fc.toFib.edges.oBA.mul fc.toFib.edges.oAB
       cover := hCov },
     rfl, st.2.2.1⟩

/-- Length-2 `StrictBox` visiting `int(regB)` at time `1` (`B → B → B`). -/
def blockBBox {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P) :
    { b : StrictBox fc 2 //
        b.bracket = fc.toFib.regB ∧
        ∀ x : Rational, b.sub.Contains x →
          fc.toFib.regB.lower < P.eval x ∧ P.eval x < fc.toFib.regB.upper } := by
  let st := composeStrictStep P P fc.toFib.edges.oBB fc.toFib.edges.oBB
    fc.toFib.regB fc.toFib.regB fc.toFib.regB
    fc.toFib.geometry.widthB_pos fc.toFib.geometry.widthB_pos
    fc.strictBB.toRatCover fc.strictBB
  have hP2 : ∀ x : Rational, (iterPoly P 2).eval x = P.eval (P.eval x) := fun x => by
    rw [eval_iterPoly]; rfl
  have hCov : StrictRatCover (iterPoly P 2) (fc.toFib.edges.oBB.mul fc.toFib.edges.oBB) st.1 fc.toFib.regB :=
    strictRatCover_of_comp hP2 st.2.2.2
  exact
    ⟨{ sub := st.1
       interior := st.2.1
       bracket := fc.toFib.regB
       inBracket := st.2.1.refines
       orient := fc.toFib.edges.oBB.mul fc.toFib.edges.oBB
       cover := hCov },
     rfl, st.2.2.1⟩

/-- Length-`(m + 1)` `StrictBox` keeping iterates `0, …, m` inside `regB`. -/
private def stayBBox {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P) :
    (m : Nat) →
    { b : StrictBox fc (m + 1) //
        ∀ x : Rational, b.sub.Contains x →
          ∀ s : Nat, s ≤ m → fc.toFib.regB.Contains ((iterPoly P s).eval x) }
  | 0 =>
      let b0 := stepBBox fc
      ⟨b0, fun x hx s hs => by
        have hs0 : s = 0 := by omega0
        subst hs0
        rw [eval_iterPoly]
        exact ⟨b0.interior.1.le.trans hx.1, hx.2.trans b0.interior.2.2.le⟩⟩
  | m + 1 =>
      let prev := stayBBox fc m
      let b0 := stepBBox fc
      let comp := prev.1.compose b0
      ⟨comp.1, fun x hx s hs => by
        by_cases hlast : s = m + 1
        · subst hlast
          have hm := comp.2.2.2 x hx
          exact ⟨b0.interior.1.le.trans hm.1.le, hm.2.le.trans b0.interior.2.2.le⟩
        · have hxPrev : prev.1.sub.Contains x :=
            ⟨comp.2.1.1.le.trans hx.1, hx.2.trans comp.2.1.2.2.le⟩
          exact prev.2 x hxPrev s (by omega0)⟩

/-- Avoidance box of length `p + 2` (`p ≥ 1`): at time `1` every point lies in `regA`,
and at time `1 + p` every point lies in `regB`. -/
def avoidBox {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P) (p : Nat) (hp : 1 ≤ p) :
    { b : StrictBox fc (p + 2) //
        ∀ x : Rational, b.sub.Contains x →
          fc.toFib.regA.Contains ((iterPoly P 1).eval x) ∧
          fc.toFib.regB.Contains ((iterPoly P (1 + p)).eval x) } := by
  let bA := blockABox fc
  let sB := stayBBox fc (p - 1)
  let comp := bA.1.compose sB.1
  have hLen : 2 + (p - 1 + 1) = p + 2 := by omega0
  refine ⟨comp.1.castLen hLen, fun x hx => ?_⟩
  rw [StrictBox.castLen_sub] at hx
  have hxA : bA.1.sub.Contains x :=
    ⟨comp.2.1.1.le.trans hx.1, hx.2.trans comp.2.1.2.2.le⟩
  have h1 := bA.2.2 x hxA
  have h2 := comp.2.2.2 x hx
  have h2In : sB.1.sub.Contains ((iterPoly P 2).eval x) := ⟨h2.1.le, h2.2.le⟩
  have hTail := sB.2 ((iterPoly P 2).eval x) h2In (p - 1) (Nat.le_refl _)
  have hTime : (iterPoly P (p - 1)).eval ((iterPoly P 2).eval x) = (iterPoly P (1 + p)).eval x := by
    rw [← eval_iterPoly_add]
    have heq : p - 1 + 2 = 1 + p := by omega0
    rw [heq]
  rw [hTime] at hTail
  exact ⟨by rw [eval_iterPoly]; exact ⟨h1.1.le, h1.2.le⟩, hTail⟩

/-! ### Exact rational bracket halving (`halveBox` and `sharedApproachBox`) -/

/-- Halve the enclosing rational bracket of any `StrictBox fc len` in 2 additional steps,
producing a strictly nested `StrictBox fc (len + 2)` of half the bracket width. -/
def halveBox {P : CoordinatePolynomial} {fc : StrictRatFibonacciCover P} {len : Nat}
    (box : StrictBox fc len) :
    { next : StrictBox fc (len + 2) //
        InteriorSub box.sub next.sub ∧
        next.bracket.Refines box.bracket ∧
        next.bracket.width = box.bracket.width / 2 } := by
  let bA := blockABox fc
  let bB := blockBBox fc
  let cA := box.compose bA.1
  let cB := box.compose bB.1
  -- `cA.1.sub` and `cB.1.sub` are strictly disjoint: at time `len + 1` they map into `regA` vs `regB`.
  have hDisj : cA.1.sub.upper < cB.1.sub.lower ∨ cB.1.sub.upper < cA.1.sub.lower := by
    have hNoCommon : ∀ x : Rational, cA.1.sub.Contains x → cB.1.sub.Contains x → False :=
      fun x hxA hxB => by
        have hmA := cA.2.2.2 x hxA
        have hmB := cB.2.2.2 x hxB
        have hPA := bA.2.2 ((iterPoly P len).eval x) ⟨hmA.1.le, hmA.2.le⟩
        have hPB := bB.2.2 ((iterPoly P len).eval x) ⟨hmB.1.le, hmB.2.le⟩
        have hGap := fc.toFib.disjoint ⟨hPA.1.le, hPA.2.le⟩ ⟨hPB.1.le, hPB.2.le⟩
        rw [BracketCycle.absDiff_self] at hGap
        exact lt_irrefl _ (lt_of_lt_of_le fc.toFib.gapPos hGap)
    by_cases h1 : cA.1.sub.upper < cB.1.sub.lower
    · exact Or.inl h1
    · by_cases h2 : cB.1.sub.upper < cA.1.sub.lower
      · exact Or.inr h2
      · exfalso
        have h1' : cB.1.sub.lower ≤ cA.1.sub.upper := le_of_not_gt h1
        have h2' : cA.1.sub.lower ≤ cB.1.sub.upper := le_of_not_gt h2
        let x := max cA.1.sub.lower cB.1.sub.lower
        have hxA : cA.1.sub.Contains x :=
          ⟨Basic.le_max_left _ _, Basic.max_le cA.1.sub.valid h1'⟩
        have hxB : cB.1.sub.Contains x :=
          ⟨Basic.le_max_right _ _, Basic.max_le h2' cB.1.sub.valid⟩
        exact hNoCommon x hxA hxB
  let mid := intervalMidpoint box.bracket
  let pick (L R : StrictBox fc (len + 2))
      (hLInt : InteriorSub box.sub L.sub) (hRInt : InteriorSub box.sub R.sub)
      (hLBr : L.bracket = box.bracket) (hRBr : R.bracket = box.bracket)
      (hLR : L.sub.upper < R.sub.lower) :
      { next : StrictBox fc (len + 2) //
          InteriorSub box.sub next.sub ∧
          next.bracket.Refines box.bracket ∧
          next.bracket.width = box.bracket.width / 2 } :=
    if hMid : L.sub.upper ≤ mid then
      ⟨{ sub := L.sub
         interior := L.interior
         bracket := leftHalf box.bracket
         inBracket := ⟨hLBr ▸ L.inBracket.1, hMid⟩
         orient := L.orient
         cover := L.cover },
       hLInt, leftHalf_refines box.bracket, leftHalf_width box.bracket⟩
    else
      have hMidLtR : mid < R.sub.lower := (lt_of_not_ge hMid).trans hLR
      ⟨{ sub := R.sub
         interior := R.interior
         bracket := rightHalf box.bracket
         inBracket := ⟨hMidLtR.le, hRBr ▸ R.inBracket.2⟩
         orient := R.orient
         cover := R.cover },
       hRInt, rightHalf_refines box.bracket, rightHalf_width box.bracket⟩
  by_cases h1 : cA.1.sub.upper < cB.1.sub.lower
  · exact pick cA.1 cB.1 cA.2.1 cB.2.1 cA.2.2.1 cB.2.2.1 h1
  · have h2 : cB.1.sub.upper < cA.1.sub.lower := by
      rcases hDisj with hA | hB
      · exact (h1 hA).elim
      · exact hB
    exact pick cB.1 cA.1 cB.2.1 cA.2.1 cB.2.2.1 cA.2.2.1 h2

/-- Shared approach box of level `k`: length `2 * k + 1` with rational bracket width
`fc.toFib.regB.width / 2 ^ k`. -/
def sharedApproachBox {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P) :
    (k : Nat) → StrictBox fc (2 * k + 1)
  | 0 => stepBBox fc
  | k + 1 =>
      let next := (halveBox (sharedApproachBox fc k)).1
      next.castLen (by omega0)

/-- Exact width formula for `sharedApproachBox fc k`. -/
theorem sharedApproachBox_width {P : CoordinatePolynomial}
    (fc : StrictRatFibonacciCover P) :
    ∀ k : Nat, (sharedApproachBox fc k).bracket.width = fc.toFib.regB.width / (2 : Rational) ^ k
  | 0 => by
      change fc.toFib.regB.width = fc.toFib.regB.width / 1
      have h1 : (1 : Rational) ≠ 0 := by decide
      have h := Fraction.Field.div_mul_cancel_of_ne fc.toFib.regB.width 1 h1
      have h2 : fc.toFib.regB.width / 1 * 1 = fc.toFib.regB.width / 1 := by ring1
      rw [h2] at h; exact h.symm
  | k + 1 => by
      dsimp only [sharedApproachBox]
      rw [StrictBox.castLen_bracket, (halveBox (sharedApproachBox fc k)).2.2.2,
          sharedApproachBox_width fc k, div_two_pow_succ]

/-! ### Pure-`Nat` alternating chaos schedule (zero real-channel imports) -/

/-- Length of stage `k`: 2 (halving) + (2k + 3) (approach) + 2 (diverge) + (k + 3) (avoid). -/
@[expose] def stageLen (k : Nat) : Nat :=
  3 * k + 10

/-- Starting time `stageStart k` of stage `k` (starts at `1` from `stepBBox`). -/
@[expose] def stageStart : Nat → Nat
  | 0 => 1
  | k + 1 => stageStart k + stageLen k

/-- Approach time of stage `k` (`n_k`): both streams visit `(sharedApproachBox fc (k + 1)).sub`. -/
@[expose] def approachTime (k : Nat) : Nat :=
  stageStart k + 2

/-- Divergence time of stage `k` (`m_k`): `σ = false` visits `regA`, `σ = true` visits `regB`. -/
@[expose] def divergeTime (k : Nat) : Nat :=
  stageStart k + 2 * k + 6

/-- Avoidance start time of stage `k`: `avoidTime k` visits `regA`, `avoidTime k + (k + 1)` visits `regB`. -/
@[expose] def avoidTime (k : Nat) : Nat :=
  stageStart k + 2 * k + 8

/-- Strict interleaving `approachTime k < divergeTime k < approachTime (k + 1)`. -/
theorem schedule_interleaving (k : Nat) :
    approachTime k < divergeTime k ∧ divergeTime k < approachTime (k + 1) := by
  unfold approachTime divergeTime
  change stageStart k + 2 < stageStart k + 2 * k + 6 ∧
    stageStart k + 2 * k + 6 < stageStart k + stageLen k + 2
  unfold stageLen
  exact ⟨by omega0, by omega0⟩

/-- Strict monotonicity of `approachTime` and `divergeTime`. -/
theorem approachTime_lt_divergeTime (k : Nat) : approachTime k < divergeTime k :=
  (schedule_interleaving k).1

theorem divergeTime_lt_next_approachTime (k : Nat) : divergeTime k < approachTime (k + 1) :=
  (schedule_interleaving k).2

/-! ### Stage advancement and computable rational cylinder stream -/

/-- Advance a `StrictBox` from `stageStart k` to `stageStart (k + 1)` along bit `bit : Bool`,
halving its initial bracket and enforcing approach, divergence, and period-`(k + 1)` avoidance. -/
private def stageAdvance {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P)
    (k : Nat) (bit : Bool) (prev : StrictBox fc (stageStart k)) :
    { next : StrictBox fc (stageStart (k + 1)) //
        InteriorSub prev.sub next.sub ∧
        next.bracket.Refines prev.bracket ∧
        next.bracket.width = prev.bracket.width / 2 ∧
        ∀ x : Rational, next.sub.Contains x →
          (sharedApproachBox fc (k + 1)).bracket.Contains ((iterPoly P (approachTime k)).eval x) ∧
          (if bit then fc.toFib.regB else fc.toFib.regA).Contains
            ((iterPoly P (divergeTime k)).eval x) ∧
          fc.toFib.regA.Contains ((iterPoly P (avoidTime k)).eval x) ∧
          fc.toFib.regB.Contains ((iterPoly P (avoidTime k + (k + 1))).eval x) } := by
  let h1 := halveBox prev
  let app := sharedApproachBox fc (k + 1)
  let c2 := h1.1.compose app
  let bA := blockABox fc
  let bB := blockBBox fc
  let divBox : StrictBox fc 2 := if bit then bB.1 else bA.1
  let c3 := c2.1.compose divBox
  let av := avoidBox fc (k + 1) (Nat.succ_pos k)
  let c4 := c3.1.compose av.1
  have hArith : stageStart k + 2 + (2 * (k + 1) + 1) + 2 + (k + 1 + 2) = stageStart (k + 1) := by
    change stageStart k + 2 + (2 * (k + 1) + 1) + 2 + (k + 1 + 2) = stageStart k + stageLen k
    unfold stageLen; omega0
  have hSubInt : InteriorSub prev.sub c4.1.sub :=
    ⟨h1.2.1.1.trans (c2.2.1.1.trans (c3.2.1.1.trans c4.2.1.1)),
     c4.2.1.2.1,
     c4.2.1.2.2.trans (c3.2.1.2.2.trans (c2.2.1.2.2.trans h1.2.1.2.2))⟩
  have hBrEq : c4.1.bracket = h1.1.bracket :=
    c4.2.2.1.trans (c3.2.2.1.trans c2.2.2.1)
  refine ⟨c4.1.castLen hArith, ?_, ?_, ?_, ?_⟩
  · rw [StrictBox.castLen_sub]; exact hSubInt
  · rw [StrictBox.castLen_bracket, hBrEq]; exact h1.2.2.1
  · rw [StrictBox.castLen_bracket, hBrEq]; exact h1.2.2.2
  · intro x hx
    rw [StrictBox.castLen_sub] at hx
    have hx3 : c3.1.sub.Contains x := ⟨c4.2.1.1.le.trans hx.1, hx.2.trans c4.2.1.2.2.le⟩
    have hx2 : c2.1.sub.Contains x := ⟨c3.2.1.1.le.trans hx3.1, hx3.2.trans c3.2.1.2.2.le⟩
    -- 1. Approach at `approachTime k = stageStart k + 2`.
    have hAppSub := c2.2.2.2 x hx2
    have hApp : app.bracket.Contains ((iterPoly P (approachTime k)).eval x) :=
      ⟨app.inBracket.1.trans hAppSub.1.le, hAppSub.2.le.trans app.inBracket.2⟩
    -- 2. Divergence at `divergeTime k = stageStart k + 2 * k + 6`.
    have hDivSub := c3.2.2.2 x hx3
    have hDivTime : P.eval ((iterPoly P (stageStart k + 2 + (2 * (k + 1) + 1))).eval x) =
        (iterPoly P (divergeTime k)).eval x := by
      have h1e : P.eval ((iterPoly P (stageStart k + 2 + (2 * (k + 1) + 1))).eval x) =
          (iterPoly P (1 + (stageStart k + 2 + (2 * (k + 1) + 1)))).eval x := by
        rw [eval_iterPoly_add P 1 (stageStart k + 2 + (2 * (k + 1) + 1)) x, eval_iterPoly P 1]; rfl
      rw [h1e]
      have heq : 1 + (stageStart k + 2 + (2 * (k + 1) + 1)) = divergeTime k := by
        unfold divergeTime; omega0
      rw [heq]
    have hDiv : (if bit then fc.toFib.regB else fc.toFib.regA).Contains
        ((iterPoly P (divergeTime k)).eval x) := by
      cases bit with
      | false =>
          dsimp only [divBox] at hDivSub
          have h := bA.2.2 _ ⟨hDivSub.1.le, hDivSub.2.le⟩
          rw [hDivTime] at h
          exact ⟨h.1.le, h.2.le⟩
      | true =>
          dsimp only [divBox] at hDivSub
          have h := bB.2.2 _ ⟨hDivSub.1.le, hDivSub.2.le⟩
          rw [hDivTime] at h
          exact ⟨h.1.le, h.2.le⟩
    -- 3. Avoidance at `avoidTime k` and `avoidTime k + (k + 1)`.
    have hAvSub := c4.2.2.2 x hx
    have hAv := av.2 _ ⟨hAvSub.1.le, hAvSub.2.le⟩
    have hAv1 : (iterPoly P 1).eval
        ((iterPoly P (stageStart k + 2 + (2 * (k + 1) + 1) + 2)).eval x) =
        (iterPoly P (avoidTime k)).eval x := by
      rw [← eval_iterPoly_add]
      have heq : 1 + (stageStart k + 2 + (2 * (k + 1) + 1) + 2) = avoidTime k := by
        unfold avoidTime; omega0
      rw [heq]
    have hAv2 : (iterPoly P (1 + (k + 1))).eval
        ((iterPoly P (stageStart k + 2 + (2 * (k + 1) + 1) + 2)).eval x) =
        (iterPoly P (avoidTime k + (k + 1))).eval x := by
      rw [← eval_iterPoly_add]
      have heq : 1 + (k + 1) + (stageStart k + 2 + (2 * (k + 1) + 1) + 2) =
          avoidTime k + (k + 1) := by
        unfold avoidTime; omega0
      rw [heq]
    rw [hAv1, hAv2] at hAv
    exact ⟨hApp, hDiv, hAv.1, hAv.2⟩

/-- Computable nested rational box stream for any bit sequence `σ : Nat → Bool`. -/
def chaosStream {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P)
    (σ : Nat → Bool) : (k : Nat) → StrictBox fc (stageStart k)
  | 0 => stepBBox fc
  | k + 1 => (stageAdvance fc k (σ k) (chaosStream fc σ k)).1

/-- One-step strict nesting of `chaosStream fc σ`. -/
theorem chaosStream_step_nested {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P)
    (σ : Nat → Bool) (k : Nat) :
    InteriorSub (chaosStream fc σ k).sub (chaosStream fc σ (k + 1)).sub ∧
    (chaosStream fc σ (k + 1)).bracket.Refines (chaosStream fc σ k).bracket ∧
    (chaosStream fc σ (k + 1)).bracket.width = (chaosStream fc σ k).bracket.width / 2 :=
  let s := stageAdvance fc k (σ k) (chaosStream fc σ k)
  ⟨s.2.1, s.2.2.1, s.2.2.2.1⟩

/-- Multi-step nesting: for any `k ≤ m`, `(chaosStream fc σ m).sub` refines `(chaosStream fc σ k).sub`. -/
theorem chaosStream_sub_nested {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P)
    (σ : Nat → Bool) {k m : Nat} (hkm : k ≤ m) :
    (chaosStream fc σ m).sub.Refines (chaosStream fc σ k).sub := by
  have hDiff : ∀ d : Nat, (chaosStream fc σ (k + d)).sub.Refines (chaosStream fc σ k).sub := by
    intro d
    induction d with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
        have hst := (chaosStream_step_nested fc σ (k + d)).1.refines
        exact ⟨ih.1.trans hst.1, hst.2.trans ih.2⟩
  have heq : k + (m - k) = m := Nat.add_sub_of_le hkm
  have h := hDiff (m - k)
  rw [heq] at h
  exact h

/-- Exact width contraction of `chaosStream fc σ k`:
`(chaosStream fc σ k).bracket.width = fc.toFib.regB.width / 2 ^ k`. -/
theorem chaosStream_width {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P)
    (σ : Nat → Bool) :
    ∀ k : Nat, (chaosStream fc σ k).bracket.width = fc.toFib.regB.width / (2 : Rational) ^ k
  | 0 => by
      change fc.toFib.regB.width = fc.toFib.regB.width / 1
      have h1 : (1 : Rational) ≠ 0 := by decide
      have h := Fraction.Field.div_mul_cancel_of_ne fc.toFib.regB.width 1 h1
      have h2 : fc.toFib.regB.width / 1 * 1 = fc.toFib.regB.width / 1 := by ring1
      rw [h2] at h; exact h.symm
  | k + 1 => by
      rw [(chaosStream_step_nested fc σ k).2.2, chaosStream_width fc σ k, div_two_pow_succ]

/-- Pointwise visit guarantees at stage `k` for any point `x ∈ (chaosStream fc σ (k + 1)).sub`. -/
theorem chaosStream_visits {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P)
    (σ : Nat → Bool) (k : Nat) {x : Rational} (hx : (chaosStream fc σ (k + 1)).sub.Contains x) :
    (sharedApproachBox fc (k + 1)).bracket.Contains ((iterPoly P (approachTime k)).eval x) ∧
    (if σ k then fc.toFib.regB else fc.toFib.regA).Contains ((iterPoly P (divergeTime k)).eval x) ∧
    fc.toFib.regA.Contains ((iterPoly P (avoidTime k)).eval x) ∧
    fc.toFib.regB.Contains ((iterPoly P (avoidTime k + (k + 1))).eval x) :=
  (stageAdvance fc k (σ k) (chaosStream fc σ k)).2.2.2.2 x hx

/-! ### Rational cylinder-stream chaos theorem -/

set_option genInjectivity false in
/-- Single nested contracting rational cylinder stream inside `hull` with outer brackets halving
from width `w0`. -/
structure RatCylinderStream (hull : Interval.Bounds) (w0 : Rational) where
  /-- Stream of nested rational intervals `I_k`. -/
  stream : Nat → Interval.Bounds
  /-- Tracked outer brackets `B_k ⊇ I_k` of width `w0 / 2 ^ k`. -/
  bracket : Nat → Interval.Bounds
  /-- Stream refines `hull`. -/
  inHull : ∀ k, (stream k).Refines hull
  /-- Stream refines its outer bracket. -/
  inBracket : ∀ k, (stream k).Refines (bracket k)
  /-- Stream nests at every step. -/
  nested : ∀ k, (stream (k + 1)).Refines (stream k)
  /-- Outer bracket nests at every step. -/
  nestedBracket : ∀ k, (bracket (k + 1)).Refines (bracket k)
  /-- Exact geometric width halving for `bracket`. -/
  width : ∀ k, (bracket k).width = w0 / (2 : Rational) ^ k

constructive_injectivity RatCylinderStream

set_option genInjectivity false in
/-- Computable pair of nested contracting rational cylinder streams exhibiting infinite
alternation of rational proximity and uniform separation (no real completion required). -/
structure RatChaosStream (P : CoordinatePolynomial) (hull : Interval.Bounds) (delta : Rational) where
  /-- Uniform separation threshold `delta > 0`. -/
  deltaPos : 0 < delta
  /-- Initial width `w0 > 0`. -/
  w0 : Rational
  /-- First nested contracting rational cylinder stream. -/
  first : RatCylinderStream hull w0
  /-- Second nested contracting rational cylinder stream. -/
  second : RatCylinderStream hull w0
  /-- Proximity at `approachTime k` for every pair in stage `k + 1`. -/
  proximal : ∀ k (x y : Rational),
    (first.stream (k + 1)).Contains x → (second.stream (k + 1)).Contains y →
    absDiff ((iterPoly P (approachTime k)).eval x) ((iterPoly P (approachTime k)).eval y) ≤
      w0 / (2 : Rational) ^ (k + 1)
  /-- Uniform separation `≥ delta` at `divergeTime k` for every pair in stage `k + 1`. -/
  distal : ∀ k (x y : Rational),
    (first.stream (k + 1)).Contains x → (second.stream (k + 1)).Contains y →
    delta ≤ absDiff ((iterPoly P (divergeTime k)).eval x) ((iterPoly P (divergeTime k)).eval y)
  /-- Scheduled periodic-orbit avoidance for every period `p = k + 1 ≥ 1`: both streams jump
  by at least `delta` between `avoidTime k` and `avoidTime k + (k + 1)`. -/
  avoidJump : ∀ k (x y : Rational),
    (first.stream (k + 1)).Contains x → (second.stream (k + 1)).Contains y →
    delta ≤ absDiff ((iterPoly P (avoidTime k)).eval x)
      ((iterPoly P (avoidTime k + (k + 1))).eval x) ∧
    delta ≤ absDiff ((iterPoly P (avoidTime k)).eval y)
      ((iterPoly P (avoidTime k + (k + 1))).eval y)

constructive_injectivity RatChaosStream

/-- **Purely Rational Cylinder-Stream Li–Yorke Theorem:**
Any `StrictRatFibonacciCover P` produces a computable `RatChaosStream P fc.toFib.hull fc.toFib.gap`. -/
def rationalChaosStream {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P) :
    RatChaosStream P fc.toFib.hull fc.toFib.gap :=
  let sx := chaosStream fc (fun _ => false)
  let sy := chaosStream fc (fun _ => true)
  { deltaPos := fc.toFib.gapPos
    w0 := fc.toFib.regB.width
    first :=
      { stream := fun k => (sx k).sub
        bracket := fun k => (sx k).bracket
        inHull := fun k =>
          ⟨fc.toFib.geometry.refB.1.trans (sx k).interior.1.le,
           (sx k).interior.2.2.le.trans fc.toFib.geometry.refB.2⟩
        inBracket := fun k => (sx k).inBracket
        nested := fun k => (chaosStream_step_nested fc (fun _ => false) k).1.refines
        nestedBracket := fun k => (chaosStream_step_nested fc (fun _ => false) k).2.1
        width := chaosStream_width fc (fun _ => false) }
    second :=
      { stream := fun k => (sy k).sub
        bracket := fun k => (sy k).bracket
        inHull := fun k =>
          ⟨fc.toFib.geometry.refB.1.trans (sy k).interior.1.le,
           (sy k).interior.2.2.le.trans fc.toFib.geometry.refB.2⟩
        inBracket := fun k => (sy k).inBracket
        nested := fun k => (chaosStream_step_nested fc (fun _ => true) k).1.refines
        nestedBracket := fun k => (chaosStream_step_nested fc (fun _ => true) k).2.1
        width := chaosStream_width fc (fun _ => true) }
    proximal := fun k x y hx hy => by
      have vx := (chaosStream_visits fc (fun _ => false) k hx).1
      have vy := (chaosStream_visits fc (fun _ => true) k hy).1
      have hle := absDiff_le_width vx vy
      rw [sharedApproachBox_width fc (k + 1)] at hle
      exact hle
    distal := fun k x y hx hy => by
      have vx := (chaosStream_visits fc (fun _ => false) k hx).2.1
      have vy := (chaosStream_visits fc (fun _ => true) k hy).2.1
      exact fc.toFib.disjoint vx vy
    avoidJump := fun k x y hx hy => by
      have vx := (chaosStream_visits fc (fun _ => false) k hx).2.2
      have vy := (chaosStream_visits fc (fun _ => true) k hy).2.2
      exact ⟨fc.toFib.disjoint vx.1 vx.2, fc.toFib.disjoint vy.1 vy.2⟩ }

/-! ### Finite-horizon literal-`ℚ` Li–Yorke theorem with periodic-bracket avoidance -/

set_option genInjectivity false in
/-- A periodic bracket to be avoided in the finite-horizon rational Li–Yorke theorem. -/
structure AvoidedPeriodicBracket (P : CoordinatePolynomial) where
  /-- Period `p ≥ 1`. -/
  period : Nat
  /-- Certified periodic bracket of period `period`. -/
  orb : RatPeriodicBracket P period

constructive_injectivity AvoidedPeriodicBracket

/-- Maximum period among a finite list of avoided periodic brackets. -/
private def maxAvoidedPeriod {P : CoordinatePolynomial} : List (AvoidedPeriodicBracket P) → Nat
  | [] => 0
  | a :: rest =>
      let m := maxAvoidedPeriod rest
      if a.period ≤ m then m else a.period

private theorem le_maxAvoidedPeriod {P : CoordinatePolynomial} :
    ∀ (xs : List (AvoidedPeriodicBracket P)) (i : Nat) (hi : i < xs.length),
      (xs[i]'hi).period ≤ maxAvoidedPeriod xs
  | [], _, hi => (Nat.not_lt_zero _ hi).elim
  | a :: rest, 0, _ => by
      dsimp only [maxAvoidedPeriod]
      by_cases h : a.period ≤ maxAvoidedPeriod rest
      · rw [ite_eq_left h]; exact h
      · rw [ite_eq_right h]; exact Nat.le_refl _
  | a :: rest, i + 1, hi => by
      dsimp only [maxAvoidedPeriod]
      have ih := le_maxAvoidedPeriod rest i (Nat.lt_of_succ_lt_succ hi)
      by_cases h : a.period ≤ maxAvoidedPeriod rest
      · rw [ite_eq_left h]; exact ih
      · rw [ite_eq_right h]
        have hgt : maxAvoidedPeriod rest < a.period := Nat.lt_of_not_ge h
        exact ih.trans hgt.le

/-- Iterative Horner enclosure and product Lipschitz constant for `iterPoly P t` on `D`,
computed in `O(t)` evaluations of `P` without expanding `iterPoly P t` into a dense polynomial. -/
private def iterBoxAndLip (P : CoordinatePolynomial) (D : Interval.Bounds) :
    Nat → Interval.Bounds × Rational
  | 0 => (D, 1)
  | t + 1 =>
      let prev := iterBoxAndLip P D t
      (evaluate P prev.1, linearLipschitz P prev.1 * prev.2)

private theorem iterBoxAndLip_spec (P : CoordinatePolynomial) (D : Interval.Bounds) :
    ∀ t : Nat,
      1 ≤ (iterBoxAndLip P D t).2 ∧
      (∀ x : Rational, D.Contains x → (iterBoxAndLip P D t).1.Contains ((iterPoly P t).eval x)) ∧
      (∀ x y : Rational, D.Contains x → D.Contains y →
        absDiff ((iterPoly P t).eval x) ((iterPoly P t).eval y) ≤
          (iterBoxAndLip P D t).2 * absDiff x y)
  | 0 =>
      ⟨le_rfl,
       fun x hx => by rw [eval_iterPoly]; exact hx,
       fun x y _ _ => by
         rw [eval_iterPoly, eval_iterPoly]; dsimp only [iterateMap, iterBoxAndLip]
         have h1 : (1 : Rational) * absDiff x y = absDiff x y := by ring1
         rw [h1]⟩
  | t + 1 => by
      have ⟨hLge1, hCont, hLip⟩ := iterBoxAndLip_spec P D t
      let prev := iterBoxAndLip P D t
      have hStepGe1 : 1 ≤ linearLipschitz P prev.1 := one_le_linearLipschitz P prev.1
      have hStepPos : 0 < linearLipschitz P prev.1 := lt_of_lt_of_le (by decide) hStepGe1
      have hSucc : ∀ u : Rational, (iterPoly P (t + 1)).eval u = P.eval ((iterPoly P t).eval u) :=
        fun u => by
          have h1 : t + 1 = 1 + t := by omega0
          rw [h1, eval_iterPoly_add P 1 t u, eval_iterPoly]; rfl
      refine ⟨?_, ?_, ?_⟩
      · have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hLge1 hStepPos.le
        have hr : linearLipschitz P prev.1 * 1 = linearLipschitz P prev.1 := by ring1
        rw [hr] at h
        exact hStepGe1.trans h
      · intro x hx
        rw [hSucc x]
        exact evaluate_contains P prev.1 (hCont x hx)
      · intro x y hx hy
        rw [hSucc x, hSucc y]
        have h1 := absDiff_eval_le P prev.1 (hCont x hx) (hCont y hy)
        have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct (hLip x y hx hy) hStepPos.le
        have hr : linearLipschitz P prev.1 * (prev.2 * absDiff x y) =
            (linearLipschitz P prev.1 * prev.2) * absDiff x y := by ring1
        rw [hr] at h2
        exact h1.trans h2

private theorem absDiff_sub_le (a b c d : Rational) :
    absDiff (a - b) (c - d) ≤ absDiff a c + absDiff b d := by
  have h1 : absDiff (a - b) (c - d) ≤ absDiff (a - b) (c - b) + absDiff (c - b) (c - d) :=
    absDiff_triangle (a - b) (c - b) (c - d)
  have hLeft : absDiff (a - b) (c - b) = absDiff a c := by
    unfold absDiff
    by_cases h : a ≤ c
    · have h' : a - b ≤ c - b := Arithmetic.add_le_add_right_direct h (-b)
      rw [ite_eq_left h, ite_eq_left h']; ring1
    · have h' : ¬ (a - b ≤ c - b) := fun hle => h (by
        have ha := Arithmetic.add_le_add_right_direct hle b
        have hl : a - b + b = a := by ring1
        have hr : c - b + b = c := by ring1
        rw [hl, hr] at ha; exact ha)
      rw [ite_eq_right h, ite_eq_right h']; ring1
  have hRight : absDiff (c - b) (c - d) = absDiff b d := by
    unfold absDiff
    by_cases h : b ≤ d
    · have h' : ¬ (c - b ≤ c - d) ∨ c - b = c - d := by
        by_cases heq : b = d
        · exact Or.inr (by rw [heq])
        · left; intro hle
          have ha := Arithmetic.add_le_add_right_direct hle (b + d - c)
          have hl : c - b + (b + d - c) = d := by ring1
          have hr : c - d + (b + d - c) = b := by ring1
          rw [hl, hr] at ha
          exact heq (Basic.le_antisymm _ _ h ha)
      rw [ite_eq_left h]
      rcases h' with hgt | heq
      · rw [ite_eq_right hgt]; ring1
      · rw [ite_eq_left (heq ▸ le_rfl)]
        have hb : d = b := by
          have ha := congrArg (fun z => z + (b + d - c)) heq
          have hl : c - b + (b + d - c) = d := by ring1
          have hr : c - d + (b + d - c) = b := by ring1
          rw [hl, hr] at ha; exact ha
        rw [hb]; ring1
    · have hlt : d < b := lt_of_not_ge h
      have h' : c - b ≤ c - d :=
        Arithmetic.add_le_add_direct (le_refl c) (Arithmetic.neg_le_neg_direct hlt.le)
      rw [ite_eq_right h, ite_eq_left h']; ring1
  rw [hLeft, hRight] at h1
  exact h1

/-- Refine a periodic bracket `orb` so that at a scheduled time `t`, every `z` in the refined
sub-bracket satisfies `|P^[t + p](z) - P^[t](z)| < gap / 4`. -/
private def refineAvoidedBracket {P : CoordinatePolynomial}
    (orb : RatPeriodicBracket P p) (t : Nat) (gap : Rational) (hGap : 0 < gap) :
    { refined : RatPeriodicBracket P p //
        refined.bracket.Refines orb.bracket ∧
        ∀ z : Rational, refined.bracket.Contains z →
          absDiff ((iterPoly P (t + p)).eval z) ((iterPoly P t).eval z) < gap / 4 } := by
  let retP := returnPoly P p
  let I0 := orb.bracket
  let pPair := iterBoxAndLip P I0 p
  let Bp := pPair.1
  let Lp := pPair.2
  have hPSpec := iterBoxAndLip_spec P I0 p
  let Lret : Rational := Lp + 1
  have hLretPos : 0 < Lret := by
    have h1 := Arithmetic.add_le_add_direct hPSpec.1 (by decide : (0 : Rational) ≤ 1)
    have hl : (1 : Rational) + 0 = 1 := by ring1
    rw [hl] at h1
    exact lt_of_lt_of_le (by decide : (0 : Rational) < 1) h1
  let D : Interval.Bounds :=
    ⟨min I0.lower Bp.lower, max I0.upper Bp.upper,
     (Basic.min_le_left _ _).trans (I0.valid.trans (Basic.le_max_left _ _))⟩
  let tPair := iterBoxAndLip P D t
  let Lt := tPair.2
  have hTSpec := iterBoxAndLip_spec P D t
  have hLtPos : 0 < Lt := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hTSpec.1
  let targetW : Rational := gap / (8 * Lt * Lret)
  have hDenPos : 0 < 8 * Lt * Lret :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide) hLtPos) hLretPos
  have hTargetPos : 0 < targetW := Field.div_pos_direct hGap hDenPos
  let depthPair := bisectionDepth I0.width targetW hTargetPos
  let depth := depthPair.1
  let refOut := orb.refineSteps depth
  let ref := refOut.refined
  have hRefWidth : ref.bracket.width < targetW := by
    have hw : ref.bracket.width * (2 : Rational) ^ depth = I0.width := refOut.widthEq
    have hd : I0.width < targetW * (2 : Rational) ^ depth := depthPair.2
    rw [← hw] at hd
    have hpPos : (0 : Rational) < (2 : Rational) ^ depth :=
      Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) depth
    by_cases hge : targetW ≤ ref.bracket.width
    · exfalso
      exact lt_irrefl _ (lt_of_le_of_lt
        (Arithmetic.mul_le_mul_of_nonneg_right_direct hge hpPos.le) hd)
    · exact lt_of_not_ge hge
  have hRefines : ref.bracket.Refines I0 := refOut.refines
  refine ⟨ref, hRefines, fun z hz => ?_⟩
  have hRetLip : ∀ u v : Rational, I0.Contains u → I0.Contains v →
      absDiff (retP.eval u) (retP.eval v) ≤ Lret * absDiff u v := by
    intro u v hu hv
    rw [eval_returnPoly, eval_returnPoly]
    have h1 := (absDiff_sub_le ((iterPoly P p).eval u) u ((iterPoly P p).eval v) v).trans
      (Arithmetic.add_le_add_right_direct (hPSpec.2.2 u v hu hv) (absDiff u v))
    have hr : Lp * absDiff u v + absDiff u v = Lret * absDiff u v := by dsimp only [Lret]; ring1
    rw [hr] at h1; exact h1
  -- Bound `|retP(z)| ≤ Lret * ref.bracket.width` using the sign change of `retP` on `ref.bracket`.
  have hRetBound : absDiff (retP.eval z) 0 ≤ Lret * ref.bracket.width := by
    have hzI0 : I0.Contains z := ⟨hRefines.1.trans hz.1, hz.2.trans hRefines.2⟩
    have hLoI0 : I0.Contains ref.bracket.lower :=
      ⟨hRefines.1, ref.bracket.valid.trans hRefines.2⟩
    have hHiI0 : I0.Contains ref.bracket.upper :=
      ⟨hRefines.1.trans ref.bracket.valid, hRefines.2⟩
    have hLipLo : absDiff (retP.eval z) (retP.eval ref.bracket.lower) ≤ Lret * ref.bracket.width :=
      (hRetLip z ref.bracket.lower hzI0 hLoI0).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (absDiff_le_width hz ⟨le_rfl, ref.bracket.valid⟩) hLretPos.le)
    have hLipHi : absDiff (retP.eval z) (retP.eval ref.bracket.upper) ≤ Lret * ref.bracket.width :=
      (hRetLip z ref.bracket.upper hzI0 hHiI0).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (absDiff_le_width hz ⟨ref.bracket.valid, le_rfl⟩) hLretPos.le)
    have hBetween : ∀ {u v : Rational}, u ≤ 0 → 0 ≤ v →
        absDiff (retP.eval z) 0 ≤ max (absDiff (retP.eval z) u) (absDiff (retP.eval z) v) :=
      fun {u v} hu hv => by
        by_cases hz0 : retP.eval z ≤ 0
        · have h1 : absDiff (retP.eval z) 0 = 0 - retP.eval z := by unfold absDiff; rw [ite_eq_left hz0]
          have h2 : 0 - retP.eval z ≤ v - retP.eval z :=
            Arithmetic.add_le_add_right_direct hv (-retP.eval z)
          have h3 : v - retP.eval z ≤ absDiff (retP.eval z) v := by
            rw [absDiff_comm]; exact sub_le_absDiff v (retP.eval z)
          rw [h1]; exact (h2.trans h3).trans (Basic.le_max_right _ _)
        · have hzPos : 0 ≤ retP.eval z := (lt_of_not_ge hz0).le
          have h1 : absDiff (retP.eval z) 0 = retP.eval z - 0 := by
            unfold absDiff; rw [ite_eq_right hz0]
          have h2 : retP.eval z - 0 ≤ retP.eval z - u :=
            Arithmetic.add_le_add_direct (le_refl _) (Arithmetic.neg_le_neg_direct hu)
          have h3 : retP.eval z - u ≤ absDiff (retP.eval z) u := sub_le_absDiff (retP.eval z) u
          rw [h1]; exact (h2.trans h3).trans (Basic.le_max_left _ _)
    cases hsc : ref.signChange with
    | up hLo hHi =>
        exact (hBetween hLo hHi).trans (Basic.max_le hLipLo hLipHi)
    | down hLo hHi =>
        exact (hBetween hHi hLo).trans (Basic.max_le hLipHi hLipLo)
  have hDiffEq : absDiff ((iterPoly P p).eval z) z = absDiff (retP.eval z) 0 := by
    have heq : retP.eval z = (iterPoly P p).eval z - z := eval_returnPoly P p z
    rw [heq]; unfold absDiff
    by_cases h : (iterPoly P p).eval z ≤ z
    · have h0 : (iterPoly P p).eval z - z ≤ 0 := by
        have ha := Arithmetic.add_le_add_right_direct h (-z)
        have hl : (iterPoly P p).eval z + -z = (iterPoly P p).eval z - z := by ring1
        have hr : z + -z = 0 := by ring1
        rw [hl, hr] at ha; exact ha
      rw [ite_eq_left h, ite_eq_left h0]; ring1
    · have h0 : ¬ ((iterPoly P p).eval z - z ≤ 0) := fun hle => by
        have ha := Arithmetic.add_le_add_right_direct hle z
        have hl : (iterPoly P p).eval z - z + z = (iterPoly P p).eval z := by ring1
        have hr : 0 + z = z := by ring1
        rw [hl, hr] at ha; exact h ha
      rw [ite_eq_right h, ite_eq_right h0]; ring1
  have hzI0 : I0.Contains z := ⟨hRefines.1.trans hz.1, hz.2.trans hRefines.2⟩
  have hzInD : D.Contains z :=
    ⟨(Basic.min_le_left _ _).trans hzI0.1, hzI0.2.trans (Basic.le_max_left _ _)⟩
  have hPzInBp : Bp.Contains ((iterPoly P p).eval z) := hPSpec.2.1 z hzI0
  have hPzInD : D.Contains ((iterPoly P p).eval z) :=
    ⟨(Basic.min_le_right _ _).trans hPzInBp.1, hPzInBp.2.trans (Basic.le_max_right _ _)⟩
  rw [eval_iterPoly_add P t p z]
  have hLipT := hTSpec.2.2 ((iterPoly P p).eval z) z hPzInD hzInD
  rw [hDiffEq] at hLipT
  have hBound : Lt * (Lret * ref.bracket.width) < gap / 4 := by
    have h1 := Arithmetic.mul_lt_mul_of_pos_left_direct
      (Arithmetic.mul_pos_direct hLtPos hLretPos) hRefWidth
    have hl : Lt * Lret * ref.bracket.width = Lt * (Lret * ref.bracket.width) := by ring1
    rw [hl] at h1
    have h2 : Lt * Lret * targetW = gap / 8 := by
      dsimp only [targetW]
      have h8ne : (8 : Rational) ≠ 0 := by decide
      have hDenNe : 8 * Lt * Lret ≠ 0 := ne_of_gt hDenPos
      have hmul : (Lt * Lret * (gap / (8 * Lt * Lret))) * (8 * Lt * Lret) =
          (gap / 8) * (8 * Lt * Lret) := by
        calc
          Lt * Lret * (gap / (8 * Lt * Lret)) * (8 * Lt * Lret)
              = Lt * Lret * ((gap / (8 * Lt * Lret)) * (8 * Lt * Lret)) := by ring1
          _ = Lt * Lret * gap := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ hDenNe]
          _ = ((gap / 8) * 8) * (Lt * Lret) := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h8ne]; ring1
          _ = (gap / 8) * (8 * Lt * Lret) := by ring1
      have h := congrArg (fun u => u * (8 * Lt * Lret)⁻¹) hmul
      have hcancel : ∀ u : Rational, u * (8 * Lt * Lret) * (8 * Lt * Lret)⁻¹ = u := fun u => by
        calc
          u * (8 * Lt * Lret) * (8 * Lt * Lret)⁻¹ = u * ((8 * Lt * Lret) * (8 * Lt * Lret)⁻¹) := by ring1
          _ = u * 1 := by rw [ExplicitField.mul_inv_cancel _ hDenNe]
          _ = u := by ring1
      rw [hcancel, hcancel] at h; exact h
    rw [h2] at h1
    have h8lt4 : gap / 8 < gap / 4 := by
      have h8pos : (0 : Rational) < 8 := by decide
      have h8ne : (8 : Rational) ≠ 0 := by decide
      have h4ne : (4 : Rational) ≠ 0 := by decide
      have hmul : (gap / 8) * 8 < (gap / 4) * 8 := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ h8ne]
        have hr : (gap / 4) * 8 = ((gap / 4) * 4) * 2 := by ring1
        rw [hr, Fraction.Field.div_mul_cancel_of_ne _ _ h4ne]
        have h12 : (1 : Rational) < 2 := by decide
        have h := Arithmetic.mul_lt_mul_of_pos_left_direct hGap h12
        have hl1 : gap * 1 = gap := by ring1
        rw [hl1] at h; exact h
      by_cases hge : gap / 4 ≤ gap / 8
      · exfalso
        exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hge h8pos.le) hmul)
      · exact lt_of_not_ge hge
    exact h1.trans h8lt4
  exact lt_of_le_of_lt
    (hLipT.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hRetBound hLtPos.le)) hBound

set_option genInjectivity false in
/-- Hull containment, interleaving, proximity, and separation laws for a finite-horizon Li–Yorke pair. -/
structure FiniteHorizonLiYorkeLaws (P : CoordinatePolynomial) (hull : Interval.Bounds)
    (delta eps : Rational) (M : Nat) (x y : Rational) (proxTime sepTime : Fin M → Nat) : Prop where
  /-- `x` lies in `hull`. -/
  xInHull : hull.Contains x
  /-- `y` lies in `hull`. -/
  yInHull : hull.Contains y
  /-- Interleaving `n_r < m_r`. -/
  prox_lt_sep : ∀ r : Fin M, proxTime r < sepTime r
  /-- Interleaving `m_r < n_{r+1}`. -/
  sep_lt_next_prox : ∀ (r : Nat) (h1 : r < M) (h2 : r + 1 < M),
    sepTime ⟨r, h1⟩ < proxTime ⟨r + 1, h2⟩
  /-- `< eps` proximity at every `n_r`. -/
  proximal : ∀ r : Fin M,
    absDiff ((iterPoly P (proxTime r)).eval x) ((iterPoly P (proxTime r)).eval y) < eps
  /-- `≥ delta` separation at every `m_r`. -/
  distal : ∀ r : Fin M,
    delta ≤ absDiff ((iterPoly P (sepTime r)).eval x) ((iterPoly P (sepTime r)).eval y)

set_option genInjectivity false in
/-- Computable periodic-bracket avoidance schedule and refinement certificates for a Li–Yorke pair. -/
structure FiniteHorizonAvoidance (P : CoordinatePolynomial) (delta : Rational)
    (avoided : List (AvoidedPeriodicBracket P)) (x y : Rational) where
  /-- Computable avoidance time for each avoided periodic bracket. -/
  timeAt : (i : Nat) → (hi : i < avoided.length) → Nat
  /-- Computable refined sub-bracket for each avoided periodic bracket. -/
  refined : (i : Nat) → (hi : i < avoided.length) →
    RatPeriodicBracket P (avoided[i]'hi).period
  /-- Each `refined i hi` refines `(avoided[i]'hi).orb.bracket`. -/
  refined_refines : ∀ (i : Nat) (hi : i < avoided.length),
    (refined i hi).bracket.Refines (avoided[i]'hi).orb.bracket
  /-- Certified separation `≥ delta / 4` from every point `z` in `refined i hi`
  at either `timeAt i hi` or `timeAt i hi + p`, for BOTH `x` and `y`. -/
  avoids : ∀ (i : Nat) (hi : i < avoided.length),
    let a := avoided[i]'hi
    let t := timeAt i hi
    ∀ z : Rational, (refined i hi).bracket.Contains z →
      (delta / 4 ≤ absDiff ((iterPoly P t).eval x) ((iterPoly P t).eval z) ∨
       delta / 4 ≤ absDiff ((iterPoly P (t + a.period)).eval x) ((iterPoly P (t + a.period)).eval z)) ∧
      (delta / 4 ≤ absDiff ((iterPoly P t).eval y) ((iterPoly P t).eval z) ∨
       delta / 4 ≤ absDiff ((iterPoly P (t + a.period)).eval y) ((iterPoly P (t + a.period)).eval z))

set_option genInjectivity false in
/-- Certified finite-horizon literal-rational Li–Yorke witness pair `(x, y)` in `hull ∩ ℚ`. -/
structure FiniteHorizonLiYorke (P : CoordinatePolynomial) (hull : Interval.Bounds)
    (delta eps : Rational) (M : Nat) (avoided : List (AvoidedPeriodicBracket P)) where
  /-- First literal rational witness `x ∈ hull ∩ ℚ`. -/
  x : Rational
  /-- Second literal rational witness `y ∈ hull ∩ ℚ`. -/
  y : Rational
  /-- Strictly increasing proximity times `n_0, …, n_{M-1}`. -/
  proxTime : Fin M → Nat
  /-- Strictly increasing separation times `m_0, …, m_{M-1}`. -/
  sepTime : Fin M → Nat
  /-- Hull containment, interleaving, proximity, and separation laws. -/
  laws : FiniteHorizonLiYorkeLaws P hull delta eps M x y proxTime sepTime
  /-- Certified avoidance of every supplied periodic bracket. -/
  avoidance : FiniteHorizonAvoidance P delta avoided x y

constructive_injectivity FiniteHorizonLiYorke

/-- Triangle-inequality avoidance lemma: if `|u1 - u2| ≥ gap` and `|z2 - z1| < gap / 4`,
then `|u1 - z1| ≥ gap / 4` or `|u2 - z2| ≥ gap / 4`. -/
private theorem avoid_or_quarter {u1 u2 z1 z2 gap : Rational}
    (hU : gap ≤ absDiff u1 u2) (hZ : absDiff z2 z1 < gap / 4) :
    gap / 4 ≤ absDiff u1 z1 ∨ gap / 4 ≤ absDiff u2 z2 := by
  by_cases h1 : gap / 4 ≤ absDiff u1 z1
  · exact Or.inl h1
  · by_cases h2 : gap / 4 ≤ absDiff u2 z2
    · exact Or.inr h2
    · exfalso
      have h1lt : absDiff u1 z1 < gap / 4 := lt_of_not_ge h1
      have h2lt : absDiff u2 z2 < gap / 4 := lt_of_not_ge h2
      have htri1 : absDiff u1 u2 ≤ absDiff u1 z1 + absDiff z1 u2 := absDiff_triangle u1 z1 u2
      have htri2 : absDiff z1 u2 ≤ absDiff z1 z2 + absDiff z2 u2 := absDiff_triangle z1 z2 u2
      have hsum : absDiff u1 u2 ≤ absDiff u1 z1 + absDiff z2 z1 + absDiff u2 z2 := by
        rw [absDiff_comm z1 z2, absDiff_comm z2 u2] at htri2
        have h := htri1.trans (Arithmetic.add_le_add_direct (le_refl _) htri2)
        have hr : absDiff u1 z1 + (absDiff z2 z1 + absDiff u2 z2) =
            absDiff u1 z1 + absDiff z2 z1 + absDiff u2 z2 := by ring1
        rw [hr] at h; exact h
      have hltSum : absDiff u1 z1 + absDiff z2 z1 + absDiff u2 z2 < gap / 4 + gap / 4 + gap / 4 :=
        Arithmetic.add_lt_add_direct (Arithmetic.add_lt_add_direct h1lt hZ) h2lt
      have h3lt4 : gap / 4 + gap / 4 + gap / 4 < gap := by
        have hGapPos : 0 < gap := by
          have hnn := absDiff_nonneg z2 z1
          have h4pos : (0 : Rational) < 4 := by decide
          have h4ne : (4 : Rational) ≠ 0 := by decide
          have h0lt : 0 < gap / 4 := lt_of_le_of_lt hnn hZ
          have h := Arithmetic.mul_lt_mul_of_pos_right_direct h0lt h4pos
          have hl : (0 : Rational) * 4 = 0 := by ring1
          rw [hl, Fraction.Field.div_mul_cancel_of_ne _ _ h4ne] at h; exact h
        have h4pos : (0 : Rational) < 4 := by decide
        have h4ne : (4 : Rational) ≠ 0 := by decide
        have hmul : (gap / 4 + gap / 4 + gap / 4) * 4 < gap * 4 := by
          have hl : (gap / 4 + gap / 4 + gap / 4) * 4 = 3 * gap := by
            calc
              (gap / 4 + gap / 4 + gap / 4) * 4
                  = (gap / 4) * 4 + (gap / 4) * 4 + (gap / 4) * 4 := by ring1
              _ = gap + gap + gap := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h4ne]
              _ = 3 * gap := by ring1
          rw [hl]
          have h34 : (3 : Rational) < 4 := by decide
          have h := Arithmetic.mul_lt_mul_of_pos_right_direct h34 hGapPos
          have hr : 4 * gap = gap * 4 := by ring1
          rw [hr] at h; exact h
        by_cases hge : gap ≤ gap / 4 + gap / 4 + gap / 4
        · exfalso
          exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hge h4pos.le) hmul)
        · exact lt_of_not_ge hge
      exact lt_irrefl _ (lt_of_le_of_lt (hU.trans hsum) (hltSum.trans h3lt4))

/-- Build `FiniteHorizonLiYorke` from explicit depth bounds `(k0, n)` without unfolding `chaosStream`. -/
private def finiteHorizonLiYorkeOfDepth {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P)
    (eps : Rational) (M : Nat) (avoided : List (AvoidedPeriodicBracket P))
    (k0 n : Nat)
    (hk0Lt : fc.toFib.regB.width / (2 : Rational) ^ (k0 + 1) < eps)
    (hnGeKM : k0 + M ≤ n) (hnGeAv : maxAvoidedPeriod avoided ≤ n) :
    FiniteHorizonLiYorke P fc.toFib.hull fc.toFib.gap eps M avoided := by
  let x := intervalMidpoint (chaosStream fc (fun _ => false) n).sub
  let y := intervalMidpoint (chaosStream fc (fun _ => true) n).sub
  have hxSub : (chaosStream fc (fun _ => false) n).sub.Contains x :=
    intervalMidpoint_contains _
  have hySub : (chaosStream fc (fun _ => true) n).sub.Contains y :=
    intervalMidpoint_contains _
  have hxHull : fc.toFib.hull.Contains x :=
    ⟨fc.toFib.geometry.refB.1.trans ((chaosStream fc (fun _ => false) n).interior.1.le.trans hxSub.1),
     (hxSub.2.trans (chaosStream fc (fun _ => false) n).interior.2.2.le).trans fc.toFib.geometry.refB.2⟩
  have hyHull : fc.toFib.hull.Contains y :=
    ⟨fc.toFib.geometry.refB.1.trans ((chaosStream fc (fun _ => true) n).interior.1.le.trans hySub.1),
     (hySub.2.trans (chaosStream fc (fun _ => true) n).interior.2.2.le).trans fc.toFib.geometry.refB.2⟩
  exact
    { x := x
      y := y
      proxTime := fun r => approachTime (k0 + r.val)
      sepTime := fun r => divergeTime (k0 + r.val)
      laws :=
        { xInHull := hxHull
          yInHull := hyHull
          prox_lt_sep := fun r => approachTime_lt_divergeTime (k0 + r.val)
          sep_lt_next_prox := fun r _ _ => by
            have h := divergeTime_lt_next_approachTime (k0 + r)
            have heq : k0 + r + 1 = k0 + (r + 1) := by omega0
            rw [heq] at h; exact h
          proximal := fun r => by
            have hLe : k0 + r.val + 1 ≤ n := by have := r.isLt; omega0
            have hrx := chaosStream_sub_nested fc (fun _ => false) hLe
            have hry := chaosStream_sub_nested fc (fun _ => true) hLe
            have vx := (chaosStream_visits fc (fun _ => false) (k0 + r.val)
              ⟨hrx.1.trans hxSub.1, hxSub.2.trans hrx.2⟩).1
            have vy := (chaosStream_visits fc (fun _ => true) (k0 + r.val)
              ⟨hry.1.trans hySub.1, hySub.2.trans hry.2⟩).1
            have hle := absDiff_le_width vx vy
            rw [sharedApproachBox_width fc (k0 + r.val + 1)] at hle
            exact lt_of_le_of_lt
              (hle.trans (div_two_pow_antitone fc.toFib.geometry.widthB_pos.le (by omega0))) hk0Lt
          distal := fun r => by
            have hLe : k0 + r.val + 1 ≤ n := by have := r.isLt; omega0
            have hrx := chaosStream_sub_nested fc (fun _ => false) hLe
            have hry := chaosStream_sub_nested fc (fun _ => true) hLe
            have vx := (chaosStream_visits fc (fun _ => false) (k0 + r.val)
              ⟨hrx.1.trans hxSub.1, hxSub.2.trans hrx.2⟩).2.1
            have vy := (chaosStream_visits fc (fun _ => true) (k0 + r.val)
              ⟨hry.1.trans hySub.1, hySub.2.trans hry.2⟩).2.1
            exact fc.toFib.disjoint vx vy }
      avoidance :=
        { timeAt := fun i hi => avoidTime ((avoided[i]'hi).period - 1)
          refined := fun i hi =>
            (refineAvoidedBracket (avoided[i]'hi).orb (avoidTime ((avoided[i]'hi).period - 1))
              fc.toFib.gap fc.toFib.gapPos).1
          refined_refines := fun i hi =>
            (refineAvoidedBracket (avoided[i]'hi).orb (avoidTime ((avoided[i]'hi).period - 1))
              fc.toFib.gap fc.toFib.gapPos).2.1
          avoids := fun i hi z hz => by
            let a := avoided[i]'hi
            have hpPos : 0 < a.period := a.orb.nPos
            let k := a.period - 1
            have hkSucc : k + 1 = a.period := Nat.sub_add_cancel hpPos
            have hkLe : k + 1 ≤ n := by
              have hm : a.period ≤ maxAvoidedPeriod avoided := le_maxAvoidedPeriod avoided i hi
              omega0
            let t := avoidTime k
            let refPair := refineAvoidedBracket a.orb t fc.toFib.gap fc.toFib.gapPos
            have hrx := chaosStream_sub_nested fc (fun _ => false) hkLe
            have hry := chaosStream_sub_nested fc (fun _ => true) hkLe
            have vx := (chaosStream_visits fc (fun _ => false) k
              ⟨hrx.1.trans hxSub.1, hxSub.2.trans hrx.2⟩).2.2
            have vy := (chaosStream_visits fc (fun _ => true) k
              ⟨hry.1.trans hySub.1, hySub.2.trans hry.2⟩).2.2
            rw [hkSucc] at vx vy
            have hGapX : fc.toFib.gap ≤
                absDiff ((iterPoly P t).eval x) ((iterPoly P (t + a.period)).eval x) :=
              fc.toFib.disjoint vx.1 vx.2
            have hGapY : fc.toFib.gap ≤
                absDiff ((iterPoly P t).eval y) ((iterPoly P (t + a.period)).eval y) :=
              fc.toFib.disjoint vy.1 vy.2
            have hZ := refPair.2.2 z hz
            exact ⟨avoid_or_quarter hGapX hZ, avoid_or_quarter hGapY hZ⟩ } }

/-- **Finite-Horizon Literal-`ℚ` Li–Yorke Theorem:**
Given any `StrictRatFibonacciCover P`, tolerance `eps > 0`, alternation count `M : Nat`,
and finite list `avoided` of periodic brackets, constructs explicit literal rational numbers
`x, y ∈ ℚ` with `M` alternating `< eps` proximity and `≥ fc.toFib.gap` separation times
plus certified separation from every avoided periodic bracket. -/
def finiteHorizonLiYorke {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P)
    (eps : Rational) (hEps : 0 < eps) (M : Nat)
    (avoided : List (AvoidedPeriodicBracket P)) :
    FiniteHorizonLiYorke P fc.toFib.hull fc.toFib.gap eps M avoided := by
  let k0Pair := bisectionDepth (fc.toFib.regB.width / 2) eps hEps
  let k0 := k0Pair.1
  let n := if k0 + M ≤ maxAvoidedPeriod avoided then maxAvoidedPeriod avoided else k0 + M
  have hk0Lt : fc.toFib.regB.width / (2 : Rational) ^ (k0 + 1) < eps := by
    have hd : fc.toFib.regB.width / 2 < eps * (2 : Rational) ^ k0 := k0Pair.2
    have hpPos : (0 : Rational) < (2 : Rational) ^ k0 :=
      Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) k0
    have hpNe : (2 : Rational) ^ k0 ≠ 0 := ne_of_gt hpPos
    have hdiv : fc.toFib.regB.width / (2 : Rational) ^ (k0 + 1) =
        (fc.toFib.regB.width / 2) / (2 : Rational) ^ k0 := by
      rw [← div_two_pow_succ fc.toFib.regB.width k0]
      simp only [ExplicitField.div_eq_mul_inv]
      ring1
    rw [hdiv]
    have hmul : ((fc.toFib.regB.width / 2) / (2 : Rational) ^ k0) * (2 : Rational) ^ k0 <
        eps * (2 : Rational) ^ k0 := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ hpNe]; exact hd
    by_cases hge : eps ≤ (fc.toFib.regB.width / 2) / (2 : Rational) ^ k0
    · exfalso
      exact lt_irrefl _ (lt_of_le_of_lt
        (Arithmetic.mul_le_mul_of_nonneg_right_direct hge hpPos.le) hmul)
    · exact lt_of_not_ge hge
  have hnGeKM : k0 + M ≤ n := by
    dsimp only [n]
    by_cases h : k0 + M ≤ maxAvoidedPeriod avoided
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]
  have hnGeAv : maxAvoidedPeriod avoided ≤ n := by
    dsimp only [n]
    by_cases h : k0 + M ≤ maxAvoidedPeriod avoided
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; omega0
  exact finiteHorizonLiYorkeOfDepth fc eps M avoided k0 n hk0Lt hnGeKM hnGeAv

/-! ### Concrete instantiation on `P(x) = x² - 29/16` -/

/-- Strict disjoint rational Fibonacci cover for `P(x) = x² - 29/16` with
`regB = [-113/64, -3/16]`, `regA = [1/16, 41/32]`, and separation gap `1/4`. -/
def quad29Over16_strictFibCover : StrictRatFibonacciCover quad29Over16 :=
  let regA : Interval.Bounds := ⟨1 / 16, 41 / 32, by decide +kernel⟩
  let regB : Interval.Bounds := ⟨-113 / 64, -3 / 16, by decide +kernel⟩
  have hsAB : StrictRatCover quad29Over16 .inc regA regB := ⟨by decide +kernel, by decide +kernel⟩
  have hsBA : StrictRatCover quad29Over16 .dec regB regA := ⟨by decide +kernel, by decide +kernel⟩
  have hsBB : StrictRatCover quad29Over16 .dec regB regB := ⟨by decide +kernel, by decide +kernel⟩
  { toFib := RatFibonacciCover.ofRightLeft regA regB
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      hsAB.toRatCover hsBA.toRatCover hsBB.toRatCover
    strictAB := hsAB
    strictBA := hsBA
    strictBB := hsBB }

/-- Computable rational cylinder stream for `P(x) = x² - 29/16`. -/
def quad29Over16_chaosStream :
    RatChaosStream quad29Over16 quad29Over16_strictFibCover.toFib.hull
      quad29Over16_strictFibCover.toFib.gap :=
  rationalChaosStream quad29Over16_strictFibCover

/-- Finite-horizon literal-rational Li–Yorke witnesses for `P(x) = x² - 29/16`. -/
def quad29Over16_finiteHorizonLiYorke (eps : Rational) (hEps : 0 < eps) (M : Nat)
    (avoided : List (AvoidedPeriodicBracket quad29Over16)) :
    FiniteHorizonLiYorke quad29Over16 quad29Over16_strictFibCover.toFib.hull
      quad29Over16_strictFibCover.toFib.gap eps M avoided :=
  finiteHorizonLiYorke quad29Over16_strictFibCover eps hEps M avoided

end Purelib.Dynamics.Rational.Chaos

end
