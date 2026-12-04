module
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Measure.Distribution.Basic
public import Purelib.Measure.Distribution.Expectation
import Purelib.Measure.Distribution.Stability
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Distance.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Measure.Weighted.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Basic

public section

/-!
# Finite rational Jensen certificates

A supporting line supplied at the exact rational mean proves Jensen's
inequality by finite linearity.  Convex functions on a completed carrier are
not introduced: the caller gives the finitely checkable support inequalities
needed on the displayed atoms.
-/

namespace Purelib.Measure

namespace Distribution

open Purelib.Data.Rat
open Fraction.Order
/-- A supporting affine line at the exact mean bounds the transform of that mean by the transformed expectation.

The supporting inequality is required on each original retained occurrence, with the same supplied slope and observable;
linearity cancels the centered affine term. -/
theorem jensen_of_supportingLine {α : Type}
    (distribution : Distribution α) (value : α → Fraction.Rational)
    (transform : Fraction.Rational → Fraction.Rational) (slope : Fraction.Rational)
    (supports : ∀ atom, atom ∈ distribution.atoms →
      transform (distribution.expectation value) +
          slope * (value atom.item - distribution.expectation value) ≤
        transform (value atom.item)) :
    transform (distribution.expectation value) ≤
      distribution.expectation (fun item => transform (value item)) := by
  calc
    transform (distribution.expectation value) =
        distribution.expectation (fun item =>
          transform (distribution.expectation value) +
            slope * (value item - distribution.expectation value)) := by
      rw [distribution.expectation_add, distribution.expectation_scale,
        distribution.expectation_sub, distribution.expectation_constant,
        distribution.expectation_constant]
      ring1
    _ ≤ distribution.expectation (fun item => transform (value item)) := by
      apply distribution.expectation_mono
      intro atom member
      exact supports atom member

/-- The square of the exact expectation is bounded by the expectation of the squared observable. -/
theorem jensen_square {α : Type} (distribution : Distribution α)
    (value : α → Fraction.Rational) :
    distribution.expectation value ^ 2 ≤
      distribution.expectation (fun item => value item ^ 2) := by
  apply distribution.jensen_of_supportingLine value (fun item => item ^ 2)
    (2 * distribution.expectation value)
  intro atom member
  apply Arithmetic.le_of_sub_nonneg_direct
  calc
    0 ≤ (value atom.item - distribution.expectation value) ^ 2 :=
      Arithmetic.sq_nonneg_direct _
    _ = value atom.item ^ 2 -
        (distribution.expectation value ^ 2 +
          2 * distribution.expectation value *
            (value atom.item - distribution.expectation value)) := by
      ring1

/-- The magnitude of the exact expectation is bounded by the expectation of the observable's magnitude. -/
theorem jensen_rationalSeparation_zero {α : Type}
    (distribution : Distribution α) (value : α → Fraction.Rational) :
    Distance.rationalSeparation (distribution.expectation value) 0 ≤
      distribution.expectation (fun item =>
        Distance.rationalSeparation (value item) 0) := by
  by_cases meanNonnegative : 0 ≤ distribution.expectation value
  · apply distribution.jensen_of_supportingLine value
      (fun item => Distance.rationalSeparation item 0) 1
    intro atom member
    rw [Distance.rationalSeparation_zero_of_nonneg meanNonnegative]
    calc
      distribution.expectation value +
            1 * (value atom.item - distribution.expectation value) =
          value atom.item := by
        ring1
      _ ≤ Distance.rationalSeparation (value atom.item) 0 :=
        by
          unfold Distance.rationalSeparation
          have leftRestore : value atom.item - 0 = value atom.item := by ring1
          have rightRestore : 0 - value atom.item = -value atom.item := by ring1
          rw [leftRestore, rightRestore]
          exact Fraction.Order.Basic.le_max_left _ _
  · have meanNonpositive : distribution.expectation value ≤ 0 :=
      (Arithmetic.lt_of_not_ge_direct meanNonnegative).le
    apply distribution.jensen_of_supportingLine value
      (fun item => Distance.rationalSeparation item 0) (-1)
    intro atom member
    rw [Distance.rationalSeparation_zero_of_nonpos meanNonpositive]
    calc
      -distribution.expectation value +
            -1 * (value atom.item - distribution.expectation value) =
          -value atom.item := by
        ring1
      _ ≤ Distance.rationalSeparation (value atom.item) 0 :=
        by
          unfold Distance.rationalSeparation
          have leftRestore : value atom.item - 0 = value atom.item := by ring1
          have rightRestore : 0 - value atom.item = -value atom.item := by ring1
          rw [leftRestore, rightRestore]
          exact Fraction.Order.Basic.le_max_right _ _

/-- Secant-slope convexity on rationals (cleared-denominator form): for `a < b < c`, the secant slope on `[a, b]` is
at most the secant slope on `[b, c]`. -/
def SecantConvex (transform : Fraction.Rational → Fraction.Rational) : Prop :=
  ∀ a b c : Fraction.Rational, a < b → b < c →
    (transform b - transform a) * (c - b) ≤ (transform c - transform b) * (b - a)

private def leftMaxSlope {α : Type} (value : α → Fraction.Rational)
    (transform : Fraction.Rational → Fraction.Rational) (mean : Fraction.Rational) :
    List (Weighted α) → Option Fraction.Rational
  | [] => none
  | atom :: remaining =>
      let tailBest := leftMaxSlope value transform mean remaining
      if value atom.item < mean then
        let slope := (transform mean - transform (value atom.item)) / (mean - value atom.item)
        match tailBest with
        | none => some slope
        | some best => some (if best ≤ slope then slope else best)
      else
        tailBest

private theorem leftMaxSlope_spec {α : Type} (value : α → Fraction.Rational)
    (transform : Fraction.Rational → Fraction.Rational) (mean : Fraction.Rational) :
    ∀ (atoms : List (Weighted α)),
      match leftMaxSlope value transform mean atoms with
      | none => ∀ atom, atom ∈ atoms → ¬ value atom.item < mean
      | some s =>
          (∃ atom, atom ∈ atoms ∧ value atom.item < mean ∧
            s = (transform mean - transform (value atom.item)) / (mean - value atom.item)) ∧
          (∀ atom, atom ∈ atoms → value atom.item < mean →
            (transform mean - transform (value atom.item)) / (mean - value atom.item) ≤ s)
  | [] => fun _ hmem => by cases hmem
  | atom :: remaining => by
      have ih := leftMaxSlope_spec value transform mean remaining
      dsimp only [leftMaxSlope]
      by_cases hlt : value atom.item < mean
      · rw [ite_eq_left hlt]
        cases hTail : leftMaxSlope value transform mean remaining with
        | none =>
            rw [hTail] at ih
            refine ⟨⟨atom, List.mem_cons_self, hlt, rfl⟩, ?_⟩
            intro cand hmem hcandLt
            cases hmem with
            | head => exact le_rfl
            | tail _ hrem => exact False.elim (ih cand hrem hcandLt)
        | some best =>
            rw [hTail] at ih
            dsimp only
            rcases ih with ⟨⟨bestAtom, bestMem, bestLt, bestEq⟩, hBound⟩
            by_cases hCmp : best ≤ (transform mean - transform (value atom.item)) / (mean - value atom.item)
            · rw [ite_eq_left hCmp]
              refine ⟨⟨atom, List.mem_cons_self, hlt, rfl⟩, ?_⟩
              intro cand hmem hcandLt
              cases hmem with
              | head => exact le_rfl
              | tail _ hrem => exact (hBound cand hrem hcandLt).trans hCmp
            · rw [ite_eq_right hCmp]
              have hSlopeLe : (transform mean - transform (value atom.item)) / (mean - value atom.item) ≤ best :=
                (Arithmetic.lt_of_not_ge_direct hCmp).le
              refine ⟨⟨bestAtom, List.mem_cons_of_mem atom bestMem, bestLt, bestEq⟩, ?_⟩
              intro cand hmem hcandLt
              cases hmem with
              | head => exact hSlopeLe
              | tail _ hrem => exact hBound cand hrem hcandLt
      · rw [ite_eq_right hlt]
        cases hTail : leftMaxSlope value transform mean remaining with
        | none =>
            rw [hTail] at ih
            intro cand hmem
            cases hmem with
            | head => exact hlt
            | tail _ hrem => exact ih cand hrem
        | some best =>
            rw [hTail] at ih
            dsimp only
            rcases ih with ⟨⟨bestAtom, bestMem, bestLt, bestEq⟩, hBound⟩
            refine ⟨⟨bestAtom, List.mem_cons_of_mem atom bestMem, bestLt, bestEq⟩, ?_⟩
            intro cand hmem hcandLt
            cases hmem with
            | head => exact False.elim (hlt hcandLt)
            | tail _ hrem => exact hBound cand hrem hcandLt

private def rightMinSlope {α : Type} (value : α → Fraction.Rational)
    (transform : Fraction.Rational → Fraction.Rational) (mean : Fraction.Rational) :
    List (Weighted α) → Option Fraction.Rational
  | [] => none
  | atom :: remaining =>
      let tailBest := rightMinSlope value transform mean remaining
      if mean < value atom.item then
        let slope := (transform (value atom.item) - transform mean) / (value atom.item - mean)
        match tailBest with
        | none => some slope
        | some best => some (if slope ≤ best then slope else best)
      else
        tailBest

private theorem rightMinSlope_spec {α : Type} (value : α → Fraction.Rational)
    (transform : Fraction.Rational → Fraction.Rational) (mean : Fraction.Rational) :
    ∀ (atoms : List (Weighted α)),
      match rightMinSlope value transform mean atoms with
      | none => ∀ atom, atom ∈ atoms → ¬ mean < value atom.item
      | some s =>
          ∀ atom, atom ∈ atoms → mean < value atom.item →
            s ≤ (transform (value atom.item) - transform mean) / (value atom.item - mean)
  | [] => fun _ hmem => by cases hmem
  | atom :: remaining => by
      have ih := rightMinSlope_spec value transform mean remaining
      dsimp only [rightMinSlope]
      by_cases hgt : mean < value atom.item
      · rw [ite_eq_left hgt]
        cases hTail : rightMinSlope value transform mean remaining with
        | none =>
            rw [hTail] at ih
            intro cand hmem hcandGt
            cases hmem with
            | head => exact le_rfl
            | tail _ hrem => exact False.elim (ih cand hrem hcandGt)
        | some best =>
            rw [hTail] at ih
            dsimp only
            by_cases hCmp : (transform (value atom.item) - transform mean) / (value atom.item - mean) ≤ best
            · rw [ite_eq_left hCmp]
              intro cand hmem hcandGt
              cases hmem with
              | head => exact le_rfl
              | tail _ hrem => exact hCmp.trans (ih cand hrem hcandGt)
            · rw [ite_eq_right hCmp]
              have hBestLe : best ≤ (transform (value atom.item) - transform mean) / (value atom.item - mean) :=
                (Arithmetic.lt_of_not_ge_direct hCmp).le
              intro cand hmem hcandGt
              cases hmem with
              | head => exact hBestLe
              | tail _ hrem => exact ih cand hrem hcandGt
      · rw [ite_eq_right hgt]
        cases hTail : rightMinSlope value transform mean remaining with
        | none =>
            rw [hTail] at ih
            intro cand hmem
            cases hmem with
            | head => exact hgt
            | tail _ hrem => exact ih cand hrem
        | some best =>
            rw [hTail] at ih
            intro cand hmem hcandGt
            cases hmem with
            | head => exact False.elim (hgt hcandGt)
            | tail _ hrem => exact ih cand hrem hcandGt

private theorem le_of_not_lt_rat {a b : Fraction.Rational} (h : ¬ b < a) : a ≤ b := by
  by_cases hLe : a ≤ b
  · exact hLe
  · exact False.elim (h ⟨(Basic.le_total a b).resolve_left hLe, hLe⟩)

/-- Constructive Jensen inequality from secant convexity alone: computes an exact rational supporting slope at the mean
over the finite atom list without requiring a caller-supplied supporting line. -/
theorem jensen_of_secantConvex {α : Type}
    (distribution : Distribution α) (value : α → Fraction.Rational)
    (transform : Fraction.Rational → Fraction.Rational)
    (convex : SecantConvex transform) :
    transform (distribution.expectation value) ≤
      distribution.expectation (fun item => transform (value item)) := by
  let mean := distribution.expectation value
  have hDivMul : ∀ (num den : Fraction.Rational), 0 < den → num / den * den = num := by
    intro num den hPos
    have hNe : den ≠ 0 := fun h0 => by
      rw [h0] at hPos
      exact hPos.2 (Basic.le_refl 0)
    exact Purelib.Algebra.Field.ExplicitField.div_mul_cancel num hNe
  have hLeftSupport : ∀ (s x : Fraction.Rational), x < mean →
      (transform mean - transform x) / (mean - x) ≤ s →
      transform mean + s * (x - mean) ≤ transform x := by
    intro s x hlt hSlopeLe
    have hDiffPos : 0 < mean - x :=
      (Basic.lt_iff_zero_lt_sub x mean).mp hlt
    have hMul := Arithmetic.mul_le_mul_of_nonneg_right_direct hSlopeLe hDiffPos.le
    rw [hDivMul _ _ hDiffPos] at hMul
    apply Arithmetic.le_of_sub_nonneg_direct
    have hSubNonneg := Arithmetic.sub_nonneg_direct hMul
    have hAlg : transform x - (transform mean + s * (x - mean)) =
        s * (mean - x) - (transform mean - transform x) := by ring1
    rw [hAlg]
    exact hSubNonneg
  have hRightSupport : ∀ (s x : Fraction.Rational), mean < x →
      s ≤ (transform x - transform mean) / (x - mean) →
      transform mean + s * (x - mean) ≤ transform x := by
    intro s x hgt hLeSlope
    have hDiffPos : 0 < x - mean :=
      (Basic.lt_iff_zero_lt_sub mean x).mp hgt
    have hMul := Arithmetic.mul_le_mul_of_nonneg_right_direct hLeSlope hDiffPos.le
    rw [hDivMul _ _ hDiffPos] at hMul
    apply Arithmetic.le_of_sub_nonneg_direct
    have hSubNonneg := Arithmetic.sub_nonneg_direct hMul
    have hAlg : transform x - (transform mean + s * (x - mean)) =
        (transform x - transform mean) - s * (x - mean) := by ring1
    rw [hAlg]
    exact hSubNonneg
  have hLeftSpec := leftMaxSlope_spec value transform mean distribution.atoms
  cases hLeft : leftMaxSlope value transform mean distribution.atoms with
  | some s =>
      rw [hLeft] at hLeftSpec
      rcases hLeftSpec with ⟨⟨pivot, _, pivotLt, pivotEq⟩, hAllLeft⟩
      apply distribution.jensen_of_supportingLine value transform s
      intro atom member
      by_cases hlt : value atom.item < mean
      · exact hLeftSupport s (value atom.item) hlt (hAllLeft atom member hlt)
      · by_cases hgt : mean < value atom.item
        · apply hRightSupport s (value atom.item) hgt
          rw [pivotEq]
          have hConv := convex (value pivot.item) mean (value atom.item) pivotLt hgt
          have hD1 : 0 < mean - value pivot.item :=
            (Basic.lt_iff_zero_lt_sub (value pivot.item) mean).mp pivotLt
          have hD2 : 0 < value atom.item - mean :=
            (Basic.lt_iff_zero_lt_sub mean (value atom.item)).mp hgt
          have hProdPos : 0 < (mean - value pivot.item) * (value atom.item - mean) :=
            Arithmetic.mul_pos_direct hD1 hD2
          apply Arithmetic.le_of_mul_le_mul_right_direct _ hProdPos
          have hLhs :
              (transform mean - transform (value pivot.item)) / (mean - value pivot.item) *
                ((mean - value pivot.item) * (value atom.item - mean)) =
              (transform mean - transform (value pivot.item)) * (value atom.item - mean) := by
            calc
              _ = ((transform mean - transform (value pivot.item)) / (mean - value pivot.item) *
                    (mean - value pivot.item)) * (value atom.item - mean) := by ring1
              _ = _ := by rw [hDivMul _ _ hD1]
          have hRhs :
              (transform (value atom.item) - transform mean) / (value atom.item - mean) *
                ((mean - value pivot.item) * (value atom.item - mean)) =
              (transform (value atom.item) - transform mean) * (mean - value pivot.item) := by
            calc
              _ = ((transform (value atom.item) - transform mean) / (value atom.item - mean) *
                    (value atom.item - mean)) * (mean - value pivot.item) := by ring1
              _ = _ := by rw [hDivMul _ _ hD2]
          rw [hLhs, hRhs]
          exact hConv
        · have hEq : value atom.item = mean :=
            Basic.le_antisymm _ _ (le_of_not_lt_rat hgt) (le_of_not_lt_rat hlt)
          rw [hEq]
          have hZero : transform mean + s * (mean - mean) = transform mean := by ring1
          rw [hZero]
  | none =>
      rw [hLeft] at hLeftSpec
      have hRightSpec := rightMinSlope_spec value transform mean distribution.atoms
      cases hRight : rightMinSlope value transform mean distribution.atoms with
      | some s =>
          rw [hRight] at hRightSpec
          apply distribution.jensen_of_supportingLine value transform s
          intro atom member
          by_cases hgt : mean < value atom.item
          · exact hRightSupport s (value atom.item) hgt (hRightSpec atom member hgt)
          · have hNotLt : ¬ value atom.item < mean := hLeftSpec atom member
            have hEq : value atom.item = mean :=
              Basic.le_antisymm _ _ (le_of_not_lt_rat hgt) (le_of_not_lt_rat hNotLt)
            rw [hEq]
            have hZero : transform mean + s * (mean - mean) = transform mean := by ring1
            rw [hZero]
      | none =>
          rw [hRight] at hRightSpec
          apply distribution.jensen_of_supportingLine value transform 0
          intro atom member
          have hNotLt : ¬ value atom.item < mean := hLeftSpec atom member
          have hNotGt : ¬ mean < value atom.item := hRightSpec atom member
          have hEq : value atom.item = mean :=
            Basic.le_antisymm _ _ (le_of_not_lt_rat hNotGt) (le_of_not_lt_rat hNotLt)
          rw [hEq]
          have hZero : transform mean + 0 * (mean - mean) = transform mean := by ring1
          rw [hZero]

end Distribution

end Purelib.Measure
