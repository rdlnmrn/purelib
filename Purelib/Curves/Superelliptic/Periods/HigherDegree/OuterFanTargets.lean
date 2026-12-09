module

public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Pure-rational scalar targets for cross-chart dyadic wedge defect bounds -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Positive linear target `target / (27 * 16 * max 1 stepScale)` paying `16 * stepScale * lin ≤ target / 27`. -/
public def outerFanWedgeLinTarget (stepScale target : Rational) (targetPos : 0 < target) :
    { v : Rational // 0 < v } :=
  let sPos : (0 : Rational) < max 1 stepScale := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let dPos : (0 : Rational) < 27 * 16 * max 1 stepScale :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 27) (by decide +kernel : (0 : Rational) < 16))
      sPos
  ⟨target / (27 * 16 * max 1 stepScale), Field.div_pos_direct targetPos dPos⟩

/-- Payment of `16 * stepScale * outerFanWedgeLinTarget ≤ target / 27`. -/
public theorem outerFanWedgeLinTarget_paid {stepScale target : Rational}
    (targetPos : 0 < target) :
    16 * stepScale * (outerFanWedgeLinTarget stepScale target targetPos).val ≤ target / 27 := by
  let S := max 1 stepScale
  have hSPos : (0 : Rational) < S := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have hDenPos : (0 : Rational) < 27 * 16 * S :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 27) (by decide +kernel : (0 : Rational) < 16))
      hSPos
  have hLinPos := (outerFanWedgeLinTarget stepScale target targetPos).property
  have hScale : 16 * stepScale ≤ 16 * S :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right _ _) (by decide +kernel)
  have hMul := Arithmetic.mul_le_mul_of_nonneg_right_direct hScale hLinPos.le
  refine hMul.trans_eq ?_
  have hCancel := Rat.Fraction.Field.div_mul_cancel_of_ne target (27 * 16 * S) hDenPos.ne'
  have h27 := Rat.Fraction.Field.div_mul_cancel_of_ne target 27 (by decide +kernel : (27 : Rational) ≠ 0)
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide +kernel : (27 : Rational) ≠ 0)
  calc
    16 * S * (target / (27 * 16 * S)) * 27 = (target / (27 * 16 * S)) * (27 * 16 * S) := by ring1
    _ = target := hCancel
    _ = (target / 27) * 27 := h27.symm

/-- Positive residual target `target / (27 * 16 * ((2^d : Nat) : Rational)^2 * max 1 stepScale)`. -/
public def outerFanWedgeResidTarget (d : Nat) (stepScale target : Rational) (targetPos : 0 < target) :
    { v : Rational // 0 < v } :=
  let sPos : (0 : Rational) < max 1 stepScale := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have hPowPosNat : 0 < 2 ^ d := Nat.pow_pos (by decide : 0 < 2)
  have hPowPos : (0 : Rational) < ((2 ^ d : Nat) : Rational) :=
    Rat.Fraction.Cast.Order.natCast_pos_direct hPowPosNat
  let dPos : (0 : Rational) < 27 * 16 * ((2 ^ d : Nat) : Rational) ^ 2 * max 1 stepScale :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct
        (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 27) (by decide +kernel : (0 : Rational) < 16))
        (Arithmetic.pow_pos_direct hPowPos 2))
      sPos
  ⟨target / (27 * 16 * ((2 ^ d : Nat) : Rational) ^ 2 * max 1 stepScale), Field.div_pos_direct targetPos dPos⟩

/-- Payment of `16 * ((2^d : Nat) : Rational)^2 * stepScale * outerFanWedgeResidTarget ≤ target / 27`. -/
public theorem outerFanWedgeResidTarget_paid (d : Nat) {stepScale target : Rational}
    (targetPos : 0 < target) :
    16 * ((2 ^ d : Nat) : Rational) ^ 2 * stepScale *
      (outerFanWedgeResidTarget d stepScale target targetPos).val ≤ target / 27 := by
  let S := max 1 stepScale
  have hSPos : (0 : Rational) < S := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have hPowPos : (0 : Rational) < ((2 ^ d : Nat) : Rational) :=
    Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.pow_pos (by decide : 0 < 2))
  have hDenPos : (0 : Rational) < 27 * 16 * ((2 ^ d : Nat) : Rational) ^ 2 * S :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct
        (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 27) (by decide +kernel : (0 : Rational) < 16))
        (Arithmetic.pow_pos_direct hPowPos 2))
      hSPos
  have hResPos := (outerFanWedgeResidTarget d stepScale target targetPos).property
  have hScale : 16 * ((2 ^ d : Nat) : Rational) ^ 2 * stepScale ≤ 16 * ((2 ^ d : Nat) : Rational) ^ 2 * S :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right _ _)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct _))
  have hMul := Arithmetic.mul_le_mul_of_nonneg_right_direct hScale hResPos.le
  refine hMul.trans_eq ?_
  have hCancel := Rat.Fraction.Field.div_mul_cancel_of_ne target _ hDenPos.ne'
  have h27 := Rat.Fraction.Field.div_mul_cancel_of_ne target 27 (by decide +kernel : (27 : Rational) ≠ 0)
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide +kernel : (27 : Rational) ≠ 0)
  calc
    16 * ((2 ^ d : Nat) : Rational) ^ 2 * S * (target / (27 * 16 * ((2 ^ d : Nat) : Rational) ^ 2 * S)) * 27
      = (target / (27 * 16 * ((2 ^ d : Nat) : Rational) ^ 2 * S)) *
          (27 * 16 * ((2 ^ d : Nat) : Rational) ^ 2 * S) := by ring1
    _ = target := hCancel
    _ = (target / 27) * 27 := h27.symm

/-- Positive endpoint-gap target paying both `16 * M^2 * diagSq * gap ≤ target / 18`
and `12 * M^2 * diagSq * gap ≤ target / 18`. -/
public def outerFanEndGapTarget (M diagSq target : Rational) (targetPos : 0 < target) :
    { v : Rational // 0 < v } :=
  let sPos : (0 : Rational) < max 1 (M ^ 2 * diagSq) :=
    (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let dPos : (0 : Rational) < 18 * 16 * max 1 (M ^ 2 * diagSq) :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 18) (by decide +kernel : (0 : Rational) < 16))
      sPos
  ⟨target / (18 * 16 * max 1 (M ^ 2 * diagSq)), Field.div_pos_direct targetPos dPos⟩

/-- Payment of both `16 * M^2 * diagSq * gap ≤ target / 18` and `12 * M^2 * diagSq * gap ≤ target / 18`. -/
public theorem outerFanEndGapTarget_paid {M diagSq target gap : Rational}
    (diagNonneg : 0 ≤ diagSq) (targetPos : 0 < target) (gapNonneg : 0 ≤ gap)
    (hGap : gap ≤ (outerFanEndGapTarget M diagSq target targetPos).val) :
    16 * M ^ 2 * diagSq * gap ≤ target / 18 ∧ 12 * M ^ 2 * diagSq * gap ≤ target / 18 := by
  let S := max 1 (M ^ 2 * diagSq)
  have hSPos : (0 : Rational) < S := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have hDenPos : (0 : Rational) < 18 * 16 * S :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 18) (by decide +kernel : (0 : Rational) < 16))
      hSPos
  have h16 : 16 * M ^ 2 * diagSq * gap ≤ target / 18 := by
    have hProdLe : 16 * M ^ 2 * diagSq ≤ 16 * S := by
      have hM := Basic.le_max_right (1 : Rational) (M ^ 2 * diagSq)
      exact (Arithmetic.mul_le_mul_of_nonneg_left_direct hM (by decide +kernel)).trans_eq' (by ring1)
    have hStep := Arithmetic.mul_le_mul_direct hProdLe hGap gapNonneg
      (Arithmetic.mul_nonneg_direct (by decide +kernel) hSPos.le)
    refine hStep.trans_eq ?_
    have hCancel := Rat.Fraction.Field.div_mul_cancel_of_ne target (18 * 16 * S) hDenPos.ne'
    have h18 := Rat.Fraction.Field.div_mul_cancel_of_ne target 18 (by decide +kernel : (18 : Rational) ≠ 0)
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide +kernel : (18 : Rational) ≠ 0)
    calc
      16 * S * (target / (18 * 16 * S)) * 18 = (target / (18 * 16 * S)) * (18 * 16 * S) := by ring1
      _ = target := hCancel
      _ = (target / 18) * 18 := h18.symm
  have h12 : 12 * M ^ 2 * diagSq * gap ≤ 16 * M ^ 2 * diagSq * gap := by
    let p : Rational := M ^ 2 * diagSq * gap
    have hNonneg : 0 ≤ p :=
      Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct M) diagNonneg) gapNonneg
    have hLe : 12 * p ≤ 16 * p :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (12 : Rational) ≤ 16) hNonneg
    calc
      12 * M ^ 2 * diagSq * gap = 12 * p := by dsimp only [p]; ring1
      _ ≤ 16 * p := hLe
      _ = 16 * M ^ 2 * diagSq * gap := by dsimp only [p]; ring1
  exact ⟨h16, h12.trans h16⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
