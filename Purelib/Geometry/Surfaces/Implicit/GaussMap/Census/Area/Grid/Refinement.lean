module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Compare the original weight of a target cell with arbitrary dyadic refinements -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.DyadicGrid

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left sumFin_mul_right sumFin_sub sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
  (cells child cells_refine cells_content sumCells sumCells_append sumCells_eq_sumFin)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The same finite depth-zero target weight reads the original whole rectangle. -/
public theorem targetWeight_zero (box : Box) (period : QuarterPeriod.Quadrature) :
    targetWeight 0 box period = CellBank.targetWeight box period := by
  calc
    _ = sumCells (fun cell => CellBank.targetWeight cell period) (cells 0 box) :=
      (targetWeight_eq_sumFin 0 box period).trans
        (sumCells_eq_sumFin (fun cell => CellBank.targetWeight cell period) (cells 0 box)).symm
    _ = _ := by
      change CellBank.targetWeight box period + 0 = _
      ring1

/-- The original fine target reading decomposes into its unchanged four quadrant readings. -/
public theorem targetWeight_succ (depth : Nat) (box : Box) (period : QuarterPeriod.Quadrature) :
    targetWeight (depth + 1) box period =
      targetWeight depth (child box false false) period + targetWeight depth (child box true false) period +
      targetWeight depth (child box false true) period + targetWeight depth (child box true true) period := by
  let read := fun cell => CellBank.targetWeight cell period
  have original (stage : Nat) (parent : Box) : targetWeight stage parent period = sumCells read (cells stage parent) :=
    (targetWeight_eq_sumFin stage parent period).trans (sumCells_eq_sumFin read (cells stage parent)).symm
  rw [original, original, original, original, original]
  dsimp only [cells]
  rw [sumCells_append, sumCells_append, sumCells_append]

/-- The finite target sum uses exactly the original rectangle content as its common mass. -/
private theorem sumContent (depth : Nat) (box : Box) :
    sumFin (fun i : Fin (cells depth box).length => boxContent ((cells depth box).get i)) = boxContent box :=
  (sumCells_eq_sumFin boxContent (cells depth box)).symm.trans (cells_content depth box)

/-- At any refinement depth the original weight stays in the same rectangle-content interval. -/
public theorem targetWeight_bounds (depth : Nat) (box : Box) (period : QuarterPeriod.Quadrature) :
    0 ≤ targetWeight depth box period ∧
      targetWeight depth box period ≤ 2 * boxContent box / period.fullTurnDenominator := by
  let area := fun i : Fin (cells depth box).length => boxContent ((cells depth box).get i)
  let norm := period.fullTurnDenominator
  rw [targetWeight_eq_sumFin]
  constructor
  · exact sumFin_zero.symm.trans_le (sumFin_le fun i => (CellBank.targetWeight_bounds _ period).1)
  · refine (sumFin_le (fun i => (CellBank.targetWeight_bounds ((cells depth box).get i) period).2)).trans_eq ?_
    change sumFin (fun i => 2 * area i / norm) = 2 * boxContent box / norm
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    rw [sumFin_mul_right, sumFin_mul_left, sumContent]

/-- The common retagging rate is evaluated only on the retained entire coarse rectangle. -/
private def retagRate (box : Box) (period : QuarterPeriod.Quadrature) : Rational :=
  112 * (box.widthX + box.widthY) / (2 * period.fullTurnDenominator)

/-- The same coarse scalar enclosure pays both its original reading and any finer dyadic reading. -/
public def refinementAllowance (box : Box) (period : QuarterPeriod.Quadrature) : Rational :=
  2 * (retagRate box period * boxContent box)

/-- A measured sum of side widths pays the original retagging allowance in full-turn units. -/
public theorem refinementAllowance_le_width (box : Box) (period : QuarterPeriod.Quadrature)
    {width : Rational} (bounded : box.widthX + box.widthY ≤ width) :
    refinementAllowance box period ≤ 28 * width * boxContent box := by
  let denominator := 2 * period.fullTurnDenominator
  have denominatorBound : (8 : Rational) ≤ denominator :=
    (show (8 : Rational) = 2 * 4 by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct period.four_le_fullTurnDenominator (by decide +kernel))
  have positive : 0 < denominator := (by decide +kernel : (0 : Rational) < 8).trans_le denominatorBound
  have originalNonnegative : 0 ≤ box.widthX + box.widthY := by
    have sum := Arithmetic.add_le_add_direct box.widthX_nonneg box.widthY_nonneg
    rw [show (0 : Rational) + 0 = 0 by decide +kernel] at sum
    exact sum
  have coefficientNonnegative : (0 : Rational) ≤ 112 := by decide +kernel
  have widthNonnegative := originalNonnegative.trans bounded
  have grew := Field.divide_mono (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded coefficientNonnegative) positive
  have shrank := Field.div_le_div_of_nonneg_left_direct (Arithmetic.mul_nonneg_direct
    coefficientNonnegative widthNonnegative) (by decide +kernel : (0 : Rational) < 8) denominatorBound
  have rate : retagRate box period ≤ 14 * width := (grew.trans shrank).trans_eq (by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = (112 * (8 : Rational)⁻¹) * width := by ring1
      _ = _ := by rw [show 112 * (8 : Rational)⁻¹ = 14 by decide +kernel])
  unfold refinementAllowance
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct rate (boxContent_nonneg box))
    (by decide +kernel : (0 : Rational) ≤ 2)).trans_eq (by ring1)

/-- Retag every refined child at the same original coarse tag using its own content. -/
private theorem abs_targetWeight_sub_weightAt_le (depth : Nat) (box : Box) (period : QuarterPeriod.Quadrature)
    (tag : Point Rational) (inside : box.Contains ⟨tag.x, tag.y⟩)
    (bounded : ∀ p : Point Rational, box.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1) :
    Fraction.abs (targetWeight depth box period - CellBank.weightAt box period tag) ≤
      retagRate box period * boxContent box := by
  let part (i : Fin (cells depth box).length) := (cells depth box).get i
  let area (i : Fin (cells depth box).length) := boxContent (part i)
  let value := projectiveQuarterArea period tag
  let norm := period.fullTurnDenominator
  let rate := retagRate box period
  have reading : sumFin (fun i => CellBank.weightAt (part i) period tag) = CellBank.weightAt box period tag := by
    calc
      _ = sumFin (fun i => (area i * value) * norm⁻¹) := sumFin_congr (fun i =>
        (CellBank.weightAt_formula (part i) period tag).trans (Fraction.Field.div_eq_mul_inv_direct _ _))
      _ = _ := by
        rw [sumFin_mul_right, sumFin_mul_right, sumContent]
        exact ((CellBank.weightAt_formula box period tag).trans (Fraction.Field.div_eq_mul_inv_direct _ _)).symm
  have paid (i : Fin (cells depth box).length) :
      Fraction.abs (CellBank.targetWeight (part i) period - CellBank.weightAt (part i) period tag) ≤ rate * area i := by
    have refines := cells_refine depth box (List.get_mem (cells depth box) i)
    rw [CellBank.weightAt_eq]
    exact CellBank.abs_targetWeight_sub_retagged_le (part i) box period tag
      (refines.contains (cellTriangle_inside (part i) false).1)
      (refines.contains (cellTriangle_inside (part i) true).1) inside bounded
  rw [targetWeight_eq_sumFin]
  rw [← reading, ← sumFin_sub]
  calc
    _ ≤ sumFin (fun i => rate * area i) := (abs_sumFin_le _).trans (sumFin_le paid)
    _ = _ := (sumFin_mul_left _ _).trans (congrArg (fun value => rate * value) (sumContent depth box))

/-- Retagging compares a coarse weight to any fine equivalent without executing a fine level.

The same original rectangle bounds the original two anchors and every
fine anchor. The allowance is a closed scalar formula on the coarse box.
-/
public theorem abs_targetWeight_sub_refined_le (depth : Nat) (box : Box) (period : QuarterPeriod.Quadrature)
    (bounded : ∀ p : Point Rational, box.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1) :
    Fraction.abs (CellBank.targetWeight box period - targetWeight depth box period) ≤
      refinementAllowance box period := by
  let tag := (cellTriangle box false).t
  let common := CellBank.weightAt box period tag
  let term := retagRate box period * boxContent box
  have coarse := abs_targetWeight_sub_weightAt_le 0 box period tag (cellTriangle_inside box false).1 bounded
  rw [targetWeight_zero] at coarse
  have fine := abs_targetWeight_sub_weightAt_le depth box period tag (cellTriangle_inside box false).1 bounded
  change Fraction.abs (targetWeight depth box period - common) ≤ term at fine
  rw [Bounds.Abs.abs_sub_comm_direct] at fine
  rw [show CellBank.targetWeight box period - targetWeight depth box period =
    (CellBank.targetWeight box period - common) + (common - targetWeight depth box period) by ring1]
  exact ((Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct coarse fine)).trans_eq (by
    change term + term = 2 * term
    ring1)

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.DyadicGrid
