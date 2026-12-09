module
import Purelib.LinearAlgebra.Matrix.Multiplication.Vector
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Algebra.FiniteSum.Prefix.Blocks

public import Purelib.Calculus.Linear.Euler.Blocks
import Purelib.Algebra.Recurrence.Affine.Constant
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Prefix growth on the original finite Euler blocks

A prefix uses the complete original blocks it reaches and at most one partial
block. The same coarse count pays growth on both, independently of the
refinement. All prefixes are read on the original coefficient grid.
-/

public section

namespace Purelib.Calculus.Linear.Euler

open Purelib
open Purelib.Algebra.FiniteSum.Prefix
open Purelib.Algebra.Recurrence
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply zipWith_apply)
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.Gaussian

/-- An original block prefix obeys the same factor-two growth estimate as a full block.

The partial count only affects the sum of its actual consecutive widths.
Its upper bound by one full coarse width suffices for finite stability.
-/
private theorem trace_norm_le_coarse_part {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (initial : Vec Canonical size) (ceiling : Rational) (nonnegative : 0 ≤ ceiling)
    (refinement : Nat) (positive : 0 < refinement) (part : Nat) (fits : part ≤ refinement)
    (bounded : ∀ index, index < part → Norm.matrix (coefficients index) ≤ ceiling) :
    let width : Rational := 1 / ((intervalCount size ceiling nonnegative * refinement : Nat) : Rational)
    Norm.vector (trace coefficients (fun _ => width) initial part) ≤ 2 * Norm.vector initial := by
  let blocks := intervalCount size ceiling nonnegative
  let width : Rational := 1 / ((blocks * refinement : Nat) : Rational)
  let zeros := vectorOfFn (fun _ : Fin size => (0 : Canonical))
  have countPositive := Nat.mul_pos (intervalCount_positive size ceiling nonnegative) positive
  have widthPositive : 0 < width := Order.Field.div_pos_direct (by decide +kernel)
    (Cast.Order.natCast_pos_direct countPositive)
  have widthUnit : width ≤ 1 := reciprocalWidth_le_one _ countPositive
  have widthBound : coordinateSum (fun _ => width) part ≤ 1 / (blocks : Rational) :=
    (coordinateSum_constant width part).trans_le
      ((mul_le_mul_of_nonneg_right_direct (Cast.Order.natCast_le_direct fits) widthPositive.le).trans_eq
        ((coordinateSum_constant width refinement).symm.trans (reciprocalWidth_sum blocks refinement positive)))
  have small : intervalRate size ceiling * coordinateSum (fun _ => width) part ≤ (1 / 2 : Rational) :=
    (mul_le_mul_of_nonneg_left_direct widthBound (intervalRate_nonnegative size ceiling nonnegative)).trans
      (intervalCount_growth_lt size ceiling nonnegative).le
  have remainders (index : Nat) (_before : index < part) :
      Norm.vector (defect (coefficients index) width
        (trace coefficients (fun _ => width) initial index)
        (trace coefficients (fun _ => width) initial (index + 1))) ≤ 0 * width ^ 4 :=
    (trace_defect_eq_zero coefficients (fun _ => width) initial index).trans_le
      ((show 0 * width ^ 4 = 0 by ring1).symm.trans_le (Order.Basic.le_refl _))
  have compared := stability_of_total_width coefficients (fun _ => width) (fun _ => 0) zeros
    (trace coefficients (fun _ => width) initial) ceiling part
    (fun _ _ => widthPositive) (fun _ _ => widthUnit) bounded (fun _ _ => by decide +kernel) small remainders
  have zeroEndpoint : trace coefficients (fun _ => width) zeros part = zeros :=
    trace_eq_of_action_zero coefficients (fun _ => width) zeros part (fun index _ row =>
      (congrArg (fun vector : Vec Canonical size => vector row)
        (Matrix.Multiplication.matrixVector_zero (coefficients index))).trans (vectorOfFn_apply _ row))
  have normSubZero (values : Vec Canonical size) :
      Norm.vector (zipWith (fun first last => first - last) values zeros) = Norm.vector values :=
    Norm.vector_congr _ _ (fun row =>
      (zipWith_apply _ _ _ row).trans ((congrArg (fun value : Canonical => values row - value)
        (vectorOfFn_apply _ row)).trans (Basic.sub_zero _)))
  have noForcing := coordinateSum_all_zero (fun _ => 0 * (width + 1) * width ^ 3) (fun _ => by ring1) part
  rewrite [zeroEndpoint, trace_zero, normSubZero, normSubZero, noForcing] at compared
  exact compared.trans_eq (by ring1)

/-- Every prefix on the original fine grid has the same uniform coarse-growth bound.

The complete original blocks and the one possible partial block use the
same widths and shifted coefficients as the whole trace. At index zero
the original initial vector is used, and the final original index is
included. The growth factor depends on the coarse count alone.
-/
theorem trace_prefix_norm_le {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (initial : Vec Canonical size) (ceiling : Rational) (nonnegative : 0 ≤ ceiling)
    (refinement : Nat) (positive : 0 < refinement)
    (bounded : ∀ index, index < intervalCount size ceiling nonnegative * refinement →
      Norm.matrix (coefficients index) ≤ ceiling)
    (index : Nat) (within : index ≤ intervalCount size ceiling nonnegative * refinement) :
    let blocks := intervalCount size ceiling nonnegative
    let width : Rational := 1 / ((blocks * refinement : Nat) : Rational)
    Norm.vector (trace coefficients (fun _ => width) initial index) ≤
      Affine.iterate (fun _ => (2 : Rational)) (fun _ => 0) 1 blocks * Norm.vector initial := by
  let blocks := intervalCount size ceiling nonnegative
  let width : Rational := 1 / ((blocks * refinement : Nat) : Rational)
  let gain := Affine.iterate (fun _ => (2 : Rational)) (fun _ => 0) 1
  let readings := trace coefficients (fun _ => width) initial
  have gainNonnegative (block : Nat) : 0 ≤ gain block :=
    Affine.iterate_nonnegative _ _ _ _ (by decide +kernel)
      (fun _ _ => by decide +kernel) (fun _ _ => by decide +kernel)
  have gainAdvance (block : Nat) : gain (block + 1) * Norm.vector initial =
      2 * (gain block * Norm.vector initial) := by
    change (2 * gain block + 0) * Norm.vector initial = _
    ring1
  have blockBound (block : Nat) (blockBefore : block ≤ blocks)
      (position : Nat) (positionBefore : position ≤ block * refinement) :
      Norm.vector (readings position) ≤ gain block * Norm.vector initial := by
    induction block generalizing position with
    | zero =>
        have atStart : position = 0 := Nat.eq_zero_of_le_zero
          (positionBefore.trans_eq (Nat.zero_mul refinement))
        subst position
        change Norm.vector initial ≤ 1 * Norm.vector initial
        rewrite [Field.one_mul]
        exact Order.Basic.le_refl _
    | succ block previous =>
        have earlierBlock := (Nat.le_succ block).trans blockBefore
        have limit := gainAdvance block
        by_cases earlier : position ≤ block * refinement
        · have paid := previous earlierBlock position earlier
          have nonnegativeReading := mul_nonneg_direct (gainNonnegative block) (Norm.vector_nonnegative initial)
          exact paid.trans
            (((show gain block * Norm.vector initial = 1 * (gain block * Norm.vector initial) by ring1).trans_le
              (mul_le_mul_of_nonneg_right_direct (by decide +kernel : (1 : Rational) ≤ 2) nonnegativeReading)).trans_eq
                limit.symm)
        · let part := position - block * refinement
          have split : block * refinement + part = position :=
            Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge earlier))
          have fits : part ≤ refinement := by
            rewrite [Nat.succ_mul] at positionBefore
            omega0
          have interior (inner : Nat) (inside : inner < part) : block * refinement + inner <
              blocks * refinement := by
            have beforeEnd := Nat.le_trans positionBefore (Nat.mul_le_mul_right refinement blockBefore)
            have beforePosition := (Nat.add_lt_add_left inside (block * refinement)).trans_eq split
            exact Nat.lt_of_lt_of_le beforePosition beforeEnd
          have shortBound := trace_norm_le_coarse_part (fun inner => coefficients (block * refinement + inner))
            (readings (block * refinement)) ceiling nonnegative refinement positive part fits
            (fun inner inside => bounded _ (interior inner inside))
          have readback : readings position =
              trace (fun inner => coefficients (block * refinement + inner)) (fun _ => width)
                (readings (block * refinement)) part :=
            (congrArg readings split.symm).trans (trace_add coefficients (fun _ => width) initial _ _)
          exact (congrArg Norm.vector readback).trans_le
            (shortBound.trans ((mul_le_mul_of_nonneg_left_direct
              (previous earlierBlock (block * refinement) (Nat.le_refl _)) (by decide +kernel)).trans_eq limit.symm))
  exact blockBound blocks (Nat.le_refl _) index within

end Purelib.Calculus.Linear.Euler

end
