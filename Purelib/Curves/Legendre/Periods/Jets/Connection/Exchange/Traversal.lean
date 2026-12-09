module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Legendre.Periods.Jets.Connection.Exchange.Bounds
import Purelib.Algebra.FiniteSum.Fin.Rational
public import Purelib.Calculus.Linear.Euler.Amplification
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.LinearAlgebra.Gaussian.Norm.Successive
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Propagation and ordered accumulation of actual Euler cell exchanges -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Connection

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Fin.Rational (sum_constant)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.PicardFuchs.Clearance (ParameterClearance)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Scale (scale scale_mul_product normSq_scale)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (vector_ext zipWith_apply)
open Purelib.LinearAlgebra (Matrix)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)
open Purelib.LinearAlgebra.Gaussian

/-- A direction scaled by its original step width gives the same complete Euler step at unit width. -/
theorem euler_step_along_scaled (parameter direction : Canonical) (width : Rational) (values : Vec Canonical 2) :
    Euler.step (alongMatrix parameter (scale width direction)) 1 values =
      Euler.step (alongMatrix parameter direction) width values := by
  apply vector_ext
  intro row
  rw [Euler.step_apply, Euler.step_apply, alongMatrix_vector, alongMatrix_vector]
  let acted := matrixVector (matrix parameter) values row
  have unit : scale 1 (scale width direction * acted) = scale width direction * acted := by
    apply Basic.ext
    · rw [Scale.scale_re]
      ring1
    · rw [Scale.scale_im]
      ring1
  exact congrArg (fun value : Canonical => values row + value)
    (unit.trans (scale_mul_product width direction acted).symm)

/-- Take two consecutive Euler steps, evaluating the second matrix at the actual attained corner. -/
@[expose] def eulerCorner (parameter first last : Canonical) (firstWidth lastWidth : Rational)
    (values : Vec Canonical 2) : Vec Canonical 2 :=
  let middle := Euler.step (alongMatrix parameter first) firstWidth values
  Euler.step (alongMatrix (parameter + scale firstWidth first) last) lastWidth middle

set_option genInjectivity false in
/-- One oriented Euler step from a parameter with its adjacent-corner pole clearances. -/
structure ExchangeStep (parameter : Canonical) (clearance : ParameterClearance parameter) where
  /-- The step direction. -/
  direction : Canonical
  /-- The original step width. -/
  width : Rational
  /-- The zero clearance at the adjacent corner reached by this step. -/
  zero : clearance.zeroBound ≤ normSq (parameter + scale width direction)
  /-- The one clearance at the adjacent corner reached by this step. -/
  one : clearance.oneBound ≤ normSq (parameter + scale width direction - 1)

constructive_injectivity ExchangeStep

set_option genInjectivity false in
/-- The unchanged Euler coefficient and width schedule after a local cell exchange. -/
structure SuffixSchedule where
  /-- The original coefficient schedule after the cell. -/
  coefficients : Nat → Matrix Canonical 2
  /-- The original step widths after the cell. -/
  widths : Nat → Rational
  /-- The number of actual steps in the unchanged suffix. -/
  count : Nat
  /-- The retained suffix widths are positive at its original indices. -/
  positive : ∀ index, index < count → 0 < widths index

constructive_injectivity SuffixSchedule

set_option genInjectivity false in
/-- A cell exchange retains the two actual Euler steps, entered vector, and unchanged ordered suffix.

Each replacement uses the same original geometric displacement and width
for the corresponding edge of the cell. It samples the first coefficient
at the base and the second at the corner it actually attains. Both runs
then enter the same coefficient and width schedule beyond the far corner.
-/
structure CellExchange where
  /-- The cell's initial parameter. -/
  parameter : Canonical
  /-- The pole floors at the start, used also at both adjacent corners. -/
  clearance : ParameterClearance parameter
  /-- The first forward step direction, width and corner clearances. -/
  across : ExchangeStep parameter clearance
  /-- The second forward step direction, width and corner clearances. -/
  along : ExchangeStep parameter clearance
  /-- The actual common vector at entrance to the cell. -/
  entered : Vec Canonical 2
  /-- The unchanged Euler suffix schedule after the cell. -/
  suffix : SuffixSchedule

constructive_injectivity CellExchange

namespace CellExchange

/-- The across-first traversal continues from its own attained far-corner value. -/
@[expose] def forward (cell : CellExchange) : Vec Canonical 2 :=
  let corner := eulerCorner cell.parameter cell.across.direction cell.along.direction
    cell.across.width cell.along.width cell.entered
  Euler.trace cell.suffix.coefficients cell.suffix.widths corner cell.suffix.count

/-- The along-first traversal uses the same suffix schedule and its own far-corner value. -/
@[expose] def opposite (cell : CellExchange) : Vec Canonical 2 :=
  let corner := eulerCorner cell.parameter cell.along.direction cell.across.direction
    cell.along.width cell.across.width cell.entered
  Euler.trace cell.suffix.coefficients cell.suffix.widths corner cell.suffix.count

/-- The original cell charge pays both local steps and the actual suffix amplification. -/
def charge (cell : CellExchange) : Rational :=
  let firstSize := normSq (scale cell.across.width cell.across.direction)
  let lastSize := normSq (scale cell.along.width cell.along.direction)
  Euler.traceAmplification cell.suffix.coefficients cell.suffix.widths cell.suffix.count *
    (eulerExchangeFactor cell.clearance * (firstSize * lastSize * (firstSize + lastSize)) * Norm.vector cell.entered)

/-- The two actual suffix endpoints obey the amplified cell charge. -/
theorem difference_le (cell : CellExchange) :
    Norm.vector (zipWith (· - ·) cell.forward cell.opposite) ≤ cell.charge := by
  unfold forward opposite charge eulerCorner
  dsimp only
  have localCharge := euler_exchange_normSq_le cell.clearance
    (scale cell.across.width cell.across.direction) (scale cell.along.width cell.along.direction) cell.entered
    cell.across.zero cell.across.one cell.along.zero cell.along.one
  rw [euler_step_along_scaled, euler_step_along_scaled, euler_step_along_scaled, euler_step_along_scaled] at localCharge
  exact (Euler.trace_difference_le_amplification cell.suffix.coefficients cell.suffix.widths _ _
      cell.suffix.count cell.suffix.positive).trans
    (mul_le_mul_of_nonneg_left_direct localCharge
      (Euler.traceAmplification_nonnegative cell.suffix.coefficients cell.suffix.widths cell.suffix.count
        (fun index before => (cell.suffix.positive index before).le)))

/-- Equal original step widths extract a sixth power from the exact suffix-paid charge.

The common allowance uses the supplied bounds on the original suffix,
cell coefficients and entered vector. The factor from the two geometric
directions retains their actual quadrances.
-/
theorem charge_le_of_width (cell : CellExchange) (width amplification coefficient entered : Rational)
    (acrossWidth : cell.across.width = width) (alongWidth : cell.along.width = width)
    (after : Euler.traceAmplification cell.suffix.coefficients cell.suffix.widths cell.suffix.count ≤ amplification)
    (localBound : eulerExchangeFactor cell.clearance ≤ coefficient)
    (before : Norm.vector cell.entered ≤ entered) :
    cell.charge ≤ amplification * coefficient *
      (normSq cell.across.direction * normSq cell.along.direction *
        (normSq cell.across.direction + normSq cell.along.direction)) * entered * width ^ 6 := by
  let directions := normSq cell.across.direction * normSq cell.along.direction *
    (normSq cell.across.direction + normSq cell.along.direction)
  let actual := Euler.traceAmplification cell.suffix.coefficients cell.suffix.widths cell.suffix.count
  have actualNonnegative : 0 ≤ actual :=
    Euler.traceAmplification_nonnegative cell.suffix.coefficients cell.suffix.widths cell.suffix.count
      (fun index within => (cell.suffix.positive index within).le)
  have localNonnegative := eulerExchangeFactor_nonnegative cell.clearance
  have positiveDirections : 0 ≤ directions :=
    mul_nonneg_direct (mul_nonneg_direct (Norm.Basic.normSq_nonneg _) (Norm.Basic.normSq_nonneg _))
      (add_le_add_direct (Norm.Basic.normSq_nonneg _) (Norm.Basic.normSq_nonneg _))
  have multiplied := mul_le_mul_direct after localBound localNonnegative (actualNonnegative.trans after)
  have moved := mul_le_mul_of_nonneg_right_direct multiplied positiveDirections
  have propagated := mul_le_mul_direct moved before (Norm.vector_nonnegative _)
    (mul_nonneg_direct (mul_nonneg_direct (actualNonnegative.trans after) (localNonnegative.trans localBound))
      positiveDirections)
  calc
    _ = (actual * eulerExchangeFactor cell.clearance * directions * Norm.vector cell.entered) * width ^ 6 := by
      unfold charge
      rw [acrossWidth, alongWidth, normSq_scale, normSq_scale]
      dsimp only [actual, directions]
      ring1
    _ ≤ _ := mul_le_mul_of_nonneg_right_direct propagated (pow_nonneg_direct (sq_nonneg_direct width) 3 |>.trans_eq
      (by ring1))

/-- Accumulate an ordered chain of exchanges through their original suffix executions.

Each interior vector is the same actual endpoint of the preceding and
following exchange as specified by the two readbacks. The bound sums the
individual charges in order and multiplies by the number of exchanges.
The empty chain keeps its single original endpoint.
-/
theorem chain_difference_le {count : Nat} (values : Fin (count + 1) → Vec Canonical 2)
    (cells : Fin count → CellExchange)
    (left : ∀ index, (cells index).forward = values index.castSucc)
    (right : ∀ index, (cells index).opposite = values index.succ) :
    Norm.vector (zipWith (· - ·) (values 0) (values (Fin.last count))) ≤
      (count : Rational) * sumFin (fun index => (cells index).charge) :=
  Norm.vector_successive_le values (fun index => (cells index).charge) (fun index => by
    rw [← left index, ← right index]
    exact (cells index).difference_le)

/-- A full square-grid chain of the actual exchanges has a second-order squared endpoint charge.

The supplied local bounds concern each original cell and its actual suffix.
There is one exchange per original cell, and both endpoint readbacks keep
the same ordered intermediate vectors.
-/
theorem squareGrid_difference_le (steps : Nat) (positive : 0 < steps)
    (values : Fin (steps * steps + 1) → Vec Canonical 2) (cells : Fin (steps * steps) → CellExchange)
    (left : ∀ index, (cells index).forward = values index.castSucc)
    (right : ∀ index, (cells index).opposite = values index.succ)
    (allowance : Rational)
    (paid : ∀ index, (cells index).charge ≤ allowance * (1 / (steps : Rational)) ^ 6) :
    Norm.vector (zipWith (· - ·) (values 0) (values (Fin.last (steps * steps)))) ≤
      allowance * (1 / (steps : Rational)) ^ 2 := by
  let width : Rational := 1 / (steps : Rational)
  let count := steps * steps
  have countNonnegative := Cast.Order.natCast_le_direct (m := 0) (n := count) (Nat.zero_le count)
  have reciprocal : (steps : Rational) * width = 1 :=
    (Field.mul_comm _ _).trans (Field.div_mul_cancel_of_ne 1 _ (Cast.Order.natCast_pos_direct positive).ne')
  calc
    _ ≤ (count : Rational) * sumFin (fun index => (cells index).charge) :=
      chain_difference_le values cells left right
    _ ≤ (count : Rational) * sumFin (fun _ : Fin count => allowance * width ^ 6) :=
      mul_le_mul_of_nonneg_left_direct (sumFin_le paid) countNonnegative
    _ = allowance * width ^ 2 := by
      rw [sum_constant]
      dsimp only [count]
      rw [Cast.natCast_mul_direct]
      calc
        _ = allowance * width ^ 2 * ((steps : Rational) * width) ^ 4 := by ring1
        _ = _ := by rw [reciprocal]; ring1

end CellExchange

end Purelib.Curves.Legendre.Periods.Jets.Connection

end
