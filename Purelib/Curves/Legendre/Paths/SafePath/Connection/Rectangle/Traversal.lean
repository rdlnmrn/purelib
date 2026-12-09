module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Orientation
public import Purelib.Curves.Legendre.Periods.Jets.Connection.Exchange.Traversal
public import Purelib.Calculus.Linear.Euler.Forward
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Calculus.Linear.Euler.Blocks
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Actual Euler execution along the cleared rectangular sweep -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Periods.Jets.Connection (CellExchange alongMatrix eulerCorner)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Data.Vector (zipWith)
open Purelib.LinearAlgebra (Matrix)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix (matrixOfFn)

variable {columns rows : Nat}

/-- Read the coefficient of a finite route step at its actual starting point and unscaled direction.

Zero pads the index beyond the finite route. Both increasing and signed
schedules use this same sampling operation.
-/
def coefficientsAlong {steps : Nat} (point : Fin (steps + 1) → Gaussian)
    (direction : Fin steps → Gaussian) (index : Nat) : Matrix Gaussian 2 :=
  if before : index < steps then
    let step : Fin steps := ⟨index, before⟩
    alongMatrix (point step.castSucc) (direction step)
  else matrixOfFn (fun _ _ => 0)

/-- Within the route, the coefficient comes from the actual point and direction of the indexed step. -/
theorem coefficientsAlong_at {steps : Nat} (point : Fin (steps + 1) → Gaussian)
    (direction : Fin steps → Gaussian) (step : Fin steps) :
    coefficientsAlong point direction step.val = alongMatrix (point step.castSucc) (direction step) := by
  unfold coefficientsAlong
  rw [dite_eq_left step.isLt]

/-- Each coefficient uses the original starting point and unscaled direction of its indexed step. -/
def coefficients (box : Box) (progress : Fin (rows * columns + 1)) (index : Nat) : Matrix Gaussian 2 :=
  coefficientsAlong (point box progress) (fun step => (stepData box progress step).2) index

/-- Widths read each actual step of the same indexed route, with zero padding beyond the final step. -/
def widths (box : Box) (progress : Fin (rows * columns + 1)) (index : Nat) : Rational :=
  if before : index < columns + rows then
    (stepData box progress ⟨index, before⟩).1
  else 0

/-- At an actual step the coefficient samples exactly the starting point and unscaled direction of that step. -/
theorem coefficients_at (box : Box) (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows)) :
    coefficients box progress step.val =
      alongMatrix (point box progress step.castSucc) (stepData box progress step).2 :=
  coefficientsAlong_at (point box progress) (fun step => (stepData box progress step).2) step

/-- At an actual step the Euler width is exactly the selected geometry width of that step. -/
theorem widths_at (box : Box) (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows)) :
    widths box progress step.val = (stepData box progress step).1 := by
  unfold widths
  rw [dite_eq_left step.isLt]

/-- Positive grid dimensions make every width of an actual Euler route positive. -/
theorem widths_positive (box : Box) (columnsPositive : 0 < columns) (rowsPositive : 0 < rows)
    (progress : Fin (rows * columns + 1)) (index : Nat) (before : index < columns + rows) :
    0 < widths box progress index := by
  let step : Fin (columns + rows) := ⟨index, before⟩
  exact (widths_at box progress step).symm ▸ stepData_positive box columnsPositive rowsPositive progress step

/-- When the axis counts coincide, every actual Euler width is the same original reciprocal count. -/
theorem widths_square (box : Box) (count : Nat) (progress : Fin (count * count + 1))
    (index : Nat) (before : index < count + count) :
    widths box progress index = width count :=
  (widths_at box progress ⟨index, before⟩).trans (stepData_squareWidth box count progress ⟨index, before⟩)

/-- The indexed prefix executes the actual original Euler schedule through the displayed count. -/
@[expose] def tracePrefix (box : Box) (progress : Fin (rows * columns + 1)) (initial : Vec Gaussian 2)
    (count : Nat) : Vec Gaussian 2 :=
  Euler.traceForward (coefficients box progress) (widths box progress) initial count

/-- The executable prefix reads the same original Euler trace at its retained count. -/
theorem tracePrefix_eq_trace (box : Box) (progress : Fin (rows * columns + 1)) (initial : Vec Gaussian 2)
    (count : Nat) : tracePrefix box progress initial count =
      Euler.trace (coefficients box progress) (widths box progress) initial count :=
  Euler.traceForward_eq (coefficients box progress) (widths box progress) initial count

/-- A full route's endpoint executes precisely its original finite number of steps. -/
@[expose] def endpoint (box : Box) (progress : Fin (rows * columns + 1)) (initial : Vec Gaussian 2) : Vec Gaussian 2 :=
  tracePrefix box progress initial (columns + rows)

/-- Only coefficient and width readings below the original count determine an Euler trace. -/
theorem trace_eq {first last : Nat → Matrix Gaussian 2} {firstWidths lastWidths : Nat → Rational}
    (initial : Vec Gaussian 2) (count : Nat)
    (same : ∀ index, index < count → first index = last index ∧ firstWidths index = lastWidths index) :
    Euler.trace first firstWidths initial count = Euler.trace last lastWidths initial count := by
  induction count with
  | zero => rfl
  | succ count prior =>
      have before := Nat.lt_succ_self count
      have here := same count before
      have previous := prior (fun index bounded => same index (bounded.trans before))
      rw [Euler.trace_succ, Euler.trace_succ, here.1, here.2, previous]

/-- The unchanged suffix is precisely the original number of steps after the exchanged pair. -/
@[expose] def suffixCount (slot : Fin (rows * columns)) : Nat := columns + rows - (swapStart slot + 2)

/-- The suffix keeps the corresponding exact original widths at the same shifted indices. -/
@[expose] def suffixWidths (box : Box) (slot : Fin (rows * columns)) (index : Nat) : Rational :=
  widths box slot.castSucc (swapStart slot + 2 + index)

/-- Every retained suffix index recovers its actual step index in the full original route. -/
theorem suffix_index_lt (slot : Fin (rows * columns)) {index : Nat} (before : index < suffixCount slot) :
    swapStart slot + 2 + index < columns + rows := by
  have cellBound := swapStart_bound slot
  unfold suffixCount at before
  omega0

namespace Orientation

variable (orientation : Orientation) (box : Box)

/-- The signed route coefficients use the original route's signed sample and exact direction. -/
def coefficients (progress : Fin (rows * columns + 1)) (index : Nat) : Matrix Gaussian 2 :=
  coefficientsAlong (orientation.point box progress) (fun step => (orientation.stepData box progress step).2) index

/-- Execute the actual signed route prefix on the original positive width schedule. -/
@[expose] def tracePrefix (progress : Fin (rows * columns + 1)) (initial : Vec Gaussian 2)
    (count : Nat) : Vec Gaussian 2 :=
  Euler.traceForward (orientation.coefficients box progress) (widths box progress) initial count

/-- The signed prefix reads the exact original Euler recurrence. -/
theorem tracePrefix_eq_trace (progress : Fin (rows * columns + 1)) (initial : Vec Gaussian 2) (count : Nat) :
    orientation.tracePrefix box progress initial count =
      Euler.trace (orientation.coefficients box progress) (widths box progress) initial count :=
  Euler.traceForward_eq (orientation.coefficients box progress) (widths box progress) initial count

/-- A signed route endpoint is the actual finite Euler execution with the original positive width schedule. -/
@[expose] def endpoint (progress : Fin (rows * columns + 1))
    (initial : Vec Gaussian 2) : Vec Gaussian 2 :=
  orientation.tracePrefix box progress initial (columns + rows)

/-- At a retained signed step, the coefficient samples its actual point and unscaled signed direction. -/
theorem coefficients_at (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows)) :
    orientation.coefficients box progress step.val =
      alongMatrix (orientation.point box progress step.castSucc) (orientation.stepData box progress step).2 :=
  coefficientsAlong_at (orientation.point box progress) (fun step => (orientation.stepData box progress step).2) step

/-- The original forward loop at the signed endpoint reads the exact scheduled Euler trace. -/
theorem endpoint_eq_trace (progress : Fin (rows * columns + 1)) (initial : Vec Gaussian 2) :
    orientation.endpoint box progress initial =
      Euler.trace (orientation.coefficients box progress) (widths box progress) initial (columns + rows) :=
  orientation.tracePrefix_eq_trace box progress initial (columns + rows)

/-- The two original Euler schedules agree at every step outside the replaced pair. -/
theorem schedule_same (box : Box) (slot : Fin (rows * columns)) (step : Fin (columns + rows))
    (before : step.val ≠ swapStart slot) (after : step.val ≠ swapStart slot + 1) :
    orientation.coefficients box slot.castSucc step.val = orientation.coefficients box slot.succ step.val ∧
      widths box slot.castSucc step.val = widths box slot.succ step.val := by
  have data := orientation.stepData_same box slot step before after
  have start := orientation.point_same box slot step.castSucc after
  refine ⟨?_, ?_⟩
  · rw [coefficients_at, coefficients_at, data, start]
  · exact (widths_at box slot.castSucc step).trans
      ((congrArg Prod.fst data).trans (widths_at box slot.succ step).symm)

/-- Both adjacent route executions reach the exchange with the very same original prefix vector. -/
theorem prefix_same (box : Box) (slot : Fin (rows * columns)) (initial : Vec Gaussian 2) :
    orientation.tracePrefix box slot.castSucc initial (swapStart slot) =
      orientation.tracePrefix box slot.succ initial (swapStart slot) := by
  rw [tracePrefix_eq_trace, tracePrefix_eq_trace]
  apply trace_eq
  intro index before
  have total := swapStart_bound slot
  let step : Fin (columns + rows) := ⟨index, by omega0⟩
  exact orientation.schedule_same box slot step (Nat.ne_of_lt before) (Nat.ne_of_lt (before.trans (Nat.lt_succ_self _)))

/-- The suffix reads the actual earlier route at the original offset just past the exchanged pair. -/
@[expose] def suffixCoefficients (box : Box) (slot : Fin (rows * columns)) (index : Nat) : Matrix Gaussian 2 :=
  orientation.coefficients box slot.castSucc (swapStart slot + 2 + index)

/-- At each retained suffix index, the shifted earlier and later route schedules are the same. -/
theorem suffix_same (box : Box) (slot : Fin (rows * columns)) (index : Nat) (before : index < suffixCount slot) :
    orientation.suffixCoefficients box slot index =
        orientation.coefficients box slot.succ (swapStart slot + 2 + index) ∧
      suffixWidths box slot index = widths box slot.succ (swapStart slot + 2 + index) := by
  let step : Fin (columns + rows) := ⟨swapStart slot + 2 + index, suffix_index_lt slot before⟩
  exact orientation.schedule_same box slot step
    (by change swapStart slot + 2 + index ≠ swapStart slot
        omega0)
    (by change swapStart slot + 2 + index ≠ swapStart slot + 1
        omega0)

/-- The common exchange starts at the literal first step of the earlier route. -/
@[expose] def swapPoint (box : Box) (slot : Fin (rows * columns)) : Gaussian :=
  orientation.point box slot.castSucc (swapFirstStep slot).castSucc

/-- The later route has the same original parameter before either exchanged step. -/
theorem swapPoint_after (box : Box) (slot : Fin (rows * columns)) :
    orientation.point box slot.succ (swapFirstStep slot).castSucc = orientation.swapPoint box slot := by
  let visit := (swapFirstStep slot).castSucc
  have unchanged : visit.val ≠ swapStart slot + 1 := by
    change (swapFirstStep slot).val ≠ _
    rw [swapFirstStep_index]
    exact Nat.ne_of_lt (Nat.lt_succ_self _)
  exact (orientation.point_same box slot visit unchanged).symm

/-- The earlier route reaches the actual horizontally adjacent corner after its first exchanged step. -/
private theorem swapPoint_across (box : Box) (slot : Fin (rows * columns)) :
    orientation.point box slot.castSucc (swapFirstStep slot).succ =
      orientation.swapPoint box slot + scale (width columns) (orientation.onVector (horizontalDirection box)) := by
  rewrite [point_succ, (orientation.swap_stepData box slot).1]
  rfl

/-- The later route reaches the actual vertically adjacent corner after its first exchanged step. -/
private theorem swapPoint_along (box : Box) (slot : Fin (rows * columns)) :
    orientation.point box slot.succ (swapFirstStep slot).succ =
      orientation.swapPoint box slot + scale (width rows) (orientation.onVector (verticalDirection box)) := by
  rw [point_succ, (orientation.swap_stepData box slot).2.2.1, swapPoint_after]

/-- Build an original Euler exchange on the actual prefix, geometric cell, and unchanged suffix.

The common box margins pay both original adjacent corners. The incoming
vector is the earlier route's literal prefix, and both orders keep the
same suffix coefficients and widths from that original grid.
-/
def cell {box : Box} (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)
    (columnsPositive : 0 < columns) (rowsPositive : 0 < rows) (initial : Vec Gaussian 2)
    (slot : Fin (rows * columns)) : CellExchange :=
  let first := swapFirstStep slot
  let base := orientation.point_inside box columnsPositive rowsPositive slot.castSucc first.castSucc
  let acrossInside := orientation.swapPoint_across box slot ▸
    orientation.point_inside box columnsPositive rowsPositive slot.castSucc first.succ
  let alongInside := orientation.swapPoint_along box slot ▸
    orientation.point_inside box columnsPositive rowsPositive slot.succ first.succ
  let acrossClearance := clearance zero one acrossInside
  let alongClearance := clearance zero one alongInside
  { parameter := orientation.swapPoint box slot
    clearance := clearance zero one base
    across :=
      { direction := orientation.onVector (horizontalDirection box)
        width := width columns
        zero := acrossClearance.zeroLower
        one := acrossClearance.oneLower }
    along :=
      { direction := orientation.onVector (verticalDirection box)
        width := width rows
        zero := alongClearance.zeroLower
        one := alongClearance.oneLower }
    entered := orientation.tracePrefix box slot.castSucc initial (swapStart slot)
    suffix :=
      { coefficients := orientation.suffixCoefficients box slot
        widths := suffixWidths box slot
        count := suffixCount slot
        positive := fun index before =>
          widths_positive box columnsPositive rowsPositive slot.castSucc (swapStart slot + 2 + index)
            (suffix_index_lt slot before) } }

/-- The two actual Euler steps at this original location read the specified geometric step data. -/
private theorem prefix_exchange (box : Box) (slot : Fin (rows * columns))
    (progress : Fin (rows * columns + 1))
    (initial : Vec Gaussian 2) {first last : Gaussian} {firstWidth lastWidth : Rational}
    (firstData : orientation.stepData box progress (swapFirstStep slot) = (firstWidth, first))
    (lastData : orientation.stepData box progress (swapSecondStep slot) = (lastWidth, last)) :
    orientation.tracePrefix box progress initial (swapStart slot + 2) =
      eulerCorner (orientation.point box progress (swapFirstStep slot).castSucc) first last firstWidth lastWidth
        (orientation.tracePrefix box progress initial (swapStart slot)) := by
  have firstCoefficient := orientation.coefficients_at box progress (swapFirstStep slot)
  have firstWidthRead : widths box progress (swapFirstStep slot).val =
      (orientation.stepData box progress (swapFirstStep slot)).1 := widths_at box progress (swapFirstStep slot)
  have lastCoefficient := orientation.coefficients_at box progress (swapSecondStep slot)
  have lastWidthRead : widths box progress (swapSecondStep slot).val =
      (orientation.stepData box progress (swapSecondStep slot)).1 := widths_at box progress (swapSecondStep slot)
  have middle := orientation.point_succ box progress (swapFirstStep slot)
  have adjacent : (swapSecondStep slot).castSucc = (swapFirstStep slot).succ :=
    Fin.ext (by change (swapSecondStep slot).val = (swapFirstStep slot).val + 1
                rw [swapFirstStep_index, swapSecondStep_index])
  rw [swapFirstStep_index, firstData] at firstCoefficient firstWidthRead
  rw [swapSecondStep_index, lastData] at lastCoefficient lastWidthRead
  rw [adjacent, middle, firstData] at lastCoefficient
  rw [tracePrefix_eq_trace, tracePrefix_eq_trace]
  unfold eulerCorner
  rw [Euler.trace_succ _ _ _ (swapStart slot + 1), Euler.trace_succ _ _ _ (swapStart slot),
    firstCoefficient, firstWidthRead, lastCoefficient, lastWidthRead]

/-- Each full route splits exactly into its attained far-corner prefix and shifted original suffix. -/
private theorem endpoint_split (box : Box) (slot : Fin (rows * columns)) (progress : Fin (rows * columns + 1))
    (initial : Vec Gaussian 2) :
    orientation.endpoint box progress initial =
      Euler.trace (fun index => orientation.coefficients box progress (swapStart slot + 2 + index))
        (fun index => widths box progress (swapStart slot + 2 + index))
        (orientation.tracePrefix box progress initial (swapStart slot + 2)) (suffixCount slot) := by
  have cut : swapStart slot + 2 + suffixCount slot = columns + rows := by
    have before := swapStart_bound slot
    unfold suffixCount
    omega0
  unfold endpoint
  rw [tracePrefix_eq_trace, tracePrefix_eq_trace]
  exact (congrArg (Euler.trace (orientation.coefficients box progress) (widths box progress) initial) cut.symm).trans
    (Euler.trace_add _ _ _ _ _)

variable {box : Box} (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)
  (columnsPositive : 0 < columns) (rowsPositive : 0 < rows) (initial : Vec Gaussian 2)

/-- The actual exchange parameter is its original grid vertex before either of the two steps. -/
theorem cell_parameter (slot : Fin (rows * columns)) :
    (orientation.cell zero one columnsPositive rowsPositive initial slot).parameter =
      orientation.swapPoint box slot := (rfl)

/-- The two stored clearance bounds are exactly the original computed box margins. -/
theorem cell_clearance_bounds (slot : Fin (rows * columns)) :
    let exchange := orientation.cell zero one columnsPositive rowsPositive initial slot
    exchange.clearance.zeroBound = zero.margin ∧ exchange.clearance.oneBound = one.margin :=
  ⟨rfl, rfl⟩

/-- The actual entering vector is the literal independently executed prefix at the original exchange index. -/
theorem cell_entered (slot : Fin (rows * columns)) :
    (orientation.cell zero one columnsPositive rowsPositive initial slot).entered =
      orientation.tracePrefix box slot.castSucc initial (swapStart slot) := (rfl)

/-- The exchange retains the full shifted suffix coefficient and width functions and the original suffix length. -/
theorem cell_suffix (slot : Fin (rows * columns)) :
    let exchange := orientation.cell zero one columnsPositive rowsPositive initial slot
    exchange.suffix.coefficients = orientation.suffixCoefficients box slot ∧
      exchange.suffix.widths = suffixWidths box slot ∧
      exchange.suffix.count = suffixCount slot :=
  ⟨rfl, rfl, rfl⟩

/-- The original step sizes and directions read the two corresponding sides of the same retained rectangle. -/
theorem cell_directions (slot : Fin (rows * columns)) :
    let exchange := orientation.cell zero one columnsPositive rowsPositive initial slot
    exchange.across.direction = orientation.onVector (horizontalDirection box) ∧
      exchange.along.direction = orientation.onVector (verticalDirection box) ∧
      exchange.across.width = width columns ∧ exchange.along.width = width rows :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Taking the original across-first cell and suffix returns the independently executed earlier route endpoint. -/
theorem cell_forward (slot : Fin (rows * columns)) :
    (orientation.cell zero one columnsPositive rowsPositive initial slot).forward =
      orientation.endpoint box slot.castSucc initial := by
  have directions := orientation.swap_stepData box slot
  have atCorner := orientation.prefix_exchange box slot slot.castSucc initial directions.1 directions.2.1
  unfold cell CellExchange.forward
  rw [endpoint_split, atCorner]
  rfl

/-- The original along-first cell and unchanged suffix return the independently executed later endpoint. -/
theorem cell_opposite (slot : Fin (rows * columns)) :
    (orientation.cell zero one columnsPositive rowsPositive initial slot).opposite =
      orientation.endpoint box slot.succ initial := by
  have directions := orientation.swap_stepData box slot
  have atCorner := orientation.prefix_exchange box slot slot.succ initial directions.2.2.1 directions.2.2.2
  rw [swapPoint_after, ← orientation.prefix_same box slot initial] at atCorner
  unfold cell CellExchange.opposite
  rw [endpoint_split, atCorner]
  exact trace_eq _ _ (orientation.suffix_same box slot)

/-- The two actual boundary Euler endpoints obey the sum of their original ordered cell charges.

Every intermediate endpoint in the sum is the corresponding independent
Euler execution on its own retained route. Each exchange pays its own
actual prefix and common suffix, with no supplied endpoint equality.
-/
theorem sweep_difference_le :
    Norm.vector (zipWith (· - ·) (orientation.endpoint box (0 : Fin (rows * columns + 1)) initial)
      (orientation.endpoint box (Fin.last (rows * columns)) initial)) ≤
      ((rows * columns : Nat) : Rational) *
        sumFin (fun slot => (orientation.cell zero one columnsPositive rowsPositive initial slot).charge) :=
  CellExchange.chain_difference_le (fun progress => orientation.endpoint box progress initial)
    (orientation.cell zero one columnsPositive rowsPositive initial)
    (orientation.cell_forward zero one columnsPositive rowsPositive initial)
    (orientation.cell_opposite zero one columnsPositive rowsPositive initial)

end Orientation

/-- The original increasing execution has the same endpoint as the common signed executor. -/
theorem endpoint_eq_increasing (box : Box) (progress : Fin (rows * columns + 1)) (initial : Vec Gaussian 2) :
    endpoint box progress initial = Orientation.increasing.endpoint box progress initial := (rfl)

/-- The two increasing schedules agree off the original exchanged pair. -/
theorem schedule_same (box : Box) (slot : Fin (rows * columns)) (step : Fin (columns + rows))
    (before : step.val ≠ swapStart slot) (after : step.val ≠ swapStart slot + 1) :
    coefficients box slot.castSucc step.val = coefficients box slot.succ step.val ∧
      widths box slot.castSucc step.val = widths box slot.succ step.val :=
  Orientation.increasing.schedule_same box slot step before after

/-- The two increasing routes reach the exchange with the same original prefix. -/
theorem prefix_same (box : Box) (slot : Fin (rows * columns)) (initial : Vec Gaussian 2) :
    tracePrefix box slot.castSucc initial (swapStart slot) = tracePrefix box slot.succ initial (swapStart slot) :=
  Orientation.increasing.prefix_same box slot initial

/-- The exact increasing coefficient suffix at the original offset. -/
@[expose] def suffixCoefficients (box : Box) (slot : Fin (rows * columns)) (index : Nat) : Matrix Gaussian 2 :=
  coefficients box slot.castSucc (swapStart slot + 2 + index)

/-- The original suffix agrees at corresponding indices of both increasing routes. -/
theorem suffix_same (box : Box) (slot : Fin (rows * columns)) (index : Nat) (before : index < suffixCount slot) :
    suffixCoefficients box slot index = coefficients box slot.succ (swapStart slot + 2 + index) ∧
      suffixWidths box slot index = widths box slot.succ (swapStart slot + 2 + index) :=
  Orientation.increasing.suffix_same box slot index before

/-- The original exchange base of the increasing route. -/
@[expose] def swapPoint (box : Box) (slot : Fin (rows * columns)) : Gaussian :=
  point box slot.castSucc (swapFirstStep slot).castSucc

/-- The later increasing route has the same exchange base. -/
theorem swapPoint_after (box : Box) (slot : Fin (rows * columns)) :
    point box slot.succ (swapFirstStep slot).castSucc = swapPoint box slot :=
  Orientation.increasing.swapPoint_after box slot

/-- Specialize the common original cell construction to the increasing direction. -/
def cell {box : Box} (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)
    (columnsPositive : 0 < columns) (rowsPositive : 0 < rows) (initial : Vec Gaussian 2)
    (slot : Fin (rows * columns)) : CellExchange :=
  Orientation.increasing.cell zero one columnsPositive rowsPositive initial slot

variable {box : Box} (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)
  (columnsPositive : 0 < columns) (rowsPositive : 0 < rows) (initial : Vec Gaussian 2)

/-- The actual exchange parameter is its original grid vertex before either of the two steps. -/
theorem cell_parameter (slot : Fin (rows * columns)) :
    (cell zero one columnsPositive rowsPositive initial slot).parameter = swapPoint box slot :=
  Orientation.increasing.cell_parameter zero one columnsPositive rowsPositive initial slot

/-- The two stored clearance bounds are exactly the original computed box margins. -/
theorem cell_clearance_bounds (slot : Fin (rows * columns)) :
    let exchange := cell zero one columnsPositive rowsPositive initial slot
    exchange.clearance.zeroBound = zero.margin ∧ exchange.clearance.oneBound = one.margin :=
  Orientation.increasing.cell_clearance_bounds zero one columnsPositive rowsPositive initial slot

/-- The actual entering vector is the literal independently executed prefix at the original exchange index. -/
theorem cell_entered (slot : Fin (rows * columns)) :
    (cell zero one columnsPositive rowsPositive initial slot).entered =
      tracePrefix box slot.castSucc initial (swapStart slot) :=
  Orientation.increasing.cell_entered zero one columnsPositive rowsPositive initial slot

/-- The exchange retains the full shifted suffix coefficient and width functions and the original suffix length. -/
theorem cell_suffix (slot : Fin (rows * columns)) :
    let exchange := cell zero one columnsPositive rowsPositive initial slot
    exchange.suffix.coefficients = suffixCoefficients box slot ∧ exchange.suffix.widths = suffixWidths box slot ∧
      exchange.suffix.count = suffixCount slot :=
  Orientation.increasing.cell_suffix zero one columnsPositive rowsPositive initial slot

/-- The original step sizes and directions read the two corresponding sides of the same retained rectangle. -/
theorem cell_directions (slot : Fin (rows * columns)) :
    let exchange := cell zero one columnsPositive rowsPositive initial slot
    exchange.across.direction = horizontalDirection box ∧ exchange.along.direction = verticalDirection box ∧
      exchange.across.width = width columns ∧ exchange.along.width = width rows :=
  Orientation.increasing.cell_directions zero one columnsPositive rowsPositive initial slot

/-- Taking the original across-first cell and suffix returns the independently executed earlier route endpoint. -/
theorem cell_forward (slot : Fin (rows * columns)) :
    (cell zero one columnsPositive rowsPositive initial slot).forward = endpoint box slot.castSucc initial :=
  Orientation.increasing.cell_forward zero one columnsPositive rowsPositive initial slot

/-- The original along-first cell and unchanged suffix return the independently executed later endpoint. -/
theorem cell_opposite (slot : Fin (rows * columns)) :
    (cell zero one columnsPositive rowsPositive initial slot).opposite = endpoint box slot.succ initial :=
  Orientation.increasing.cell_opposite zero one columnsPositive rowsPositive initial slot

/-- The two actual boundary Euler endpoints obey the sum of their original ordered cell charges.

Every intermediate endpoint in the sum is the corresponding independent
Euler execution on its own retained route. Each exchange pays its own
actual prefix and common suffix, with no supplied endpoint equality.
-/
theorem sweep_difference_le :
    Norm.vector (zipWith (· - ·) (endpoint box (0 : Fin (rows * columns + 1)) initial)
      (endpoint box (Fin.last (rows * columns)) initial)) ≤
      ((rows * columns : Nat) : Rational) *
        sumFin (fun slot => (cell zero one columnsPositive rowsPositive initial slot).charge) :=
  Orientation.increasing.sweep_difference_le zero one columnsPositive rowsPositive initial

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
