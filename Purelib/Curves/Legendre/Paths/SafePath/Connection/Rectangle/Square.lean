module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Coefficients
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Traversal
import Purelib.Calculus.Linear.Euler.Amplification
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic

/-! # The endpoint comparison on the actual uniformly refined rectangular sweep -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Periods.Jets.Connection
open Purelib.Curves.Legendre.PicardFuchs.Clearance (ParameterClearance)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra (Matrix)
open Purelib.LinearAlgebra.Gaussian

variable {box : Box} (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)

/-- Compute the common coarse grid directly from the original directional coefficient ceiling. -/
@[expose] def coarseCount : Nat :=
  Euler.intervalCount 2 (directionalCeiling zero one) (directionalCeiling_nonnegative zero one)

/-- The same positive refinement applies to both axes of the original rectangle. -/
@[expose] def refinedCount (refinement : Nat) : Nat := coarseCount zero one * refinement

/-- The actual common refined count is positive. -/
theorem refinedCount_positive {refinement : Nat} (positive : 0 < refinement) :
    0 < refinedCount zero one refinement :=
  Nat.mul_pos (Euler.intervalCount_positive 2 (directionalCeiling zero one)
    (directionalCeiling_nonnegative zero one)) positive

/-- The same amplification bound covers both coordinate directions at every refinement. -/
def amplificationBound : Rational := (2 : Rational) ^ (2 * coarseCount zero one)

/-- An actual prefix or shifted suffix with the same finite bounded widths has the common amplification. -/
private theorem amplification_le (refinement : Nat) (positive : 0 < refinement)
    (coefficients : Nat → Matrix Canonical 2) (widths : Nat → Rational) (count : Nat)
    (within : count ≤ refinedCount zero one refinement + refinedCount zero one refinement)
    (same : ∀ index, index < count → widths index = width (refinedCount zero one refinement))
    (bounded : ∀ index, index < count → Norm.matrix (coefficients index) ≤ directionalCeiling zero one) :
    Euler.traceAmplification coefficients widths count ≤ amplificationBound zero one := by
  have width_eq : width (refinedCount zero one refinement) = 1 / (refinedCount zero one refinement : Rational) :=
    ((Field.div_eq_mul_inv_direct 1 _).trans (Field.one_mul _)).symm
  have retained := Euler.traceAmplification_eq_of_widths coefficients widths
    (fun _ => 1 / (refinedCount zero one refinement : Rational)) count
    (fun index before => (same index before).trans width_eq)
  have fits : count ≤ 2 * refinedCount zero one refinement := Nat.two_mul _ ▸ within
  exact retained.trans_le (Euler.traceAmplification_le_unitGrid coefficients (directionalCeiling zero one)
    (directionalCeiling_nonnegative zero one) refinement positive 2 count fits bounded)

/-- Pole clearances with the same two bounds agree at the same original parameter. -/
private theorem clearance_eq {point : Canonical} (first last : ParameterClearance point)
    (zero : first.zeroBound = last.zeroBound) (one : first.oneBound = last.oneBound) : first = last := by
  cases first
  cases last
  cases zero
  cases one
  rfl

/-- A single refinement-independent coefficient pays the original two directions and input norm. -/
def endpointAllowance (initial : Vec Canonical 2) : Rational :=
  let across := normSq (horizontalDirection box)
  let along := normSq (verticalDirection box)
  amplificationBound zero one * exchangeCeiling zero one * (across * along * (across + along)) *
    (amplificationBound zero one * Norm.vector initial)

namespace Orientation

/-- Each actual coefficient on a retained route is paid by the rectangle's common ceiling. -/
private theorem route_coefficient_le (orientation : Orientation) {steps : Nat} (positive : 0 < steps)
    (progress : Fin (steps * steps + 1)) (index : Nat) (before : index < steps + steps) :
    Norm.matrix (orientation.coefficients box progress index) ≤ directionalCeiling zero one :=
  (congrArg Norm.matrix (orientation.coefficients_at box progress ⟨index, before⟩)).trans_le
    (Orientation.stepCoefficient_le zero one orientation positive progress ⟨index, before⟩)

/-- Every original Euler prefix on the common square grid has a fixed quadrance bound. -/
private theorem prefix_norm_le (orientation : Orientation) (refinement : Nat) (positive : 0 < refinement)
    (progress : Fin (refinedCount zero one refinement * refinedCount zero one refinement + 1))
    (initial : Vec Canonical 2) (count : Nat)
    (within : count ≤ refinedCount zero one refinement + refinedCount zero one refinement) :
    Norm.vector (orientation.tracePrefix box progress initial count) ≤
      amplificationBound zero one * Norm.vector initial := by
  let steps := refinedCount zero one refinement
  have stepsPositive := refinedCount_positive zero one positive
  have amp := amplification_le zero one refinement positive (orientation.coefficients box progress)
    (widths box progress) count within
    (fun index before => widths_square box steps progress index (Nat.lt_of_lt_of_le before within))
    (fun index before => route_coefficient_le zero one orientation stepsPositive progress index
      (Nat.lt_of_lt_of_le before within))
  rw [tracePrefix_eq_trace]
  exact (Euler.trace_norm_le_amplification (orientation.coefficients box progress) (widths box progress) initial count
    (fun index before => widths_positive box stepsPositive stepsPositive progress index
      (Nat.lt_of_lt_of_le before within))).trans
    (mul_le_mul_of_nonneg_right_direct amp (Norm.vector_nonnegative initial))

/-- The actual cell and its unchanged shifted suffix share the fixed sixth-order charge. -/
private theorem cell_charge_le (orientation : Orientation) (refinement : Nat) (positive : 0 < refinement)
    (initial : Vec Canonical 2)
    (slot : Fin (refinedCount zero one refinement * refinedCount zero one refinement)) :
    let steps := refinedCount zero one refinement
    let stepsPositive := refinedCount_positive zero one positive
    (orientation.cell zero one stepsPositive stepsPositive initial slot).charge ≤
      endpointAllowance zero one initial * width steps ^ 6 := by
  let steps := refinedCount zero one refinement
  let stepsPositive := refinedCount_positive zero one positive
  let cached := orientation.cell zero one stepsPositive stepsPositive initial slot
  have dir := orientation.cell_directions zero one stepsPositive stepsPositive initial slot
  have tail := orientation.cell_suffix zero one stepsPositive stepsPositive initial slot
  have amp : Euler.traceAmplification cached.suffix.coefficients cached.suffix.widths cached.suffix.count ≤
      amplificationBound zero one := by
    rw [tail.1, tail.2.1, tail.2.2]
    exact amplification_le zero one refinement positive (orientation.suffixCoefficients box slot)
      (suffixWidths box slot) (suffixCount slot) (Nat.sub_le _ _)
      (fun index before => widths_square box steps slot.castSucc _ (suffix_index_lt slot before))
      (fun index before => route_coefficient_le zero one orientation stepsPositive slot.castSucc _
        (suffix_index_lt slot before))
  have inside : box.Contains cached.parameter :=
    (orientation.cell_parameter zero one stepsPositive stepsPositive initial slot).symm ▸
      orientation.point_inside box stepsPositive stepsPositive slot.castSucc (swapFirstStep slot).castSucc
  have margins := orientation.cell_clearance_bounds zero one stepsPositive stepsPositive initial slot
  have sameClearance : cached.clearance = clearance zero one inside :=
    clearance_eq _ _ margins.1 margins.2
  have localBound : eulerExchangeFactor cached.clearance ≤ exchangeCeiling zero one :=
    (congrArg eulerExchangeFactor sameClearance).trans_le (eulerExchangeFactor_le_onBox zero one inside)
  have startBound : swapStart slot ≤ steps + steps :=
    Nat.le_trans (Nat.le_add_right _ _) (swapStart_bound slot)
  have enter : Norm.vector cached.entered ≤ amplificationBound zero one * Norm.vector initial :=
    (congrArg Norm.vector (orientation.cell_entered zero one stepsPositive stepsPositive initial slot)).trans_le
      (prefix_norm_le zero one orientation refinement positive slot.castSucc initial (swapStart slot) startBound)
  have paid := cached.charge_le_of_width (width steps) (amplificationBound zero one) (exchangeCeiling zero one)
    (amplificationBound zero one * Norm.vector initial) dir.2.2.1 dir.2.2.2 amp localBound enter
  rw [dir.1, dir.2.1, orientation.onVector_normSq, orientation.onVector_normSq] at paid
  exact paid

/-- The two actual signed boundary Euler routes agree to second order on the common square grid.

Both endpoints execute their own original route. A fixed coefficient from
the box's two pole margins bounds the ordered exchanges for every positive
refinement of the original coarse grid.
-/
theorem boundary_difference_le (orientation : Orientation) (refinement : Nat) (positive : 0 < refinement)
    (initial : Vec Canonical 2) :
    let steps := refinedCount zero one refinement
    Norm.vector (zipWith (· - ·) (orientation.endpoint box (0 : Fin (steps * steps + 1)) initial)
      (orientation.endpoint box (Fin.last (steps * steps)) initial)) ≤
      endpointAllowance zero one initial * width steps ^ 2 := by
  let steps := refinedCount zero one refinement
  have stepsPositive := refinedCount_positive zero one positive
  have width_eq : (1 : Rational) / (steps : Rational) = width steps :=
    (Field.div_eq_mul_inv_direct 1 _).trans (Field.one_mul _)
  have paid := CellExchange.squareGrid_difference_le steps stepsPositive
    (fun progress => orientation.endpoint box progress initial)
    (orientation.cell zero one stepsPositive stepsPositive initial)
    (orientation.cell_forward zero one stepsPositive stepsPositive initial)
    (orientation.cell_opposite zero one stepsPositive stepsPositive initial) (endpointAllowance zero one initial)
    (fun slot => by
      rw [width_eq]
      exact cell_charge_le zero one orientation refinement positive initial slot)
  rw [width_eq] at paid
  exact paid

end Orientation

/-- The same quantitative square-grid bound specialized to the original increasing diagonal. -/
theorem boundary_difference_le (refinement : Nat) (positive : 0 < refinement) (initial : Vec Canonical 2) :
    let steps := refinedCount zero one refinement
    Norm.vector (zipWith (· - ·) (endpoint box (0 : Fin (steps * steps + 1)) initial)
      (endpoint box (Fin.last (steps * steps)) initial)) ≤ endpointAllowance zero one initial * width steps ^ 2 := by
  intro steps
  rw [endpoint_eq_increasing, endpoint_eq_increasing]
  exact Orientation.boundary_difference_le zero one Orientation.increasing refinement positive initial

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
