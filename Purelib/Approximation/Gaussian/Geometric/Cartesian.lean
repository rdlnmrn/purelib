module

public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.List.Maximum
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Common stages for Cartesian approximate coordinates -/

namespace Purelib.Approximation.Gaussian.Geometric.GeometricApproximation

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Data.Gaussian.Norm.Coordinates (re_sub_sq_le_basic_normSq)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Nat.List.Maximum (listMaximum member_le_listMaximum)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order

/-- Find common tail bounds for two tuples of equivalent Cartesian coordinates.

Each coordinate supplies its own finite comparison. The returned two
floors retain all requested stage bounds. Every pair of later samples
pays the same positive rational gap in every real coordinate.
-/
public def compareCartesianTails {arity : Nat} (first last : Fin arity → GeometricApproximation)
    (agree : ∀ axis, Equivalent (first axis).toApproximation (last axis).toApproximation)
    (gap : Rational) (positive : 0 < gap) (firstFloor lastFloor : Nat) :
    {stages : Nat × Nat // firstFloor ≤ stages.1 ∧ lastFloor ≤ stages.2 ∧
      ∀ {left right : Nat}, stages.1 ≤ left → stages.2 ≤ right →
        ∀ axis, ratAbs (((last axis).sample right).re - ((first axis).sample left).re) < gap} := by
  let matched := fun axis => (agree axis).compare firstFloor lastFloor (gap ^ 2)
    (Arithmetic.exact_rational_sq_pos positive.ne')
  let firstIndices := List.ofFn (fun axis => (matched axis).leftIndex)
  let lastIndices := List.ofFn (fun axis => (matched axis).rightIndex)
  let earlier := max firstFloor (listMaximum firstIndices)
  let later := max lastFloor (listMaximum lastIndices)
  have firstEnough (axis : Fin arity) : (matched axis).leftIndex ≤ earlier :=
    (member_le_listMaximum firstIndices _ (mem_ofFn.mpr ⟨axis, rfl⟩)).trans
      (Purelib.Data.Nat.Order.le_max_right _ _)
  have lastEnough (axis : Fin arity) : (matched axis).rightIndex ≤ later :=
    (member_le_listMaximum lastIndices _ (mem_ofFn.mpr ⟨axis, rfl⟩)).trans
      (Purelib.Data.Nat.Order.le_max_right _ _)
  refine ⟨(earlier, later), Purelib.Data.Nat.Order.le_max_left _ _,
    Purelib.Data.Nat.Order.le_max_left _ _, ?_⟩
  intro left right leftOrder rightOrder axis
  have close := (matched axis).close ((firstEnough axis).trans leftOrder) ((lastEnough axis).trans rightOrder)
  rw [toApproximation_sample, toApproximation_sample] at close
  have paid := (re_sub_sq_le_basic_normSq ((first axis).sample left) ((last axis).sample right)).trans_lt close
  rw [← Bounds.Abs.abs_sq_direct, Bounds.Abs.abs_sub_comm_direct] at paid
  exact Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le paid

/-- Use a common later stage in each tuple of equivalent original coordinates. -/
public def compareCartesianStages {arity : Nat} (first last : Fin arity → GeometricApproximation)
    (agree : ∀ axis, Equivalent (first axis).toApproximation (last axis).toApproximation)
    (gap : Rational) (positive : 0 < gap) (firstFloor lastFloor : Nat) :
    {stages : Nat × Nat // firstFloor ≤ stages.1 ∧ lastFloor ≤ stages.2 ∧
      ∀ axis, ratAbs (((last axis).sample stages.2).re - ((first axis).sample stages.1).re) < gap} :=
  let tails := compareCartesianTails first last agree gap positive firstFloor lastFloor
  ⟨tails.val, tails.property.1, tails.property.2.1, tails.property.2.2 le_rfl le_rfl⟩

end Purelib.Approximation.Gaussian.Geometric.GeometricApproximation
