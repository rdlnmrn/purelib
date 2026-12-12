module
import Purelib.Data.Nat.Order

import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
import Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy
import Purelib.Approximation.InverseRootPolynomial
public import Purelib.Integration.Polynomial.Rectangle.Accuracy.Fragment
import Purelib.Data.Rat.Geometric.QuarterRadius
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

@[expose] public section

/-!
# Synchronizing scalar grid budgets before polynomial construction

An explicitly supplied later index changes only the scalar residual bounds.
It is retained literally, so shared polynomial data have the same dependent
index across independently budgeted segment occurrences.
-/

section

open Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy (GridPrimitiveAccuracy)
open Purelib.Integration.Polynomial.Rectangle.Accuracy.Fragment (FragmentAccuracy)

open Purelib.Approximation.InverseRootPolynomial

variable {polynomial numerator : InverseRootPolynomial.Polynomial} {ambient :
  InverseRootPolynomial.Box} {clearance :
  PrimitiveEdgeComparison.RegionClearance polynomial ambient}
  {bounds : PrimitiveEdgeComparison.PrimitiveOverlapBounds clearance numerator} {columns
    fragments pairs : Nat} {target : InverseRootPolynomial.Coordinate}

section

namespace Purelib.Integration.Polynomial.Rectangle.Accuracy.FragmentIndex.GridPrimitiveAccuracy

open Purelib.Integration.Polynomial.Rectangle in
open Purelib.Data.Nat in
/-- Raise the grid request to the supplied index known to be at least its original index.

The construction uses the existing refinement operation and retains the exact requested index with its updated bounds.
-/
def atIndex (request : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds columns target pairs)
    (index : Nat) (later : request.index ≤ index) :
    RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds columns target pairs :=
  let raised := RectangularPrimitiveAccuracy.GridPrimitiveAccuracy.atLeast request index
  { raised with index := index
                laws :=
                  { edgeScale_eq := raised.edgeScale_eq
                    scale_eq := raised.scale_eq
                    edgeBound_eq := by
                      rw [raised.edgeBound_eq]
                      have maximum : max index request.index = index :=
                        (Order.max_eq_natMax index request.index).trans
                          (Nat.le_antisymm
                            (Order.max_le (Nat.le_refl index) later)
                            (Order.le_max_left index request.index))
                      exact congrArg _ maximum
                    globalBound_eq := raised.globalBound_eq
                    accurate := raised.accurate } }

open Purelib.Integration.Polynomial.Rectangle in
/-- The refined grid request has exactly the supplied index. -/
theorem atIndex_index (request : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds columns target pairs)
    (index : Nat) (later : request.index ≤ index) :
    (atIndex request index later).index = index := rfl

end Purelib.Integration.Polynomial.Rectangle.Accuracy.FragmentIndex.GridPrimitiveAccuracy

end

section

open Purelib.Integration.Polynomial.Rectangle

namespace Purelib.Integration.Polynomial.Rectangle.Accuracy.Fragment.FragmentAccuracy

/-- Raise only the retained fragment budget's grid request to a later index.

The original fragment allocation, residual scale and analytic minimum remain unchanged. -/
def atGridIndex (budget : Accuracy.Fragment.FragmentAccuracy bounds columns fragments target pairs)
    (index : Nat) (later : budget.grid.index ≤ index) :
    Accuracy.Fragment.FragmentAccuracy bounds columns fragments target pairs :=
  { budget with
      grid := Accuracy.FragmentIndex.GridPrimitiveAccuracy.atIndex budget.grid index later
      laws := { budget.laws with grid_ge := budget.grid_ge.trans later } }

/-- The updated fragment budget's grid index is exactly the supplied index. -/
theorem atGridIndex_index (budget : Accuracy.Fragment.FragmentAccuracy bounds columns fragments target pairs)
    (index : Nat) (later : budget.grid.index ≤ index) :
    (atGridIndex budget index later).grid.index = index := rfl

end Purelib.Integration.Polynomial.Rectangle.Accuracy.Fragment.FragmentAccuracy

end
end
