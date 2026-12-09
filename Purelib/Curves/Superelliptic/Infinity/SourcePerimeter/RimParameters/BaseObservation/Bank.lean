module

public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.List.OfFn.Basic

/-! # One geometric observation rate for a finite original rim bank -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Basic (le_trans)
open Purelib.Data.Rat.List.Maximum
  (nonnegativeMaximum nonnegativeMaximum_nonneg le_nonnegativeMaximum_of_mem)

/-- Fold the largest nonnegative scale over one original finite index. -/
private theorem rate_le_max {count : Nat} (read : Fin count → Rational) (index : Fin count) :
    read index ≤ nonnegativeMaximum (List.ofFn read) := by
  exact le_nonnegativeMaximum_of_mem (Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)

/-- Read one observation scale over every actual endpoint pair of every original rim component.

The finite indices are the component word lengths. The two nested
folds use the retained component order and the local original position
order without requiring any separate enumeration or lookup.
-/
public def prepareRimEndpointScale {components : Nat} (width : Fin components → Nat)
    (read : (component : Fin components) → Fin (width component) → Rational) :
    {scale : Rational // 0 ≤ scale ∧
      ∀ (component : Fin components) (position : Fin (width component)), read component position ≤ scale} :=
  let componentScale := fun component => nonnegativeMaximum (List.ofFn (read component))
  let values := List.ofFn componentScale
  ⟨nonnegativeMaximum values, nonnegativeMaximum_nonneg values,
    fun component position =>
      le_trans _ _ _ (rate_le_max (read component) position) (rate_le_max componentScale component)⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
