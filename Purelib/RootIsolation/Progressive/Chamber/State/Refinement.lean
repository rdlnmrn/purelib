module

import Purelib.RootIsolation.Progressive.Chamber.State.Request
public import Purelib.RootIsolation.Progressive.Chamber.State.Extraction
import Purelib.RootIsolation.Progressive.Chamber.State.Reading
import Purelib.Data.Rat.Fraction
import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table
import Purelib.RootIsolation.Progressive.Chamber.Basic
import Purelib.RootIsolation.Progressive.Chamber.State
import Purelib.Tactic.Ring
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.RootIsolation.Owner.Family.Basic
import Purelib.RootIsolation.Owner.Local.Basic

/-! Refinement laws for progressive chamber continuation states. -/

public section

open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.RootIsolation.Progressive.Chamber.Basic (SimpleRootChamber)
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation

namespace Purelib.RootIsolation.Progressive.Chamber.State
namespace ChamberContinuationState

open Purelib.Data.Gaussian

/-- One complete executable coefficient/root refinement. -/
@[expose] def next
    {reference : CoefficientTable} {chamber :
      SimpleRootChamber reference}
    (state : ChamberContinuationState chamber) (epsilon : Fraction.Rational)
    (positive : 0 < epsilon) : ChamberContinuationState chamber where
  table := state.nextTable epsilon positive
  family := state.nextFamily epsilon positive
  guardTarget := state.nextGuardTarget epsilon
  budgetBox := fun index => (state.family.owner index).box
  laws :=
    { same := state.reference_same_nextTable epsilon positive
      chamberSmall := state.nextTable_chamberSmall epsilon positive
      refinesSeed := by
        intro index
        exact (state.nextFamily_nested epsilon positive index).trans
          (state.refinesSeed index)
      guardPositive := state.nextGuardTarget_pos positive
      guardSmall := state.nextTable_nextGuardSmall epsilon positive
      ownerRefinesBudget := state.nextFamily_nested epsilon positive
      stable := state.nextFamily_stable epsilon positive }

/-- The next continuation state's indexed owner box meets the original positive accuracy request. -/
theorem next_accurate
    {reference : CoefficientTable} {chamber :
      SimpleRootChamber reference}
    (state : ChamberContinuationState chamber) (epsilon : Fraction.Rational)
    (positive : 0 < epsilon) (index : chamber.Index) :
    ((state.next epsilon positive).family.owner index).box.diagonalSq ≤
      epsilon ^ 2 :=
  state.nextFamily_accurate epsilon positive index

/-- The next continuation state's indexed owner box refines its original predecessor. -/
theorem next_nested
    {reference : CoefficientTable} {chamber :
      SimpleRootChamber reference}
    (state : ChamberContinuationState chamber) (epsilon : Fraction.Rational)
    (positive : 0 < epsilon) (index : chamber.Index) :
    ((state.next epsilon positive).family.owner index).box.Refines
      (state.family.owner index).box :=
  state.nextFamily_nested epsilon positive index

/-- The next continuation state's indexed owner box lies strictly inside its original predecessor. -/
theorem next_strict
    {reference : CoefficientTable} {chamber :
      SimpleRootChamber reference}
    (state : ChamberContinuationState chamber) (epsilon : Fraction.Rational)
    (positive : 0 < epsilon) (index : chamber.Index) :
    ((state.next epsilon positive).family.owner index).box.StrictInterior
      (state.family.owner index).box :=
  state.nextFamily_strict epsilon positive index

/-- The next continuation state retains exactly the coefficient table selected by the original request. -/
@[simp] theorem next_table
    {reference : CoefficientTable} {chamber :
      SimpleRootChamber reference}
    (state : ChamberContinuationState chamber) (epsilon : Fraction.Rational)
    (positive : 0 < epsilon) :
    (state.next epsilon positive).table = state.nextTable epsilon positive := rfl

end ChamberContinuationState
end Purelib.RootIsolation.Progressive.Chamber.State

end
