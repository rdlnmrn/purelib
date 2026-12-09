module

public import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Relation
public import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table
public import Purelib.Approximation.Gaussian.Name.Coherent.State.Exact
public import Purelib.Curves.Legendre.Paths.Polynomial
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-! Exact descending progressive coefficient tables for the monic Legendre cubic. -/

public section

namespace Purelib.Curves.Legendre.Coefficients.Exact

open Purelib.Approximation.Gaussian.Name.Coherent.State.Exact
open Purelib.Curves.Legendre
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table

/-- The three lower coefficients of the monic Legendre cubic, in descending order. -/
@[expose] def coefficientValues (lambda : Canonical) : List Canonical :=
  [-(1 + lambda), lambda, 0]

/-- Retain exact coefficient states for the displayed Legendre cubic at the chosen parameter. -/
@[expose] def coefficientTable (lambda : Canonical) :
    ExplicitLegendreSegment.CoefficientTable where
  entries := coefficientValues lambda |>.map
    ExplicitLegendreFrame.exactCoefficientState

/-- The exact retained Legendre coefficient table has degree three. -/
@[simp] theorem coefficientTable_degree (lambda : Canonical) :
    (coefficientTable lambda).degree = 3 := rfl

/-- The retained coefficient table reads back to the exact displayed Legendre polynomial. -/
@[simp] theorem coefficientTable_polynomial (lambda : Canonical) :
    (coefficientTable lambda).polynomial = Paths.polynomial lambda := rfl

/-- Every exact coefficient allowance is below any strictly positive rational target. -/
theorem coefficientTable_allowances_lt (lambda : Canonical)
    {target : Rational} (positive : 0 < target) :
    CoefficientTable.AllowancesLt (coefficientTable lambda).entries target := by
  simp only [coefficientTable, coefficientValues,
    List.map_cons, List.map_nil,
    CoefficientTable.AllowancesLt,
    ExplicitLegendreFrame.exactCoefficientState_allowance]
  exact ⟨positive, positive, positive, trivial⟩

end Purelib.Curves.Legendre.Coefficients.Exact

end
