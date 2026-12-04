module

import Purelib.Polynomial.Approximation.Gaussian.Residual.SignBracket
meta import Purelib.Polynomial.Approximation.Gaussian.Residual.SignBracket

/-! A fixed finite localization of the zero of a linear polynomial. -/

namespace TestPurelib.Polynomial.SignBracket

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Interval.SignBracket (Bracket)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation.Gaussian.Residual.SignBracket (rootOwner)

/-- The descending coefficient table for the identity polynomial. -/
private def polynomial : Basic.CoordinatePolynomial := ⟨[1, 0]⟩

/-- The identity polynomial has opposite signs at the retained interval endpoints. -/
private def bracket : Bracket polynomial.eval :=
  ⟨⟨-1, 1, by decide⟩, by decide, by decide⟩

/-- The exact bracket channel retains its original closed interval. -/
example : Name.RealInterval.Contains bracket.interval (Geometric.SignBracket.channel bracket).name :=
  Geometric.SignBracket.channel_contains bracket

/-- Execute an original bracket-derived root selection and one finite localization request.

The midpoint is an exact zero, so this also exercises the weak-sign branch.
The selected owner and observation must retain the original polynomial and
the same real bracket samples.
-/
private def checkOwner : IO Unit := do
  let root := rootOwner polynomial bracket (by decide)
  unless root.owner.polynomial = Map.Gaussian.gaussianPolynomial polynomial do
    throw (IO.userError "selected owner lost the original embedded polynomial")
  match root.owner with
  | .selected preparation selection _ =>
    unless selection.multiplicity = 1 do
      throw (IO.userError "the linear root has the wrong source multiplicity")
    match selection.scalar? with
    | some reading =>
      unless reading.value = 0 do
        throw (IO.userError "the selected linear factor has the wrong exact root")
    | none => throw (IO.userError "the selected linear factor lost its exact root")
    let observed := preparation.observe 0 (epsilon := (1 : Fraction.Rational)) (by decide)
    unless observed.sample.im = 0 ∧ (-1 : Fraction.Rational) ≤ observed.sample.re ∧
        observed.sample.re ≤ 1 do
      throw (IO.userError "the retained observation left the original real bracket")
    unless observed.localization.selected.index = selection.occurrence.factorIndex do
      throw (IO.userError "the observation selected a different retained factor")
  | _ => throw (IO.userError "the bracket did not retain a computed root selection")

#eval checkOwner

end TestPurelib.Polynomial.SignBracket
