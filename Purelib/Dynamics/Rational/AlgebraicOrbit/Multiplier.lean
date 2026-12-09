module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Dynamics.Rational.AlgebraicOrbit
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery
import Purelib.Dynamics.Rational.Covering
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Derivative

/-! Exact signed comparisons of the multiplier of an isolated periodic orbit. -/

public section

namespace Purelib.Dynamics.Rational.AlgebraicOrbit

open Purelib.Dynamics.Rational.Covering (iterPoly)
open Purelib.Dynamics.Rational.OrbitBracket (returnPoly)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial (constant)

variable {map : CoordinatePolynomial} {period : Nat}

/-- The polynomial giving the derivative of the complete return map. -/
@[expose] def Orbit.multiplier (_orbit : Orbit map period) : CoordinatePolynomial :=
  Derivative.derivative (iterPoly map period)

/-- The ordered signed comparisons of the same multiplier with minus one and plus one. -/
abbrev Orbit.MultiplierSigns (orbit : Orbit map period) :=
  {below : RootSign // RootSign.Certificate (returnPoly map period) (orbit.multiplier + constant 1)
    orbit.interval below} ×
  {above : RootSign // RootSign.Certificate (returnPoly map period) (orbit.multiplier - constant 1)
    orbit.interval above}

/-- Compute and certify both signed comparisons on the original orbit cut. -/
def Orbit.multiplierSigns (orbit : Orbit map period) :
    Except (Sum
      {index : Int // signQuery2 (returnPoly map period) (orbit.multiplier + constant 1) orbit.interval = index ∧
        ∀ sign : RootSign, index ≠ sign.doubled}
      {index : Int // signQuery2 (returnPoly map period) (orbit.multiplier - constant 1) orbit.interval = index ∧
        ∀ sign : RootSign, index ≠ sign.doubled})
      orbit.MultiplierSigns := do
  let minusOne ← (RootSign.read (returnPoly map period) (orbit.multiplier + constant 1)
    orbit.interval orbit.rootCount orbit.lowerClear orbit.upperClear).mapError Sum.inl
  let plusOne ← (RootSign.read (returnPoly map period) (orbit.multiplier - constant 1)
    orbit.interval orbit.rootCount orbit.lowerClear orbit.upperClear).mapError Sum.inr
  return (minusOne, plusOne)

set_option genInjectivity false in
/-- The multiplier classifications distinguished by their signed comparisons with the two unit multipliers. -/
inductive MultiplierKind where
  /-- The multiplier is below minus one. -/
  | negativeRepelling
  /-- The multiplier equals minus one. -/
  | negativeNeutral
  /-- The multiplier is strictly between the two unit multipliers. -/
  | attracting
  /-- The multiplier equals plus one. -/
  | positiveNeutral
  /-- The multiplier exceeds plus one. -/
  | positiveRepelling
  deriving DecidableEq

constructive_injectivity MultiplierKind

/-- Read the class from the retained signed comparisons. An inconsistent pair has no class. -/
def Orbit.MultiplierSigns.kind {orbit : Orbit map period} (signs : orbit.MultiplierSigns) :
    Option MultiplierKind :=
  match signs.1.val, signs.2.val with
  | .negative, .negative => some .negativeRepelling
  | .zero, .negative => some .negativeNeutral
  | .positive, .negative => some .attracting
  | .positive, .zero => some .positiveNeutral
  | .positive, .positive => some .positiveRepelling
  | _, _ => none

end Purelib.Dynamics.Rational.AlgebraicOrbit

end
