module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Family.Regular
public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Connection.Exact
import Purelib.Algebra.Quadratic.Pair.Polynomial
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients
import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic
import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative.Parameter
import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction

/-! The exact arbitrary-genus Gauss–Manin connection and its row identities. -/

public section

namespace Purelib.Curves.Hyperelliptic.GaussManin.Algebraic

open Purelib.Algebra.Quadratic.Pair.Polynomial (Expression)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients (Jet)
open Purelib.Curves.Hyperelliptic.Differentials.Basis
open Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative.Parameter (Fibre)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation)
open Purelib.Curves.Hyperelliptic.Family
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Bivariate.Resultant (derivativeResultant)

set_option genInjectivity false in
/-- The complete algebraic connection at one regular parameter. The retained fibre, infinity jet,
squarefree preparation, rows and primitives use the same original coefficients. -/
structure AlgebraicFibreConnection (family : RegularHyperellipticFamily) (parameter : Canonical)
    (leading : (family.coefficients.coeffs.headD 0).eval parameter ≠ 0)
    (resultant : (derivativeResultant family.coefficients
      (family.coefficients.coeffs.length - 1)).eval parameter ≠ 0) where
  /-- Exact specialized regular hyperelliptic fibre at `parameter`. -/
  fibre : Fibre (genus := family.genus) family.coefficients parameter
  /-- Canonical infinity jet on the specialized fibre. -/
  jet : Jet fibre.val
  /-- Squarefree reduction preparation on the specialized fibre. -/
  preparation : Preparation fibre.val.polynomial fibre.val.squarefree
  /-- Complete `2g`-row algebraic Gauss–Manin connection bank (both parities). -/
  bank : ConnectionBank family.coefficients parameter fibre jet preparation (fun _ => leading)

constructive_injectivity AlgebraicFibreConnection

namespace AlgebraicFibreConnection

variable {family : RegularHyperellipticFamily} {parameter : Canonical}
    {leading : (family.coefficients.coeffs.headD 0).eval parameter ≠ 0}
    {resultant : (derivativeResultant family.coefficients
      (family.coefficients.coeffs.length - 1)).eval parameter ≠ 0}

/-- Read the `(row, col)` entry of the `2g × 2g` algebraic Gauss–Manin connection matrix. -/
@[expose] def matrix (conn : AlgebraicFibreConnection family parameter leading resultant)
    (row col : Fin (2 * family.genus)) : Canonical :=
  conn.bank.coefficient row col

/-- Read the full `2g`-entry coordinate vector for connection row `index`. -/
@[expose] def rowCoordinates (conn : AlgebraicFibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) : Purelib.Data.Vector Canonical (2 * family.genus) :=
  conn.bank.coordinates index

/-- Read both exact algebraic primitives retained for connection row `index`. -/
@[expose] def primitives (conn : AlgebraicFibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) :
    OddPowerDifferential conn.fibre.val.polynomial × OddPowerDifferential conn.fibre.val.polynomial :=
  conn.bank.primitives index

/-- Read the combined exact rational primitive expression for connection row `index`. -/
@[expose] def rowPrimitive (conn : AlgebraicFibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) : Expression conn.fibre.val.polynomial :=
  conn.bank.rowPrimitive index

/-- Both retained primitives for every connection row satisfy exact formal derivative identities. -/
theorem primitives_exact (conn : AlgebraicFibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) :
    let original := conn.primitives index
    let retained := (conn.bank.row index).1
    original.1.denominatorPairs = 0 ∧ original.2.denominatorPairs = 0 ∧
      original.1.coefficient.derivative.Equal retained.chain.1.specification.differential.coefficient ∧
      original.2.coefficient.derivative.Equal retained.degree.specification.differential.coefficient :=
  conn.bank.primitives_exact index

/-- Every connection row equals its stored basis combination modulo the exact primitive derivative. -/
theorem row_mod_exact (conn : AlgebraicFibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) :
    (columnDifferential family.coefficients parameter conn.fibre conn.jet index).coefficient.Equal
      ((differential conn.fibre.val conn.jet (conn.rowCoordinates index)).coefficient.add
        (conn.rowPrimitive index).derivative) :=
  conn.bank.row_mod_exact index

/-- Every connection row is the unique basis-coordinate representative modulo admitted rational derivatives. -/
theorem row_coordinates_unique (conn : AlgebraicFibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) (alternative : Purelib.Data.Vector Canonical (2 * family.genus))
    (primitive : Expression conn.fibre.val.polynomial) (admitted : primitive.denominator.isZero = false)
    (identity : (columnDifferential family.coefficients parameter conn.fibre conn.jet index).coefficient.Equal
      ((differential conn.fibre.val conn.jet alternative).coefficient.add primitive.derivative)) :
    conn.rowCoordinates index = alternative :=
  conn.bank.row_coordinates_unique index alternative primitive admitted identity

/-- Pointwise denominator-cleared algebraic connection identity for every row at any point. -/
theorem row_coefficient_eq (conn : AlgebraicFibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) (point : Canonical) :
    let input := columnDifferential family.coefficients parameter conn.fibre conn.jet index
    let retained := (conn.bank.row index).1
    let value := conn.fibre.val.polynomial.eval point
    (input.scale * input.numerator.eval point) * value =
      (combination conn.fibre.val conn.jet (conn.rowCoordinates index)).eval point *
          value ^ (input.denominatorPairs + 1) +
        (retained.degree.specification.differential.scale *
          retained.degree.specification.differential.numerator.eval point) *
          value ^ input.denominatorPairs +
        retained.chain.exactCoefficient point * value :=
  conn.bank.row_coefficient_eq index point

end AlgebraicFibreConnection

set_option genInjectivity false in
/-- The exact connection at every regular parameter of the original family. -/
structure AlgebraicConnectionResult (family : RegularHyperellipticFamily) where
  /-- Construct the full `AlgebraicFibreConnection` package at any regular parameter in `family.region`. -/
  atPoint : (parameter : Canonical) → (inside : family.region parameter) →
    AlgebraicFibreConnection family parameter (family.leading_nonzero inside) (family.resultant_nonzero inside)
  /-- The specialized curve at every regular parameter matches the family specialization literally. -/
  fibre_eq : ∀ (parameter : Canonical) (inside : family.region parameter),
    (atPoint parameter inside).fibre.val.polynomial =
      Purelib.Polynomial.Dense.Bivariate.Specialization.atInner parameter family.coefficients

constructive_injectivity AlgebraicConnectionResult

/-- Construct the exact connection at any regular specialization. -/
def buildAlgebraicFibreConnection (family : RegularHyperellipticFamily) (parameter : Canonical)
    (leading : (family.coefficients.coeffs.headD 0).eval parameter ≠ 0)
    (resultant : (derivativeResultant family.coefficients
      (family.coefficients.coeffs.length - 1)).eval parameter ≠ 0) :
    AlgebraicFibreConnection family parameter leading resultant :=
  let built := ConnectionBank.ofRegularSpecialization family.coefficients family.degreeShape parameter
    leading resultant
  { fibre := built.1
    jet := built.2.1
    preparation := built.2.2.1
    bank := built.2.2.2 }

/-- Construct the exact connection at all regular points in the given family. -/
def algebraicGaussManinConnectionTheorem (family : RegularHyperellipticFamily) :
    AlgebraicConnectionResult family where
  atPoint := fun parameter inside =>
    buildAlgebraicFibreConnection family parameter (family.leading_nonzero inside) (family.resultant_nonzero inside)
  fibre_eq := fun parameter inside =>
    (buildAlgebraicFibreConnection family parameter (family.leading_nonzero inside)
      (family.resultant_nonzero inside)).fibre.property

end Purelib.Curves.Hyperelliptic.GaussManin.Algebraic

end
