module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Connection
public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Exact

/-! # Exact algebraic representatives of the original connection rows -/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.ConnectionBank

open Purelib.Algebra.Quadratic.Pair.Polynomial (Expression)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients (Jet)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative.Parameter (Fibre)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)

variable {genus : Nat} {family : GaussianBivariate} {parameter : Canonical}
  {fibre : Fibre (genus := genus) family parameter} {jet : Jet fibre.val}
  {preparation : Preparation fibre.val.polynomial fibre.val.squarefree}
  {leading : EvenLeading family parameter fibre} (bank : ConnectionBank family parameter fibre jet preparation leading)

/-- Sum the original stored row's affine primitives in the rational expression algebra. -/
def rowPrimitive (index : Fin (2 * genus)) : Expression fibre.val.polynomial :=
  (bank.row index).1.primitiveExpression

/-- The rational primitive for the stored row has a nonzero retained denominator. -/
theorem rowPrimitive_nonzero (index : Fin (2 * genus)) : (bank.rowPrimitive index).denominator.isZero = false :=
  (bank.row index).1.primitiveExpression_nonzero

/-- The actual retained remainder of an original row has zero finite infinity coefficient. -/
theorem row_infinity_zero (index : Fin (2 * genus)) :
    let remainder := (bank.row index).1.2.1.val.remainder
    infinityCoefficient fibre.val jet (remainder.numerator.scale remainder.scale) = 0 :=
  CoordinateReduction.infinity_zero (bank.row index)

/-- The original derivative column equals its stored basis combination modulo the stored exact primitive.

This identity is in the original finite rational expression algebra and
applies to each original odd or corrected-even column.
-/
theorem row_mod_exact (index : Fin (2 * genus)) :
    (columnDifferential family parameter fibre jet index).coefficient.Equal
      ((differential fibre.val jet (bank.coordinates index)).coefficient.add (bank.rowPrimitive index).derivative) := by
  rewrite [bank.coordinates_eq]
  exact (bank.row index).1.coefficient_mod_exact (bank.row index).2.val

/-- The original row is the unique basis-coordinate representative modulo admitted rational derivatives. -/
theorem row_coordinates_unique (index : Fin (2 * genus)) (alternative : Purelib.Data.Vector Canonical (2 * genus))
    (primitive : Expression fibre.val.polynomial) (admitted : primitive.denominator.isZero = false)
    (identity : (columnDifferential family parameter fibre jet index).coefficient.Equal
      ((differential fibre.val jet alternative).coefficient.add primitive.derivative)) :
    bank.coordinates index = alternative :=
  (bank.coordinates_eq index).trans
    ((bank.row index).1.coordinates_unique (bank.row index).2.val alternative primitive admitted identity)

end Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.ConnectionBank

end
