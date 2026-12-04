module

public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative.Mixed

/-! # Symmetry of the original retained polynomial Hessian -/

namespace Purelib.Geometry.Surfaces.Implicit.PolynomialJet

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Space.Box} {first : DerivativeRanges equation box}

/-- The actual entries of every original polynomial Hessian are symmetric in the retained axis order. -/
public theorem hessian_symmetric (jet : PolynomialJet first) (normal : Fin 3) (point : Fin 3 → Rational) :
    (jet.hessian normal point).IsSymmetric := by
  unfold Matrix3.IsSymmetric
  rw [jet.hessian_original]
  apply Matrix3.ext <;> first
  | rfl
  | exact Sparse.eval_coordinateDerivative_commute _ _ _ _

end Purelib.Geometry.Surfaces.Implicit.PolynomialJet
