module

public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Polynomial.Dense.Rational.Substitution.Affine

/-!
# Affine parameter changes of original polynomial edges

Both original coordinate tables are substituted by the same actual affine
parameter. The resulting two tables are computed once, with their new
oriented endpoints retained in the existing polynomial-edge owner.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Substitution

/-- Substitute the same affine parameter into both original coordinate tables and retain the supplied oriented
endpoints. -/
@[expose] def affine (edge : PolynomialEdge) (origin slope start stop : Rational) : PolynomialEdge :=
  let realPart := Affine.subst edge.realPart origin slope
  let imagPart := Affine.subst edge.imagPart origin slope
  ⟨realPart, imagPart, start, stop⟩

/-- The actual substituted real table evaluates on the original edge at the mapped parameter. -/
theorem affine_real (edge : PolynomialEdge) (origin slope start stop time : Rational) :
    (edge.affine origin slope start stop).realPart.eval time = edge.realPart.eval (origin + slope * time) :=
  Affine.subst_eval edge.realPart origin slope time

/-- The actual substituted imaginary table evaluates on the same original edge at the same mapped parameter. -/
theorem affine_imaginary (edge : PolynomialEdge) (origin slope start stop time : Rational) :
    (edge.affine origin slope start stop).imagPart.eval time = edge.imagPart.eval (origin + slope * time) :=
  Affine.subst_eval edge.imagPart origin slope time

/-- Reversing the substituted edge adopts its two computed coordinate tables and exchanges only its endpoints. -/
theorem affine_reverse (edge : PolynomialEdge) (origin slope start stop : Rational) :
    (edge.affine origin slope start stop).reverse = edge.affine origin slope stop start := rfl

end Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge
