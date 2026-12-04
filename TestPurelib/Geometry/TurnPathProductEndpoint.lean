module
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Direction.Carry
import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Sign.Jump

namespace TestPurelib.Geometry.TurnPathProductEndpoint

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding

/-- The original endpoint theorem applies to arbitrary positively scaled sample products. -/
example {parameter : Rational} (parameterPositive : 0 < parameter)
    {leftEdge rightEdge imageEdge : PolynomialEdge} {leftTime rightTime imageTime : Rational}
    (left : Sample leftEdge parameter leftTime) (right : Sample rightEdge parameter rightTime)
    (image : Sample imageEdge parameter imageTime) (factor : Rational) (positive : 0 < factor)
    (actual : value imageEdge parameter imageTime =
      Pair.scale factor (value leftEdge parameter leftTime * value rightEdge parameter rightTime)) :
    image.direction = Direction.multiply parameterPositive left.direction right.direction ∧
    quarterPhase leftEdge leftTime + quarterPhase rightEdge rightTime - quarterPhase imageEdge imageTime +
      (Sign.Jump.signJump 1 ((value imageEdge parameter imageTime).im *
        ((value leftEdge parameter leftTime).im * (value rightEdge parameter rightTime).im)) : Int) =
      1 + 4 * Direction.carry parameterPositive left.direction right.direction :=
  Comparison.quadratic_product_endpoint parameterPositive left right image factor positive actual

end TestPurelib.Geometry.TurnPathProductEndpoint
