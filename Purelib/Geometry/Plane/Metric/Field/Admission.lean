module

public import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds

/-! # Positive metric margins on an original rational plane domain -/

public section

namespace Purelib.Geometry.Plane.Metric.Field

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)

/-- An explicit positive lower bound for a reading on its admitted original domain. -/
abbrev FloorOn (domain : Point Rational → Prop) (read : Point Rational → Rational) :=
  {value : Rational // 0 < value ∧ ∀ point, domain point → value ≤ read point}

set_option genInjectivity false in
/-- The original coefficient domains and positive principal minors of an original rational metric.

The numerical floors concern the actual metric selected by the caller. The
three denominator floors are for the unreduced original coefficient tables,
and the principal-minor floors concern the retained evaluated Gram form.
-/
structure Admission (metric : Field) (domain : Point Rational → Prop) where
  /-- A positive floor on the square of the original first coefficient denominator. -/
  xxDenominator : FloorOn domain (fun point => metric.xx.denominator.eval (environment point) ^ 2)
  /-- A positive floor on the square of the original mixed coefficient denominator. -/
  xyDenominator : FloorOn domain (fun point => metric.xy.denominator.eval (environment point) ^ 2)
  /-- A positive floor on the square of the original second coefficient denominator. -/
  yyDenominator : FloorOn domain (fun point => metric.yy.denominator.eval (environment point) ^ 2)
  /-- A positive floor on the actual first diagonal entry of the original metric. -/
  first : FloorOn domain (fun point => (metric.formAt point).matrix.a)
  /-- A positive floor on the determinant of the original metric. -/
  determinant : FloorOn domain (fun point => (metric.formAt point).determinant)

namespace Admission

variable {domain : Point Rational → Prop} {metric : Field}

/-- The numerical lower bound on the first metric coefficient. -/
abbrev firstLower (saved : Admission metric domain) : Rational := saved.first.val

/-- The numerical lower bound on the determinant of the original metric. -/
abbrev determinantLower (saved : Admission metric domain) : Rational := saved.determinant.val

/-- The three stored denominator margins supply the original metric's domain at each point of the original domain. -/
theorem defined (saved : Admission metric domain) (point : Point Rational)
    (inside : domain point) : metric.Defined point :=
  ⟨metric.xx.defined_of_square_lower _ _ saved.xxDenominator.property.1 (saved.xxDenominator.property.2 point inside),
    metric.xy.defined_of_square_lower _ _ saved.xyDenominator.property.1 (saved.xyDenominator.property.2 point inside),
    metric.yy.defined_of_square_lower _ _ saved.yyDenominator.property.1 (saved.yyDenominator.property.2 point inside)⟩

/-- The original metric is defined and positive definite throughout the original domain. -/
theorem admitted (saved : Admission metric domain) (point : Point Rational)
    (inside : domain point) : metric.Admitted point :=
  ⟨saved.defined point inside,
    saved.first.property.1.trans_le (saved.first.property.2 point inside),
    saved.determinant.property.1.trans_le (saved.determinant.property.2 point inside)⟩

end Admission

end Purelib.Geometry.Plane.Metric.Field

end
