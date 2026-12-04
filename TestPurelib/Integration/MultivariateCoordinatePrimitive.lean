module

import Purelib.Integration.Polynomial.Multivariate.CoordinatePrimitive

/-!
# Original two-variable coordinate primitive client

The original polynomial is `2y + xy`. Its primitive and boundary are built
from those terms on both the unit square and an original zero-width box.
-/

namespace TestPurelib.Integration.MultivariateCoordinatePrimitive

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)

/-- A nonconstant polynomial with distinct first and second coordinate dependence. -/
private def polynomial : Sparse Rational 2 := Sparse.ofTerms
  [⟨.cons 0 (.cons 1 .nil), 2⟩, ⟨.cons 1 (.cons 1 .nil), 1⟩]

/-- A box whose first interval has zero width and whose second interval is nontrivial. -/
private def flatBox : Box := ⟨1, 1, 0, 2, by decide, by decide⟩

/-- The input has a genuinely nonconstant two-coordinate reading. -/
theorem original_value : polynomial.eval (fun index => if index.val = 0 then 2 else 3) = 12 := by
  decide

/-- The executable primitive has the two expected transformed original terms. -/
theorem primitive_terms : polynomial.coordinatePrimitive.terms =
    [⟨.cons 1 (.cons 1 .nil), 2⟩, ⟨.cons 2 (.cons 1 .nil), (1 / 2 : Rational)⟩] := by
  decide

/-- The original exact derivative is recovered by the public primitive API. -/
theorem derivative : Sparse.derivative 0 polynomial.coordinatePrimitive = polynomial :=
  Sparse.derivative_coordinatePrimitive polynomial

/-- The actual unit-square boundary sample is the original exact polynomial moment. -/
theorem unit_green : (polynomial.coordinatePrimitiveBoundary Box.unit).integral = ⟨(5 / 4 : Rational), 0⟩ := by
  rewrite [Sparse.coordinatePrimitiveBoundary_green]
  decide

/-- The same construction retains a zero-width original box and has zero boundary integral. -/
theorem flat_green : (polynomial.coordinatePrimitiveBoundary flatBox).integral = ⟨0, 0⟩ := by
  rewrite [Sparse.coordinatePrimitiveBoundary_green]
  decide

end TestPurelib.Integration.MultivariateCoordinatePrimitive
