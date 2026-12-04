module

public import Purelib.Polynomial.Ascending.Rational.Iteration.Return
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained return-polynomial tables

The ascending return table and its exact Gaussian embedding are computed
once and retained with their original defining equations.
-/

public section
namespace Purelib.Polynomial.Ascending.Rational.Iteration

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

set_option genInjectivity false in
/-- The exact ascending return table and its Gaussian coefficient embedding. -/
structure ReturnTable (polynomial : Basic.CoefficientPolynomial) (count : Nat) where
  /-- The actual ascending table for the original finite return polynomial. -/
  ascending : Basic.CoefficientPolynomial
  /-- The retained ascending table is the original return table. -/
  ascending_eq : ascending = returnAscending polynomial count
  /-- The actual dense rational conversion of the retained ascending table. -/
  dense : Dense.Rational.Basic.CoordinatePolynomial
  /-- The retained dense table converts that same ascending table. -/
  dense_eq : dense = Ascending.ofAscending ascending
  /-- The actual Gaussian embedding of the retained dense table. -/
  gaussian : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial
  /-- The retained Gaussian table embeds that same dense table. -/
  gaussian_eq : gaussian = Map.Gaussian.gaussianPolynomial dense

constructive_injectivity ReturnTable

/-- Compute each table once and retain its original coefficient identity. -/
def returnTable (polynomial : Basic.CoefficientPolynomial) (count : Nat) : ReturnTable polynomial count := by
  let ascending := returnAscending polynomial count
  let dense := Ascending.ofAscending ascending
  let gaussian := Map.Gaussian.gaussianPolynomial dense
  exact ⟨ascending, rfl, dense, rfl, gaussian, rfl⟩

/-- The Gaussian table embeds the exact retained ascending table. -/
theorem ReturnTable.ascendingGaussian {polynomial : Basic.CoefficientPolynomial} {count : Nat}
    (table : ReturnTable polynomial count) : table.gaussian = gaussianTable table.ascending :=
  table.gaussian_eq.trans (congrArg Map.Gaussian.gaussianPolynomial table.dense_eq)

/-- The retained Gaussian table is exactly the original embedded return table. -/
theorem ReturnTable.original {polynomial : Basic.CoefficientPolynomial} {count : Nat}
    (table : ReturnTable polynomial count) : table.gaussian = gaussianTable (returnAscending polynomial count) :=
  table.ascendingGaussian.trans (congrArg gaussianTable table.ascending_eq)

end Purelib.Polynomial.Ascending.Rational.Iteration
end
