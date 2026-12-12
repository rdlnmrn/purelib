module

import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Basic
public import Purelib.Polynomial.Dense.Basic

open Purelib.Data.Rat

open Purelib.Polynomial

/-!
# Dense polynomials over constructive rationals

Reducible aliases for descending dense coefficient-list polynomials over
constructive rational carriers.
-/

@[expose] public section

namespace Purelib.Polynomial.Dense.Rational.Basic
/-- Descending dense polynomials over the constructive rational carrier.

This is a reducible alias of the retained coefficient-list representation, preserving its original type identity and
executable operations. -/
abbrev CoordinatePolynomial := Dense.Basic.DensePolynomial
  Fraction.Rational

end Purelib.Polynomial.Dense.Rational.Basic

namespace Purelib.Polynomial.Dense.Rational.Basic.Integer
/-- Descending dense polynomials over the constructive rational carrier.

This is a reducible alias of the retained coefficient-list representation, preserving its original type identity and
executable operations. -/
abbrev CoefficientPolynomial :=
  Dense.Basic.DensePolynomial Fraction.Rational

end Purelib.Polynomial.Dense.Rational.Basic.Integer

namespace Purelib.Polynomial.Dense.Rational.Basic.RootCandidates
/-- Descending dense polynomials over the constructive rational carrier.

This is a reducible alias of the retained coefficient-list representation, preserving its original type identity and
executable operations. -/
abbrev CoefficientPolynomial := Dense.Basic.DensePolynomial
  Fraction.Rational

end Purelib.Polynomial.Dense.Rational.Basic.RootCandidates

namespace Purelib.Polynomial.Geometry.BoxClearance
end Purelib.Polynomial.Geometry.BoxClearance

namespace Purelib.Roots.Cauchy.Cells
end Purelib.Roots.Cauchy.Cells

namespace Purelib.Roots.Sturm.CoordinateTaylor
end Purelib.Roots.Sturm.CoordinateTaylor

namespace Purelib.Roots.Cauchy.Degenerate
end Purelib.Roots.Cauchy.Degenerate

namespace Purelib.Roots.Sturm.EventPartition
end Purelib.Roots.Sturm.EventPartition

namespace Purelib.Polynomial.Geometry.HalfPlane
end Purelib.Polynomial.Geometry.HalfPlane

namespace Purelib.Roots.Isolation.AxisSafeCuts
end Purelib.Roots.Isolation.AxisSafeCuts

namespace Purelib.Roots.Isolation.CalculationSize
end Purelib.Roots.Isolation.CalculationSize

namespace Purelib.Roots.Sturm.NonzeroEvent
end Purelib.Roots.Sturm.NonzeroEvent

namespace Purelib.Roots.Sturm.OneDimensional
end Purelib.Roots.Sturm.OneDimensional

namespace Purelib.Roots.Cauchy.Partition
end Purelib.Roots.Cauchy.Partition

namespace Purelib.Polynomial.Path
end Purelib.Polynomial.Path

namespace Purelib.Polynomial.Geometry.PathClearance
end Purelib.Polynomial.Geometry.PathClearance

namespace Purelib.Polynomial.Geometry.PolynomialClearanceCover
end Purelib.Polynomial.Geometry.PolynomialClearanceCover

namespace Purelib.Polynomial.Geometry.PolynomialEnclosures
end Purelib.Polynomial.Geometry.PolynomialEnclosures

namespace Purelib.Polynomial.Geometry.PolynomialPathBounds
end Purelib.Polynomial.Geometry.PolynomialPathBounds

namespace Purelib.Polynomial.Geometry.PolynomialQuadraticBounds
end Purelib.Polynomial.Geometry.PolynomialQuadraticBounds

namespace Purelib.Polynomial.Geometry.PolynomialSampleBounds
end Purelib.Polynomial.Geometry.PolynomialSampleBounds

namespace Purelib.Roots.Cauchy.Product
end Purelib.Roots.Cauchy.Product

namespace Purelib.Roots.Cauchy.ProductCells
end Purelib.Roots.Cauchy.ProductCells

namespace Purelib.RationalFunctions.Winding
end Purelib.RationalFunctions.Winding

namespace Purelib.Roots.Cauchy.Resolution
end Purelib.Roots.Cauchy.Resolution

namespace Purelib.Roots.Sturm.RootCount
end Purelib.Roots.Sturm.RootCount

namespace Purelib.Roots.Isolation.SafeCandidates
end Purelib.Roots.Isolation.SafeCandidates

namespace Purelib.Roots.Sturm
end Purelib.Roots.Sturm

namespace Purelib.Polynomial.Elimination.SylvesterBezout
end Purelib.Polynomial.Elimination.SylvesterBezout

namespace Purelib.CCL.Transcendental.RootPowerBitComplexity
end Purelib.CCL.Transcendental.RootPowerBitComplexity

namespace Purelib.CCL.Transcendental.RootPowers

/-! ## Automatic sparse derivation of every rational candidate -/

end Purelib.CCL.Transcendental.RootPowers

namespace Purelib.Roots.Winding
end Purelib.Roots.Winding

namespace Purelib.Roots.Winding.Affine
end Purelib.Roots.Winding.Affine

namespace Purelib.Roots.Winding.Global
end Purelib.Roots.Winding.Global

namespace Purelib.Roots.Winding.Homotopy
end Purelib.Roots.Winding.Homotopy

namespace Purelib.Roots.Winding.Polygon
end Purelib.Roots.Winding.Polygon

namespace Purelib.Roots.Winding.Product
end Purelib.Roots.Winding.Product

namespace Purelib.Polynomial.NormalizedEliminant

end Purelib.Polynomial.NormalizedEliminant

namespace Purelib.Polynomial.NormalizedEliminant

/-! ## The two coordinate eliminants used by safe subdivision -/

end Purelib.Polynomial.NormalizedEliminant

namespace Purelib.Roots.CalculationSize
end Purelib.Roots.CalculationSize

namespace Purelib.Roots.Sturm.IntervalSign
end Purelib.Roots.Sturm.IntervalSign

namespace Purelib.Roots.Sturm.Normalized
end Purelib.Roots.Sturm.Normalized

namespace Purelib.Polynomial.Dense.Rational
/-- Descending dense polynomials with canonical reduced-fraction coefficients.

This is a reducible alias of the original coefficient-list representation; it carries no additional normalization
certificate for the polynomial list. -/
abbrev NormalizedPolynomial :=
  Dense.Basic.DensePolynomial Fraction.Basic.ReducedFraction

end Purelib.Polynomial.Dense.Rational

end
