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

namespace Purelib.RootIsolation.Cauchy.Cells
end Purelib.RootIsolation.Cauchy.Cells

namespace Purelib.RootIsolation.Sturm.CoordinateTaylor
end Purelib.RootIsolation.Sturm.CoordinateTaylor

namespace Purelib.RootIsolation.Cauchy.Degenerate
end Purelib.RootIsolation.Cauchy.Degenerate

namespace Purelib.RootIsolation.Sturm.EventPartition
end Purelib.RootIsolation.Sturm.EventPartition

namespace Purelib.Polynomial.Geometry.HalfPlane
end Purelib.Polynomial.Geometry.HalfPlane

namespace Purelib.RootIsolation.Isolation.AxisSafeCuts
end Purelib.RootIsolation.Isolation.AxisSafeCuts

namespace Purelib.RootIsolation.Isolation.CalculationSize
end Purelib.RootIsolation.Isolation.CalculationSize

namespace Purelib.RootIsolation.Sturm.NonzeroEvent
end Purelib.RootIsolation.Sturm.NonzeroEvent

namespace Purelib.RootIsolation.Sturm.OneDimensional
end Purelib.RootIsolation.Sturm.OneDimensional

namespace Purelib.RootIsolation.Cauchy.Partition
end Purelib.RootIsolation.Cauchy.Partition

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

namespace Purelib.RootIsolation.Cauchy.Product
end Purelib.RootIsolation.Cauchy.Product

namespace Purelib.RootIsolation.Cauchy.ProductCells
end Purelib.RootIsolation.Cauchy.ProductCells

namespace Purelib.RationalFunctions.Winding
end Purelib.RationalFunctions.Winding

namespace Purelib.RootIsolation.Cauchy.Resolution
end Purelib.RootIsolation.Cauchy.Resolution

namespace Purelib.RootIsolation.Sturm.RootCount
end Purelib.RootIsolation.Sturm.RootCount

namespace Purelib.RootIsolation.Isolation.SafeCandidates
end Purelib.RootIsolation.Isolation.SafeCandidates

namespace Purelib.RootIsolation.Sturm
end Purelib.RootIsolation.Sturm

namespace Purelib.Polynomial.Elimination.SylvesterBezout
end Purelib.Polynomial.Elimination.SylvesterBezout

namespace Purelib.CCL.Transcendental.RootPowerBitComplexity
end Purelib.CCL.Transcendental.RootPowerBitComplexity

namespace Purelib.CCL.Transcendental.RootPowers

/-! ## Automatic sparse derivation of every rational candidate -/

end Purelib.CCL.Transcendental.RootPowers

namespace Purelib.RootIsolation.Winding
end Purelib.RootIsolation.Winding

namespace Purelib.RootIsolation.Winding.Affine
end Purelib.RootIsolation.Winding.Affine

namespace Purelib.RootIsolation.Winding.Global
end Purelib.RootIsolation.Winding.Global

namespace Purelib.RootIsolation.Winding.Homotopy
end Purelib.RootIsolation.Winding.Homotopy

namespace Purelib.RootIsolation.Winding.Polygon
end Purelib.RootIsolation.Winding.Polygon

namespace Purelib.RootIsolation.Winding.Product
end Purelib.RootIsolation.Winding.Product

namespace Purelib.Polynomial.NormalizedEliminant

end Purelib.Polynomial.NormalizedEliminant

namespace Purelib.Polynomial.NormalizedEliminant

/-! ## The two coordinate eliminants used by safe subdivision -/

end Purelib.Polynomial.NormalizedEliminant

namespace Purelib.RootIsolation.CalculationSize
end Purelib.RootIsolation.CalculationSize

namespace Purelib.RootIsolation.Sturm.IntervalSign
end Purelib.RootIsolation.Sturm.IntervalSign

namespace Purelib.RootIsolation.Sturm.Normalized
end Purelib.RootIsolation.Sturm.Normalized

namespace Purelib.Polynomial.Dense.Rational
/-- Descending dense polynomials with canonical reduced-fraction coefficients.

This is a reducible alias of the original coefficient-list representation; it carries no additional normalization
certificate for the polynomial list. -/
abbrev NormalizedPolynomial :=
  Dense.Basic.DensePolynomial Fraction.Basic.ReducedFraction

end Purelib.Polynomial.Dense.Rational

end
