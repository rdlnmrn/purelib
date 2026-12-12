module

import Purelib.Data.Gaussian.Basic
public import Purelib.Polynomial.Dense.Basic

public import Purelib.Data.Gaussian.Field

open Purelib.Data

open Purelib.Polynomial

/-!
# Dense polynomials over canonical Gaussian rationals

Reducible aliases and basic polynomial constructors specializing
`Purelib.Polynomial.Dense.Basic.DensePolynomial` to canonical Gaussian
rationals.
-/

@[expose] public section

namespace Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients
/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev CoefficientPolynomial :=
  Dense.Basic.DensePolynomial Gaussian.Basic.Canonical

end Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients

namespace Purelib.CCL.Progressive.PolynomialRoots
end Purelib.CCL.Progressive.PolynomialRoots

namespace Purelib.CCL.Progressive.PowerMonodromy
end Purelib.CCL.Progressive.PowerMonodromy

namespace Purelib.Polynomial.Dense.Gaussian.Basic.ExactPolynomialLoops

/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev GaussianPolynomial :=
  CanonicalCoefficients.CoefficientPolynomial

end Purelib.Polynomial.Dense.Gaussian.Basic.ExactPolynomialLoops

namespace Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendreConnectors

/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev GaussianPolynomial :=
  CanonicalCoefficients.CoefficientPolynomial
end Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendreConnectors

namespace Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendreFrame

/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev GaussianPolynomial :=
  CanonicalCoefficients.CoefficientPolynomial
end Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendreFrame

namespace Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendreOneLoop

/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev GaussianPolynomial :=
  CanonicalCoefficients.CoefficientPolynomial
end Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendreOneLoop

namespace Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendrePreparedData
/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev GaussianPolynomial :=
  CanonicalCoefficients.CoefficientPolynomial
end Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendrePreparedData

namespace Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendrePreparedPeriods

/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev GaussianPolynomial :=
  CanonicalCoefficients.CoefficientPolynomial
end Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendrePreparedPeriods

namespace Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendreSegment

/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev GaussianPolynomial :=
  CanonicalCoefficients.CoefficientPolynomial
end Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendreSegment

namespace Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendreZeroLoop

/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev GaussianPolynomial :=
  CanonicalCoefficients.CoefficientPolynomial
end Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitLegendreZeroLoop

namespace Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitQuarticPreparedHorizontalCells

/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev
  HorizontalGaussianPolynomial :=
  CanonicalCoefficients.CoefficientPolynomial

end Purelib.Polynomial.Dense.Gaussian.Basic.ExplicitQuarticPreparedHorizontalCells

namespace Purelib.Polynomial.Dense.Gaussian.Basic.GaussianCanonical
/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev CoefficientPolynomial := Dense.Basic.DensePolynomial
  Gaussian.Basic.Canonical
end Purelib.Polynomial.Dense.Gaussian.Basic.GaussianCanonical

namespace Purelib.Polynomial.Dense.Gaussian.Basic
/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev GaussianPolynomial :=
  Dense.Basic.DensePolynomial Gaussian.Basic.Canonical

end Purelib.Polynomial.Dense.Gaussian.Basic

namespace Purelib.Polynomial.Dense.Gaussian.Basic.PolynomialBraid

/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev GaussianPolynomial :=
  CanonicalCoefficients.CoefficientPolynomial

end Purelib.Polynomial.Dense.Gaussian.Basic.PolynomialBraid

namespace Purelib.CCL.Adapters.General

end Purelib.CCL.Adapters.General

namespace Purelib.CCL.Adapters.Polynomial
end Purelib.CCL.Adapters.Polynomial

namespace Purelib.CCL.Adapters.ProjectiveRationalEvaluation
end Purelib.CCL.Adapters.ProjectiveRationalEvaluation

namespace Purelib.CCL.Adapters.Rational

end Purelib.CCL.Adapters.Rational

namespace Purelib.Roots.Sturm.CoordinateTaylor
end Purelib.Roots.Sturm.CoordinateTaylor

namespace Purelib.Polynomial.DerivativeSeparation
end Purelib.Polynomial.DerivativeSeparation

namespace Purelib.Polynomial.Squarefree.Evaluation
end Purelib.Polynomial.Squarefree.Evaluation

namespace Purelib.Polynomial.Irreducible

end Purelib.Polynomial.Irreducible

namespace Purelib.CCL.Progressive.Monodromy
end Purelib.CCL.Progressive.Monodromy

namespace Purelib.Curves.Hyperelliptic.Curves.AlgebraicDifferentials

end Purelib.Curves.Hyperelliptic.Curves.AlgebraicDifferentials

namespace Purelib.Curves.Hyperelliptic.Periods.LegendrePeriodJets

end Purelib.Curves.Hyperelliptic.Periods.LegendrePeriodJets

namespace Purelib.Curves.Hyperelliptic.Integration.LegendrePicardFuchs
end Purelib.Curves.Hyperelliptic.Integration.LegendrePicardFuchs

namespace Purelib.CCL.Progressive.PolynomialRootRelation

end Purelib.CCL.Progressive.PolynomialRootRelation

namespace Purelib.Polynomial.SeparatedVariables
end Purelib.Polynomial.SeparatedVariables

namespace Purelib.Polynomial.SeparatedVariables
end Purelib.Polynomial.SeparatedVariables

namespace Purelib.Polynomial.Elimination.SylvesterBezout
end Purelib.Polynomial.Elimination.SylvesterBezout

namespace Purelib.Polynomial.Elimination.SylvesterBezout
end Purelib.Polynomial.Elimination.SylvesterBezout

namespace Purelib.CCL.Transcendental.RootPowers
end Purelib.CCL.Transcendental.RootPowers

namespace Purelib.Roots.Winding.Polygon
end Purelib.Roots.Winding.Polygon

namespace Purelib.Polynomial.Dense.Gaussian.Basic

/-! ## The displayed Legendre value/derivative specifications -/

/-- The constant-one Gaussian polynomial with coefficient list `[1]`. -/
def constantOnePolynomial : (Dense.Basic.DensePolynomial
  Gaussian.Basic.Canonical) := ⟨[1]⟩

end Purelib.Polynomial.Dense.Gaussian.Basic

namespace Purelib.Polynomial.Dense.Gaussian.Basic

/-- The affine coordinate polynomial. -/
def coordinatePolynomial : (Dense.Basic.DensePolynomial
  Gaussian.Basic.Canonical) := ⟨[1, 0]⟩
end Purelib.Polynomial.Dense.Gaussian.Basic

namespace Purelib.Polynomial.Dense.Gaussian.Basic

/-- Remove only the finitely displayed leading zero coefficients. -/
def normalize (polynomial : GaussianCanonical.CoefficientPolynomial)
  : (Dense.Basic.DensePolynomial Gaussian.Basic.Canonical) := polynomial.normalize
end Purelib.Polynomial.Dense.Gaussian.Basic

namespace Purelib.Polynomial.Dense.Gaussian.Basic

/-- Removing displayed leading zero coefficients twice is the same as removing them once. -/
theorem normalize_idempotent (polynomial :
  GaussianCanonical.CoefficientPolynomial) :
    normalize (normalize polynomial) = normalize
      polynomial :=
  Dense.Basic.DensePolynomial.normalize_normalize polynomial
end Purelib.Polynomial.Dense.Gaussian.Basic

namespace Purelib.Polynomial.NormalizedEliminant
end Purelib.Polynomial.NormalizedEliminant

namespace Purelib.Polynomial.Dense.Gaussian
/-- Dense polynomials over canonical Gaussian rationals, with descending coefficient lists. -/
abbrev NormalizedPolynomial :=
  Dense.Basic.DensePolynomial Gaussian.Basic.Number
end Purelib.Polynomial.Dense.Gaussian

end
