module

import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor
import Purelib.RationalFunctions.Multivariate.Identity

/-!
# Rejection of an invalid determinant factor

The unit metric has determinant one. A positive density of one with parameter
two therefore cannot certify its determinant, even though both factors are
positive and defined everywhere.
-/

namespace TestPurelib.Geometry.MetricFactorRejection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

private def metric : Field :=
  ⟨RationalFunction.constant 1, RationalFunction.constant 0, RationalFunction.constant 1⟩

private def density : RationalFunction 2 := RationalFunction.constant 1

/-- The unit metric accepts its actual determinant factorization. -/
theorem valid_factor : Field.DeterminantFactor metric 1 density :=
  Field.DeterminantFactor.ofConstant metric 1 1 (by decide) (by decide) (by decide)

/-- The original coefficient identity rejects the claimed factor of two. -/
theorem invalid_identity :
    ¬ metric.determinant.Identity
      (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant 2)) := by
  decide

/-- The invalid identity cannot construct a determinant-factor certificate. -/
theorem invalid_factor : ¬ Field.DeterminantFactor metric 2 density := by
  intro factor
  exact invalid_identity factor.identity

end TestPurelib.Geometry.MetricFactorRejection
