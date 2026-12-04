module

public import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Geometry.Plane.Metric.Gram

/-!
# The original rational Euclidean plane metric

The original Gram coefficient constructor retains the identity form and its
determinant cache. Its two actual principal minors supply positivity. This
is a metric object, independent of any chart, mesh or integration program.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat.Fraction (Rational)

/-- The original Euclidean Gram form has coefficients one, zero and one. -/
@[expose] def euclidean : Gram Rational := Gram.ofCoefficients 1 0 1

/-- Both actual principal minors of the same original Euclidean form are positive. -/
theorem euclidean_positive : euclidean.Positive := by
  constructor <;> decide

end Purelib.Geometry.Plane.Metric.Gram
