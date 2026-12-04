module

public import Purelib.Geometry.Plane.Metric.Connection
public import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.Ring

/-!
# Connections of constant rational Gram metrics

Actual first-partial readbacks force the retained Levi–Civita forms to
vanish for every constant positive Gram metric. The same connection then
reads ordinary directional derivatives without changing its original caches.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Constant

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {form : Gram Rational} {point : Point Rational}
  {admitted : (Field.constant form).Admitted point}
  {data : Field.Differential (Field.constant form) point admitted}

/-- The retained connection of a constant Gram metric has zero coordinate forms.

The original differential's first-bank equations identify each actual
quotient partial with zero. Connection uniqueness applies to those same
retained coefficients and the original positive metric inverse.
-/
theorem forms (connection : Connection data) (direction : Fin 2) :
    formMatrix (connection.coefficients.get 0) (connection.coefficients.get 1) direction = ⟨0, 0, 0, 0⟩ :=
  connection.forms_zero_of_first
    (fun index => (data.first_original index).trans (Field.constant_derivative form point index)) direction

/-- The original constant-metric connection vanishes along every coordinate velocity. -/
theorem along (connection : Connection data) (velocity : Point Rational) :
    connection.along velocity = ⟨0, 0, 0, 0⟩ := by
  dsimp only [Connection.along]
  rewrite [forms connection 0, forms connection 1]
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1

/-- Covariant differentiation in the same constant Gram metric reads the supplied ordinary derivative. -/
theorem covariantDerivative (connection : Connection data) (velocity value derivative : Point Rational) :
    connection.covariantDerivative velocity value derivative = derivative := by
  dsimp only [Connection.covariantDerivative]
  rewrite [along connection velocity]
  apply Point.ext <;> ring1

end Purelib.Geometry.Plane.Metric.Connection.Constant
