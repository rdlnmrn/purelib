module

public import Purelib.Geometry.Plane.Metric.Connection
public import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.LinearAlgebra.Coordinates2.Matrix

/-! # Agreement of independent metric and connection caches at the same point -/

namespace Purelib.Geometry.Plane.Metric

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {firstMetric lastMetric : Field} {point : Point Rational}
  {firstAdmission : firstMetric.Admitted point} {lastAdmission : lastMetric.Admitted point}

namespace Field.Differential

/-- Original coefficient identities identify both retained Gram forms and first derivative banks.

Each identity is evaluated on the two original admitted metric domains.
The first jets of the corresponding quotient expressions give equality of
the retained derivative at every original coordinate index.
-/
public theorem form_first_eq_of_identities
    (firstData : Differential firstMetric point firstAdmission)
    (lastData : Differential lastMetric point lastAdmission)
    (xx : firstMetric.xx.Identity lastMetric.xx) (xy : firstMetric.xy.Identity lastMetric.xy)
    (yy : firstMetric.yy.Identity lastMetric.yy) :
    firstData.form = lastData.form ∧ ∀ direction, firstData.first.get direction = lastData.first.get direction := by
  have metric : firstMetric.formAt point = lastMetric.formAt point := by
    apply Gram.eq_of_matrix_eq
    exact Matrix.ext (xx.eval _ firstAdmission.1.1 lastAdmission.1.1)
      (xy.eval _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (xy.eval _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (yy.eval _ firstAdmission.1.2.2 lastAdmission.1.2.2)
  refine ⟨firstData.form_eq.trans (metric.trans lastData.form_eq.symm), fun direction => ?_⟩
  apply (firstData.first_original direction).trans
  apply Eq.trans _ (lastData.first_original direction).symm
  exact Matrix.ext (xx.derivative_eval direction _ firstAdmission.1.1 lastAdmission.1.1)
    (xy.derivative_eval direction _ firstAdmission.1.2.1 lastAdmission.1.2.1)
    (xy.derivative_eval direction _ firstAdmission.1.2.1 lastAdmission.1.2.1)
    (yy.derivative_eval direction _ firstAdmission.1.2.2 lastAdmission.1.2.2)

end Field.Differential

namespace Connection

variable {firstData : Field.Differential firstMetric point firstAdmission}
  {lastData : Field.Differential lastMetric point lastAdmission}

/-- Equal Gram and first jet caches determine the same Levi–Civita contraction.

The two original connections retain their own raised coefficient banks.
Torsion-freeness and metric compatibility identify their coordinate forms
before contracting them by the common velocity.
-/
private theorem along_eq_of_first
    (firstConnection : Connection firstData) (lastConnection : Connection lastData)
    (form : firstData.form = lastData.form)
    (first : ∀ direction, firstData.first.get direction = lastData.first.get direction)
    (velocity : Point Rational) :
    firstConnection.along velocity = lastConnection.along velocity := by
  let dx := formMatrix (firstConnection.coefficients.get 0) (firstConnection.coefficients.get 1) 0
  let dy := formMatrix (firstConnection.coefficients.get 0) (firstConnection.coefficients.get 1) 1
  have compatibility (direction : Fin 2) : lastData.first.get direction = Matrix.add
      (Matrix.mul (formMatrix (firstConnection.coefficients.get 0)
        (firstConnection.coefficients.get 1) direction).transpose lastData.form.matrix)
      (Matrix.mul lastData.form.matrix (formMatrix (firstConnection.coefficients.get 0)
        (firstConnection.coefficients.get 1) direction)) := by
    have actual := firstConnection.form_metric_compatibility direction
    rewrite [first direction, form] at actual
    exact actual
  have compatible := lastConnection.forms_eq_of_compatible dx dy
    (firstConnection.torsion_free 0).symm (firstConnection.torsion_free 1).symm
    (compatibility 0) (compatibility 1)
  dsimp only [along]
  rewrite [compatible.1, compatible.2]
  rfl

/-- Equal Gram and first jet caches give the same covariant derivative of the supplied field.

The original connections use the same coordinate velocity, value and
derivative. Equality of their Levi–Civita contractions supplies the
connection term.
-/
public theorem covariantDerivative_eq_of_first
    (firstConnection : Connection firstData) (lastConnection : Connection lastData)
    (form : firstData.form = lastData.form)
    (first : ∀ direction, firstData.first.get direction = lastData.first.get direction)
    (velocity value derivative : Point Rational) :
    firstConnection.covariantDerivative velocity value derivative =
      lastConnection.covariantDerivative velocity value derivative := by
  dsimp only [covariantDerivative]
  rewrite [firstConnection.along_eq_of_first lastConnection form first velocity]
  rfl

end Connection
end Purelib.Geometry.Plane.Metric
