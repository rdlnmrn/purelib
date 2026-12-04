module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Conformal
public import Purelib.Geometry.Plane.RationalForm
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Scaled forms of the original conformal connection

When the determinant density is the same original conformal coefficient,
the retained density ratio is one and its actual quotient derivative is zero.
The supplied scaled forms and partial caches therefore read the same original
connection and its variations, without constructing replacement expressions.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.Conformal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane

variable {coefficient : RationalFunction 2} {partials : Field.Expressions (Field.conformal coefficient)}
variable {connection : Expressions (Field.conformal coefficient) partials}
variable {curvature : Curvature.Expressions connection} {parameter : Rational}
variable {factor : Field.DeterminantFactor.Factorization (Field.conformal coefficient) parameter coefficient}
variable {point : Point Rational} {admitted : (Field.conformal coefficient).Admitted point}
variable {data : Field.Differential (Field.conformal coefficient) point admitted}
variable {retained : data.expressions = partials} {pointConnection : Connection data}
variable (differential : Differential connection data retained pointConnection)

/-- The density reads the first coefficient of the same supplied conformal Gram cache. -/
private theorem density : coefficient.eval (Point.environment point) = data.form.matrix.a := by
  rewrite [data.form_eq, Field.Conformal.formAt]
  rfl

/-- Each density partial reads the first entry of the same retained conformal derivative matrix. -/
private theorem density_partial (direction : Fin 2) :
    (coefficient.derivative direction).eval (Point.environment point) = (data.first.get direction).a := by
  have original := congrArg Matrix.a (data.first_original direction)
  rewrite [Field.Conformal.derivative] at original
  exact original.symm

/-- Scaling by the original conformal density preserves the supplied connection's actual first-column entry. -/
theorem forms (scaled : Scaled curvature factor) (direction : Fin 2) :
    (scaled.forms.get direction).eval (Point.environment point) = (differential.forms.get direction).c := by
  rewrite [scaled.forms_eval (differential := differential) direction, ← density,
    Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.mul_inv_cancel _ (Field.Conformal.coefficient_positive coefficient point admitted).ne',
    Fraction.Field.one_mul]
  rfl

/-- The retained scaled partial reads the same original variation when density equals the coefficient. -/
theorem derivatives (scaled : Scaled curvature factor) (direction formIndex : Fin 2) :
    ((scaled.derivatives.get direction).get formIndex).eval (Point.environment point) =
      (differential.formDerivative direction formIndex).c := by
  rewrite [scaled.derivatives_eval (differential := differential) admitted.1.1 direction formIndex,
    ← density, ← density_partial direction]
  have zero : (coefficient.derivative direction).eval (Point.environment point) *
      coefficient.eval (Point.environment point) - coefficient.eval (Point.environment point) *
        (coefficient.derivative direction).eval (Point.environment point) = 0 := by ring1
  rewrite [zero, Fraction.Field.zero_div_direct, Fraction.Field.zero_mul_direct,
    Fraction.Field.zero_add, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.mul_inv_cancel _ (Field.Conformal.coefficient_positive coefficient point admitted).ne',
    Fraction.Field.one_mul]
  rfl

include differential in
/-- The supplied scaled exterior derivative is the sum of the two original conformal slope variations. -/
theorem exterior (scaled : Scaled curvature factor) :
    scaled.exteriorCoefficient.eval (Point.environment point) =
      Connection.Conformal.slopeVariation coefficient point 0 0 +
        Connection.Conformal.slopeVariation coefficient point 1 1 := by
  rewrite [scaled.exteriorCoefficient_eq, RationalFunction.eval_sub _ _ _
    (scaled.derivatives_defined point admitted admitted.1.1 0 1)
      (scaled.derivatives_defined point admitted admitted.1.1 1 0),
    derivatives differential scaled 0 1, derivatives differential scaled 1 0,
    Connection.Conformal.forms_variation differential 0 1,
    Connection.Conformal.forms_variation differential 1 0]
  simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 from rfl),
    ite_eq_right (show (1 : Fin 2).val ≠ 0 by decide)]
  ring1

/-- The same original conformal variations equal minus the supplied Gaussian curvature times its original density. -/
theorem curvature_density (scaled : Scaled curvature factor) (pointCurvature : Curvature differential) :
    Connection.Conformal.slopeVariation coefficient point 0 0 +
        Connection.Conformal.slopeVariation coefficient point 1 1 =
      -pointCurvature.gaussian * coefficient.eval (Point.environment point) := by
  exact (exterior differential scaled).symm.trans
    ((scaled.exterior_eval admitted.1.1 pointCurvature).trans
      ((congrArg Neg.neg (scaled.curvature_eval pointCurvature)).trans (by ring1)))

include differential in
/-- The actual scaled conformal one-form is the angular contribution of the same retained covariant derivative.

The supplied pointwise connection, original rational form bank and retained
metric differential are unchanged. Its value and derivative may vary; only
the original field value must be nonzero in the coordinate pair.
-/
theorem angular_covariantDerivative (scaled : Scaled curvature factor)
    (velocity value derivative : Point Rational)
    (nonzero : (⟨value.x, value.y⟩ : Pair Rational 1) ≠ 0) :
    Turn.Differential.eta (⟨value.x, value.y⟩ : Pair Rational 1)
        ⟨(pointConnection.covariantDerivative velocity value derivative).x,
          (pointConnection.covariantDerivative velocity value derivative).y⟩ =
      Turn.Differential.eta (⟨value.x, value.y⟩ : Pair Rational 1) ⟨derivative.x, derivative.y⟩ +
        RationalForm.value scaled.forms point velocity := by
  have actual := Connection.Conformal.angular_covariantDerivative pointConnection velocity value derivative nonzero
  dsimp only [RationalForm.value]
  rewrite [forms differential scaled 0, forms differential scaled 1,
    Connection.Conformal.forms differential 0, Connection.Conformal.forms differential 1]
  simp only [-eq_self, -iff_self,
    ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
  exact actual.trans (by ring1)

end Purelib.Geometry.Plane.Metric.Connection.Scaled.Conformal
