module

public import Purelib.Geometry.Plane.Metric.Connection.Differential
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Data.Rat.Fraction.Field
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.RationalFunctions.Multivariate.Identity

/-!
# Actual rational curvature of the retained metric connection

The curvature matrix is the coordinate exterior derivative of the original
connection plus its matrix commutator. Actual rational coefficient derivatives
and the original cached pointwise connection supply those two terms. Gaussian
curvature pairs its second column with the first metric row and divides by the
original determinant, the squared coordinate area density.
-/

public section

namespace Purelib.Geometry.Plane.Metric

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Point.Vector (transform)
open Point.Determinant (positionDeterminant)

namespace Curvature

variable {metric : Field} {partials : Field.Expressions metric}
variable {expressions : Connection.Expressions metric partials}
variable {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
variable {connection : Connection data}

/-- Compute the original mixed-coordinate curvature matrix from the actual connection and derivative caches.

Its columns retain the transported-vector index. The sign convention is
`R(ex,ey) = partial_x Gamma_y - partial_y Gamma_x + Gamma_x Gamma_y - Gamma_y Gamma_x`.
-/
@[expose] def matrixFormula (differential : Connection.Differential expressions data retained connection) :
    Matrix Rational :=
  let dx := differential.formDerivative 0 1
  let dy := differential.formDerivative 1 0
  let first := differential.forms.get 0
  let second := differential.forms.get 1
  Matrix.add (Matrix.sub dx dy) (Matrix.sub (Matrix.mul first second) (Matrix.mul second first))

/-- Read the original metric's sectional quotient from its mixed-coordinate curvature matrix. -/
@[expose] def gaussianFormula (data : Field.Differential metric point admitted) (curvature : Matrix Rational) :
    Rational :=
  (data.form.matrix.a * curvature.b + data.form.matrix.b * curvature.d) / data.form.determinant

end Curvature

set_option genInjectivity false in
/-- The retained actual curvature matrix and Gaussian curvature of the same original admitted metric connection.

The complete connection differential remains an index of both cached values.
The matrix identity fixes the differentiated connection and commutator, while
the scalar identity uses that same matrix and the original metric determinant.
-/
structure Curvature {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials} {point : Point Rational}
    {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
    {retained : data.expressions = partials} {connection : Connection data}
    (differential : Connection.Differential expressions data retained connection) where
  /-- The actual retained mixed-coordinate curvature matrix. -/
  matrix : Matrix Rational
  /-- The matrix consumes the same connection and derivative caches. -/
  matrix_eq : matrix = Curvature.matrixFormula differential
  /-- The retained exact rational Gaussian curvature at the original admitted point. -/
  gaussian : Rational
  /-- The scalar is the sectional quotient of the same retained matrix and original metric. -/
  gaussian_eq : gaussian = Curvature.gaussianFormula data matrix

constructive_injectivity Curvature

namespace Curvature

variable {metric : Field} {partials : Field.Expressions metric}
variable {expressions : Connection.Expressions metric partials}
variable {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
variable {connection : Connection data}
variable {differential : Connection.Differential expressions data retained connection}

/-- Construct and retain the original connection's curvature matrix and its exact sectional scalar once. -/
@[expose] def ofDifferential (differential : Connection.Differential expressions data retained connection) :
    Curvature differential :=
  let matrix := matrixFormula differential
  let gaussian := gaussianFormula data matrix
  ⟨matrix, rfl, gaussian, rfl⟩

/-- The retained Gaussian curvature satisfies the original denominator-cleared sectional formula. -/
theorem gaussian_mul_determinant (curvature : Curvature differential) :
    curvature.gaussian * data.form.determinant =
      data.form.matrix.a * curvature.matrix.b + data.form.matrix.b * curvature.matrix.d := by
  rewrite [curvature.gaussian_eq]
  exact Fraction.Field.div_mul_cancel_of_ne _ _ data.determinant_ne_zero

/-- Original coefficient identities identify the Gaussian scalars of two retained metric-curvature chains.

Both metrics keep their own coefficient tables, partial-expression banks,
connections and numeric curvature caches. The three identities determine
their actual first and ordered second jets on both admitted domains.
Torsion-free metric compatibility then identifies the connection forms and
their derivatives before comparing the sectional quotients.
-/
theorem gaussian_eq_of_identities
    {firstMetric lastMetric : Field} {point : Point Rational}
    {firstAdmission : firstMetric.Admitted point} {lastAdmission : lastMetric.Admitted point}
    {firstData : Field.Differential firstMetric point firstAdmission}
    {lastData : Field.Differential lastMetric point lastAdmission}
    {firstPartials : Field.Expressions firstMetric} {lastPartials : Field.Expressions lastMetric}
    {firstExpressions : Connection.Expressions firstMetric firstPartials}
    {lastExpressions : Connection.Expressions lastMetric lastPartials}
    {firstRetained : firstData.expressions = firstPartials}
    {lastRetained : lastData.expressions = lastPartials}
    {firstConnection : Connection firstData} {lastConnection : Connection lastData}
    {firstDifferential : Connection.Differential firstExpressions firstData firstRetained firstConnection}
    {lastDifferential : Connection.Differential lastExpressions lastData lastRetained lastConnection}
    (firstCurvature : Curvature firstDifferential) (lastCurvature : Curvature lastDifferential)
    (xx : firstMetric.xx.Identity lastMetric.xx) (xy : firstMetric.xy.Identity lastMetric.xy)
    (yy : firstMetric.yy.Identity lastMetric.yy) : firstCurvature.gaussian = lastCurvature.gaussian := by
  have metric : firstMetric.formAt point = lastMetric.formAt point := by
    apply Gram.eq_of_matrix_eq
    exact Matrix.ext (xx.eval _ firstAdmission.1.1 lastAdmission.1.1)
      (xy.eval _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (xy.eval _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (yy.eval _ firstAdmission.1.2.2 lastAdmission.1.2.2)
  have form : firstData.form = lastData.form := firstData.form_eq.trans (metric.trans lastData.form_eq.symm)
  have first (direction : Fin 2) : firstData.first.get direction = lastData.first.get direction := by
    apply (firstData.first_original direction).trans
    apply Eq.trans _ (lastData.first_original direction).symm
    exact Matrix.ext (xx.derivative_eval direction _ firstAdmission.1.1 lastAdmission.1.1)
      (xy.derivative_eval direction _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (xy.derivative_eval direction _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (yy.derivative_eval direction _ firstAdmission.1.2.2 lastAdmission.1.2.2)
  have second (outer inner : Fin 2) :
      (firstData.second.get outer).get inner = (lastData.second.get outer).get inner := by
    apply (firstData.second_original outer inner).trans
    apply Eq.trans _ (lastData.second_original outer inner).symm
    exact Matrix.ext (xx.second_derivative_eval outer inner _ firstAdmission.1.1 lastAdmission.1.1)
      (xy.second_derivative_eval outer inner _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (xy.second_derivative_eval outer inner _ firstAdmission.1.2.1 lastAdmission.1.2.1)
      (yy.second_derivative_eval outer inner _ firstAdmission.1.2.2 lastAdmission.1.2.2)
  let dx := Connection.formMatrix (firstConnection.coefficients.get 0) (firstConnection.coefficients.get 1) 0
  let dy := Connection.formMatrix (firstConnection.coefficients.get 0) (firstConnection.coefficients.get 1) 1
  have compatible (direction : Fin 2) : lastData.first.get direction = Matrix.add
      (Matrix.mul (Connection.formMatrix (firstConnection.coefficients.get 0)
        (firstConnection.coefficients.get 1) direction).transpose lastData.form.matrix)
      (Matrix.mul lastData.form.matrix (Connection.formMatrix (firstConnection.coefficients.get 0)
        (firstConnection.coefficients.get 1) direction)) := by
    have actual := firstConnection.form_metric_compatibility direction
    rewrite [first direction, form] at actual
    exact actual
  have equalForms := lastConnection.forms_eq_of_compatible dx dy
    (firstConnection.torsion_free 0).symm (firstConnection.torsion_free 1).symm
    (compatible 0) (compatible 1)
  have forms (direction : Fin 2) : firstDifferential.forms.get direction =
      lastDifferential.forms.get direction := by
    have cases : direction = 0 ∨ direction = 1 := (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) direction
    rcases cases with rfl | rfl
    · exact (firstDifferential.forms_eq 0).trans
        (equalForms.1.symm.trans (lastDifferential.forms_eq 0).symm)
    · exact (firstDifferential.forms_eq 1).trans
        (equalForms.2.symm.trans (lastDifferential.forms_eq 1).symm)
  have derivatives (direction formIndex : Fin 2) : firstDifferential.formDerivative direction formIndex =
      lastDifferential.formDerivative direction formIndex := by
    have compatibility (index : Fin 2) : (lastData.second.get direction).get index = Matrix.add
        (Matrix.add (Matrix.mul (firstDifferential.formDerivative direction index).transpose lastData.form.matrix)
          (Matrix.mul (lastDifferential.forms.get index).transpose (lastData.first.get direction)))
        (Matrix.add (Matrix.mul (lastData.first.get direction) (lastDifferential.forms.get index))
          (Matrix.mul lastData.form.matrix (firstDifferential.formDerivative direction index))) := by
      have actual := (firstDifferential.metric_derivative direction index).symm
      dsimp only [Connection.Differential.metricDerivative] at actual
      rewrite [second direction index, form, first direction, forms index] at actual
      exact actual
    have torsion := firstDifferential.formDerivative_torsion direction
    have equalDerivatives := lastDifferential.formDerivatives_eq_of_compatible direction
      (firstDifferential.formDerivative direction 0) (firstDifferential.formDerivative direction 1)
      torsion.1 torsion.2 (compatibility 0) (compatibility 1)
    have cases : formIndex = 0 ∨ formIndex = 1 := (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) formIndex
    rcases cases with rfl | rfl
    · exact equalDerivatives.1.symm
    · exact equalDerivatives.2.symm
  have matrix : firstCurvature.matrix = lastCurvature.matrix := by
    rewrite [firstCurvature.matrix_eq, lastCurvature.matrix_eq]
    dsimp only [matrixFormula]
    rewrite [derivatives 0 1, derivatives 1 0, forms 0, forms 1]
    rfl
  rewrite [firstCurvature.gaussian_eq, lastCurvature.gaussian_eq]
  dsimp only [gaussianFormula]
  rewrite [form, matrix]
  rfl

/-- Actual zero first and second metric banks make the same retained connection curvature matrix zero. -/
theorem matrix_zero_of_first_second (curvature : Curvature differential)
    (first : ∀ direction, data.first.get direction = ⟨0, 0, 0, 0⟩)
    (second : ∀ outer inner, (data.second.get outer).get inner = ⟨0, 0, 0, 0⟩) :
    curvature.matrix = ⟨0, 0, 0, 0⟩ := by
  have forms (direction : Fin 2) : differential.forms.get direction = ⟨0, 0, 0, 0⟩ :=
    (differential.forms_eq direction).trans (connection.forms_zero_of_first first direction)
  rewrite [curvature.matrix_eq]
  dsimp only [matrixFormula]
  rewrite [differential.formDerivative_zero_of_first_second first second 0 1,
    differential.formDerivative_zero_of_first_second first second 1 0, forms 0, forms 1]
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.sub, Matrix.mul] <;> ring1

/-- The same retained Gaussian quotient is zero when its actual metric first and second banks vanish. -/
theorem gaussian_zero_of_first_second (curvature : Curvature differential)
    (first : ∀ direction, data.first.get direction = ⟨0, 0, 0, 0⟩)
    (second : ∀ outer inner, (data.second.get outer).get inner = ⟨0, 0, 0, 0⟩) :
    curvature.gaussian = 0 := by
  rewrite [curvature.gaussian_eq, curvature.matrix_zero_of_first_second first second]
  dsimp only [gaussianFormula]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual curvature matrix is skew with respect to the same original metric.

The original rational metric's mixed partials commute. Differentiating its
constructed metric-compatibility equations therefore cancels the two actual
connection partials against their retained connection commutator.
-/
theorem metric_skew (curvature : Curvature differential) :
    Matrix.add (Matrix.mul curvature.matrix.transpose data.form.matrix)
      (Matrix.mul data.form.matrix curvature.matrix) = ⟨0, 0, 0, 0⟩ := by
  have mixed := (differential.metric_derivative 0 1).trans
    ((data.second_commute 0 1).trans (differential.metric_derivative 1 0).symm)
  have algebra : Matrix.add (Matrix.mul curvature.matrix.transpose data.form.matrix)
      (Matrix.mul data.form.matrix curvature.matrix) =
        Matrix.sub (differential.metricDerivative 0 1) (differential.metricDerivative 1 0) := by
    rewrite [curvature.matrix_eq]
    dsimp only [matrixFormula, Connection.Differential.metricDerivative]
    rewrite [differential.metric_compatibility 0, differential.metric_compatibility 1]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.sub, Matrix.mul, Matrix.transpose] <;> ring1
  exact algebra.trans (by rewrite [mixed]; apply Matrix.ext <;> dsimp only [Matrix.sub] <;> ring1)

/-- Lowering the actual curvature matrix gives the alternating form determined by its same retained Gaussian scalar. -/
theorem lowered_eq (curvature : Curvature differential) :
    Matrix.mul data.form.matrix curvature.matrix =
      ⟨0, curvature.gaussian * data.form.determinant, -(curvature.gaussian * data.form.determinant), 0⟩ := by
  have first := congrArg Matrix.a curvature.metric_skew
  have upper := congrArg Matrix.b curvature.metric_skew
  have last := congrArg Matrix.d curvature.metric_skew
  dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] at first upper last
  rewrite [data.form.symmetric] at first last
  dsimp only [Matrix.mul]
  rewrite [data.form.symmetric]
  apply Matrix.ext
  · apply Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
    calc
      _ = curvature.matrix.a * data.form.matrix.a + curvature.matrix.c * data.form.matrix.b +
        (data.form.matrix.a * curvature.matrix.a + data.form.matrix.b * curvature.matrix.c) := by ring1
      _ = 0 := first
      _ = _ := by ring1
  · exact curvature.gaussian_mul_determinant.symm
  · calc
      _ = (curvature.matrix.a * data.form.matrix.b + curvature.matrix.c * data.form.matrix.d +
        (data.form.matrix.a * curvature.matrix.b + data.form.matrix.b * curvature.matrix.d)) -
          (data.form.matrix.a * curvature.matrix.b + data.form.matrix.b * curvature.matrix.d) := by ring1
      _ = -(data.form.matrix.a * curvature.matrix.b + data.form.matrix.b * curvature.matrix.d) := by
        rewrite [upper]
        ring1
      _ = _ := congrArg Neg.neg curvature.gaussian_mul_determinant.symm
  · apply Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
    calc
      _ = curvature.matrix.b * data.form.matrix.b + curvature.matrix.d * data.form.matrix.d +
        (data.form.matrix.b * curvature.matrix.b + data.form.matrix.d * curvature.matrix.d) := by ring1
      _ = 0 := last
      _ = _ := by ring1

private theorem quotientTimesScale (value factor denominator : Rational) (nonzero : denominator ≠ 0) :
    (value / denominator) * (factor * denominator) = value * factor := by
  calc
    _ = ((value / denominator) * denominator) * factor := by ring1
    _ = _ := congrArg (fun scalar => scalar * factor) (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero)

/-- The actual curvature matrix is determined by the same original metric and retained Gaussian scalar. -/
theorem matrix_sectional (curvature : Curvature differential) :
    curvature.matrix = Matrix.scalarScale curvature.gaussian
      ⟨data.form.matrix.b, data.form.matrix.d, -data.form.matrix.a, -data.form.matrix.b⟩ := by
  have recovered : curvature.matrix = Matrix.mul data.inverse (Matrix.mul data.form.matrix curvature.matrix) :=
    (Matrix.identity_mul curvature.matrix).symm.trans
      ((congrArg (fun matrix => Matrix.mul matrix curvature.matrix) data.inverse_mul.symm).trans
        (Matrix.mul_assoc data.inverse data.form.matrix curvature.matrix))
  rewrite [curvature.lowered_eq, data.inverse_eq] at recovered
  dsimp only [Gram.inverse, Matrix.mul] at recovered
  rewrite [data.form.symmetric] at recovered
  apply recovered.trans
  apply Matrix.ext <;> dsimp only [Matrix.scalarScale]
  all_goals
    simp only [mul_zero, zero_add, add_zero, -eq_self, -iff_self,
      show -(curvature.gaussian * data.form.determinant) =
        (-curvature.gaussian) * data.form.determinant by ring1]
    rewrite [quotientTimesScale _ _ _ data.determinant_ne_zero]
    ring1

/-- The actual coordinate curvature pairing is its Gaussian scalar times the two vectors' oriented area. -/
theorem pairing (curvature : Curvature differential) (first second : Point Rational) :
    data.form.pairing first (transform curvature.matrix second) =
      curvature.gaussian * data.form.determinant * positionDeterminant first second := by
  have firstEntry := congrArg Matrix.a curvature.lowered_eq
  have upperEntry := congrArg Matrix.b curvature.lowered_eq
  have lowerEntry := congrArg Matrix.c curvature.lowered_eq
  have lastEntry := congrArg Matrix.d curvature.lowered_eq
  dsimp only [Matrix.mul] at firstEntry upperEntry lowerEntry lastEntry
  dsimp only [Gram.pairing, transform, positionDeterminant]
  calc
    _ = (data.form.matrix.a * curvature.matrix.a + data.form.matrix.b * curvature.matrix.c) * first.x * second.x +
      (data.form.matrix.a * curvature.matrix.b + data.form.matrix.b * curvature.matrix.d) * first.x * second.y +
      (data.form.matrix.c * curvature.matrix.a + data.form.matrix.d * curvature.matrix.c) * first.y * second.x +
      (data.form.matrix.c * curvature.matrix.b + data.form.matrix.d * curvature.matrix.d) * first.y * second.y := by
        ring1
    _ = _ := by rewrite [firstEntry, upperEntry, lowerEntry, lastEntry]; ring1

/-- Apply the original alternating coordinate curvature tensor to three original vectors.

The first two vectors supply their signed coordinate area once. That factor
scales the same retained curvature matrix, whose action transports the third
original vector. No new connection or curvature evaluation is performed.
-/
@[expose] def apply (curvature : Curvature differential) (first second vector : Point Rational) : Point Rational :=
  let factor := positionDeterminant first second
  transform (Matrix.scalarScale factor curvature.matrix) vector

/-- Reversing the original two curvature directions reverses the actual transported vector. -/
theorem apply_reverse (curvature : Curvature differential) (first second vector : Point Rational) :
    curvature.apply second first vector = Point.Vector.opposite (curvature.apply first second vector) := by
  apply Point.ext <;> dsimp only [apply, transform, Matrix.scalarScale, positionDeterminant, Point.Vector.opposite] <;>
    ring1

/-- Repeating a curvature direction gives the zero vector for every original transported vector. -/
theorem apply_self (curvature : Curvature differential) (direction vector : Point Rational) :
    curvature.apply direction direction vector = ⟨0, 0⟩ := by
  apply Point.ext <;> dsimp only [apply, transform, Matrix.scalarScale, positionDeterminant] <;> ring1

/-- Adding original curvature directions adds their actual transported vectors. -/
theorem apply_add_first (curvature : Curvature differential) (first other second vector : Point Rational) :
    curvature.apply ⟨first.x + other.x, first.y + other.y⟩ second vector =
      ⟨(curvature.apply first second vector).x + (curvature.apply other second vector).x,
        (curvature.apply first second vector).y + (curvature.apply other second vector).y⟩ := by
  apply Point.ext <;> dsimp only [apply, transform, Matrix.scalarScale, positionDeterminant] <;> ring1

/-- Scaling an original curvature direction scales the same actual transported vector. -/
theorem apply_scale_first (curvature : Curvature differential) (factor : Rational)
    (first second vector : Point Rational) :
    curvature.apply ⟨factor * first.x, factor * first.y⟩ second vector =
      ⟨factor * (curvature.apply first second vector).x, factor * (curvature.apply first second vector).y⟩ := by
  apply Point.ext <;> dsimp only [apply, transform, Matrix.scalarScale, positionDeterminant] <;> ring1

/-- Adding original transported vectors adds their actual curvature images. -/
theorem apply_add_vector (curvature : Curvature differential) (first second vector other : Point Rational) :
    curvature.apply first second ⟨vector.x + other.x, vector.y + other.y⟩ =
      ⟨(curvature.apply first second vector).x + (curvature.apply first second other).x,
        (curvature.apply first second vector).y + (curvature.apply first second other).y⟩ := by
  apply Point.ext <;> dsimp only [apply, transform, Matrix.scalarScale, positionDeterminant] <;> ring1

/-- Scaling an original transported vector scales its same actual curvature image. -/
theorem apply_scale_vector (curvature : Curvature differential) (factor : Rational)
    (first second vector : Point Rational) :
    curvature.apply first second ⟨factor * vector.x, factor * vector.y⟩ =
      ⟨factor * (curvature.apply first second vector).x, factor * (curvature.apply first second vector).y⟩ := by
  apply Point.ext <;> dsimp only [apply, transform, Matrix.scalarScale, positionDeterminant] <;> ring1

/-- The actual curvature tensor pairing is the retained Gaussian scalar times the two original signed areas. -/
theorem apply_pairing (curvature : Curvature differential) (first second left right : Point Rational) :
    data.form.pairing left (curvature.apply first second right) =
      curvature.gaussian * data.form.determinant *
        positionDeterminant first second * positionDeterminant left right := by
  calc
    _ = positionDeterminant first second * data.form.pairing left (transform curvature.matrix right) := by
      dsimp only [apply, Matrix.scalarScale, transform, Gram.pairing]
      ring1
    _ = _ := by rewrite [curvature.pairing left right]; ring1

/-- The actual plane curvature tensor satisfies the sectional-curvature formula for arbitrary original vectors. -/
theorem sectional (curvature : Curvature differential) (first second : Point Rational) :
    data.form.pairing first (curvature.apply first second second) =
      curvature.gaussian * (data.form.quadrance first * data.form.quadrance second -
        data.form.pairing first second ^ 2) := by
  have area := data.form.pairing_determinant first second
  calc
    _ = curvature.gaussian * (data.form.pairing first second ^ 2 +
        data.form.determinant * positionDeterminant first second ^ 2 - data.form.pairing first second ^ 2) := by
      rewrite [curvature.apply_pairing first second first second]
      ring1
    _ = _ := by rewrite [area]; rfl

end Curvature

end Purelib.Geometry.Plane.Metric
