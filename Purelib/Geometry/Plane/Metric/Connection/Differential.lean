module

public import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Actual coordinate derivatives of the retained rational connection

The original raised rational coefficient expressions supply their actual
coordinate partials. The retained pointwise jet computes each connection derivative and agrees
with the original retained rational derivative.
The metric, point, coefficient bank and connection remain the original owners.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

set_option genInjectivity false in
/-- Retained coordinate connection matrices and the actual derivatives of their original rational coefficients.

The original metric point and its retained metric partial bank index every
reading. The bank identity links the rational coefficient expressions to the
same constructed Levi–Civita connection whose caches supply the form matrices.
-/
structure Differential {metric : Field} {partials : Field.Expressions metric}
    (expressions : Expressions metric partials) {point : Point Rational} {admitted : metric.Admitted point}
    (data : Field.Differential metric point admitted) (retained : data.expressions = partials)
    (connection : Connection data) where
  /-- The two coordinate connection matrices, consuming the actual connection coefficient cache. -/
  forms : Data.Vector (Matrix Rational) 2
  /-- Each form reads the original ordered coefficient row of that same connection. -/
  forms_eq : ∀ direction, forms.get direction =
    formMatrix (connection.coefficients.get 0) (connection.coefficients.get 1) direction
  /-- All four actual coordinate derivative matrices of the raised rational coefficient fields. -/
  derivatives : Data.Vector (Data.Vector (Matrix Rational) 2) 2
  /-- Every derivative reading agrees with its actual retained rational partial expression. -/
  derivatives_eq : ∀ direction component,
    (derivatives.get direction).get component =
      ((expressions.derivatives.get direction).get component).coefficientMatrix point

constructive_injectivity Differential

namespace Differential

variable {metric : Field} {partials : Field.Expressions metric}
variable {expressions : Expressions metric partials} {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
variable {connection : Connection data}

/-- Compute the coordinate forms and their partials from the original pointwise metric jet.

The same connection cache supplies the forms and coefficient variations.
The variation law identifies each matrix with the corresponding original
symbolic rational derivative at this point. -/
@[expose] def ofConnection (expressions : Expressions metric partials)
    (data : Field.Differential metric point admitted) (retained : data.expressions = partials)
    (connection : Connection data) : Differential expressions data retained connection :=
  let first := connection.coefficients.get 0
  let second := connection.coefficients.get 1
  let forms := vectorOfFn (formMatrix first second)
  let row := fun direction => vectorOfFn (connection.derivativeFormula direction)
  let derivatives := vectorOfFn row
  ⟨forms, fun direction => vectorOfFn_apply _ direction,
    derivatives, fun direction component => by
      rw [show derivatives.get direction = row direction from vectorOfFn_apply _ _]
      rw [show (row direction).get component = connection.derivativeFormula direction component from
        vectorOfFn_apply _ _]
      have variation :=
        expressions.coefficients_derivative_eval point admitted data retained connection direction component
      exact variation.symm.trans
        (congrArg (fun field => field.coefficientMatrix point) (expressions.derivatives_eq direction component).symm)⟩

/-- The retained derivative is the actual original rational coefficient field's coordinate partial. -/
theorem derivative_original (differential : Differential expressions data retained connection)
    (direction component : Fin 2) : (differential.derivatives.get direction).get component =
      (expressions.coefficients.get component).derivative point direction :=
  (differential.derivatives_eq direction component).trans
    (congrArg (fun field => field.coefficientMatrix point) (expressions.derivatives_eq direction component))

/-- The actual retained coordinate derivative reads the constructed variation of the same pointwise connection. -/
theorem derivative_eq (differential : Differential expressions data retained connection)
    (direction component : Fin 2) :
    (differential.derivatives.get direction).get component = connection.derivativeFormula direction component :=
  (differential.derivative_original direction component).trans
    (expressions.coefficients_derivative_eval point admitted data retained connection direction component)

private theorem combineVariation (a b da db c d e f dc dd de df keepFirst keepSecond : Rational)
    (first second firstDerivative secondDerivative : Matrix Rational)
    (firstInverse : a * c + b * e = keepFirst) (secondInverse : a * d + b * f = keepSecond)
    (firstVariation : a * dc + b * de + da * c + db * e = 0)
    (secondVariation : a * dd + b * df + da * d + db * f = 0) :
    Matrix.add
      (Matrix.add
        (Matrix.scalarScale a (Matrix.add
          (Matrix.add (Matrix.scalarScale dc first) (Matrix.scalarScale c firstDerivative))
          (Matrix.add (Matrix.scalarScale dd second) (Matrix.scalarScale d secondDerivative))))
        (Matrix.scalarScale b (Matrix.add
          (Matrix.add (Matrix.scalarScale de first) (Matrix.scalarScale e firstDerivative))
          (Matrix.add (Matrix.scalarScale df second) (Matrix.scalarScale f secondDerivative)))))
      (Matrix.add
        (Matrix.scalarScale da (Matrix.add (Matrix.scalarScale c first) (Matrix.scalarScale d second)))
        (Matrix.scalarScale db (Matrix.add (Matrix.scalarScale e first) (Matrix.scalarScale f second)))) =
      Matrix.add (Matrix.scalarScale keepFirst firstDerivative) (Matrix.scalarScale keepSecond secondDerivative) := by
  have scalar (left right leftDerivative rightDerivative : Rational) :
      a * ((dc * left + c * leftDerivative) + (dd * right + d * rightDerivative)) +
        b * ((de * left + e * leftDerivative) + (df * right + f * rightDerivative)) +
        (da * (c * left + d * right) + db * (e * left + f * right)) =
          keepFirst * leftDerivative + keepSecond * rightDerivative := by
    calc
      _ = (a * dc + b * de + da * c + db * e) * left +
          (a * dd + b * df + da * d + db * f) * right +
          (a * c + b * e) * leftDerivative + (a * d + b * f) * rightDerivative := by ring1
      _ = _ := by rewrite [firstVariation, secondVariation, firstInverse, secondInverse]; ring1
  exact Matrix.ext (scalar first.a second.a firstDerivative.a secondDerivative.a)
    (scalar first.b second.b firstDerivative.b secondDerivative.b)
    (scalar first.c second.c firstDerivative.c secondDerivative.c)
    (scalar first.d second.d firstDerivative.d secondDerivative.d)

/-- The actual raised coefficient variation lowers to the original first-kind variation with its metric product term. -/
theorem lowered_derivative_first (differential : Differential expressions data retained connection)
    (direction : Fin 2) :
    Matrix.add
      (Matrix.add (Matrix.scalarScale data.form.matrix.a ((differential.derivatives.get direction).get 0))
        (Matrix.scalarScale data.form.matrix.b ((differential.derivatives.get direction).get 1)))
      (Matrix.add (Matrix.scalarScale (data.first.get direction).a (connection.coefficients.get 0))
        (Matrix.scalarScale (data.first.get direction).b (connection.coefficients.get 1))) =
      Connection.firstKindDerivative data direction 0 := by
  have inverse := data.mul_inverse
  have variation := data.mul_inverse_derivative direction
  have firstInverse := congrArg Matrix.a inverse
  have secondInverse := congrArg Matrix.b inverse
  have firstVariation := congrArg Matrix.a variation
  have secondVariation := congrArg Matrix.b variation
  dsimp only [Matrix.mul, Matrix.identity] at firstInverse secondInverse
  dsimp only [Matrix.mul, Matrix.add] at firstVariation secondVariation
  have firstVariation' : data.form.matrix.a * (data.inverseDerivative direction).a +
      data.form.matrix.b * (data.inverseDerivative direction).c +
      (data.first.get direction).a * data.inverse.a + (data.first.get direction).b * data.inverse.c = 0 :=
    (by ring1 : _ = _).trans firstVariation
  have secondVariation' : data.form.matrix.a * (data.inverseDerivative direction).b +
      data.form.matrix.b * (data.inverseDerivative direction).d +
      (data.first.get direction).a * data.inverse.b + (data.first.get direction).b * data.inverse.d = 0 :=
    (by ring1 : _ = _).trans secondVariation
  rewrite [differential.derivative_eq direction 0, differential.derivative_eq direction 1,
    connection.coefficients_eq 0, connection.coefficients_eq 1]
  dsimp only [Connection.derivativeFormula, Connection.raise]
  have result := combineVariation data.form.matrix.a data.form.matrix.b
    (data.first.get direction).a (data.first.get direction).b
    data.inverse.a data.inverse.b data.inverse.c data.inverse.d
    (data.inverseDerivative direction).a (data.inverseDerivative direction).b
    (data.inverseDerivative direction).c (data.inverseDerivative direction).d 1 0
    (connection.lowered.get 0) (connection.lowered.get 1)
    (Connection.firstKindDerivative data direction 0) (Connection.firstKindDerivative data direction 1)
    firstInverse secondInverse firstVariation' secondVariation'
  exact result.trans (by apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1)

/-- The second lowered coefficient variation reads the same actual first-kind and metric product terms. -/
theorem lowered_derivative_second (differential : Differential expressions data retained connection)
    (direction : Fin 2) :
    Matrix.add
      (Matrix.add (Matrix.scalarScale data.form.matrix.b ((differential.derivatives.get direction).get 0))
        (Matrix.scalarScale data.form.matrix.d ((differential.derivatives.get direction).get 1)))
      (Matrix.add (Matrix.scalarScale (data.first.get direction).b (connection.coefficients.get 0))
        (Matrix.scalarScale (data.first.get direction).d (connection.coefficients.get 1))) =
      Connection.firstKindDerivative data direction 1 := by
  have inverse := data.mul_inverse
  have variation := data.mul_inverse_derivative direction
  have firstInverse := congrArg Matrix.c inverse
  have secondInverse := congrArg Matrix.d inverse
  have firstVariation := congrArg Matrix.c variation
  have secondVariation := congrArg Matrix.d variation
  dsimp only [Matrix.mul, Matrix.identity] at firstInverse secondInverse
  dsimp only [Matrix.mul, Matrix.add] at firstVariation secondVariation
  rewrite [data.form.symmetric] at firstInverse secondInverse
  rewrite [data.form.symmetric, data.first_symmetric direction] at firstVariation secondVariation
  have firstVariation' : data.form.matrix.b * (data.inverseDerivative direction).a +
      data.form.matrix.d * (data.inverseDerivative direction).c +
      (data.first.get direction).b * data.inverse.a + (data.first.get direction).d * data.inverse.c = 0 :=
    (by ring1 : _ = _).trans firstVariation
  have secondVariation' : data.form.matrix.b * (data.inverseDerivative direction).b +
      data.form.matrix.d * (data.inverseDerivative direction).d +
      (data.first.get direction).b * data.inverse.b + (data.first.get direction).d * data.inverse.d = 0 :=
    (by ring1 : _ = _).trans secondVariation
  rewrite [differential.derivative_eq direction 0, differential.derivative_eq direction 1,
    connection.coefficients_eq 0, connection.coefficients_eq 1]
  dsimp only [Connection.derivativeFormula, Connection.raise]
  have result := combineVariation data.form.matrix.b data.form.matrix.d
    (data.first.get direction).b (data.first.get direction).d
    data.inverse.a data.inverse.b data.inverse.c data.inverse.d
    (data.inverseDerivative direction).a (data.inverseDerivative direction).b
    (data.inverseDerivative direction).c (data.inverseDerivative direction).d 0 1
    (connection.lowered.get 0) (connection.lowered.get 1)
    (Connection.firstKindDerivative data direction 0) (Connection.firstKindDerivative data direction 1)
    firstInverse secondInverse firstVariation' secondVariation'
  exact result.trans (by apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1)

/-- Each actual raised coefficient derivative preserves torsion symmetry in its original two lower indices. -/
theorem derivative_symmetric (differential : Differential expressions data retained connection)
    (direction component : Fin 2) :
    ((differential.derivatives.get direction).get component).c =
      ((differential.derivatives.get direction).get component).b := by
  rewrite [differential.derivative_original]
  rfl

/-- Read one coordinate partial of an original connection form from its retained derivative matrices. -/
@[expose] def formDerivative (differential : Differential expressions data retained connection)
    (direction formIndex : Fin 2) : Matrix Rational :=
  let first := (differential.derivatives.get direction).get 0
  let second := (differential.derivatives.get direction).get 1
  formMatrix first second formIndex

/-- Each original first metric partial is the matrix contraction of the same retained connection form. -/
theorem metric_compatibility (differential : Differential expressions data retained connection)
    (formIndex : Fin 2) :
    data.first.get formIndex = Matrix.add
      (Matrix.mul (differential.forms.get formIndex).transpose data.form.matrix)
      (Matrix.mul data.form.matrix (differential.forms.get formIndex))  := by
  rewrite [differential.forms_eq]
  exact connection.form_metric_compatibility formIndex

/-- Differentiate the two connection contractions with the original metric using their actual cached product terms. -/
@[expose] def metricDerivative (differential : Differential expressions data retained connection)
    (direction formIndex : Fin 2) : Matrix Rational :=
  let form := differential.forms.get formIndex
  let derivative := differential.formDerivative direction formIndex
  let first := data.first.get direction
  Matrix.add
    (Matrix.add (Matrix.mul derivative.transpose data.form.matrix) (Matrix.mul form.transpose first))
    (Matrix.add (Matrix.mul first form) (Matrix.mul data.form.matrix derivative))

/-- The differentiated connection contractions equal the original retained metric's actual second partial.

The constructed inverse variation cancels the metric product variation when
lowering each actual coefficient partial. The differentiated Koszul half-sums
then recover all four entries of the same original metric second-partial cache.
-/
theorem metric_derivative (differential : Differential expressions data retained connection)
    (direction formIndex : Fin 2) :
    differential.metricDerivative direction formIndex = (data.second.get direction).get formIndex := by
  have firstA := congrArg Matrix.a (differential.lowered_derivative_first direction)
  have firstB := congrArg Matrix.b (differential.lowered_derivative_first direction)
  have firstD := congrArg Matrix.d (differential.lowered_derivative_first direction)
  have secondA := congrArg Matrix.a (differential.lowered_derivative_second direction)
  have secondB := congrArg Matrix.b (differential.lowered_derivative_second direction)
  have secondD := congrArg Matrix.d (differential.lowered_derivative_second direction)
  dsimp only [Matrix.add, Matrix.scalarScale, Connection.firstKindDerivative] at firstA firstB firstD
  dsimp only [Matrix.add, Matrix.scalarScale, Connection.firstKindDerivative] at secondA secondB secondD
  simp only [ite_eq_left (show (0 : Fin 2).val = 0 by rfl),
    ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)] at firstA firstB firstD secondA secondB secondD
  by_cases firstIndex : formIndex.val = 0
  · have index : formIndex = 0 := Fin.ext firstIndex
    rewrite [index]
    dsimp only [metricDerivative, formDerivative]
    rewrite [differential.forms_eq]
    dsimp only [Connection.formMatrix]
    simp only [ite_eq_left (show (0 : Fin 2).val = 0 by rfl)]
    dsimp only [Matrix.add, Matrix.mul, Matrix.transpose]
    rewrite [data.form.symmetric, data.first_symmetric direction]
    apply Matrix.ext
    · calc
        _ = 2 * ((data.form.matrix.a * ((differential.derivatives.get direction).get 0).a +
          data.form.matrix.b * ((differential.derivatives.get direction).get 1).a) +
          ((data.first.get direction).a * (connection.coefficients.get 0).a +
          (data.first.get direction).b * (connection.coefficients.get 1).a)) := by ring1
        _ = _ := by rewrite [firstA]; exact Fraction.Compatibility.twice_half _
    · calc
        _ = ((data.form.matrix.b * ((differential.derivatives.get direction).get 0).a +
          data.form.matrix.d * ((differential.derivatives.get direction).get 1).a) +
          ((data.first.get direction).b * (connection.coefficients.get 0).a +
          (data.first.get direction).d * (connection.coefficients.get 1).a)) +
          ((data.form.matrix.a * ((differential.derivatives.get direction).get 0).b +
          data.form.matrix.b * ((differential.derivatives.get direction).get 1).b) +
          ((data.first.get direction).a * (connection.coefficients.get 0).b +
          (data.first.get direction).b * (connection.coefficients.get 1).b)) := by ring1
        _ = _ := by rewrite [secondA, firstB]; exact Fraction.Compatibility.complementary_halves _ _
    · rewrite [data.second_symmetric direction 0]
      calc
        _ = ((data.form.matrix.b * ((differential.derivatives.get direction).get 0).a +
          data.form.matrix.d * ((differential.derivatives.get direction).get 1).a) +
          ((data.first.get direction).b * (connection.coefficients.get 0).a +
          (data.first.get direction).d * (connection.coefficients.get 1).a)) +
          ((data.form.matrix.a * ((differential.derivatives.get direction).get 0).b +
          data.form.matrix.b * ((differential.derivatives.get direction).get 1).b) +
          ((data.first.get direction).a * (connection.coefficients.get 0).b +
          (data.first.get direction).b * (connection.coefficients.get 1).b)) := by ring1
        _ = _ := by rewrite [secondA, firstB]; exact Fraction.Compatibility.complementary_halves _ _
    · calc
        _ = 2 * ((data.form.matrix.b * ((differential.derivatives.get direction).get 0).b +
          data.form.matrix.d * ((differential.derivatives.get direction).get 1).b) +
          ((data.first.get direction).b * (connection.coefficients.get 0).b +
          (data.first.get direction).d * (connection.coefficients.get 1).b)) := by ring1
        _ = _ := by rewrite [secondB]; exact Fraction.Compatibility.twice_half _
  · have value : formIndex.val = 1 := by omega0
    have index : formIndex = 1 := Fin.ext value
    rewrite [index]
    dsimp only [metricDerivative, formDerivative]
    rewrite [differential.forms_eq]
    dsimp only [Connection.formMatrix]
    simp only [ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)]
    dsimp only [Matrix.add, Matrix.mul, Matrix.transpose]
    rewrite [data.form.symmetric, data.first_symmetric direction,
      connection.torsion_free 0, connection.torsion_free 1,
      differential.derivative_symmetric direction 0, differential.derivative_symmetric direction 1]
    apply Matrix.ext
    · calc
        _ = 2 * ((data.form.matrix.a * ((differential.derivatives.get direction).get 0).b +
          data.form.matrix.b * ((differential.derivatives.get direction).get 1).b) +
          ((data.first.get direction).a * (connection.coefficients.get 0).b +
          (data.first.get direction).b * (connection.coefficients.get 1).b)) := by ring1
        _ = _ := by rewrite [firstB]; exact Fraction.Compatibility.twice_half _
    · calc
        _ = ((data.form.matrix.a * ((differential.derivatives.get direction).get 0).d +
          data.form.matrix.b * ((differential.derivatives.get direction).get 1).d) +
          ((data.first.get direction).a * (connection.coefficients.get 0).d +
          (data.first.get direction).b * (connection.coefficients.get 1).d)) +
          ((data.form.matrix.b * ((differential.derivatives.get direction).get 0).b +
          data.form.matrix.d * ((differential.derivatives.get direction).get 1).b) +
          ((data.first.get direction).b * (connection.coefficients.get 0).b +
          (data.first.get direction).d * (connection.coefficients.get 1).b)) := by ring1
        _ = _ := by rewrite [firstD, secondB]; exact Fraction.Compatibility.complementary_halves _ _
    · rewrite [data.second_symmetric direction 1]
      calc
        _ = ((data.form.matrix.a * ((differential.derivatives.get direction).get 0).d +
          data.form.matrix.b * ((differential.derivatives.get direction).get 1).d) +
          ((data.first.get direction).a * (connection.coefficients.get 0).d +
          (data.first.get direction).b * (connection.coefficients.get 1).d)) +
          ((data.form.matrix.b * ((differential.derivatives.get direction).get 0).b +
          data.form.matrix.d * ((differential.derivatives.get direction).get 1).b) +
          ((data.first.get direction).b * (connection.coefficients.get 0).b +
          (data.first.get direction).d * (connection.coefficients.get 1).b)) := by ring1
        _ = _ := by rewrite [firstD, secondB]; exact Fraction.Compatibility.complementary_halves _ _
    · calc
        _ = 2 * ((data.form.matrix.b * ((differential.derivatives.get direction).get 0).d +
          data.form.matrix.d * ((differential.derivatives.get direction).get 1).d) +
          ((data.first.get direction).b * (connection.coefficients.get 0).d +
          (data.first.get direction).d * (connection.coefficients.get 1).d)) := by ring1
        _ = _ := by rewrite [secondD]; exact Fraction.Compatibility.twice_half _

/-- Both actual coordinate form derivatives retain torsion in their same original ordered coefficient bank. -/
theorem formDerivative_torsion (differential : Differential expressions data retained connection) (direction : Fin 2) :
    (differential.formDerivative direction 0).b = (differential.formDerivative direction 1).a ∧
      (differential.formDerivative direction 0).d = (differential.formDerivative direction 1).c := by
  constructor
  · change ((differential.derivatives.get direction).get 0).b =
      ((differential.derivatives.get direction).get 0).c
    exact (differential.derivative_symmetric direction 0).symm
  · change ((differential.derivatives.get direction).get 1).b =
      ((differential.derivatives.get direction).get 1).c
    exact (differential.derivative_symmetric direction 1).symm

/-- Cancel the same two actual metric product variations from a differentiated contraction equality. -/
private theorem cancelMetricVariation (metric first form actual candidate : Matrix Rational)
    (equality : Matrix.add
        (Matrix.add (Matrix.mul actual.transpose metric) (Matrix.mul form.transpose first))
        (Matrix.add (Matrix.mul first form) (Matrix.mul metric actual)) =
      Matrix.add
        (Matrix.add (Matrix.mul candidate.transpose metric) (Matrix.mul form.transpose first))
        (Matrix.add (Matrix.mul first form) (Matrix.mul metric candidate))) :
    Matrix.add (Matrix.mul actual.transpose metric) (Matrix.mul metric actual) =
      Matrix.add (Matrix.mul candidate.transpose metric) (Matrix.mul metric candidate) := by
  have scalar (left first second right otherLeft otherRight : Rational)
      (equal : left + first + (second + right) = otherLeft + first + (second + otherRight)) :
      left + right = otherLeft + otherRight := by
    calc
      _ = (left + first + (second + right)) - first - second := by ring1
      _ = (otherLeft + first + (second + otherRight)) - first - second :=
        congrArg (fun value : Rational => value - first - second) equal
      _ = _ := by ring1
  exact Matrix.ext (scalar _ _ _ _ _ _ (congrArg Matrix.a equality))
    (scalar _ _ _ _ _ _ (congrArg Matrix.b equality))
    (scalar _ _ _ _ _ _ (congrArg Matrix.c equality))
    (scalar _ _ _ _ _ _ (congrArg Matrix.d equality))

/-- Torsion and actual differentiated metric compatibility determine the same original two form derivatives.

Both candidates remain explicit input matrices. The original retained
second metric bank and actual connection forms determine their common
metric contractions. The same original metric inverse then identifies
these candidates with the actual retained rational coefficient derivatives.
-/
theorem formDerivatives_eq_of_compatible (differential : Differential expressions data retained connection)
    (direction : Fin 2) (first second : Matrix Rational)
    (torsionFirst : first.b = second.a) (torsionSecond : first.d = second.c)
    (compatibleFirst : (data.second.get direction).get 0 = Matrix.add
      (Matrix.add (Matrix.mul first.transpose data.form.matrix)
        (Matrix.mul (differential.forms.get 0).transpose (data.first.get direction)))
      (Matrix.add (Matrix.mul (data.first.get direction) (differential.forms.get 0))
        (Matrix.mul data.form.matrix first)))
    (compatibleSecond : (data.second.get direction).get 1 = Matrix.add
      (Matrix.add (Matrix.mul second.transpose data.form.matrix)
        (Matrix.mul (differential.forms.get 1).transpose (data.first.get direction)))
      (Matrix.add (Matrix.mul (data.first.get direction) (differential.forms.get 1))
        (Matrix.mul data.form.matrix second))) :
    differential.formDerivative direction 0 = first ∧ differential.formDerivative direction 1 = second := by
  have firstContraction := cancelMetricVariation data.form.matrix (data.first.get direction)
    (differential.forms.get 0) (differential.formDerivative direction 0) first
    ((differential.metric_derivative direction 0).trans compatibleFirst)
  have secondContraction := cancelMetricVariation data.form.matrix (data.first.get direction)
    (differential.forms.get 1) (differential.formDerivative direction 1) second
    ((differential.metric_derivative direction 1).trans compatibleSecond)
  have torsion := differential.formDerivative_torsion direction
  exact forms_eq_of_contractions data _ _ _ _ torsion.1 torsion.2 torsionFirst torsionSecond
    firstContraction secondContraction

/-- Zero actual metric first and second banks give zero derivatives of the same original connection forms.

The zero candidate satisfies torsion and differentiated metric
compatibility using the supplied original jet readbacks. The retained
inverse then identifies it with the actual rational coefficient partials. -/
theorem formDerivative_zero_of_first_second (differential : Differential expressions data retained connection)
    (first : ∀ direction, data.first.get direction = ⟨0, 0, 0, 0⟩)
    (second : ∀ outer inner, (data.second.get outer).get inner = ⟨0, 0, 0, 0⟩)
    (direction formIndex : Fin 2) : differential.formDerivative direction formIndex = ⟨0, 0, 0, 0⟩ := by
  have compatible (index : Fin 2) : (data.second.get direction).get index = Matrix.add
      (Matrix.add (Matrix.mul (⟨0, 0, 0, 0⟩ : Matrix Rational).transpose data.form.matrix)
        (Matrix.mul (differential.forms.get index).transpose (data.first.get direction)))
      (Matrix.add (Matrix.mul (data.first.get direction) (differential.forms.get index))
        (Matrix.mul data.form.matrix ⟨0, 0, 0, 0⟩)) := by
    rewrite [second direction index, first direction]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] <;> ring1
  have same := differential.formDerivatives_eq_of_compatible direction ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ rfl rfl
    (compatible 0) (compatible 1)
  have positions : formIndex = 0 ∨ formIndex = 1 :=
    (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) formIndex
  rcases positions with zero | one
  · cases zero
    exact same.1
  · cases one
    exact same.2

end Differential

set_option genInjectivity false in
/-- The original metric, connection and differentiated connection retained without computing curvature.

The record keeps the original metric point and its actual partial-bank
identity, followed by the connection and differentiated connection built
from that same point. It copies no coefficient matrices and introduces no
replacement metric or connection owner.
-/
structure Values {metric : Field} {partials : Field.Expressions metric}
    (expressions : Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) where
  /-- The same retained original metric point. -/
  data : Field.Differential metric point admitted
  /-- The retained original metric point uses the same supplied partial bank. -/
  retained : data.expressions = partials
  /-- The original connection of that same retained metric point. -/
  connection : Connection data
  /-- The original differentiated connection with its same retained parents. -/
  differential : Differential expressions data retained connection

namespace Values

variable {metric : Field} {partials : Field.Expressions metric}
variable {expressions : Expressions metric partials} {point : Point Rational} {admitted : metric.Admitted point}

/-- Adopt the complete supplied original connection chain without rebuilding any numeric object. -/
@[expose] def ofDifferential {data : Field.Differential metric point admitted}
    {retained : data.expressions = partials} {connection : Connection data}
    (differential : Differential expressions data retained connection) : Values expressions point admitted :=
  ⟨data, retained, connection, differential⟩

/-- Complete the connection chain once from the supplied original metric point. -/
@[expose] def ofData (expressions : Expressions metric partials)
    (data : Field.Differential metric point admitted) (retained : data.expressions = partials) :
    Values expressions point admitted :=
  let connection := Connection.ofDifferential data
  let differential := Differential.ofConnection expressions data retained connection
  ofDifferential differential

/-- Read each original metric and connection bank once at its genuinely admitted point. -/
@[expose] def ofExpressions (expressions : Expressions metric partials)
    (point : Point Rational) (admitted : metric.Admitted point) : Values expressions point admitted :=
  let data := Field.Differential.ofPoint partials point admitted
  ofData expressions data rfl

/-- Adoption preserves the exact supplied original metric point. -/
theorem ofDifferential_data {data : Field.Differential metric point admitted}
    {retained : data.expressions = partials} {connection : Connection data}
    (differential : Differential expressions data retained connection) :
    (ofDifferential differential).data = data := rfl

/-- Adoption preserves the exact supplied original connection. -/
theorem ofDifferential_connection {data : Field.Differential metric point admitted}
    {retained : data.expressions = partials} {connection : Connection data}
    (differential : Differential expressions data retained connection) :
    (ofDifferential differential).connection = connection := rfl

/-- Adoption preserves the exact supplied original differentiated connection. -/
theorem ofDifferential_differential {data : Field.Differential metric point admitted}
    {retained : data.expressions = partials} {connection : Connection data}
    (differential : Differential expressions data retained connection) :
    (ofDifferential differential).differential = differential := rfl

/-- Completing a supplied metric point preserves that exact numeric cache. -/
theorem ofData_data (expressions : Expressions metric partials)
    (data : Field.Differential metric point admitted) (retained : data.expressions = partials) :
    (ofData expressions data retained).data = data := rfl

end Values

end Purelib.Geometry.Plane.Metric.Connection
