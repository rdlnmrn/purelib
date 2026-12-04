module

public import Purelib.Geometry.Plane.Metric.Curvature
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Curvature of an original one-coordinate diagonal metric jet

The original numeric metric, connection and differentiated connection remain
unchanged. Their actual first and second coefficient readbacks determine the
Gaussian curvature by metric compatibility and its differentiated uniqueness.
The result uses no determinant-square density or assumed curvature formula.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials} {point : Point Rational}
    {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
    {retained : data.expressions = partials} {connection : Connection data}
    {differential : Connection.Differential expressions data retained connection}

/-- Actual diagonal metric jets derive the original Gaussian curvature in denominator-cleared area units.

The first metric coefficient is one; the second varies only in the first
coordinate through the supplied genuine first and second cache readings.
Original torsion and differentiated compatibility determine the connection
forms and their derivatives. The actual curvature matrix then gives the
stated scalar identity without expanding rational expression constructors.
-/
theorem gaussian_diagonal (curvature : Curvature differential) (coefficient first second : Rational)
    (form : data.form.matrix = ⟨1, 0, 0, coefficient⟩)
    (dx : data.first.get 0 = ⟨0, 0, 0, first⟩) (dy : data.first.get 1 = ⟨0, 0, 0, 0⟩)
    (dxx : (data.second.get 0).get 0 = ⟨0, 0, 0, second⟩)
    (dxy : (data.second.get 0).get 1 = ⟨0, 0, 0, 0⟩)
    (dyx : (data.second.get 1).get 0 = ⟨0, 0, 0, 0⟩)
    (dyy : (data.second.get 1).get 1 = ⟨0, 0, 0, 0⟩) :
    curvature.gaussian * (4 * coefficient * coefficient) = first ^ 2 - 2 * coefficient * second := by
  have coefficientNonzero : coefficient ≠ 0 := by
    have original := data.determinant_ne_zero
    rewrite [Gram.determinant_coordinate, form] at original
    exact (show (1 : Rational) * coefficient - 0 * 0 = coefficient by ring1) ▸ original
  have twiceNonzero := Fraction.Field.mul_ne_zero_direct (show (2 : Rational) ≠ 0 by decide) coefficientNonzero
  let half := first / 2
  let raised := first / (2 * coefficient)
  let variation := (second - 2 * first * raised) / (2 * coefficient)
  have halfTwice : half * 2 = first := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  have raisedTwice : raised * (2 * coefficient) = first :=
    Fraction.Field.div_mul_cancel_of_ne _ _ twiceNonzero
  have variationTwice : variation * (2 * coefficient) = second - 2 * first * raised :=
    Fraction.Field.div_mul_cancel_of_ne _ _ twiceNonzero
  have raisedValue : coefficient * raised = half := by
    apply Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
    exact (by ring1 : coefficient * raised * 2 = raised * (2 * coefficient)).trans
      (raisedTwice.trans halfTwice.symm)
  have firstValue : first = 2 * coefficient * raised :=
    raisedTwice.symm.trans (by ring1)
  have secondValue : second = 2 * coefficient * variation + 2 * first * raised := by
    exact (by ring1 : second = (second - 2 * first * raised) + 2 * first * raised).trans
      ((congrArg (fun value => value + 2 * first * raised) variationTwice.symm).trans (by ring1))
  have forms := connection.forms_eq_of_compatible (⟨0, 0, 0, raised⟩ : Matrix Rational)
    ⟨0, -half, raised, 0⟩ rfl rfl (by
      rewrite [form, dx]
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose]
      · ring1
      · ring1
      · ring1
      · exact firstValue.trans (by ring1)) (by
      rewrite [form, dy]
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose]
      · ring1
      · exact (by ring1 : (0 : Rational) = half - half).trans
          ((congrArg (fun value => value - half) raisedValue.symm).trans (by ring1))
      · exact (by ring1 : (0 : Rational) = half - half).trans
          ((congrArg (fun value => value - half) raisedValue.symm).trans (by ring1))
      · ring1)
  have formFirst : differential.forms.get 0 = ⟨0, 0, 0, raised⟩ :=
    (differential.forms_eq 0).trans forms.1
  have formLast : differential.forms.get 1 = ⟨0, -half, raised, 0⟩ :=
    (differential.forms_eq 1).trans forms.2
  have derivatives := differential.formDerivatives_eq_of_compatible 0
    (⟨0, 0, 0, variation⟩ : Matrix Rational) ⟨0, -(second / 2), variation, 0⟩ rfl rfl (by
      rewrite [form, dx, dxx, formFirst]
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose]
      · ring1
      · ring1
      · ring1
      · exact secondValue.trans (by ring1)) (by
      rewrite [form, dx, dxy, formLast]
      have halfSecond : second / 2 = coefficient * variation + first * raised := by
        apply Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
        exact (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)).trans
          (secondValue.trans (by ring1))
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose]
      · ring1
      · exact (by ring1 : (0 : Rational) = second / 2 - second / 2).trans
          ((congrArg (fun value => value - second / 2) halfSecond).trans (by ring1))
      · exact (by ring1 : (0 : Rational) = second / 2 - second / 2).trans
          ((congrArg (fun value => value - second / 2) halfSecond).trans (by ring1))
      · ring1)
  have vertical := differential.formDerivatives_eq_of_compatible 1
    (⟨0, 0, 0, 0⟩ : Matrix Rational) ⟨0, 0, 0, 0⟩ rfl rfl (by
      rewrite [form, dy, dyx]
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] <;> ring1) (by
      rewrite [form, dy, dyy]
      apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] <;> ring1)
  have curvatureEntry : curvature.matrix.b = -(second / 2) + half * raised := by
    rewrite [curvature.matrix_eq]
    dsimp only [matrixFormula]
    rewrite [derivatives.2, vertical.1, formFirst, formLast]
    dsimp only [Matrix.add, Matrix.sub, Matrix.mul]
    ring1
  have gaussian := curvature.gaussian_mul_determinant
  rewrite [Gram.determinant_coordinate, form, curvatureEntry] at gaussian
  have contracted : curvature.gaussian * coefficient = -(second / 2) + half * raised :=
    (by ring1 : curvature.gaussian * coefficient = curvature.gaussian * (1 * coefficient - 0 * 0)).trans
      (gaussian.trans (by ring1))
  calc
    curvature.gaussian * (4 * coefficient * coefficient) =
        (curvature.gaussian * coefficient) * (4 * coefficient) := by ring1
    _ = (-(second / 2) + half * raised) * (4 * coefficient) :=
      congrArg (fun value => value * (4 * coefficient)) contracted
    _ = -2 * coefficient * ((second / 2) * 2) + (half * 2) * (raised * (2 * coefficient)) := by ring1
    _ = first ^ 2 - 2 * coefficient * second := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (show (2 : Rational) ≠ 0 by decide), halfTwice, raisedTwice]
      ring1

end Purelib.Geometry.Plane.Metric.Curvature
