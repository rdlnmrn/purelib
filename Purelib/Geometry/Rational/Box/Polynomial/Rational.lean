module

public import Purelib.Geometry.Rational.Box.Polynomial.Integral
public import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
import Purelib.Data.Rat.Bounds.Square
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Tactic.Ring

/-!
# Original rational coefficient models and Green families

The original forms, coordinate partial bank and curl expression remain
indices. Genuine whole-box coefficient bounds pay the actual polynomial
curl residual and derive the original boundary family's coherence.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- The two retained scalar bound banks certify the original horizontal second and vertical first partials. -/
abbrev ReciprocalBounds (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (data : VectorData (VectorData Rational 5) 2) : Prop :=
  Reciprocal.CoefficientBounds box (forms.get 0) 1 (data.get 0) ∧
    Reciprocal.CoefficientBounds box (forms.get 1) 0 (data.get 1)

/-- Both actual polynomial families adopt their original retained coefficient caches at the proved finite schedules. -/
abbrev ReciprocalModels (forms : VectorData (RationalFunction 2) 2)
    (data : VectorData (VectorData Rational 5) 2)
    (parameters numerators : VectorData (Sparse Rational 2) 2)
    (parameter_eq : ∀ direction, parameters.get direction =
      Reciprocal.parameter (forms.get direction) ((data.get direction).get 1))
    (numerator_eq : ∀ direction, numerators.get direction =
      Reciprocal.scaledNumerator (forms.get direction) ((data.get direction).get 1))
    (horizontal vertical : Nat → Sparse Rational 2) : Prop :=
  Reciprocal.ModelReadback (forms.get 0) (data.get 0) (parameters.get 0) (parameter_eq 0)
    (numerators.get 0) (numerator_eq 0) horizontal ∧
  Reciprocal.ModelReadback (forms.get 1) (data.get 1) (parameters.get 1) (parameter_eq 1)
    (numerators.get 1) (numerator_eq 1) vertical

/-- The original partial bank keeps the actual horizontal second and vertical first quotient derivatives. -/
abbrev CurlPartials (forms partials : VectorData (RationalFunction 2) 2) : Prop :=
  partials.get 0 = (forms.get 0).derivative 1 ∧ partials.get 1 = (forms.get 1).derivative 0

/-- Read the actual derived squared curl-residual scale from both retained coefficient-bound banks. -/
@[expose] def reciprocalCurlScale (data : VectorData (VectorData Rational 5) 2) : Rational :=
  2 * (Reciprocal.partialScale (data.get 1) + Reciprocal.partialScale (data.get 0))

/-- Genuine uniform data make the same actual curl-residual scale nonnegative. -/
theorem reciprocalCurlScale_nonnegative {box : Box} {forms : VectorData (RationalFunction 2) 2}
    {data : VectorData (VectorData Rational 5) 2} (bounds : ReciprocalBounds box forms data) :
    0 ≤ reciprocalCurlScale data := by
  have verticalNonnegative : 0 ≤ Reciprocal.partialScale (data.get 1) :=
    Reciprocal.partialScale_nonnegative (box := box) (input := forms.get 1)
      (direction := 0) (data := data.get 1) bounds.2
  have horizontalNonnegative : 0 ≤ Reciprocal.partialScale (data.get 0) :=
    Reciprocal.partialScale_nonnegative (box := box) (input := forms.get 0)
      (direction := 1) (data := data.get 0) bounds.1
  have sumNonnegative :
      0 ≤ Reciprocal.partialScale (data.get 1) + Reciprocal.partialScale (data.get 0) := calc
    0 = 0 + 0 := (Fraction.Field.zero_add (0 : Rational)).symm
    _ ≤ _ := Arithmetic.add_le_add_direct verticalNonnegative horizontalNonnegative
  change 0 ≤ (2 : Rational) * (Reciprocal.partialScale (data.get 1) + Reciprocal.partialScale (data.get 0))
  exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) sumNonnegative

/-- Pay both the pointwise residual and the genuine original rectangle-moment coherence with one retained scale. -/
@[expose] def reciprocalProgramScale (box : Box) (data : VectorData (VectorData Rational 5) 2) : Rational :=
  reciprocalCurlScale data * (1 + 16 * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2)

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
variable {forms partials : VectorData (RationalFunction 2) 2}
variable {data : VectorData (VectorData Rational 5) 2}
variable {parameters numerators : VectorData (Sparse Rational 2) 2}
variable {parameter_eq : ∀ direction, parameters.get direction =
  Reciprocal.parameter (forms.get direction) ((data.get direction).get 1)}
variable {numerator_eq : ∀ direction, numerators.get direction =
  Reciprocal.scaledNumerator (forms.get direction) ((data.get direction).get 1)}

/-- Actual original quotient partials give the genuine whole-box curl residual of the retained polynomial families.

The density is the supplied original difference of the same retained
partial records. Domains follow from the genuine denominator floors;
neither a derivative-model error nor a curl balance is supplied.
-/
theorem reciprocal_curl_error_le (bounds : ReciprocalBounds box forms data)
    (models : ReciprocalModels forms data parameters numerators parameter_eq numerator_eq horizontal vertical)
    (originalPartials : CurlPartials forms partials) (density : RationalFunction 2)
    (density_eq : density = RationalFunction.sub (partials.get 1) (partials.get 0))
    (stage : Nat) (point : Canonical) (inside : box.Contains point) :
    (density.eval (fun component => if component.val = 0 then point.re else point.im) -
      (Sparse.sub (Sparse.derivative 0 (vertical stage)) (Sparse.derivative 1 (horizontal stage))).eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius (reciprocalCurlScale data) stage := by
  let environment := fun component : Fin 2 => if component.val = 0 then point.re else point.im
  have firstDefined := RationalFunction.defined_of_square_lower (forms.get 0) environment ((data.get 0).get 0)
    bounds.1.1 ((bounds.1.2.2.2.2.2 point inside).1)
  have secondDefined := RationalFunction.defined_of_square_lower (forms.get 1) environment ((data.get 1).get 0)
    bounds.2.1 ((bounds.2.2.2.2.2.2 point inside).1)
  have firstPartial : (partials.get 0).Defined environment := by
    rewrite [originalPartials.1]
    exact RationalFunction.defined_derivative 1 environment (forms.get 0) firstDefined
  have secondPartial : (partials.get 1).Defined environment := by
    rewrite [originalPartials.2]
    exact RationalFunction.defined_derivative 0 environment (forms.get 1) secondDefined
  have first := Reciprocal.box_partial_error_le bounds.1 models.1 (partials.get 0) originalPartials.1
    stage point inside
  have second := Reciprocal.box_partial_error_le bounds.2 models.2 (partials.get 1) originalPartials.2
    stage point inside
  rewrite [density_eq, RationalFunction.eval_sub _ _ _ secondPartial firstPartial, Sparse.eval_sub]
  calc
    _ = (((partials.get 1).eval environment - (Sparse.derivative 0 (vertical stage)).eval environment) +
        -((partials.get 0).eval environment - (Sparse.derivative 1 (horizontal stage)).eval environment)) ^ 2 := by
          ring1
    _ ≤ 2 * (((partials.get 1).eval environment - (Sparse.derivative 0 (vertical stage)).eval environment) ^ 2 +
        (-((partials.get 0).eval environment - (Sparse.derivative 1 (horizontal stage)).eval environment)) ^ 2) :=
          Bounds.Square.add_sq_le_two _ _
    _ = 2 * (((partials.get 1).eval environment - (Sparse.derivative 0 (vertical stage)).eval environment) ^ 2 +
        ((partials.get 0).eval environment - (Sparse.derivative 1 (horizontal stage)).eval environment) ^ 2) := by ring1
    _ ≤ 2 * (quarterRadius (Reciprocal.partialScale (data.get 1)) stage +
        quarterRadius (Reciprocal.partialScale (data.get 0)) stage) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct second first) (by decide)
    _ = _ := by rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow]; dsimp only [reciprocalCurlScale]; ring1

/-- The same program scale pays the original pointwise curl residual, even on a small or degenerate box. -/
theorem reciprocalCurlScale_le_programScale (bounds : ReciprocalBounds box forms data) :
    reciprocalCurlScale data ≤ reciprocalProgramScale box data := by
  have nonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 16) (reciprocalCurlScale_nonnegative bounds))
    (Arithmetic.sq_nonneg_direct ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)))
  calc
    _ = reciprocalCurlScale data + 0 := by ring1
    _ ≤ reciprocalCurlScale data + 16 * reciprocalCurlScale data *
        ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 :=
      Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative
    _ = _ := by dsimp only [reciprocalProgramScale]; ring1

/-- The derived program scale is nonnegative for the same actual uniform coefficient data. -/
theorem reciprocalProgramScale_nonnegative (bounds : ReciprocalBounds box forms data) :
    0 ≤ reciprocalProgramScale box data :=
  (reciprocalCurlScale_nonnegative bounds).trans (reciprocalCurlScale_le_programScale bounds)

/-- Containment contracts the actual program scale for the same retained rational coefficient data.

Both physical side lengths contract and remain nonnegative. Their product
therefore contracts before the genuine squared area payment is multiplied
by the original nonnegative curl scale.
-/
theorem reciprocalProgramScale_refines {outer inner : Box}
    (bounds : ReciprocalBounds outer forms data) (within : inner.Refines outer) :
    reciprocalProgramScale inner data ≤ reciprocalProgramScale outer data := by
  have horizontal : inner.widthX ≤ outer.widthX := Arithmetic.sub_le_sub_direct within.2.1 within.1
  have vertical : inner.widthY ≤ outer.widthY := Arithmetic.sub_le_sub_direct within.2.2.2 within.2.2.1
  have area : inner.widthX * inner.widthY ≤ outer.widthX * outer.widthY :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct horizontal inner.widthY_nonneg).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct vertical outer.widthX_nonneg)
  have squared := Arithmetic.pow_le_pow_direct
    (Arithmetic.mul_nonneg_direct inner.widthX_nonneg inner.widthY_nonneg) area 2
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct squared (by decide : (0 : Rational) ≤ 16)))
    (reciprocalCurlScale_nonnegative bounds)

/-- Genuine original rational residuals derive coherence of the retained original Green boundary family.

The original coefficient moment estimate pays the area factor, while the
larger program scale also pays the pointwise density residual. No source
integral balance or family-coherence certificate is an input.
-/
theorem reciprocal_coherent (family : Family (box := box) horizontal vertical)
    (bounds : ReciprocalBounds box forms data)
    (models : ReciprocalModels forms data parameters numerators parameter_eq numerator_eq horizontal vertical)
    (originalPartials : CurlPartials forms partials) (density : RationalFunction 2)
    (density_eq : density = RationalFunction.sub (partials.get 1) (partials.get 0)) :
    Coherent family (reciprocalProgramScale box data) := by
  intro earlier later ordered
  have derived := @coherent_of_residual box horizontal vertical family
    (fun point => density.eval (fun component => if component.val = 0 then point.re else point.im))
    (reciprocalCurlScale data) (reciprocalCurlScale_nonnegative bounds)
    (reciprocal_curl_error_le bounds models originalPartials density density_eq)
  have paid := @derived earlier later ordered
  have scale : 16 * reciprocalCurlScale data *
      ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 ≤ reciprocalProgramScale box data := by
    calc
      _ = 0 + 16 * reciprocalCurlScale data *
          ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 := by ring1
      _ ≤ reciprocalCurlScale data + 16 * reciprocalCurlScale data *
          ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 :=
        Arithmetic.add_le_add_direct (reciprocalCurlScale_nonnegative bounds) (Basic.le_refl _)
      _ = _ := by dsimp only [reciprocalProgramScale]; ring1
  exact paid.trans (quarterRadius_scale_mono scale earlier)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family
