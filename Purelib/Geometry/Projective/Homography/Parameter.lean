module

public import Purelib.LinearAlgebra.Coordinates2.Matrix
public import Purelib.RationalFunctions.Ascending.Rational.Derivative
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original rational fractional-linear parameters

An original rational two-by-two matrix gives its actual numerator,
denominator and rational-polynomial expression. Formal quotient derivatives,
exact finite increments and the actual adjugate inverse retain those same
entries and denominator domains. Strict order follows from the actual
positive determinant and the two positive denominator readings.
-/

public section

namespace Purelib.Geometry.Projective.Homography.Parameter

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (linear constant)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Read the affine numerator from the same original rational matrix entries. -/
@[expose] def numerator (matrix : Matrix2 Rational) (time : Rational) : Rational := matrix.a * time + matrix.b

/-- Read the affine denominator from the same original rational matrix entries. -/
@[expose] def denominator (matrix : Matrix2 Rational) (time : Rational) : Rational := matrix.c * time + matrix.d

/-- Read the actual fractional-linear quotient of the same original affine numerator and denominator. -/
@[expose] def value (matrix : Matrix2 Rational) (time : Rational) : Rational :=
  numerator matrix time / denominator matrix time

/-- Construct the actual original rational-polynomial expression from its same two affine coefficient tables. -/
@[expose] def expression (matrix : Matrix2 Rational) : RationalPolynomial :=
  ⟨linear matrix.b matrix.a, linear matrix.d matrix.c⟩

/-- Read the genuine quotient derivative from the same original matrix determinant and denominator square. -/
@[expose] def derivative (matrix : Matrix2 Rational) (time : Rational) : Rational :=
  matrix.determinant / (denominator matrix time) ^ 2

/-- Precompose the same original fractional-linear matrix with an actual affine parameter interval.

The retained matrix product uses the supplied original endpoints. Neither
its determinant nor either endpoint span is required to be nonzero, so
constant and descending parameter images use this same operation.
-/
@[expose] def restrict (matrix : Matrix2 Rational) (first last : Rational) : Matrix2 Rational :=
  matrix.mul ⟨last - first, first, 0, 1⟩

/-- Affine restriction reads the original numerator at the actual original source parameter. -/
theorem restrict_numerator (matrix : Matrix2 Rational) (first last time : Rational) :
    numerator (restrict matrix first last) time = numerator matrix (first + (last - first) * time) := by
  dsimp only [restrict, Matrix2.mul, numerator]
  ring1

/-- Affine restriction retains exactly the original denominator at the same actual source parameter. -/
theorem restrict_denominator (matrix : Matrix2 Rational) (first last time : Rational) :
    denominator (restrict matrix first last) time = denominator matrix (first + (last - first) * time) := by
  dsimp only [restrict, Matrix2.mul, denominator]
  ring1

/-- The restricted denominator domain is exactly the same original denominator domain after affine precomposition. -/
theorem restrict_defined (matrix : Matrix2 Rational) (first last time : Rational) :
    denominator (restrict matrix first last) time ≠ 0 ↔
      denominator matrix (first + (last - first) * time) ≠ 0 := by
  rewrite [restrict_denominator]
  exact Iff.rfl

/-- The retained affine precomposition multiplies the original determinant by the signed source width. -/
theorem restrict_determinant (matrix : Matrix2 Rational) (first last : Rational) :
    (restrict matrix first last).determinant = (last - first) * matrix.determinant := by
  dsimp only [restrict, Matrix2.mul, Matrix2.determinant]
  ring1

/-- The actual restricted quotient reads the original quotient at the same affine source coordinate. -/
theorem restrict_value (matrix : Matrix2 Rational) (first last time : Rational) :
    value (restrict matrix first last) time = value matrix (first + (last - first) * time) := by
  dsimp only [value]
  rewrite [restrict_numerator, restrict_denominator]
  rfl

/-- The same restricted matrix has the signed affine derivative, including zero widths and determinants. -/
theorem restrict_derivative (matrix : Matrix2 Rational) (first last time : Rational) :
    derivative (restrict matrix first last) time = (last - first) *
      derivative matrix (first + (last - first) * time) := by
  rewrite [derivative, restrict_determinant, restrict_denominator, derivative]
  change ((last - first) * matrix.determinant) *
    ((denominator matrix (first + (last - first) * time)) ^ 2)⁻¹ =
      (last - first) * (matrix.determinant *
        ((denominator matrix (first + (last - first) * time)) ^ 2)⁻¹)
  exact Fraction.mul_assoc _ _ _

/-- The retained restricted quotient has its same two original endpoint readings. -/
theorem restrict_endpoints (matrix : Matrix2 Rational) (first last : Rational) :
    value (restrict matrix first last) 0 = value matrix first ∧
      value (restrict matrix first last) 1 = value matrix last := by
  constructor <;> rewrite [restrict_value]
  · exact congrArg (value matrix) (by ring1)
  · exact congrArg (value matrix) (by ring1)

/-- The same original endpoint denominator floor bounds every retained affine-restricted unit parameter. -/
theorem restrict_floor_le (matrix : Matrix2 Rational) (first last floor time : Rational)
    (initial : floor ≤ denominator matrix first) (terminal : floor ≤ denominator matrix last)
    (inside : 0 ≤ time ∧ time ≤ 1) : floor ≤ denominator (restrict matrix first last) time := by
  have lower := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct initial
    (Order.Arithmetic.sub_nonneg_direct inside.2)
  have upper := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct terminal inside.1
  exact (show floor = floor * (1 - time) + floor * time by ring1).trans_le
    ((Order.Arithmetic.add_le_add_direct lower upper).trans_eq (by
      rewrite [restrict_denominator]
      dsimp only [denominator]
      ring1))

/-- The actual formal parameter derivative has the original affine quotient's reciprocal form. -/
theorem derivative_eq_rule (matrix : Matrix2 Rational) (time : Rational)
    (nonzero : denominator matrix time ≠ 0) :
    derivative matrix time = matrix.a * (denominator matrix time)⁻¹ -
      matrix.c * numerator matrix time *
        ((denominator matrix time)⁻¹ * (denominator matrix time)⁻¹) := by
  have determinant : matrix.determinant =
      matrix.a * denominator matrix time - matrix.c * numerator matrix time := by
    dsimp only [Matrix2.determinant, denominator, numerator]
    ring1
  have inverse := Fraction.Field.mul_inv_cancel _ nonzero
  rewrite [derivative, determinant, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_pow_direct]
  calc
    _ = matrix.a * (denominator matrix time)⁻¹ *
        (denominator matrix time * (denominator matrix time)⁻¹) -
      matrix.c * numerator matrix time *
        ((denominator matrix time)⁻¹ * (denominator matrix time)⁻¹) := by ring1
    _ = _ := by rewrite [inverse]; ring1

/-- The expression numerator reads its original affine matrix numerator on the actual real parameter axis. -/
theorem expression_numerator (matrix : Matrix2 Rational) (time : Rational) :
    GaussianEvaluation.eval (expression matrix).numerator (⟨time, 0⟩ : Canonical) =
      ⟨numerator matrix time, 0⟩ := by
  change GaussianEvaluation.eval (linear matrix.b matrix.a) (ComplexLog.scalar time) = _
  rewrite [GaussianEvaluation.eval_scalar, Evaluation.scalarEval_linear]
  apply Gaussian.Basic.ext
  · dsimp only [ComplexLog.scalar, numerator]
    ring1
  · rfl

/-- The expression denominator reads its original affine matrix denominator on the same actual real axis. -/
theorem expression_denominator (matrix : Matrix2 Rational) (time : Rational) :
    GaussianEvaluation.eval (expression matrix).denominator (⟨time, 0⟩ : Canonical) =
      ⟨denominator matrix time, 0⟩ := by
  change GaussianEvaluation.eval (linear matrix.d matrix.c) (ComplexLog.scalar time) = _
  rewrite [GaussianEvaluation.eval_scalar, Evaluation.scalarEval_linear]
  apply Gaussian.Basic.ext
  · dsimp only [ComplexLog.scalar, denominator]
    ring1
  · rfl

/-- The original expression domain is exactly its same scalar matrix-denominator domain. -/
theorem expression_defined (matrix : Matrix2 Rational) (time : Rational) :
    (expression matrix).Defined (⟨time, 0⟩ : Canonical) ↔ denominator matrix time ≠ 0 := by
  change GaussianEvaluation.eval (expression matrix).denominator (⟨time, 0⟩ : Canonical) ≠ 0 ↔ _
  rewrite [expression_denominator]
  constructor
  · intro nonzero zero
    exact nonzero (Gaussian.Basic.ext zero rfl)
  · intro nonzero zero
    exact nonzero (congrArg Gaussian.Basic.re zero)

/-- The actual quotient expression reads the same original scalar fractional-linear parameter. -/
theorem expression_value (matrix : Matrix2 Rational) (time : Rational)
    (defined : denominator matrix time ≠ 0) :
    (expression matrix).eval (⟨time, 0⟩ : Canonical) = ⟨value matrix time, 0⟩ := by
  dsimp only [RationalPolynomial.eval]
  rewrite [expression_numerator, expression_denominator]
  exact (coordinate_div _ _ defined).symm

/-- The actual formal quotient derivative reads the same original determinant quotient.

The two original affine coefficient derivatives are computed by their
actual finite derivative procedure, with the original denominator domain.
-/
theorem expression_derivative (matrix : Matrix2 Rational) (time : Rational)
    (defined : denominator matrix time ≠ 0) :
    (expression matrix).derivativeEval (⟨time, 0⟩ : Canonical) = ⟨derivative matrix time, 0⟩ := by
  dsimp only [RationalPolynomial.derivativeEval]
  rewrite [expression_numerator, expression_denominator]
  change (GaussianEvaluation.eval (Derivative.derivative (linear matrix.b matrix.a)) _ *
      (⟨denominator matrix time, 0⟩ : Canonical) - ⟨numerator matrix time, 0⟩ *
        GaussianEvaluation.eval (Derivative.derivative (linear matrix.d matrix.c)) _) / _ = _
  rewrite [Derivative.linear, Derivative.linear]
  have coefficient (entry : Rational) : GaussianEvaluation.eval (constant entry) (⟨time, 0⟩ : Canonical) =
      ⟨entry, 0⟩ := by
    change GaussianEvaluation.eval (constant entry) (ComplexLog.scalar time) = _
    rewrite [GaussianEvaluation.eval_scalar, Evaluation.scalarEval_constant]
    rfl
  rewrite [coefficient, coefficient]
  have upper : ((⟨matrix.a, 0⟩ : Canonical) *
      (⟨denominator matrix time, 0⟩ : Canonical) - ⟨numerator matrix time, 0⟩ *
        (⟨matrix.c, 0⟩ : Canonical)) = ⟨matrix.determinant, 0⟩ := by
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;>
      dsimp only [Matrix2.determinant, numerator, denominator] <;> ring1
  have lower : (⟨denominator matrix time, 0⟩ : Canonical) * ⟨denominator matrix time, 0⟩ =
      ⟨(denominator matrix time) ^ 2, 0⟩ := by
    apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
  rewrite [upper, lower]
  have square : (denominator matrix time) ^ 2 ≠ 0 := by
    rewrite [pow_two]
    exact Fraction.Field.mul_ne_zero_direct defined defined
  exact (coordinate_div _ _ square).symm

/-- Two original nonzero denominator readings give the exact finite parameter increment. -/
theorem difference (matrix : Matrix2 Rational) (first last : Rational)
    (firstDefined : denominator matrix first ≠ 0) (lastDefined : denominator matrix last ≠ 0) :
    value matrix first - value matrix last =
      matrix.determinant * (first - last) / (denominator matrix first * denominator matrix last) := by
  dsimp only [value]
  rewrite [Fraction.Field.div_sub_div_direct _ _ _ _ firstDefined lastDefined]
  apply congrArg (fun top : Rational => top / (denominator matrix first * denominator matrix last))
  dsimp only [numerator, denominator, Matrix2.determinant]
  ring1

/-- A positive original determinant gives a strictly positive true derivative on the same denominator domain. -/
theorem derivative_positive (matrix : Matrix2 Rational) (time : Rational)
    (positive : 0 < matrix.determinant) (defined : denominator matrix time ≠ 0) :
    0 < derivative matrix time :=
  Order.Field.div_pos_direct positive (Order.Arithmetic.exact_rational_sq_pos defined)

/-- Positive original determinant and denominator readings preserve strict order at the same actual two parameters. -/
theorem value_increasing (matrix : Matrix2 Rational) (first last : Rational)
    (positive : 0 < matrix.determinant) (firstPositive : 0 < denominator matrix first)
    (lastPositive : 0 < denominator matrix last) (ordered : first < last) : value matrix first < value matrix last := by
  apply (Fraction.Order.Basic.lt_iff_zero_lt_sub _ _).mpr
  rewrite [difference matrix last first lastPositive.ne' firstPositive.ne']
  exact Order.Field.div_pos_direct (Order.Arithmetic.mul_pos_direct positive (Order.Arithmetic.sub_pos_direct ordered))
    (Order.Arithmetic.mul_pos_direct lastPositive firstPositive)

/-- The actual adjugate denominator at a forward image is the original determinant quotient. -/
theorem adjugate_denominator (matrix : Matrix2 Rational) (time : Rational)
    (defined : denominator matrix time ≠ 0) :
    denominator matrix.adjugate (value matrix time) = matrix.determinant / denominator matrix time := by
  apply Fraction.Field.mul_right_cancel_of_ne defined
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ defined]
  change (-matrix.c * (numerator matrix time / denominator matrix time) + matrix.a) * denominator matrix time = _
  calc
    _ = -matrix.c * ((numerator matrix time / denominator matrix time) * denominator matrix time) +
        matrix.a * denominator matrix time := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ defined]
      dsimp only [numerator, denominator, Matrix2.determinant]
      ring1

/-- The actual adjugate numerator at a forward image is the original parameter times its determinant quotient. -/
theorem adjugate_numerator (matrix : Matrix2 Rational) (time : Rational)
    (defined : denominator matrix time ≠ 0) :
    numerator matrix.adjugate (value matrix time) =
      (matrix.determinant * time) / denominator matrix time := by
  apply Fraction.Field.mul_right_cancel_of_ne defined
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ defined]
  change (matrix.d * (numerator matrix time / denominator matrix time) - matrix.b) * denominator matrix time = _
  calc
    _ = matrix.d * ((numerator matrix time / denominator matrix time) * denominator matrix time) -
        matrix.b * denominator matrix time := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ defined]
      dsimp only [numerator, denominator, Matrix2.determinant]
      ring1

/-- The actual original adjugate parameter map recovers its original input.

Both actual denominator domains follow from the same retained original
matrix determinant and original forward denominator.
-/
theorem adjugate_value (matrix : Matrix2 Rational) (time : Rational)
    (determinantNonzero : matrix.determinant ≠ 0) (defined : denominator matrix time ≠ 0) :
    value matrix.adjugate (value matrix time) = time := by
  have inverseDefined : denominator matrix.adjugate (value matrix time) ≠ 0 := by
    rewrite [adjugate_denominator matrix time defined, Fraction.Field.div_eq_mul_inv_direct]
    exact Fraction.Field.mul_ne_zero_direct determinantNonzero (Fraction.Field.inv_ne_zero_direct defined)
  apply Fraction.Field.mul_right_cancel_of_ne inverseDefined
  dsimp only [value] at inverseDefined ⊢
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ inverseDefined]
  change numerator matrix.adjugate (value matrix time) = time * denominator matrix.adjugate (value matrix time)
  rewrite [adjugate_numerator matrix time defined, adjugate_denominator matrix time defined]
  apply Fraction.Field.mul_right_cancel_of_ne defined
  calc
    _ = matrix.determinant * time := Fraction.Field.div_mul_cancel_of_ne _ _ defined
    _ = time * matrix.determinant := by ring1
    _ = _ := by
      rewrite [show time * (matrix.determinant / denominator matrix time) * denominator matrix time =
        time * ((matrix.determinant / denominator matrix time) * denominator matrix time) by ring1,
        Fraction.Field.div_mul_cancel_of_ne _ _ defined]
      rfl

/-- Positive endpoint readings of the original affine denominator certify its whole closed interval. -/
theorem denominator_positive_between (matrix : Matrix2 Rational) (lower upper time : Rational)
    (lowerPositive : 0 < denominator matrix lower) (upperPositive : 0 < denominator matrix upper)
    (inside : lower ≤ time ∧ time ≤ upper) : 0 < denominator matrix time := by
  by_cases increasing : 0 ≤ matrix.c
  · have compared := Order.Arithmetic.add_le_add_direct
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inside.1 increasing)
      (Fraction.Order.Basic.le_refl matrix.d)
    exact lowerPositive.trans_le compared
  · have nonpositive := Order.Arithmetic.le_of_not_gt_direct (fun positive => increasing positive.le)
    have compared := Order.Arithmetic.add_le_add_direct
      (Order.Arithmetic.mul_le_mul_of_nonpositive_left inside.2 nonpositive)
      (Fraction.Order.Basic.le_refl matrix.d)
    exact upperPositive.trans_le compared

/-- The original forward matrix recovers the actual adjugate input on its true inverse domain. -/
theorem value_adjugate (matrix : Matrix2 Rational) (time : Rational)
    (determinantNonzero : matrix.determinant ≠ 0) (defined : denominator matrix.adjugate time ≠ 0) :
    value matrix (value matrix.adjugate time) = time := by
  have adjugateDeterminant : matrix.adjugate.determinant ≠ 0 := by
    rewrite [Matrix2.determinant_adjugate]
    exact determinantNonzero
  have twice : matrix.adjugate.adjugate = matrix := by
    apply Matrix2.ext <;> dsimp only [Matrix2.adjugate] <;> ring1
  have inverse := adjugate_value matrix.adjugate time adjugateDeterminant defined
  rewrite [twice] at inverse
  exact inverse

/-- Every parameter in the actual endpoint image interval has a positive adjugate denominator. -/
theorem inverse_denominator_positive (matrix : Matrix2 Rational) (lower upper time : Rational)
    (positive : 0 < matrix.determinant) (lowerPositive : 0 < denominator matrix lower)
    (upperPositive : 0 < denominator matrix upper)
    (inside : value matrix lower ≤ time ∧ time ≤ value matrix upper) :
    0 < denominator matrix.adjugate time := by
  have lowerImage : 0 < denominator matrix.adjugate (value matrix lower) := by
    rewrite [adjugate_denominator matrix lower lowerPositive.ne']
    exact Order.Field.div_pos_direct positive lowerPositive
  have upperImage : 0 < denominator matrix.adjugate (value matrix upper) := by
    rewrite [adjugate_denominator matrix upper upperPositive.ne']
    exact Order.Field.div_pos_direct positive upperPositive
  exact denominator_positive_between matrix.adjugate _ _ time lowerImage upperImage inside

/-- The actual rational adjugate sends every strict image-interior parameter into the strict original interval. -/
theorem inverse_inside (matrix : Matrix2 Rational) (lower upper time : Rational)
    (positive : 0 < matrix.determinant) (lowerPositive : 0 < denominator matrix lower)
    (upperPositive : 0 < denominator matrix upper)
    (inside : value matrix lower < time ∧ time < value matrix upper) :
    lower < value matrix.adjugate time ∧ value matrix.adjugate time < upper := by
  have middle := inverse_denominator_positive matrix lower upper time positive lowerPositive upperPositive
    ⟨inside.1.le, inside.2.le⟩
  have lowerImage : 0 < denominator matrix.adjugate (value matrix lower) := by
    rewrite [adjugate_denominator matrix lower lowerPositive.ne']
    exact Order.Field.div_pos_direct positive lowerPositive
  have upperImage : 0 < denominator matrix.adjugate (value matrix upper) := by
    rewrite [adjugate_denominator matrix upper upperPositive.ne']
    exact Order.Field.div_pos_direct positive upperPositive
  have determinant : 0 < matrix.adjugate.determinant := by
    rewrite [Matrix2.determinant_adjugate]
    exact positive
  have first := value_increasing matrix.adjugate _ time determinant lowerImage middle inside.1
  have last := value_increasing matrix.adjugate time _ determinant middle upperImage inside.2
  rewrite [adjugate_value matrix lower positive.ne' lowerPositive.ne'] at first
  rewrite [adjugate_value matrix upper positive.ne' upperPositive.ne'] at last
  exact ⟨first, last⟩

/-- The original adjugate gives a defined preimage throughout the closed endpoint image interval.

Positive determinant and original endpoint denominators retain both cut
endpoints. The same actual inverse reads a bounded original parameter
and returns the supplied image value without choosing another map.
-/
theorem inverse_mem (matrix : Matrix2 Rational) (lower upper time : Rational)
    (positive : 0 < matrix.determinant) (lowerPositive : 0 < denominator matrix lower)
    (upperPositive : 0 < denominator matrix upper)
    (inside : value matrix lower ≤ time ∧ time ≤ value matrix upper) :
    0 < denominator matrix.adjugate time ∧
      lower ≤ value matrix.adjugate time ∧ value matrix.adjugate time ≤ upper ∧
      value matrix (value matrix.adjugate time) = time := by
  have middle := inverse_denominator_positive matrix lower upper time positive lowerPositive upperPositive inside
  have lowerImage : 0 < denominator matrix.adjugate (value matrix lower) := by
    rewrite [adjugate_denominator matrix lower lowerPositive.ne']
    exact Order.Field.div_pos_direct positive lowerPositive
  have upperImage : 0 < denominator matrix.adjugate (value matrix upper) := by
    rewrite [adjugate_denominator matrix upper upperPositive.ne']
    exact Order.Field.div_pos_direct positive upperPositive
  have determinant : 0 < matrix.adjugate.determinant := by
    rewrite [Matrix2.determinant_adjugate]
    exact positive
  have lowerBound : lower ≤ value matrix.adjugate time := by
    by_cases endpoint : value matrix lower = time
    · rewrite [← endpoint, adjugate_value matrix lower positive.ne' lowerPositive.ne']
      exact Order.Basic.le_refl lower
    · have actual := value_increasing matrix.adjugate _ time determinant lowerImage middle
        (inside.1.lt_of_ne endpoint)
      rewrite [adjugate_value matrix lower positive.ne' lowerPositive.ne'] at actual
      exact actual.le
  have upperBound : value matrix.adjugate time ≤ upper := by
    by_cases endpoint : time = value matrix upper
    · rewrite [endpoint, adjugate_value matrix upper positive.ne' upperPositive.ne']
      exact Order.Basic.le_refl upper
    · have actual := value_increasing matrix.adjugate time _ determinant middle upperImage
        (inside.2.lt_of_ne endpoint)
      rewrite [adjugate_value matrix upper positive.ne' upperPositive.ne'] at actual
      exact actual.le
  exact ⟨middle, lowerBound, upperBound, value_adjugate matrix time positive.ne' middle.ne'⟩

/-- The actual first-order fractional-linear remainder is an exact quadratic rational expression. -/
theorem remainder (matrix : Matrix2 Rational) (first last : Rational)
    (firstDefined : denominator matrix first ≠ 0) (lastDefined : denominator matrix last ≠ 0) :
    value matrix first - value matrix last - derivative matrix last * (first - last) =
      -(matrix.determinant * matrix.c) * (first - last) ^ 2 /
        (denominator matrix first * (denominator matrix last) ^ 2) := by
  have tangent : derivative matrix last * (first - last) =
      (matrix.determinant * (first - last)) / ((denominator matrix last) ^ 2) := by
    dsimp only [derivative]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have square : (denominator matrix last) ^ 2 ≠ 0 := by
    rewrite [pow_two]
    exact Fraction.Field.mul_ne_zero_direct lastDefined lastDefined
  rewrite [difference matrix first last firstDefined lastDefined, tangent,
    Fraction.Field.div_sub_div_direct _ _ _ _
      (Fraction.Field.mul_ne_zero_direct firstDefined lastDefined) square]
  calc
    _ = (denominator matrix last * (-(matrix.determinant * matrix.c) * (first - last) ^ 2)) /
        (denominator matrix last * (denominator matrix first * (denominator matrix last) ^ 2)) := by
      apply congrArg₂ (fun top bottom : Rational => top / bottom)
      · dsimp only [denominator]
        ring1
      · ring1
    _ = _ := Fraction.Field.mul_div_mul_left_direct _ _ _ lastDefined

/-- A genuine positive denominator floor bounds the square of the same actual rational quotient. -/
private theorem quotient_square_le (numerator denominator floor : Rational) (positive : 0 < floor)
    (bounded : floor ≤ denominator) : (numerator / denominator) ^ 2 ≤ numerator ^ 2 / floor ^ 2 := by
  have bound := Order.Field.scaled_div_square_antitone (Order.Arithmetic.sq_nonneg_direct numerator) positive bounded
  calc
    _ = numerator ^ 2 / (denominator * denominator) := by
      rewrite [pow_two (numerator / denominator), Fraction.Field.div_mul_div_direct, pow_two numerator]
      rfl
    _ ≤ numerator ^ 2 / (floor * floor) := bound
    _ = _ := by rewrite [pow_two floor]; rfl

/-- A positive original denominator floor gives an explicit uniform square bound for the true quotient derivative. -/
theorem derivative_square_le (matrix : Matrix2 Rational) (time floor : Rational) (positive : 0 < floor)
    (bounded : floor ≤ denominator matrix time) :
    (derivative matrix time) ^ 2 ≤ matrix.determinant ^ 2 / floor ^ 4 := by
  have squared := Order.Arithmetic.pow_le_pow_direct positive.le bounded 2
  have bound := quotient_square_le matrix.determinant ((denominator matrix time) ^ 2) (floor ^ 2)
    (Order.Arithmetic.pow_pos_direct positive 2) squared
  change (derivative matrix time) ^ 2 ≤ matrix.determinant ^ 2 / (floor ^ 2) ^ 2 at bound
  rewrite [show (floor ^ 2) ^ 2 = floor ^ 4 by ring1] at bound
  exact bound

/-- The same positive original denominator floor bounds every actual fractional-linear displacement square. -/
theorem displacement_square_le (matrix : Matrix2 Rational) (first last floor : Rational) (positive : 0 < floor)
    (firstFloor : floor ≤ denominator matrix first) (lastFloor : floor ≤ denominator matrix last) :
    (value matrix first - value matrix last) ^ 2 ≤
      (matrix.determinant ^ 2 / floor ^ 4) * (first - last) ^ 2 := by
  have firstPositive := positive.trans_le firstFloor
  have lastPositive := positive.trans_le lastFloor
  have product := Order.Arithmetic.mul_le_mul_direct firstFloor lastFloor positive.le firstPositive.le
  have bound := quotient_square_le matrix.determinant
    (denominator matrix first * denominator matrix last) (floor * floor)
    (Order.Arithmetic.mul_pos_direct positive positive) product
  rewrite [show (floor * floor) ^ 2 = floor ^ 4 by ring1] at bound
  rewrite [difference matrix first last firstPositive.ne' lastPositive.ne']
  have factor : matrix.determinant * (first - last) / (denominator matrix first * denominator matrix last) =
      (matrix.determinant / (denominator matrix first * denominator matrix last)) * (first - last) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [factor]
  calc
    _ = (matrix.determinant / (denominator matrix first * denominator matrix last)) ^ 2 *
        (first - last) ^ 2 := by ring1
    _ ≤ _ := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct bound (Order.Arithmetic.sq_nonneg_direct _)

/-- The same positive original denominator floor bounds the actual first-order remainder by a fourth-power error. -/
theorem remainder_square_le (matrix : Matrix2 Rational) (first last floor : Rational) (positive : 0 < floor)
    (firstFloor : floor ≤ denominator matrix first) (lastFloor : floor ≤ denominator matrix last) :
    (value matrix first - value matrix last - derivative matrix last * (first - last)) ^ 2 ≤
      ((matrix.determinant * matrix.c) ^ 2 / floor ^ 6) * (first - last) ^ 4 := by
  have firstPositive := positive.trans_le firstFloor
  have lastPositive := positive.trans_le lastFloor
  have square := Order.Arithmetic.pow_le_pow_direct positive.le lastFloor 2
  have product := Order.Arithmetic.mul_le_mul_direct firstFloor square
    (Order.Arithmetic.pow_nonneg_direct positive.le 2) firstPositive.le
  rewrite [show floor * floor ^ 2 = floor ^ 3 by ring1] at product
  have bound := quotient_square_le (-(matrix.determinant * matrix.c))
    (denominator matrix first * (denominator matrix last) ^ 2) (floor ^ 3)
    (Order.Arithmetic.pow_pos_direct positive 3) product
  rewrite [show (floor ^ 3) ^ 2 = floor ^ 6 by ring1,
    show (-(matrix.determinant * matrix.c)) ^ 2 = (matrix.determinant * matrix.c) ^ 2 by ring1] at bound
  rewrite [remainder matrix first last firstPositive.ne' lastPositive.ne']
  have factor : -(matrix.determinant * matrix.c) * (first - last) ^ 2 /
      (denominator matrix first * (denominator matrix last) ^ 2) =
      (-(matrix.determinant * matrix.c) / (denominator matrix first * (denominator matrix last) ^ 2)) *
        (first - last) ^ 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [factor]
  calc
    _ = (-(matrix.determinant * matrix.c) / (denominator matrix first * (denominator matrix last) ^ 2)) ^ 2 *
        (first - last) ^ 4 := by ring1
    _ ≤ _ := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct bound
      (Order.Arithmetic.pow_nonneg_direct (Order.Arithmetic.sq_nonneg_direct (first - last)) 2 |>.trans_eq (by ring1))

/-- Construct the original homography fixing both unit endpoints with their two retained positive ray weights.

The actual matrix has affine denominator equal to the interpolation of the
two supplied weights. Positivity is proved separately on the whole closed
unit interval; neither a parameter image nor a source equality is stored.
-/
@[expose] def endpointWeights (initial terminal : Rational) : Matrix2 Rational :=
  ⟨terminal, 0, terminal - initial, initial⟩

/-- The same endpoint-weight matrix has the exact product of the two original weights as its determinant. -/
theorem endpointWeights_determinant (initial terminal : Rational) :
    (endpointWeights initial terminal).determinant = initial * terminal := by
  dsimp only [endpointWeights, Matrix2.determinant]
  ring1

/-- Read the original affine denominator as the same two weights' actual unit interpolation. -/
theorem endpointWeights_denominator (initial terminal time : Rational) :
    denominator (endpointWeights initial terminal) time = initial * (1 - time) + terminal * time := by
  dsimp only [endpointWeights, denominator]
  ring1

/-- The original weighted parameter is its retained terminal-weight numerator divided by the same affine denominator. -/
theorem endpointWeights_value (initial terminal time : Rational) :
    value (endpointWeights initial terminal) time =
      terminal * time / (initial * (1 - time) + terminal * time) := by
  change (terminal * time + 0) / denominator (endpointWeights initial terminal) time = _
  rewrite [endpointWeights_denominator]
  exact congrArg (fun top : Rational => top / (initial * (1 - time) + terminal * time)) (by ring1)

/-- The actual endpoint-weight derivative keeps the same original weights and denominator square. -/
theorem endpointWeights_derivative (initial terminal time : Rational) :
    derivative (endpointWeights initial terminal) time =
      initial * terminal / (initial * (1 - time) + terminal * time) ^ 2 := by
  exact congrArg₂ (fun top bottom : Rational => top / bottom ^ 2)
    (endpointWeights_determinant initial terminal) (endpointWeights_denominator initial terminal time)

/-- The minimum of both actual endpoint weights bounds the same denominator throughout the closed unit interval. -/
theorem endpointWeights_floor (initial terminal time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    min initial terminal ≤ denominator (endpointWeights initial terminal) time := by
  have first := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Fraction.Order.Basic.min_le_left initial terminal) (Order.Arithmetic.sub_nonneg_direct inside.2)
  have last := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Fraction.Order.Basic.min_le_right initial terminal) inside.1
  exact (show min initial terminal = min initial terminal * (1 - time) +
      min initial terminal * time by ring1).trans_le
    ((Order.Arithmetic.add_le_add_direct first last).trans_eq (endpointWeights_denominator _ _ _).symm)

/-- Two positive original endpoint weights give a genuine positive denominator on the whole closed unit interval. -/
theorem endpointWeights_positive (initial terminal time : Rational)
    (firstPositive : 0 < initial) (lastPositive : 0 < terminal) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < denominator (endpointWeights initial terminal) time :=
  (Fraction.Order.Basic.lt_min firstPositive lastPositive).trans_le
    (endpointWeights_floor initial terminal time inside)

/-- The same weighted original parameter fixes both actual endpoints without a zero denominator. -/
theorem endpointWeights_endpoints (initial terminal : Rational)
    (_firstPositive : 0 < initial) (lastPositive : 0 < terminal) :
    value (endpointWeights initial terminal) 0 = 0 ∧ value (endpointWeights initial terminal) 1 = 1 := by
  constructor
  · rewrite [endpointWeights_value]
    rewrite [show terminal * (0 : Rational) = 0 by ring1]
    exact Fraction.Field.zero_div_direct _
  · rewrite [endpointWeights_value]
    have top : terminal * (1 : Rational) = terminal := by ring1
    have bottom : initial * (1 - (1 : Rational)) + terminal * 1 = terminal := by ring1
    rewrite [bottom, top]
    apply Fraction.Field.mul_right_cancel_of_ne lastPositive.ne'
    exact (Fraction.Field.div_mul_cancel_of_ne terminal terminal lastPositive.ne').trans
      (Fraction.one_mul terminal).symm

/-- Positive endpoint weights carry every actual closed unit parameter into the same closed unit interval. -/
theorem endpointWeights_inside (initial terminal time : Rational)
    (firstPositive : 0 < initial) (lastPositive : 0 < terminal) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ value (endpointWeights initial terminal) time ∧ value (endpointWeights initial terminal) time ≤ 1 := by
  have positive := endpointWeights_positive initial terminal time firstPositive lastPositive inside
  constructor
  · change 0 ≤ numerator (endpointWeights initial terminal) time /
      denominator (endpointWeights initial terminal) time
    apply Order.Field.div_nonneg_direct _ positive.le
    change 0 ≤ terminal * time + 0
    exact (Order.Arithmetic.mul_nonneg_direct lastPositive.le inside.1).trans_eq
      (show terminal * time = terminal * time + 0 by ring1)
  · change numerator (endpointWeights initial terminal) time /
      denominator (endpointWeights initial terminal) time ≤ 1
    apply (Order.Field.div_le_iff_pos positive).mpr
    apply Order.Arithmetic.le_of_sub_nonneg_direct
    exact (Order.Arithmetic.mul_nonneg_direct firstPositive.le
      (Order.Arithmetic.sub_nonneg_direct inside.2)).trans_eq (by
        dsimp only [numerator, denominator, endpointWeights]
        ring1)

/-- The true endpoint-weight derivative is strictly positive at every original closed unit parameter. -/
theorem endpointWeights_derivative_positive (initial terminal time : Rational)
    (firstPositive : 0 < initial) (lastPositive : 0 < terminal) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < derivative (endpointWeights initial terminal) time :=
  derivative_positive _ time
    ((Order.Arithmetic.mul_pos_direct firstPositive lastPositive).trans_eq
      (endpointWeights_determinant _ _).symm)
    (endpointWeights_positive initial terminal time firstPositive lastPositive inside).ne'

/-- The same weighted homography strictly orders two actual closed unit parameters. -/
theorem endpointWeights_increasing (initial terminal first last : Rational)
    (firstPositive : 0 < initial) (lastPositive : 0 < terminal)
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) (ordered : first < last) :
    value (endpointWeights initial terminal) first < value (endpointWeights initial terminal) last :=
  value_increasing _ first last
    ((Order.Arithmetic.mul_pos_direct firstPositive lastPositive).trans_eq
      (endpointWeights_determinant _ _).symm)
    (endpointWeights_positive initial terminal first firstPositive lastPositive firstInside)
    (endpointWeights_positive initial terminal last firstPositive lastPositive lastInside) ordered

/-- Reversing the actual endpoint weights is exactly the adjugate of their original parameter matrix. -/
theorem endpointWeights_adjugate (initial terminal : Rational) :
    (endpointWeights initial terminal).adjugate = endpointWeights terminal initial := by
  apply Matrix2.ext <;> dsimp only [Matrix2.adjugate, endpointWeights] <;> ring1

/-- The true reverse-weight homography recovers every actual original closed unit parameter. -/
theorem endpointWeights_inverse (initial terminal time : Rational)
    (firstPositive : 0 < initial) (lastPositive : 0 < terminal) (inside : 0 ≤ time ∧ time ≤ 1) :
    value (endpointWeights terminal initial) (value (endpointWeights initial terminal) time) = time := by
  have actual := adjugate_value (endpointWeights initial terminal) time
    ((Order.Arithmetic.mul_pos_direct firstPositive lastPositive).trans_eq
      (endpointWeights_determinant _ _).symm).ne'
    (endpointWeights_positive initial terminal time firstPositive lastPositive inside).ne'
  rewrite [endpointWeights_adjugate] at actual
  exact actual

/-- The same retained denominator clears the actual weighted parameter to its original terminal-weight coordinate. -/
theorem endpointWeights_scaled_value (initial terminal time : Rational)
    (defined : denominator (endpointWeights initial terminal) time ≠ 0) :
    value (endpointWeights initial terminal) time * denominator (endpointWeights initial terminal) time =
      terminal * time := by
  exact (Fraction.Field.div_mul_cancel_of_ne (numerator (endpointWeights initial terminal) time)
    (denominator (endpointWeights initial terminal) time) defined).trans (by
      dsimp only [numerator, endpointWeights]
      ring1)

/-- The same denominator clears the complementary weighted coordinate to its original initial ray weight. -/
theorem endpointWeights_scaled_complement (initial terminal time : Rational)
    (defined : denominator (endpointWeights initial terminal) time ≠ 0) :
    (1 - value (endpointWeights initial terminal) time) *
      denominator (endpointWeights initial terminal) time = initial * (1 - time) := by
  calc
    _ = denominator (endpointWeights initial terminal) time -
        value (endpointWeights initial terminal) time * denominator (endpointWeights initial terminal) time := by
      ring1
    _ = denominator (endpointWeights initial terminal) time - terminal * time := by
      rewrite [endpointWeights_scaled_value initial terminal time defined]
      rfl
    _ = _ := by
      rewrite [endpointWeights_denominator]
      ring1

/-- The genuine weighted derivative differentiates the same denominator-scaled terminal coordinate. -/
theorem endpointWeights_scaled_derivative (initial terminal time : Rational)
    (defined : denominator (endpointWeights initial terminal) time ≠ 0) :
    (terminal - initial) * value (endpointWeights initial terminal) time +
      denominator (endpointWeights initial terminal) time *
        derivative (endpointWeights initial terminal) time = terminal := by
  let actual := endpointWeights initial terminal
  let scale := denominator actual time
  have weighted : value actual time * scale = terminal * time :=
    endpointWeights_scaled_value initial terminal time defined
  have square : scale * scale ≠ 0 := Fraction.Field.mul_ne_zero_direct defined defined
  have tangent : derivative actual time * (scale * scale) = initial * terminal := by
    change (actual.determinant / scale ^ 2) * (scale * scale) = initial * terminal
    rewrite [pow_two]
    exact (Fraction.Field.div_mul_cancel_of_ne _ _ square).trans (endpointWeights_determinant _ _)
  apply Fraction.Field.mul_right_cancel_of_ne defined
  change ((terminal - initial) * value actual time + scale * derivative actual time) * scale = terminal * scale
  calc
    _ = (terminal - initial) * (value actual time * scale) +
        derivative actual time * (scale * scale) := by ring1
    _ = (terminal - initial) * (terminal * time) + initial * terminal := by
      rewrite [weighted, tangent]
      rfl
    _ = _ := by
      dsimp only [scale, actual]
      rewrite [endpointWeights_denominator]
      ring1

/-- The same true derivative differentiates the complementary denominator-scaled initial coordinate. -/
theorem endpointWeights_scaled_complement_derivative (initial terminal time : Rational)
    (defined : denominator (endpointWeights initial terminal) time ≠ 0) :
    (terminal - initial) * (1 - value (endpointWeights initial terminal) time) -
      denominator (endpointWeights initial terminal) time *
        derivative (endpointWeights initial terminal) time = -initial := by
  calc
    _ = (terminal - initial) -
        ((terminal - initial) * value (endpointWeights initial terminal) time +
          denominator (endpointWeights initial terminal) time *
            derivative (endpointWeights initial terminal) time) := by ring1
    _ = _ := by
      rewrite [endpointWeights_scaled_derivative initial terminal time defined]
      ring1

end Purelib.Geometry.Projective.Homography.Parameter
