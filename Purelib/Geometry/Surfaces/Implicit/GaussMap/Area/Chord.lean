module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective
public import Purelib.Geometry.Surfaces.Implicit.Graph.Sample.Hessian
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed area of original graph chords under the projective normal map -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
  (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative abs_sub_comm_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Twice the oriented triangle area given by the two ordered chord vectors. -/
@[expose] public def chordDeterminant (first last : Point Rational) : Rational :=
  first.x * last.y - last.x * first.y

/-- The projective Gauss-map Jacobian is the determinant of the original implicit graph Hessian. -/
public theorem projectiveGraphJacobian_eq_hessian (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (regular : gradient.s ≠ 0) :
    projectiveGraphJacobian gradient ambient =
      (Graph.hessian gradient.s ambient (Graph.slope gradient)).determinant := by
  let q := projectiveQuadrance (projectiveCoordinates gradient)
  have pos := (by decide +kernel : (0 : Rational) < 1).trans_le (one_le_projectiveQuadrance
    (projectiveCoordinates gradient))
  have same := (gaussian_eq_projectiveJacobian gradient ambient regular).symm.trans
    (gaussian_eq_graph gradient ambient regular)
  rw [graphGram_eq_projectiveQuadrance] at same
  have scale := congrArg (fun value => value * q ^ 2) same
  exact (Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.pow_ne_zero_direct _ pos.ne' 2)).symm.trans
    (scale.trans (Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.pow_ne_zero_direct _ pos.ne' 2)))

/-- The two opposite projective normal coordinates are the two implicit graph slope coordinates. -/
public theorem slope_eq_neg_projective (gradient : Vector3 Rational) :
    Graph.slope gradient = ⟨-(projectiveCoordinates gradient).x, -(projectiveCoordinates gradient).y⟩ := by
  rw [projectiveCoordinates_eq]
  apply Point.ext <;> dsimp only [Graph.slope] <;>
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The determinant of the two linear predictions reads the same original source chord determinant. -/
public theorem chordDeterminant_hessianPrediction (matrix : Matrix Rational) (first last : Point Rational) :
    chordDeterminant (Graph.hessianPrediction matrix first.x first.y)
      (Graph.hessianPrediction matrix last.x last.y) = matrix.determinant * chordDeterminant first last := by
  dsimp only [Graph.hessianPrediction, chordDeterminant, Matrix.determinant]
  ring1

/-- Two bounded component errors pay the difference of products in the signed determinant. -/
private theorem abs_product_sub_le {a b c d first last : Rational}
    (horizontal : Fraction.abs (a - c) ≤ first) (vertical : Fraction.abs (b - d) ≤ last) :
    Fraction.abs (a * b - c * d) ≤ first * Fraction.abs b + Fraction.abs c * last := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring1]
  apply (abs_add_le_direct _ _).trans
  apply Arithmetic.add_le_add_direct
  · rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct horizontal (Arithmetic.abs_nonneg_direct _)
  · rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct vertical (Arithmetic.abs_nonneg_direct _)

/-- The first and second component errors give a rational bound for the actual determinant error. -/
public def chordDeterminantAllowance (first last predictedFirst predictedLast firstError lastError : Point Rational) :
    Rational :=
  (firstError.x * Fraction.abs last.y + Fraction.abs predictedFirst.x * lastError.y) +
    (lastError.x * Fraction.abs first.y + Fraction.abs predictedLast.x * firstError.y)

/-- Linear exact chord components and quadratic slope budgets give a cubic determinant allowance. -/
public theorem chordDeterminantAllowance_le_cubic
    {first last predictedFirst predictedLast firstError lastError : Point Rational}
    {scale linear quadratic : Rational} (quadraticNonnegative : 0 ≤ quadratic)
    (firstLinear : Fraction.abs first.y ≤ linear * scale) (lastLinear : Fraction.abs last.y ≤ linear * scale)
    (predictedFirstLinear : Fraction.abs predictedFirst.x ≤ linear * scale)
    (predictedLastLinear : Fraction.abs predictedLast.x ≤ linear * scale)
    (firstSize : firstError.x ≤ quadratic * scale ^ 2 ∧ firstError.y ≤ quadratic * scale ^ 2)
    (lastSize : lastError.x ≤ quadratic * scale ^ 2 ∧ lastError.y ≤ quadratic * scale ^ 2) :
    chordDeterminantAllowance first last predictedFirst predictedLast firstError lastError ≤
      4 * linear * quadratic * scale ^ 3 := by
  have errorNonnegative := Arithmetic.mul_nonneg_direct quadraticNonnegative (Arithmetic.sq_nonneg_direct scale)
  have head := Arithmetic.mul_le_mul_direct firstSize.1 lastLinear
    (Arithmetic.abs_nonneg_direct last.y) errorNonnegative
  have headCross := (Arithmetic.mul_le_mul_of_nonneg_left_direct lastSize.2
    (Arithmetic.abs_nonneg_direct predictedFirst.x)).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct predictedFirstLinear errorNonnegative)
  have tail := Arithmetic.mul_le_mul_direct lastSize.1 firstLinear
    (Arithmetic.abs_nonneg_direct first.y) errorNonnegative
  have tailCross := (Arithmetic.mul_le_mul_of_nonneg_left_direct firstSize.2
    (Arithmetic.abs_nonneg_direct predictedLast.x)).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct predictedLastLinear errorNonnegative)
  unfold chordDeterminantAllowance
  exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct head headCross)
    (Arithmetic.add_le_add_direct tail tailCross)).trans_eq (by ring1)

/-- Actual component errors pay the absolute difference between two signed chord areas. -/
public theorem abs_chordDeterminant_sub_le
    {first last predictedFirst predictedLast firstError lastError : Point Rational}
    (firstX : Fraction.abs (first.x - predictedFirst.x) ≤ firstError.x)
    (firstY : Fraction.abs (first.y - predictedFirst.y) ≤ firstError.y)
    (lastX : Fraction.abs (last.x - predictedLast.x) ≤ lastError.x)
    (lastY : Fraction.abs (last.y - predictedLast.y) ≤ lastError.y) :
    Fraction.abs (chordDeterminant first last - chordDeterminant predictedFirst predictedLast) ≤
      chordDeterminantAllowance first last predictedFirst predictedLast firstError lastError := by
  dsimp only [chordDeterminant, chordDeterminantAllowance]
  rw [show first.x * last.y - last.x * first.y - (predictedFirst.x * predictedLast.y -
    predictedLast.x * predictedFirst.y) =
      (first.x * last.y - predictedFirst.x * predictedLast.y) +
        -(last.x * first.y - predictedLast.x * predictedFirst.y) by ring1]
  apply (abs_add_le_direct _ _).trans
  rw [abs_neg_direct]
  exact Arithmetic.add_le_add_direct (abs_product_sub_le firstX lastY) (abs_product_sub_le lastX firstY)

open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {derivatives : DerivativeRanges equation box}

/-- An original ambient chord read in the two transverse coordinates of the third-axis graph. -/
@[expose] public def graphChord (first last : Fin 3 → Rational) : Point Rational :=
  ⟨last 0 - first 0, last 1 - first 1⟩

/-- The same actual ambient chord read through both original projective normal ratios.

The graph slope has both projective signs reversed. Reversing both
coordinates preserves the signed determinant of a pair of such chords.
-/
@[expose] public def normalChord (derivatives : DerivativeRanges equation box)
    (first last : Fin 3 → Rational) : Point Rational :=
  let start := Graph.slope (PolynomialJet.gradient derivatives 2 first)
  let finish := Graph.slope (PolynomialJet.gradient derivatives 2 last)
  ⟨finish.x - start.x, finish.y - start.y⟩

/-- Read the actual signed doubled projected area of the original three sampled points. -/
@[expose] public def normalChordArea (derivatives : DerivativeRanges equation box)
    (anchor first last : Fin 3 → Rational) : Rational :=
  chordDeterminant (normalChord derivatives anchor first) (normalChord derivatives anchor last)

/-- The graph Hessian and both original endpoint residuals compute an allowance for its doubled chord area.

The same original ambient radius, displacement diameter and positive
third-axis derivative floor are retained by both projected chords.
-/
public def normalChordAllowance (jet : PolynomialJet derivatives) (anchor first last : Fin 3 → Rational)
    (radius diameter floor firstResidual lastResidual : Rational) : Rational :=
  let gradient := PolynomialJet.gradient derivatives 2 anchor
  let matrix := Graph.hessian gradient.s (jet.hessian 2 anchor) (Graph.slope gradient)
  let a := graphChord anchor first
  let b := graphChord anchor last
  chordDeterminantAllowance (normalChord derivatives anchor first) (normalChord derivatives anchor last)
    (Graph.hessianPrediction matrix a.x a.y) (Graph.hessianPrediction matrix b.x b.y)
    (Graph.slopeSampleBudget jet 2 anchor radius diameter floor firstResidual)
    (Graph.slopeSampleBudget jet 2 anchor radius diameter floor lastResidual)

/-- The checked original normal-chord allowance is cubic under common component rates.

The linear bound is used for the actual normal chords and the same
Hessian predictions. The quadratic bound uses both original endpoint
residual budgets that the allowance already evaluates.
-/
public theorem normalChordAllowance_le_cubic (jet : PolynomialJet derivatives)
    (anchor first last : Fin 3 → Rational) (radius diameter floor firstResidual lastResidual : Rational)
    {scale linear quadratic : Rational} (quadraticNonnegative : 0 ≤ quadratic) :
    let gradient := PolynomialJet.gradient derivatives 2 anchor
    let matrix := Graph.hessian gradient.s (jet.hessian 2 anchor) (Graph.slope gradient)
    let a := graphChord anchor first
    let b := graphChord anchor last
    let firstError := Graph.slopeSampleBudget jet 2 anchor radius diameter floor firstResidual
    let lastError := Graph.slopeSampleBudget jet 2 anchor radius diameter floor lastResidual
    Fraction.abs (normalChord derivatives anchor first).y ≤ linear * scale →
    Fraction.abs (normalChord derivatives anchor last).y ≤ linear * scale →
    Fraction.abs (Graph.hessianPrediction matrix a.x a.y).x ≤ linear * scale →
    Fraction.abs (Graph.hessianPrediction matrix b.x b.y).x ≤ linear * scale →
    (firstError.x ≤ quadratic * scale ^ 2 ∧ firstError.y ≤ quadratic * scale ^ 2) →
    (lastError.x ≤ quadratic * scale ^ 2 ∧ lastError.y ≤ quadratic * scale ^ 2) →
    normalChordAllowance jet anchor first last radius diameter floor firstResidual lastResidual ≤
      4 * linear * quadratic * scale ^ 3 := by
  dsimp only [normalChordAllowance]
  exact chordDeterminantAllowance_le_cubic quadraticNonnegative

/-- The actual signed projected chord area approximates the original Jacobian times the actual graph chord area.

The estimate is uniform for the two original vertex displacements. Its
slope errors use the square of the displayed ambient diameter and the
actual original equation residual allowances, without requiring affine
inverse coordinates or exact rational zeros.
-/
public theorem abs_normalChordArea_sub_le (jet : PolynomialJet derivatives)
    {anchor first last : Fin 3 → Rational}
    (anchorInside : box.Contains anchor) (firstInside : box.Contains first) (lastInside : box.Contains last)
    {radius diameter floor anchorResidual firstResidual lastResidual : Rational}
    (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (firstGap : ∀ axis, Fraction.abs (first axis - anchor axis) ≤ diameter)
    (lastGap : ∀ axis, Fraction.abs (last axis - anchor axis) ≤ diameter)
    (anchorSmall : Fraction.abs (equation.eval anchor) ≤ anchorResidual)
    (firstSmall : Fraction.abs (equation.eval first) ≤ firstResidual)
    (lastSmall : Fraction.abs (equation.eval last) ≤ lastResidual)
    (positive : 0 < floor)
    (anchorPivot : floor ≤ Fraction.abs (PolynomialJet.gradient derivatives 2 anchor).s)
    (firstPivot : floor ≤ Fraction.abs (PolynomialJet.gradient derivatives 2 first).s)
    (lastPivot : floor ≤ Fraction.abs (PolynomialJet.gradient derivatives 2 last).s) :
    let gradient := PolynomialJet.gradient derivatives 2 anchor
    let physical := chordDeterminant (graphChord anchor first) (graphChord anchor last)
    Fraction.abs (normalChordArea derivatives anchor first last -
      projectiveGraphJacobian gradient (jet.hessian 2 anchor) * physical) ≤
        normalChordAllowance jet anchor first last radius diameter floor
          (firstResidual + anchorResidual) (lastResidual + anchorResidual) := by
  let gradient := PolynomialJet.gradient derivatives 2 anchor
  let matrix := Graph.hessian gradient.s (jet.hessian 2 anchor) (Graph.slope gradient)
  let a := graphChord anchor first
  let b := graphChord anchor last
  have regular : gradient.s ≠ 0 := by
    intro vanished
    have contradiction := positive.trans_le anchorPivot
    change 0 < Fraction.abs gradient.s at contradiction
    rw [vanished, abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)] at contradiction
    exact contradiction.false
  have firstPaid := Graph.abs_slopeSampleError_le_of_pivots jet 2 anchorInside firstInside magnitudes
    firstGap anchorSmall firstSmall positive anchorPivot firstPivot
  have lastPaid := Graph.abs_slopeSampleError_le_of_pivots jet 2 anchorInside lastInside magnitudes
    lastGap anchorSmall lastSmall positive anchorPivot lastPivot
  let predictedFirst := Graph.hessianPrediction matrix a.x a.y
  let predictedLast := Graph.hessianPrediction matrix b.x b.y
  let firstErr := Graph.slopeSampleBudget jet 2 anchor radius diameter floor (firstResidual + anchorResidual)
  let lastErr := Graph.slopeSampleBudget jet 2 anchor radius diameter floor (lastResidual + anchorResidual)
  let chordFirst := normalChord derivatives anchor first
  let chordLast := normalChord derivatives anchor last
  have area := abs_chordDeterminant_sub_le (first := chordFirst) (last := chordLast)
    (predictedFirst := predictedFirst) (predictedLast := predictedLast) (firstError := firstErr) (lastError := lastErr)
    firstPaid.1 firstPaid.2 lastPaid.1 lastPaid.2
  have read : chordDeterminant predictedFirst predictedLast =
      projectiveGraphJacobian gradient (jet.hessian 2 anchor) * chordDeterminant a b := by
    dsimp only [predictedFirst, predictedLast]
    rw [chordDeterminant_hessianPrediction, projectiveGraphJacobian_eq_hessian gradient _ regular]
  rw [read] at area
  exact area

end Purelib.Geometry.Surfaces.Implicit.GaussMap
