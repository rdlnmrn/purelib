module

public import Purelib.Polynomial.Dense.Bivariate.Resultant.Squarefree
public import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
-- Reduce the original derivative-resultant definition to its exact Sylvester matrix.
public import Purelib.Polynomial.Dense.Bivariate.Derivative
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.LinearAlgebra.Matrix.Determinant.Laplace.Bounds
import Purelib.LinearAlgebra.Matrix.Determinant.Laplace.Row
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Fin
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Uniform derivative separation from an original resultant floor

The original Sylvester determinant controls simultaneous smallness of
a specialized polynomial and its fibre derivative. A uniformly bounded
scaled evaluation row exposes that control without choosing or bounding a
pivot program.
-/

namespace Purelib.Polynomial.Dense.Bivariate.Resultant

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds.AccuracyRadius
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Multiplication
open Purelib.LinearAlgebra.PolynomialMatrix.Evaluation (evalMatrix evalMatrix_apply)

/-- Compute one positive quadrance majorant for all original Sylvester entries over the parameter box. -/
private def matrixBound (f g : Basic.DenseBivariate Canonical) (m n : Nat) (parameterBox : Box) : Rational :=
  let matrix := sylvester f g m n
  max 1 (List.Maximum.nonnegativeMaximum (List.ofFn fun row : Fin (m + n) =>
    List.Maximum.nonnegativeMaximum (List.ofFn fun column : Fin (m + n) =>
      Gaussian.Bounds.Box.denseEvalNormBound (matrix row column) parameterBox)))

/-- The common matrix bound dominates every exact evaluated Sylvester entry. -/
private theorem evalEntry_le {f g : Basic.DenseBivariate Canonical} {m n : Nat} {parameterBox : Box}
    {parameter : Canonical} (inside : parameterBox.Contains parameter) (row column : Fin (m + n)) :
    Norm.Basic.normSq (evalMatrix parameter (sylvester f g m n) row column) ≤ matrixBound f g m n parameterBox := by
  rw [evalMatrix_apply]
  apply (Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound _ inside).trans
  let entryBound (r c : Fin (m + n)) := Gaussian.Bounds.Box.denseEvalNormBound
    (sylvester f g m n r c) parameterBox
  let rowBound (r : Fin (m + n)) := List.Maximum.nonnegativeMaximum (List.ofFn (entryBound r))
  have inRow : entryBound row column ≤ rowBound row :=
    List.Maximum.le_nonnegativeMaximum_of_mem (List.OfFn.Basic.mem_ofFn.mpr ⟨column, rfl⟩)
  have inMatrix : rowBound row ≤ List.Maximum.nonnegativeMaximum (List.ofFn rowBound) :=
    List.Maximum.le_nonnegativeMaximum_of_mem (List.OfFn.Basic.mem_ofFn.mpr ⟨row, rfl⟩)
  exact inRow.trans (inMatrix.trans (Fraction.Order.Basic.le_max_right _ _))

/-- Powers of a rational number at least one are monotone in the natural exponent. -/
private theorem powerIndex_le {base : Rational} (one : 1 ≤ base) {first last : Nat}
    (ordered : first ≤ last) : base ^ first ≤ base ^ last := by
  induction ordered with
  | refl => exact le_rfl
  | @step earlier _ previous =>
    have nonnegative : 0 ≤ base := (show (0 : Rational) ≤ 1 by decide +kernel).trans one
    have lifted := Arithmetic.mul_le_mul_of_nonneg_left_direct one (Arithmetic.pow_nonneg_direct nonnegative earlier)
    rw [Rat.Fraction.Field.mul_one_direct, ← pow_succ] at lifted
    exact previous.trans lifted

/-- A sufficient common bound on the fixed-length evaluation monomials over the original fibre box. -/
private def monomialBound (size : Nat) (fibreBox : Box) : Rational :=
  (max 1 fibreBox.normSqBound) ^ size

/-- The power of the affine fibre coordinate obeys the same common monomial bound. -/
private theorem monomial_le {size : Nat} {fibreBox : Box} {point : Canonical}
    (inside : fibreBox.Contains point) {exponent : Nat} (small : exponent ≤ size) :
    Norm.Basic.normSq (point ^ exponent) ≤ monomialBound size fibreBox := by
  rewrite [Norm.Power.normSq_pow]
  exact (Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _)
    ((fibreBox.normSq_le_normSqBound inside).trans (Fraction.Order.Basic.le_max_right _ _)) exponent).trans
    (powerIndex_le (Fraction.Order.Basic.le_max_left _ _) small)

/-- The exact original determinant excludes simultaneous small specialized values.

The displayed common entry majorant dominates one. A single positive radius
is chosen from the determinant floor and the corresponding Laplace bound.
Both original polynomial readings below its scaled threshold would make
every entry of the evaluation-row replacement fit the same entry majorant.
-/
private theorem not_simultaneously_small (f g : Basic.DenseBivariate Canonical) (m n : Nat)
    (positiveSize : 0 < m + n) (firstShape : f.coeffs.length ≤ m + 1) (secondShape : g.coeffs.length ≤ n + 1)
    (parameterBox fibreBox : Box) {parameter point : Canonical}
    (parameterInside : parameterBox.Contains parameter) (pointInside : fibreBox.Contains point)
    {floor radius : Rational} (floorBound : floor ≤ Norm.Basic.normSq ((resultant f g m n).eval parameter))
    (radiusPositive : 0 < radius) (paid : radius ^ 2 * normBound (matrixBound f g m n parameterBox) (m + n) < floor)
    (firstSmall : Norm.Basic.normSq (Basic.eval f point parameter) ≤ radius ^ 2 / monomialBound (m + n) fibreBox)
    (secondSmall : Norm.Basic.normSq (Basic.eval g point parameter) ≤ radius ^ 2 / monomialBound (m + n) fibreBox) :
    False := by
  let size := m + n
  let original := evalMatrix parameter (sylvester f g m n)
  let selected : Fin size := ⟨0, positiveSize⟩
  let scale := Cast.CoordinateTaylor.ofCoordinate radius
  let vector := Vector.Basic.vectorOfFn (fun row : Fin size => scale⁻¹ * point ^ row.val)
  let modified := matrixOfFn (fun row column : Fin size =>
    if row = selected then vectorMatrix vector original column else original row column)
  have scaleNonzero : scale ≠ 0 := fun zero => radiusPositive.ne' (congrArg Canonical.re zero)
  have normScale : Norm.Basic.normSq (scale⁻¹) = (radius ^ 2)⁻¹ := by
    rw [Norm.Basic.normSq_eq_canonical, Canonical.normSq_inv scale scaleNonzero, Cast.ofCoordinate_normSq]
  have squarePositive := Arithmetic.pow_pos_direct radiusPositive 2
  have monomialsPositive : 0 < monomialBound size fibreBox := Arithmetic.pow_pos_direct
    ((show (0 : Rational) < 1 by decide +kernel).trans_le (Fraction.Order.Basic.le_max_left _ _)) size
  have entryRead (column : Fin size) :
      vectorMatrix vector original column =
        scale⁻¹ * sumFin (fun row : Fin size => original row column * point ^ row.val) := by
    rw [vectorMatrix_apply, ← sumFin_mul_left]
    apply sumFin_congr
    intro row
    rw [Vector.Basic.vectorOfFn_apply]
    ring1
  have combinedBound (polynomial : Basic.DenseBivariate Canonical) (exponent : Nat) (exponentLe : exponent ≤ size)
      (small : Norm.Basic.normSq (Basic.eval polynomial point parameter) ≤ radius ^ 2 / monomialBound size fibreBox) :
      Norm.Basic.normSq (scale⁻¹ * (point ^ exponent * Basic.eval polynomial point parameter)) ≤
        matrixBound f g m n parameterBox := by
    rw [Norm.Basic.normSq_mul, Norm.Basic.normSq_mul, normScale]
    have powerBound := monomial_le pointInside exponentLe
    have product := Arithmetic.mul_le_mul_direct powerBound small
      (Norm.Basic.normSq_nonneg _) monomialsPositive.le
    have multiplied := Arithmetic.mul_le_mul_of_nonneg_left_direct product
      (Fraction.Order.Field.inv_pos_direct squarePositive).le
    have cancel : (radius ^ 2)⁻¹ * (monomialBound size fibreBox * (radius ^ 2 / monomialBound size fibreBox)) = 1 := by
      rw [Rat.Fraction.Field.mul_comm (monomialBound size fibreBox) _,
        Rat.Fraction.Field.div_mul_cancel_of_ne _ _ monomialsPositive.ne',
        Rat.Fraction.Field.inv_mul_cancel _ squarePositive.ne']
    exact (multiplied.trans_eq cancel).trans (Fraction.Order.Basic.le_max_left _ _)
  have modifiedBound (row column : Fin size) :
      Norm.Basic.normSq (modified row column) ≤ matrixBound f g m n parameterBox := by
    unfold modified
    rewrite [matrixOfFn_apply]
    by_cases equal : row = selected
    · rewrite [ite_eq_left equal, entryRead]
      rcases Data.Fin.addCases_split column with ⟨left, rfl⟩ | ⟨right, rfl⟩
      · rewrite [leftColumnPowerSum f g m n secondShape]
        exact combinedBound g left.val (Nat.le_trans left.isLt.le (Nat.le_add_right m n)) secondSmall
      · rewrite [rightColumnPowerSum f g m n firstShape]
        exact combinedBound f right.val (Nat.le_trans right.isLt.le (Nat.le_add_left n m)) firstSmall
    · rewrite [ite_eq_right equal]
      exact evalEntry_le parameterInside row column
  have scaled := determinant_rowCombination original modified (by decide +kernel) vector selected
    (fun row column different => by
      unfold modified
      rewrite [matrixOfFn_apply, ite_eq_right different]
      rfl)
    (fun column => by unfold modified; rewrite [matrixOfFn_apply, ite_eq_left rfl]; rfl)
  have weight : vector selected = scale⁻¹ := by
    change Vector.Basic.vectorOfFn (fun row : Fin size => scale⁻¹ * point ^ row.val) selected = _
    rw [Vector.Basic.vectorOfFn_apply]
    change scale⁻¹ * point ^ 0 = _
    rw [pow_zero, mul_one]
  have upper := normSq_scalarDeterminant_le
    ((show (0 : Rational) ≤ 1 by decide +kernel).trans (Fraction.Order.Basic.le_max_left 1 _))
    size modified modifiedBound
  have determinantRead : (resultant f g m n).eval parameter = scalarDeterminant size original :=
    eval_resultant f g m n parameter
  rw [scaled, weight, ← determinantRead, Norm.Basic.normSq_mul, normScale] at upper
  have divided : Norm.Basic.normSq ((resultant f g m n).eval parameter) / radius ^ 2 ≤
      normBound (matrixBound f g m n parameterBox) size := by
    change Norm.Basic.normSq ((resultant f g m n).eval parameter) * (radius ^ 2)⁻¹ ≤ _
    rw [Rat.Fraction.Field.mul_comm]
    exact upper
  have lower := (Fraction.Order.Field.div_le_iff_pos squarePositive).mp divided
  rw [Rat.Fraction.Field.mul_comm] at lower
  exact not_lt_of_ge (floorBound.trans lower) paid

set_option genInjectivity false in
/-- One retained derivative-separation threshold common to the original specialized fibres.

The exact resultant floor and the displayed common parameter and fibre boxes
index the certificate. The same positive threshold controls small residuals
and bounds the derivative quadrance at each admissible parameter.
-/
public structure SeparationBudget (family : Basic.DenseBivariate Canonical) (degree : Nat)
    (parameterBox fibreBox : Box) (floor : Rational) where
  /-- The common positive threshold computed before the individual fibre queries. -/
  threshold : Rational
  /-- The original threshold is strictly positive. -/
  positive : 0 < threshold
  /-- The exact original derivative quadrance on every permitted specialized fibre. -/
  lower : ∀ {parameter point : Canonical}, parameterBox.Contains parameter → fibreBox.Contains point →
    floor ≤ Norm.Basic.normSq ((derivativeResultant family degree).eval parameter) →
    Norm.Basic.normSq (Basic.eval family point parameter) ≤ threshold →
    threshold ≤ Norm.Basic.normSq (Basic.eval (Derivative.outer family) point parameter)

constructive_injectivity SeparationBudget

/-- Derive and cache a uniform derivative-separation budget from a positive original resultant floor.

The computed threshold depends only on the original coefficient table, degree,
boxes and floor. The indexed query proof refers to the same original family.
-/
public def prepareSeparation (family : Basic.DenseBivariate Canonical) (degree : Nat)
    (degreePositive : 0 < degree) (shape : family.coeffs.length ≤ degree + 1)
    (parameterBox fibreBox : Box) (floor : Rational) (floorPositive : 0 < floor) :
    SeparationBudget family degree parameterBox fibreBox floor := by
  let derivative := Derivative.outer family
  let size := degree + (degree - 1)
  let determinantBound := normBound (matrixBound family derivative degree (degree - 1) parameterBox) size
  have entryPositive : 0 < matrixBound family derivative degree (degree - 1) parameterBox :=
    (show (0 : Rational) < 1 by decide +kernel).trans_le (Fraction.Order.Basic.le_max_left _ _)
  have determinantPositive := normBound_pos entryPositive size
  have targetPositive := Fraction.Order.Field.div_pos_direct floorPositive determinantPositive
  let radius := accuracyRadius (floor / determinantBound)
  have radiusPositive := accuracyRadius_pos targetPositive
  let threshold := radius ^ 2 / monomialBound size fibreBox
  have monomialsPositive : 0 < monomialBound size fibreBox := Arithmetic.pow_pos_direct
    ((show (0 : Rational) < 1 by decide +kernel).trans_le (Fraction.Order.Basic.le_max_left _ _)) size
  have thresholdPositive := Fraction.Order.Field.div_pos_direct (Arithmetic.pow_pos_direct radiusPositive 2)
    monomialsPositive
  have paid : radius ^ 2 * determinantBound < floor :=
    (Fraction.Order.Field.lt_div_iff_pos determinantPositive).mp (accuracyRadius_sq_lt targetPositive)
  have sizePositive : 0 < size := degreePositive.trans_le (Nat.le_add_right _ _)
  have derivativeShape : derivative.coeffs.length ≤ (degree - 1) + 1 := by
    change (Derivative.outer family).coeffs.length ≤ _
    rewrite [Derivative.outer_coeffs_length]
    omega0
  refine ⟨threshold, thresholdPositive, ?_⟩
  intro parameter point inside pointInside floorBound small
  apply Arithmetic.le_of_not_gt_direct
  intro derivativeSmall
  exact not_simultaneously_small family derivative degree (degree - 1) sizePositive shape derivativeShape
    parameterBox fibreBox inside pointInside floorBound radiusPositive paid small derivativeSmall.le

/-- Use the same retained uniform budget on the original specialized polynomial. -/
public def SeparationBudget.atParameter {family : Basic.DenseBivariate Canonical} {degree : Nat}
    {parameterBox fibreBox : Box} {floor : Rational}
    (budget : SeparationBudget family degree parameterBox fibreBox floor) {parameter : Canonical}
    (inside : parameterBox.Contains parameter)
    (floorBound : floor ≤ Norm.Basic.normSq ((derivativeResultant family degree).eval parameter)) :
    Gaussian.Derivative.Separation.Basic.Certificate (Specialization.atInner parameter family) fibreBox := by
  refine ⟨budget.threshold, budget.positive, budget.threshold, budget.positive, ?_⟩
  intro point pointInside small
  rw [Specialization.eval_atInner] at small
  have lower := budget.lower inside pointInside floorBound small
  rw [Derivative.eval_outer] at lower
  exact lower

/-- Both scales of the original fibre certificate read the same retained common threshold. -/
public theorem SeparationBudget.atParameter_scales {family : Basic.DenseBivariate Canonical} {degree : Nat}
    {parameterBox fibreBox : Box} {floor : Rational}
    (budget : SeparationBudget family degree parameterBox fibreBox floor) {parameter : Canonical}
    (inside : parameterBox.Contains parameter)
    (floorBound : floor ≤ Norm.Basic.normSq ((derivativeResultant family degree).eval parameter)) :
    (budget.atParameter inside floorBound).threshold = budget.threshold ∧
      (budget.atParameter inside floorBound).margin = budget.threshold :=
  ⟨rfl, rfl⟩

end Purelib.Polynomial.Dense.Bivariate.Resultant
