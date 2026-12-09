module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
public import Purelib.Calculus.Jet.Quadratic.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Data.Gaussian.Field
public import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Quantitative polynomial inverse bounds on small rational boxes

The original box Taylor bound controls the exact quadratic remainder.
On a sufficiently small subbox, a positive derivative-quadrance margin
absorbs that remainder and bounds input displacement by value displacement.
All points, bounds and comparisons are finite Gaussian-rational data.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Inverse

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational

/-- A derivative margin and a paid small-box Taylor budget bound inverse displacement.

Both displayed points lie in the same retained subbox of the original
ambient box. Derivative separation at the second point and the subbox's
squared diagonal absorb the Taylor remainder using the original coefficient
bound; no root or completed inverse function is assumed.
-/
theorem normSq_sub_le
    (polynomial : CoefficientPolynomial)
    {ambient small : Geometry.Rational.Box} (refines : small.Refines ambient)
    {margin : Fraction.Rational} (positive : 0 < margin)
    (diagonal : small.diagonalSq ≤ margin / (4 * Taylor.denseTaylorRemainderBound polynomial ambient))
    {first second : Gaussian.Basic.Canonical}
    (firstInside : small.Contains first) (secondInside : small.Contains second)
    (derivativeLower : margin ≤
      Gaussian.Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative polynomial).eval second)) :
    Gaussian.Norm.Basic.normSq (first - second) ≤
      4 * Gaussian.Norm.Basic.normSq (polynomial.eval first - polynomial.eval second) / margin := by
  let displacement := Gaussian.Norm.Basic.normSq (first - second)
  let difference := Gaussian.Norm.Basic.normSq (polynomial.eval first - polynomial.eval second)
  let coefficient := Taylor.denseTaylorRemainderBound polynomial ambient
  let remainder := polynomial.eval first - polynomial.eval second -
    (Dense.Gaussian.GCD.derivative polynomial).eval second * (first - second)
  have coefficientPositive : 0 < coefficient := Taylor.denseTaylorRemainderBound_pos polynomial ambient
  have displacementNonnegative : 0 ≤ displacement := Gaussian.Norm.Basic.normSq_nonneg _
  have displacementSmall : displacement ≤ margin / (4 * coefficient) :=
    (small.normSq_sub_le_diagonalSq firstInside secondInside).trans diagonal
  have productSmall : displacement * (4 * coefficient) ≤ margin :=
    (Fraction.Order.Field.le_div_iff_pos
      (Arithmetic.mul_pos_direct (by decide) coefficientPositive)).mp displacementSmall
  have halfBudget : 2 * coefficient * displacement ≤ margin / 2 := by
    apply (Fraction.Order.Field.le_div_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
    calc
      (2 * coefficient * displacement) * 2 = displacement * (4 * coefficient) := by ring1
      _ ≤ margin := productSmall
  have remainderBound : Gaussian.Norm.Basic.normSq remainder ≤ coefficient * displacement ^ 2 :=
    Taylor.normSq_dense_taylor_remainder_le_denseTaylorRemainderBound polynomial
      (refines.contains firstInside) (refines.contains secondInside)
  have identity : (Dense.Gaussian.GCD.derivative polynomial).eval second * (first - second) =
      (polynomial.eval first - polynomial.eval second) - remainder := by
    unfold remainder
    ring1
  have linearBound : margin * displacement ≤ 2 * difference + (margin / 2) * displacement := by
    calc
      margin * displacement ≤
          Gaussian.Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative polynomial).eval second) * displacement :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct derivativeLower displacementNonnegative
      _ = Gaussian.Norm.Basic.normSq
          ((Dense.Gaussian.GCD.derivative polynomial).eval second * (first - second)) :=
        (Gaussian.Norm.Basic.normSq_mul _ _).symm
      _ = Gaussian.Norm.Basic.normSq ((polynomial.eval first - polynomial.eval second) - remainder) := by
        rw [identity]
      _ ≤ 2 * (difference + Gaussian.Norm.Basic.normSq remainder) :=
        Gaussian.Norm.Bounds.normSq_sub_le_two _ _
      _ ≤ 2 * (difference + coefficient * displacement ^ 2) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl difference) remainderBound)
          (by decide)
      _ = 2 * difference + (2 * coefficient * displacement) * displacement := by ring1
      _ ≤ 2 * difference + (margin / 2) * displacement :=
        Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (2 * difference))
          (Arithmetic.mul_le_mul_of_nonneg_right_direct halfBudget displacementNonnegative)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct linearBound
    (show (0 : Fraction.Rational) ≤ 2 by decide)
  have leftIdentity : 2 * (margin * displacement) = margin * displacement + margin * displacement := by ring1
  have rightIdentity : 2 * (2 * difference + (margin / 2) * displacement) =
      4 * difference + margin * displacement := by
    calc
      2 * (2 * difference + (margin / 2) * displacement) =
          4 * difference + ((margin / 2) * 2) * displacement := by ring1
      _ = 4 * difference + margin * displacement := by
        rw [Fraction.Field.div_mul_cancel_of_ne margin 2 (by decide)]
  rw [leftIdentity, rightIdentity] at scaled
  have cancelled := Arithmetic.le_of_add_le_add_right_direct scaled
  apply (Fraction.Order.Field.le_div_iff_pos positive).mpr
  exact (Fraction.Field.mul_comm displacement margin).trans_le cancelled

/-- The reciprocal derivative bounds the exact inverse first-order error on the polynomial graph.

The two displayed points lie in the original ambient box. A positive
derivative margin at the second point bounds division of the original
polynomial Taylor remainder by that same actual derivative.
-/
theorem normSq_inverse_taylor_remainder_le
    (polynomial : CoefficientPolynomial)
    {ambient : Geometry.Rational.Box} {margin : Fraction.Rational} (positive : 0 < margin)
    {first second : Gaussian.Basic.Canonical} (firstInside : ambient.Contains first)
    (secondInside : ambient.Contains second)
    (derivativeLower : margin ≤ Gaussian.Norm.Basic.normSq
      ((Dense.Gaussian.GCD.derivative polynomial).eval second)) :
    Gaussian.Norm.Basic.normSq (first - second -
      (polynomial.eval first - polynomial.eval second) / (Dense.Gaussian.GCD.derivative polynomial).eval second) ≤
      Taylor.denseTaylorRemainderBound polynomial ambient * Gaussian.Norm.Basic.normSq (first - second) ^ 2 /
        margin := by
  let slope := (Dense.Gaussian.GCD.derivative polynomial).eval second
  let remainder := polynomial.eval first - polynomial.eval second - slope * (first - second)
  have slopePositive : 0 < Gaussian.Norm.Basic.normSq slope := positive.trans_le derivativeLower
  have slopeNonzero : slope ≠ 0 := by
    intro zero
    rw [zero, Gaussian.Norm.Basic.normSq_zero] at slopePositive
    exact (by decide : ¬ (0 : Fraction.Rational) < 0) slopePositive
  have cancellation := Gaussian.Basic.Canonical.mul_inv_cancel slope slopeNonzero
  have identity : first - second - (polynomial.eval first - polynomial.eval second) / slope =
      -(remainder / slope) := by
    change first - second - (polynomial.eval first - polynomial.eval second) * slope⁻¹ = -(remainder * slope⁻¹)
    calc
      first - second - (polynomial.eval first - polynomial.eval second) * slope⁻¹ =
          -(remainder * slope⁻¹) + (1 - slope * slope⁻¹) * (first - second) := by
            unfold remainder
            ring1
      _ = -(remainder * slope⁻¹) := by rw [cancellation]; ring1
  have remainderBound := Taylor.normSq_dense_taylor_remainder_le_denseTaylorRemainderBound polynomial
    firstInside secondInside
  rw [identity, Gaussian.Norm.Basic.normSq_neg, Gaussian.Field.normSq_div _ _ slopeNonzero]
  calc
    Gaussian.Norm.Basic.normSq remainder * (Gaussian.Norm.Basic.normSq slope)⁻¹ ≤
        (Taylor.denseTaylorRemainderBound polynomial ambient * Gaussian.Norm.Basic.normSq (first - second) ^ 2) *
          (Gaussian.Norm.Basic.normSq slope)⁻¹ :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct remainderBound
        (Fraction.Order.Field.inv_pos_direct slopePositive).le
    _ = (Taylor.denseTaylorRemainderBound polynomial ambient * Gaussian.Norm.Basic.normSq (first - second) ^ 2) /
        Gaussian.Norm.Basic.normSq slope := (Fraction.Field.div_eq_mul_inv_direct _ _).symm
    _ ≤ (Taylor.denseTaylorRemainderBound polynomial ambient * Gaussian.Norm.Basic.normSq (first - second) ^ 2) /
        margin :=
      Fraction.Order.Field.div_le_div_of_nonneg_left_direct
        (Arithmetic.mul_nonneg_direct (Taylor.denseTaylorRemainderBound_pos polynomial ambient).le
          (Arithmetic.pow_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg _) 2)) positive
        derivativeLower

/-- A paid small-box budget gives a uniform quadratic inverse remainder in the actual polynomial-value increment. -/
theorem normSq_inverse_taylor_remainder_le_box
    (polynomial : CoefficientPolynomial)
    {ambient small : Geometry.Rational.Box} (refines : small.Refines ambient)
    {margin : Fraction.Rational} (positive : 0 < margin)
    (diagonal : small.diagonalSq ≤ margin / (4 * Taylor.denseTaylorRemainderBound polynomial ambient))
    {first second : Gaussian.Basic.Canonical}
    (firstInside : small.Contains first) (secondInside : small.Contains second)
    (derivativeLower : margin ≤ Gaussian.Norm.Basic.normSq
      ((Dense.Gaussian.GCD.derivative polynomial).eval second)) :
    Gaussian.Norm.Basic.normSq (first - second -
      (polynomial.eval first - polynomial.eval second) / (Dense.Gaussian.GCD.derivative polynomial).eval second) ≤
      (16 * Taylor.denseTaylorRemainderBound polynomial ambient / margin ^ 3) *
        Gaussian.Norm.Basic.normSq (polynomial.eval first - polynomial.eval second) ^ 2 := by
  let coefficient := Taylor.denseTaylorRemainderBound polynomial ambient
  let difference := Gaussian.Norm.Basic.normSq (polynomial.eval first - polynomial.eval second)
  have movement := normSq_sub_le polynomial refines positive diagonal firstInside secondInside derivativeLower
  have squared := Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) movement 2
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct squared
    (Taylor.denseTaylorRemainderBound_pos polynomial ambient).le
  have estimate := Arithmetic.mul_le_mul_of_nonneg_right_direct scaled
    (Fraction.Order.Field.inv_pos_direct positive).le
  calc
    _ ≤ coefficient * Gaussian.Norm.Basic.normSq (first - second) ^ 2 / margin :=
      normSq_inverse_taylor_remainder_le polynomial positive
        (refines.contains firstInside) (refines.contains secondInside) derivativeLower
    _ ≤ coefficient * (4 * difference / margin) ^ 2 / margin := estimate
    _ = (16 * coefficient / margin ^ 3) * difference ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct _ margin, Fraction.Field.div_eq_mul_inv_direct _ margin,
        Fraction.Field.div_eq_mul_inv_direct _ (margin ^ 3), Fraction.Field.inv_pow_direct]
      ring1

/-- Construct the actual inverse first jet with a uniform quadratic factor on the paid source box.

The increment is the original polynomial-value difference, the output and
base are the original displayed points, and the slope is the reciprocal
of the actual derivative at the base. The coefficient-computed factor is
independent of both points and uses the retained derivative margin.
-/
@[expose] def inverseJet
    (polynomial : CoefficientPolynomial)
    {ambient small : Geometry.Rational.Box} (refines : small.Refines ambient)
    {margin : Fraction.Rational} (positive : 0 < margin)
    (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient = Taylor.denseTaylorRemainderBound polynomial ambient)
    (diagonal : small.diagonalSq ≤ margin / (4 * coefficient))
    {first second : Gaussian.Basic.Canonical}
    (firstInside : small.Contains first) (secondInside : small.Contains second)
    (derivativeLower : margin ≤ Gaussian.Norm.Basic.normSq
      ((Dense.Gaussian.GCD.derivative polynomial).eval second)) :
    Calculus.Jet.Quadratic.Basic.Certificate (polynomial.eval first - polynomial.eval second) where
  base := second
  slope := ((Dense.Gaussian.GCD.derivative polynomial).eval second)⁻¹
  output := first
  remainder := first - second -
    (polynomial.eval first - polynomial.eval second) / (Dense.Gaussian.GCD.derivative polynomial).eval second
  expansion := rfl
  factor := 16 * coefficient / margin ^ 3
  factor_nonneg := by
    rw [coefficient_eq]
    exact Fraction.Order.Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide)
        (Taylor.denseTaylorRemainderBound_pos polynomial ambient).le)
      (Arithmetic.pow_nonneg_direct positive.le 3)
  remainder_le := by
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical
      (first - second - (polynomial.eval first - polynomial.eval second) /
        (Dense.Gaussian.GCD.derivative polynomial).eval second),
      ← Gaussian.Norm.Basic.normSq_eq_canonical (polynomial.eval first - polynomial.eval second)]
    rw [coefficient_eq]
    have originalDiagonal :
        small.diagonalSq ≤ margin / (4 * Taylor.denseTaylorRemainderBound polynomial ambient) := by
      rw [← coefficient_eq]
      exact diagonal
    exact normSq_inverse_taylor_remainder_le_box polynomial refines positive originalDiagonal firstInside
      secondInside derivativeLower

/-- Actual paired polynomial readings have a first-order graph bound with both finite equation residuals.

The two source points lie in one retained source box, and the two target
points lie in one retained target box. A positive derivative-quadrance
margin at the target base pays division. Both original Taylor coefficients
and both actual graph residuals remain in the displayed squared error.
-/
theorem normSq_graph_taylor_remainder_le (source target : CoefficientPolynomial)
    {sourceBox targetBox : Geometry.Rational.Box} {margin : Fraction.Rational} (positive : 0 < margin)
    {sourceFirst sourceLast targetFirst targetLast : Gaussian.Basic.Canonical}
    (sourceFirstInside : sourceBox.Contains sourceFirst) (sourceLastInside : sourceBox.Contains sourceLast)
    (targetFirstInside : targetBox.Contains targetFirst) (targetLastInside : targetBox.Contains targetLast)
    (derivativeLower : margin ≤ Gaussian.Norm.Basic.normSq
      ((Dense.Gaussian.GCD.derivative target).eval targetLast)) :
    Gaussian.Norm.Basic.normSq (targetFirst - targetLast -
      ((Dense.Gaussian.GCD.derivative source).eval sourceLast * (sourceFirst - sourceLast)) /
        (Dense.Gaussian.GCD.derivative target).eval targetLast) ≤
      4 * (Taylor.denseTaylorRemainderBound source sourceBox *
          Gaussian.Norm.Basic.normSq (sourceFirst - sourceLast) ^ 2 +
        Taylor.denseTaylorRemainderBound target targetBox *
          Gaussian.Norm.Basic.normSq (targetFirst - targetLast) ^ 2 +
        Gaussian.Norm.Basic.normSq (target.eval targetFirst - source.eval sourceFirst) +
        Gaussian.Norm.Basic.normSq (target.eval targetLast - source.eval sourceLast)) / margin := by
  let sourceSlope := (Dense.Gaussian.GCD.derivative source).eval sourceLast
  let targetSlope := (Dense.Gaussian.GCD.derivative target).eval targetLast
  let sourceRemainder := source.eval sourceFirst - source.eval sourceLast -
    sourceSlope * (sourceFirst - sourceLast)
  let targetRemainder := target.eval targetFirst - target.eval targetLast -
    targetSlope * (targetFirst - targetLast)
  let residual := (target.eval targetFirst - source.eval sourceFirst) -
    (target.eval targetLast - source.eval sourceLast)
  let displacement := targetSlope * (targetFirst - targetLast) - sourceSlope * (sourceFirst - sourceLast)
  have sourceBound := Taylor.normSq_dense_taylor_remainder_le_denseTaylorRemainderBound source
    sourceFirstInside sourceLastInside
  have targetBound := Taylor.normSq_dense_taylor_remainder_le_denseTaylorRemainderBound target
    targetFirstInside targetLastInside
  have residualBound := Gaussian.Norm.Bounds.normSq_sub_le_two
    (target.eval targetFirst - source.eval sourceFirst) (target.eval targetLast - source.eval sourceLast)
  have remainderBound := (Gaussian.Norm.Bounds.normSq_sub_le_two sourceRemainder targetRemainder).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct sourceBound targetBound)
      (by decide : (0 : Fraction.Rational) ≤ 2))
  have identity : displacement = residual + (sourceRemainder - targetRemainder) := by
    unfold displacement residual sourceRemainder targetRemainder
    ring1
  have numerator := (congrArg Gaussian.Norm.Basic.normSq identity).trans_le
    ((Gaussian.Norm.Bounds.normSq_add_le_two residual (sourceRemainder - targetRemainder)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct residualBound remainderBound) (by decide : (0 : Fraction.Rational) ≤ 2)))
  have targetPositive : 0 < Gaussian.Norm.Basic.normSq targetSlope := positive.trans_le derivativeLower
  have targetNonzero : targetSlope ≠ 0 := by
    intro zero
    rewrite [zero, Gaussian.Norm.Basic.normSq_zero] at targetPositive
    exact (by decide : ¬ (0 : Fraction.Rational) < 0) targetPositive
  have cancelled := Gaussian.Basic.Canonical.mul_inv_cancel targetSlope targetNonzero
  have difference : targetFirst - targetLast - sourceSlope * (sourceFirst - sourceLast) / targetSlope =
      displacement / targetSlope := by
    change targetFirst - targetLast - (sourceSlope * (sourceFirst - sourceLast)) * targetSlope⁻¹ =
      displacement * targetSlope⁻¹
    calc
      _ = displacement * targetSlope⁻¹ + (1 - targetSlope * targetSlope⁻¹) * (targetFirst - targetLast) := by
        unfold displacement
        ring1
      _ = _ := by rewrite [cancelled]; ring1
  rewrite [difference, Gaussian.Field.normSq_div _ _ targetNonzero]
  calc
    Gaussian.Norm.Basic.normSq displacement * (Gaussian.Norm.Basic.normSq targetSlope)⁻¹ =
        Gaussian.Norm.Basic.normSq displacement / Gaussian.Norm.Basic.normSq targetSlope :=
      (Fraction.Field.div_eq_mul_inv_direct _ _).symm
    _ ≤ Gaussian.Norm.Basic.normSq displacement / margin :=
      Fraction.Order.Field.div_le_div_of_nonneg_left_direct
        (Gaussian.Norm.Basic.normSq_nonneg _) positive derivativeLower
    _ ≤ _ := Fraction.Order.Field.divide_mono (numerator.trans_eq (by ring1)) positive

end Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Inverse
