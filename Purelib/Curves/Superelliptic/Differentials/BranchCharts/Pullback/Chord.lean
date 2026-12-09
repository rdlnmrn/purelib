module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Pullback
public import Purelib.Curves.Superelliptic.Charts.Branch.Inverse
import Purelib.RootIsolation.Track.Inverse.Target
import Purelib.Polynomial.Power.Gaussian.Jet
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.Bounds
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Chord remainder of the actual paid higher-degree branch map -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Coordinate

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive (reverse_target_chord_le_of_near_endpoints)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.RootIsolation.Track.Inverse.Neighborhood (CoordinateSamples Sample)
open Purelib.Polynomial.Power.Gaussian (quadraticJet quadraticJet_slope rootPolynomial rootPolynomial_eval)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
  (denseLipschitzBound normSq_eval_sub_eval_le_denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
  (denseTaylorRemainderBound denseTaylorRemainderBound_pos)

/-- The same derivative composes the original power remainder with the paid inverse remainder. -/
private theorem compose_paid_chord (first last displacement powerDisplacement powerSlope derivative : Canonical)
    (lipschitz taylor inverseFactor margin residual : Rational) (marginPositive : 0 < margin)
    (factorNonnegative : 0 ≤ inverseFactor)
    (lower : margin ≤ normSq derivative)
    (powerMovement : normSq powerDisplacement ≤ lipschitz * normSq displacement)
    (powerError : normSq (powerDisplacement - powerSlope * displacement) ≤ taylor * normSq displacement ^ 2)
    (inverseError : normSq (last - first - powerDisplacement / derivative) ≤
      32 * inverseFactor * (normSq powerDisplacement + residual) ^ 2 + 4 * residual / margin) :
    normSq (last - first - (powerSlope * derivative⁻¹) * displacement) ≤
      (128 * inverseFactor * lipschitz ^ 2 + 2 * taylor / margin) * normSq displacement ^ 2 +
        128 * inverseFactor * residual ^ 2 + 8 * residual / margin := by
  have derivativeNonzero : derivative ≠ 0 := by
    intro bad
    have impossible := marginPositive.trans_le lower
    rw [bad, normSq_zero] at impossible
    exact (by decide : ¬ (0 : Rational) < 0) impossible
  let powerRemainder := powerDisplacement - powerSlope * displacement
  let inverseRemainder := last - first - powerDisplacement / derivative
  have moved : normSq (powerRemainder / derivative) ≤ (taylor * normSq displacement ^ 2) / margin := by
    rw [Gaussian.Field.normSq_div _ _ derivativeNonzero]
    calc
      _ = normSq powerRemainder / normSq derivative := (Fraction.Field.div_eq_mul_inv_direct _ _).symm
      _ ≤ normSq powerRemainder / margin :=
        Field.div_le_div_of_nonneg_left_direct (normSq_nonneg powerRemainder) marginPositive lower
      _ ≤ _ := Field.divide_mono powerError marginPositive
  have identity : last - first - (powerSlope * derivative⁻¹) * displacement =
      inverseRemainder + powerRemainder / derivative := by
    change last - first - (powerSlope * derivative⁻¹) * displacement =
      (last - first - powerDisplacement * derivative⁻¹) +
        (powerDisplacement - powerSlope * displacement) * derivative⁻¹
    ring1
  have combined := (normSq_add_le_two inverseRemainder (powerRemainder / derivative)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct inverseError moved) (by decide))
  have powerSquared := Arithmetic.pow_le_pow_direct (normSq_nonneg powerDisplacement) powerMovement 2
  have nonnegative : 0 ≤ 32 * inverseFactor :=
    Arithmetic.mul_nonneg_direct (by decide) factorNonnegative
  have sums : (normSq powerDisplacement + residual) ^ 2 ≤
      2 * ((lipschitz * normSq displacement) ^ 2 + residual ^ 2) :=
    (Bounds.Square.add_sq_le_two (normSq powerDisplacement) residual).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct powerSquared (Basic.le_refl _)) (by decide))
  rw [identity]
  calc
    _ ≤ 2 * ((32 * inverseFactor * (normSq powerDisplacement + residual) ^ 2 + 4 * residual / margin) +
      (taylor * normSq displacement ^ 2) / margin) := combined
    _ ≤ 2 * ((32 * inverseFactor * (2 * ((lipschitz * normSq displacement) ^ 2 + residual ^ 2)) +
      4 * residual / margin) + (taylor * normSq displacement ^ 2) / margin) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct sums nonnegative) (Basic.le_refl _))
          (Basic.le_refl _)) (by decide)
    _ = _ := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1

/-- The exact original positive-power Taylor estimate at the displayed base. -/
private theorem power_chord_remainder (degree : Nat.Positive.RootDegree) (box : Purelib.Geometry.Rational.Box)
    {first last : Canonical} (firstInside : box.Contains first) (lastInside : box.Contains last) :
    let polynomial := rootPolynomial 0 degree
    let slope := (degree.value : Canonical) * first ^ (degree.value - 1)
    normSq (last ^ degree.value - first ^ degree.value - slope * (last - first)) ≤
      denseTaylorRemainderBound polynomial box * normSq (last - first) ^ 2 := by
  intro polynomial slope
  let taylor := denseTaylorRemainderBound polynomial box
  let jet := quadraticJet degree box taylor rfl last first lastInside firstInside
  have error := jet.remainder_le
  change Canonical.normSq (last ^ degree.value - first ^ degree.value - (last - first) * jet.slope) ≤
    taylor * Canonical.normSq (last - first) ^ 2 at error
  have read : jet.slope = slope := quadraticJet_slope degree box taylor rfl last first lastInside firstInside
  rw [read, Gaussian.Basic.mul_comm (last - first), ← Gaussian.Norm.Basic.normSq_eq_canonical,
    ← Gaussian.Norm.Basic.normSq_eq_canonical] at error
  exact error

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {family : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {first last : Canonical} {firstInside : (family.box index).Contains first}
  {lastInside : (family.box index).Contains last}

/-- The original higher-degree inverse remainder has a nonnegative chord coefficient. -/
private theorem inverse_chord_factor_nonneg (family : Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (index : Fin curve.polynomial.natDegree) :
    0 ≤ 16 * (family.inverseNeighborhood higher index).remainder / (family.separation higher).margin ^ 3 := by
  let inverse := family.inverseNeighborhood higher index
  have bound := (denseTaylorRemainderBound_pos curve.polynomial (largeSquareBox curve.polynomial)).le
  have remainder : 0 ≤ inverse.remainder := inverse.remainder_eq ▸ bound
  exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) remainder)
    (Arithmetic.pow_nonneg_direct (family.separation higher).margin_pos.le 3)

/-- Bound the actual paid branch chord at the same slope sample used by the original first coordinate.

The two endpoint readings keep independent paid stages. The quadratic
part uses the retained inverse margin and Taylor coefficient and the
same positive power on the original chart box. Both paid residual
allowances remain explicit, including for coincident power targets.
-/
public theorem paid_chord_remainder_le (higher : 1 < curve.polynomial.natDegree)
    (base : Coordinate family index first firstInside) (output : Coordinate family index last lastInside)
    (baseStage outputStage : Nat) :
    let inverse := family.inverseNeighborhood higher index
    let margin := (family.separation higher).margin
    let inverseFactor := 16 * inverse.remainder / margin ^ 3
    let power := rootPolynomial 0 ⟨sheets, family.sheetsPositive⟩
    let lipschitz := denseLipschitzBound power (family.box index)
    let taylor := denseTaylorRemainderBound power (family.box index)
    let residual := quarterRadius 1 outputStage + quarterRadius 1 baseStage
    normSq (output.paidReading outputStage - base.paidReading baseStage -
      base.paidSlope.sample baseStage * (last - first)) ≤
      (128 * inverseFactor * lipschitz ^ 2 + 2 * taylor / margin) * normSq (last - first) ^ 2 +
        128 * inverseFactor * residual ^ 2 + 8 * residual / margin := by
  intro inverse margin inverseFactor power lipschitz taylor residual
  let degree : Nat.Positive.RootDegree := ⟨sheets, family.sheetsPositive⟩
  let baseCache := base.inverseCoordinate higher
  let outputCache := output.inverseCoordinate higher
  let baseSamples := CoordinateSamples.ofCoordinate (neighborhood := inverse) baseCache
  let outputSamples := CoordinateSamples.ofCoordinate (neighborhood := inverse) outputCache
  let derivative := (GCD.derivative curve.polynomial).eval (base.paidReading baseStage)
  let powerSlope := (sheets : Canonical) * first ^ (sheets - 1)
  have baseRead : baseSamples.geometric.sample baseStage = base.paidReading baseStage :=
    base.inverseSample_reading higher baseStage
  have outputRead : outputSamples.geometric.sample outputStage = output.paidReading outputStage :=
    output.inverseSample_reading higher outputStage
  have lower : margin ≤ normSq derivative := by
    let sample := Sample.ofCoordinate (neighborhood := inverse) baseCache baseStage
    have paid := sample.reading_derivative_lower
    change margin ≤ normSq ((GCD.derivative curve.polynomial).eval (baseSamples.geometric.sample baseStage)) at paid
    rw [baseRead] at paid
    exact paid
  have inverseError := CoordinateSamples.readings_remainder_bound outputSamples baseSamples outputStage baseStage
  rw [outputRead, baseRead] at inverseError
  have observed : normSq (output.paidReading outputStage - base.paidReading baseStage -
      (last ^ sheets - first ^ sheets) / derivative) ≤
      32 * inverseFactor * (normSq (last ^ sheets - first ^ sheets) + residual) ^ 2 + 4 * residual / margin := by
    change _ ≤ 32 * inverseFactor * (normSq (last ^ sheets - first ^ sheets) +
      quarterRadius 1 outputStage + quarterRadius 1 baseStage) ^ 2 +
        4 * (quarterRadius 1 outputStage + quarterRadius 1 baseStage) / margin at inverseError
    exact inverseError.trans_eq (by rw [Fraction.Field.add_assoc])
  have powerMovement := normSq_eval_sub_eval_le_denseLipschitzBound power lastInside firstInside
  change normSq ((rootPolynomial 0 degree).eval last - (rootPolynomial 0 degree).eval first) ≤ _ at powerMovement
  rw [rootPolynomial_eval, rootPolynomial_eval, Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero] at powerMovement
  have powerError := power_chord_remainder degree (family.box index) firstInside lastInside
  have positive : 0 < margin := (family.separation higher).margin_pos
  have factorNonnegative : 0 ≤ inverseFactor := inverse_chord_factor_nonneg family higher index
  have combined := compose_paid_chord (base.paidReading baseStage) (output.paidReading outputStage)
    (last - first) (last ^ sheets - first ^ sheets) powerSlope derivative lipschitz taylor inverseFactor margin residual
    positive factorNonnegative lower powerMovement powerError observed
  exact (congrArg (fun slope => normSq (output.paidReading outputStage - base.paidReading baseStage -
    slope * (last - first))) (base.paidSlope_sample baseStage)).trans_le combined

/-- Pay the opposite target chord from the two actual branch coordinates and their common short span.

The two target comparisons use the separately selected inverse stages.
The source start and stop compare to the target stop and start,
respectively. The measured parameter span pays the fourth-order part
while both inverse and both target comparison allowances remain.
-/
public theorem paid_reverse_chord_le_of_span (higher : 1 < curve.polynomial.natDegree)
    (base : Coordinate family index first firstInside) (output : Coordinate family index last lastInside)
    (baseStage outputStage : Nat) {targetStart targetStop : Canonical} {width firstError lastError : Rational}
    (span : normSq (last - first) ≤ width ^ 2)
    (firstPaid : normSq (base.paidReading baseStage - targetStop) ≤ firstError)
    (lastPaid : normSq (output.paidReading outputStage - targetStart) ≤ lastError) :
    let margin := (family.separation higher).margin
    let inverseFactor := 16 * (family.inverseNeighborhood higher index).remainder / margin ^ 3
    let power := rootPolynomial 0 ⟨sheets, family.sheetsPositive⟩
    let lipschitz := denseLipschitzBound power (family.box index)
    let taylor := denseTaylorRemainderBound power (family.box index)
    let residual := quarterRadius 1 outputStage + quarterRadius 1 baseStage
    let chord := (128 * inverseFactor * lipschitz ^ 2 + 2 * taylor / margin) * width ^ 4 +
      128 * inverseFactor * residual ^ 2 + 8 * residual / margin
    normSq (targetStart - targetStop - base.paidSlope.sample baseStage * (last - first)) ≤
      2 * chord + 4 * (firstError + lastError) := by
  intro margin inverseFactor power lipschitz taylor residual chord
  let gain := 128 * inverseFactor * lipschitz ^ 2 + 2 * taylor / margin
  have positive : 0 < margin := (family.separation higher).margin_pos
  have inverseNonnegative : 0 ≤ inverseFactor := inverse_chord_factor_nonneg family higher index
  have coefficientNonnegative : 0 ≤ (128 : Rational) := by
    change (0 : Rational) ≤ ((128 : Nat) : Rational)
    rw [Fraction.Cast.natCast_eq_fromInt 128]
    decide +kernel
  have mainNonnegative : 0 ≤ 128 * inverseFactor * lipschitz ^ 2 :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct coefficientNonnegative inverseNonnegative)
      (Arithmetic.sq_nonneg_direct lipschitz)
  have powerNonnegative : 0 ≤ 2 * taylor / margin :=
    Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide : 0 ≤ (2 : Rational))
      (denseTaylorRemainderBound_pos power (family.box index)).le) positive.le
  have gainNonnegative : 0 ≤ gain := by
    have sum := Arithmetic.add_le_add_direct mainNonnegative powerNonnegative
    rw [Fraction.Field.zero_add] at sum
    exact sum
  have fourth : normSq (last - first) ^ 2 ≤ width ^ 4 :=
    (Arithmetic.pow_le_pow_direct (normSq_nonneg (last - first)) span 2).trans_eq (by ring1)
  have paid := base.paid_chord_remainder_le higher output baseStage outputStage
  have branch : normSq (output.paidReading outputStage - base.paidReading baseStage -
      base.paidSlope.sample baseStage * (last - first)) ≤ chord :=
    paid.trans (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct fourth gainNonnegative) (Basic.le_refl _)) (Basic.le_refl _))
  exact reverse_target_chord_le_of_near_endpoints branch firstPaid lastPaid

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Coordinate
