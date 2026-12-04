module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialFloor
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-! # Selecting a face refinement from the admitted spatial denominator floor -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Nat.Order (le_max_left le_max_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Transversal (WeightedVariation)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {quarter : QuarterPeriod.Quadrature}

/-- The normalized face-refinement allowance per unit of dyadic mesh width. -/
public def spatialRefinementRate (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first) (quarter : QuarterPeriod.Quadrature)
    (variation : WeightedVariation (weightedInputRadiusSq jet) (seed.spatialPeriodFloor quarter)) : Rational :=
  (1 + variation.rate * weightedInputRateSq jet) / quarter.fullTurnDenominator

/-- Choose a sufficient spatial depth for a positive rational tolerance on this original face. -/
public def spatialDepthFor (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first) (quarter : QuarterPeriod.Quadrature)
    (variation : WeightedVariation (weightedInputRadiusSq jet) (seed.spatialPeriodFloor quarter))
    (tolerance : Rational) : Nat :=
  firstQuarterBelow (seed.spatialRefinementRate jet quarter variation ^ 2) 0 (tolerance ^ 2)

/-- A normalized rate for the same original face valid on every auxiliary grid. -/
public def uniformSpatialRefinementRate (seed : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet first)
    (variation : WeightedVariation (weightedInputRadiusSq jet) seed.uniformSpatialPeriodFloor) : Rational :=
  (1 + variation.rate * weightedInputRateSq jet) / 4

namespace CurvatureObservation

variable {depth extra firstClock lastClock : Nat}

/-- The retained admission pays both actual same-face spatial observations without a supplied floor. -/
public theorem valueGap_le_refinementOfAdmission
    (initial : CurvatureObservation seed depth firstClock quarter)
    (last : CurvatureObservation seed (depth + extra) lastClock quarter)
    (sameFirst : initial.first = last.first) (sameJet : HEq initial.jet last.jet)
    (variation : WeightedVariation (weightedInputRadiusSq initial.jet) (seed.spatialPeriodFloor quarter))
    (earlyDeep : depth ≤ firstClock) (lateDeep : depth ≤ lastClock) :
    Fraction.abs (initial.value - last.value) ≤
      seed.spatialRefinementRate initial.jet quarter variation * (1 / 2 : Rational) ^ depth := by
  have paid := initial.valueGap_le_refinement last sameFirst sameJet variation earlyDeep lateDeep
    (fun row column _ member => (initial.sampleAt row column).spatialPeriodFloor_le member)
    (fun row column _ member => (last.sampleAt row column).spatialPeriodFloor_le member)
  refine paid.trans_eq ?_
  let numerator := 1 + variation.rate * weightedInputRateSq initial.jet
  let step := (1 / 2 : Rational) ^ depth
  let divisor := quarter.fullTurnDenominator
  change (numerator * step) / divisor = numerator / divisor * step
  rw [Fraction.Field.div_eq_mul_inv_direct (numerator * step) divisor,
    Fraction.Field.div_eq_mul_inv_direct numerator divisor]
  ring1

/-- The computed depth pays the rational tolerance for the two actual same-face readings.

Both observations use the same initial derivative bank and auxiliary grid.
Each keeps at least the coarse spatial depth in extra original bracket
rounds, so the accounted residual and the dyadic spatial width shrink together.
-/
public theorem valueGap_lt_of_spatialDepthFor
    (initial : CurvatureObservation seed depth firstClock quarter)
    (last : CurvatureObservation seed (depth + extra) lastClock quarter)
    (sameFirst : initial.first = last.first) (sameJet : HEq initial.jet last.jet)
    (variation : WeightedVariation (weightedInputRadiusSq initial.jet) (seed.spatialPeriodFloor quarter))
    (earlyDeep : depth ≤ firstClock) (lateDeep : depth ≤ lastClock)
    {tolerance : Rational} (positive : 0 < tolerance)
    (sufficient : seed.spatialDepthFor initial.jet quarter variation tolerance ≤ depth) :
    Fraction.abs (initial.value - last.value) < tolerance := by
  let rate := seed.spatialRefinementRate initial.jet quarter variation
  have rateSq := Arithmetic.sq_nonneg_direct rate
  have chosen := firstQuarterBelow_accurate (rate ^ 2) rateSq 0 (tolerance ^ 2)
    (Arithmetic.pow_pos_direct positive 2)
  have contracted := (quarterRadius_antitone rateSq sufficient).trans_lt chosen
  have squared : quarterRadius (rate ^ 2) depth = (rate * (1 / 2 : Rational) ^ depth) ^ 2 := by
    rw [quarterRadius_eq_mul_pow, show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide +kernel,
      Fraction.Field.mul_pow_direct]
    ring1
  rw [squared] at contracted
  have raw := initial.valueGap_le_refinementOfAdmission last sameFirst sameJet variation earlyDeep lateDeep
  exact raw.trans_lt (Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le contracted)

/-- The same geometric spatial allowance holds for each original auxiliary grid.

The two readings use a common grid for this comparison. The floor and the
resulting normalized rate are independent of that grid's refinement depth.
One extra clock round pays the uniform frame floor even at spatial depth zero.
-/
public theorem valueGap_le_refinementUniform
    (initial : CurvatureObservation seed depth firstClock quarter)
    (last : CurvatureObservation seed (depth + extra) lastClock quarter)
    (sameFirst : initial.first = last.first) (sameJet : HEq initial.jet last.jet)
    (variation : WeightedVariation (weightedInputRadiusSq initial.jet) seed.uniformSpatialPeriodFloor)
    (earlyDeep : max 1 depth ≤ firstClock) (lateDeep : max 1 depth ≤ lastClock) :
    Fraction.abs (initial.value - last.value) ≤
      seed.uniformSpatialRefinementRate initial.jet variation * (1 / 2 : Rational) ^ depth := by
  have raw := initial.valueGap_le_refinement last sameFirst sameJet variation
    ((le_max_right _ _).trans earlyDeep) ((le_max_right _ _).trans lateDeep)
    (fun row column cell _ =>
      (initial.sampleAt row column).uniformSpatialPeriodFloor_le ((le_max_left _ _).trans earlyDeep) cell.start)
    (fun row column cell _ =>
      (last.sampleAt row column).uniformSpatialPeriodFloor_le ((le_max_left _ _).trans lateDeep) cell.start)
  let numerator := 1 + variation.rate * weightedInputRateSq initial.jet
  let step := (1 / 2 : Rational) ^ depth
  have nonnegative : 0 ≤ numerator * step :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
        (Arithmetic.mul_nonneg_direct variation.rate_nonnegative (weightedInputRateSq_nonneg initial.jet))).le
      (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
  have scaled := Field.div_le_div_of_nonneg_left_direct nonnegative
    (by decide +kernel : (0 : Rational) < 4) quarter.four_le_fullTurnDenominator
  refine raw.trans (scaled.trans_eq ?_)
  change numerator * step / 4 = numerator / 4 * step
  rw [Fraction.Field.div_eq_mul_inv_direct (numerator * step) 4, Fraction.Field.div_eq_mul_inv_direct numerator 4]
  ring1

end CurvatureObservation
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
