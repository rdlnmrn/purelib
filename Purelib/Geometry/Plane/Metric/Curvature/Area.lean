module

public import Purelib.Geometry.Plane.Metric.Curvature.Values
public import Purelib.Approximation.Rational.SquareRootBracket.Bounds
public import Purelib.Integration.Cell.Basic
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Signed finite curvature-area readings without rational area factors

Each original positive metric cache determines an actual positive determinant
bracket. Multiplying its retained upper reading by the same original Gaussian
curvature gives a signed numerical reading with a derived squared-density
residual. Genuine determinant and curvature variation bounds compare these
readings over a physical cell. Original finite integration cells retain the
payload, weights, readings and requested two-sided error budget.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature.Values.Area

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Rational.SquareRootBracket
open Purelib.NumberTheory.SquareClass.Rational.Basic.TheoremSixtyTwo (PositiveSquareClassRepresentative)
open Purelib.Integration (IntegrationCell)

variable {metric : Field} {partials : Field.Expressions metric}
    {expressions : Connection.Expressions metric partials} {point : Point Rational}
    {admitted : metric.Admitted point}

/-- Use the same original positive metric determinant as the finite square-root target. -/
@[expose] def target (values : Values expressions point admitted) : PositiveSquareClassRepresentative :=
  ⟨⟨values.data.form.determinant, values.data.positive.2.ne'⟩, values.data.positive.2⟩

/-- Retain an original square-root bracket indexed by this exact numeric metric cache and finite scale. -/
abbrev Bracket (values : Values expressions point admitted) (scale : Nat) :=
  KernelApproximation.SqrtBracket (target values) scale

/-- Exact original determinant equality identifies the two actual finite root targets.

The numeric curvature owners and points may differ. Only their displayed
positive rational determinant values are identified; no metric, curvature,
reading, completed root or observation equality is inferred.
-/
theorem target_eq_of_determinant_eq
    {otherMetric : Field} {otherPartials : Field.Expressions otherMetric}
    {otherExpressions : Connection.Expressions otherMetric otherPartials}
    {otherPoint : Point Rational} {otherAdmitted : otherMetric.Admitted otherPoint}
    (first : Values expressions point admitted)
    (last : Values otherExpressions otherPoint otherAdmitted)
    (same : first.data.form.determinant = last.data.form.determinant) : target first = target last := by
  have scalar (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last)
      (same : first = last) :
      (⟨⟨first, firstPositive.ne'⟩, firstPositive⟩ : PositiveSquareClassRepresentative) =
        ⟨⟨last, lastPositive.ne'⟩, lastPositive⟩ := by
    cases same
    rfl
  exact scalar _ _ _ _ same

namespace Bracket

/-- Adopt the SAME original bracket at another genuine numeric determinant index without rebuilding any field.

The actual Values owners, finite stage and true determinant equality remain
explicit. Erased equality transport preserves the original radicand, floor,
denominator and endpoints; no new square-root calculation is performed.
-/
def ofDeterminant
    {otherMetric : Field} {otherPartials : Field.Expressions otherMetric}
    {otherExpressions : Connection.Expressions otherMetric otherPartials}
    {otherPoint : Point Rational} {otherAdmitted : otherMetric.Admitted otherPoint}
    (first : Values expressions point admitted)
    (last : Values otherExpressions otherPoint otherAdmitted) {stage : Nat}
    (bracket : Bracket first stage) (same : first.data.form.determinant = last.data.form.determinant) :
    Bracket last stage :=
  Eq.ndrec (motive := fun value => KernelApproximation.SqrtBracket value stage) bracket
    (target_eq_of_determinant_eq first last same)

/-- Determinant transport retains all five actual runtime fields of the same supplied finite bracket. -/
theorem ofDeterminant_original
    {otherMetric : Field} {otherPartials : Field.Expressions otherMetric}
    {otherExpressions : Connection.Expressions otherMetric otherPartials}
    {otherPoint : Point Rational} {otherAdmitted : otherMetric.Admitted otherPoint}
    (first : Values expressions point admitted)
    (last : Values otherExpressions otherPoint otherAdmitted) {stage : Nat}
    (bracket : Bracket first stage) (same : first.data.form.determinant = last.data.form.determinant) :
    let saved := ofDeterminant first last bracket same
    saved.radicand = bracket.radicand ∧ saved.lowerNumerator = bracket.lowerNumerator ∧
      saved.denominator = bracket.denominator ∧ saved.lower = bracket.lower ∧ saved.upper = bracket.upper := by
  have transport (first last : PositiveSquareClassRepresentative) (equal : first = last)
      (bracket : KernelApproximation.SqrtBracket first stage) :
      let saved := Eq.ndrec (motive := fun value => KernelApproximation.SqrtBracket value stage) bracket equal
      saved.radicand = bracket.radicand ∧ saved.lowerNumerator = bracket.lowerNumerator ∧
        saved.denominator = bracket.denominator ∧ saved.lower = bracket.lower ∧ saved.upper = bracket.upper := by
    cases equal
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact transport _ _ (target_eq_of_determinant_eq first last same) bracket

end Bracket

/-- Read signed curvature times the supplied original positive determinant-root upper reading. -/
@[expose] def reading (values : Values expressions point admitted) {scale : Nat} (bracket : Bracket values scale) :
    Rational := values.curvature.gaussian * bracket.upper

/-- The actual signed reading has the same sign as the retained original Gaussian curvature. -/
theorem reading_nonnegative (values : Values expressions point admitted) {scale : Nat}
    (bracket : Bracket values scale) (curvatureNonnegative : 0 ≤ values.curvature.gaussian) :
    0 ≤ reading values bracket := Arithmetic.mul_nonneg_direct curvatureNonnegative bracket.upper_positive.le

/-- The finite signed reading's square approximates Gaussian-curvature squared times the actual metric determinant.

The exact same original bracket supplies the nonnegative density-square
residual and its explicit finite-scale upper bound. No rational square root
or determinant-square factorization of the metric is required.
-/
theorem square_residual (values : Values expressions point admitted) {scale : Nat}
    (bracket : Bracket values scale) :
    0 ≤ reading values bracket ^ 2 - values.curvature.gaussian ^ 2 * values.data.form.determinant ∧
      reading values bracket ^ 2 - values.curvature.gaussian ^ 2 * values.data.form.determinant ≤
        values.curvature.gaussian ^ 2 * (2 * values.data.form.determinant + 3) /
          ((scale + 1 : Nat) : Rational) := by
  have residual := bracket.square_residual
  have identity : reading values bracket ^ 2 -
      values.curvature.gaussian ^ 2 * values.data.form.determinant =
      values.curvature.gaussian ^ 2 * (bracket.upper ^ 2 - values.data.form.determinant) := by
    dsimp only [reading]
    ring1
  rewrite [identity]
  constructor
  · exact Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) residual.1
  · have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct residual.2
      (Arithmetic.sq_nonneg_direct values.curvature.gaussian)
    change values.curvature.gaussian ^ 2 * (bracket.upper ^ 2 - values.data.form.determinant) ≤
      values.curvature.gaussian ^ 2 * ((2 * values.data.form.determinant + 3) /
        ((scale + 1 : Nat) : Rational)) at bound
    exact bound.trans_eq (by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1)

section Variation

variable {otherPoint : Point Rational} {otherAdmitted : metric.Admitted otherPoint}
    (first : Values expressions point admitted) (last : Values expressions otherPoint otherAdmitted)
    {firstScale lastScale : Nat} (firstBracket : Bracket first firstScale) (lastBracket : Bracket last lastScale)

/-- Genuine determinant variation and the two retained bracket payments bound their actual root-reading distance.

Both original positive determinant floors are used. The two signed
variation inequalities concern the actual same metric determinants; the
separate stage payments come from the original integer-floor residuals.
-/
theorem root_difference_sq_le (floor variation radius : Rational)
    (floorPositive : 0 < floor) (variationNonnegative : 0 ≤ variation)
    (firstFloor : floor ^ 2 ≤ first.data.form.determinant)
    (lastFloor : floor ^ 2 ≤ last.data.form.determinant)
    (forward : first.data.form.determinant - last.data.form.determinant ≤ variation)
    (backward : last.data.form.determinant - first.data.form.determinant ≤ variation)
    (firstPaid : (variation + (2 * first.data.form.determinant + 3) /
      ((firstScale + 1 : Nat) : Rational)) / floor ≤ radius)
    (lastPaid : (variation + (2 * last.data.form.determinant + 3) /
      ((lastScale + 1 : Nat) : Rational)) / floor ≤ radius) :
    (firstBracket.upper - lastBracket.upper) ^ 2 ≤ radius ^ 2 := by
  have upper := (firstBracket.upper_sub_le lastBracket floor variation floorPositive variationNonnegative
    lastFloor forward).trans firstPaid
  have reverse := (lastBracket.upper_sub_le firstBracket floor variation floorPositive variationNonnegative
    firstFloor backward).trans lastPaid
  have lower : -radius ≤ firstBracket.upper - lastBracket.upper := by
    have negative := Arithmetic.neg_le_neg_direct reverse
    exact negative.trans_eq (by ring1)
  have bound := Purelib.Geometry.Rational.Box.sq_le_endpoint_max lower upper
  have negativeSquare : (-radius) ^ 2 = radius ^ 2 := by ring1
  rewrite [negativeSquare, Fraction.Order.Basic.max_self] at bound
  exact bound

/-- Actual Gaussian and determinant-root variation bound the signed curvature-area reading difference.

The supplied upper and curvature bounds concern the retained readings.
The root-distance proof is independently derived from genuine determinant
variation and actual bracket residual payments by `root_difference_sq_le`.
-/
theorem reading_difference_sq_le (curvatureVariation rootVariation rootBound curvatureBound : Rational)
    (curvatureVariationNonnegative : 0 ≤ curvatureVariation)
    (curvatureDifference : (first.curvature.gaussian - last.curvature.gaussian) ^ 2 ≤ curvatureVariation)
    (rootDifference : (firstBracket.upper - lastBracket.upper) ^ 2 ≤ rootVariation)
    (firstRoot : firstBracket.upper ^ 2 ≤ rootBound)
    (lastCurvature : last.curvature.gaussian ^ 2 ≤ curvatureBound) :
    (reading first firstBracket - reading last lastBracket) ^ 2 ≤
      2 * (curvatureVariation * rootBound + curvatureBound * rootVariation) := by
  have firstProduct := Arithmetic.mul_le_mul_of_nonneg_right_direct curvatureDifference
    (Arithmetic.sq_nonneg_direct firstBracket.upper)
  have firstBound := Arithmetic.mul_le_mul_of_nonneg_left_direct firstRoot curvatureVariationNonnegative
  have lastProduct := Arithmetic.mul_le_mul_of_nonneg_right_direct lastCurvature
    (Arithmetic.sq_nonneg_direct (firstBracket.upper - lastBracket.upper))
  have lastBound := Arithmetic.mul_le_mul_of_nonneg_left_direct rootDifference
    ((Arithmetic.sq_nonneg_direct last.curvature.gaussian).trans lastCurvature)
  have twoTerms := Arithmetic.add_le_add_direct (firstProduct.trans firstBound) (lastProduct.trans lastBound)
  have sumBound := Bounds.Square.twice_le_twice twoTerms
  have scalar := Bounds.Square.add_sq_le_two
    ((first.curvature.gaussian - last.curvature.gaussian) * firstBracket.upper)
    (last.curvature.gaussian * (firstBracket.upper - lastBracket.upper))
  have normalize : reading first firstBracket - reading last lastBracket =
      (first.curvature.gaussian - last.curvature.gaussian) * firstBracket.upper +
        last.curvature.gaussian * (firstBracket.upper - lastBracket.upper) := by
    dsimp only [reading]
    ring1
  rewrite [normalize]
  exact scalar.trans (by
    have firstIdentity : ((first.curvature.gaussian - last.curvature.gaussian) * firstBracket.upper) ^ 2 =
        (first.curvature.gaussian - last.curvature.gaussian) ^ 2 * firstBracket.upper ^ 2 := by ring1
    have lastIdentity : (last.curvature.gaussian * (firstBracket.upper - lastBracket.upper)) ^ 2 =
        last.curvature.gaussian ^ 2 * (firstBracket.upper - lastBracket.upper) ^ 2 := by ring1
    rewrite [firstIdentity, lastIdentity]
    exact sumBound)

end Variation

/-- Build an original finite integration cell around this same retained signed reading and supplied physical payload. -/
@[expose] def cell {Payload : Type} (values : Values expressions point admitted) {scale : Nat}
    (bracket : Bracket values scale) (payload : Payload) (weight radius : Rational)
    (weightNonnegative : 0 ≤ weight) (radiusNonnegative : 0 ≤ radius) : IntegrationCell Payload :=
  let center := reading values bracket
  ⟨payload, weight, weightNonnegative, center - radius, center + radius, by
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Bounds.Square.twice_nonneg radiusNonnegative).trans_eq (by ring1)⟩

/-- Adopt an actual retained signed curvature-area reading in an original integration cell.

The cache equation retains the exact original numeric metric chain and root
bracket. The constructor consumes the supplied scalar directly, so a later
cell or whole weighted fold does not multiply curvature and root again.
-/
def cellOfReading {Payload : Type} (values : Values expressions point admitted) {scale : Nat}
    (bracket : Bracket values scale) (saved : Rational) (_original : saved = reading values bracket)
    (payload : Payload) (weight radius : Rational)
    (weightNonnegative : 0 ≤ weight) (radiusNonnegative : 0 ≤ radius) : IntegrationCell Payload :=
  ⟨payload, weight, weightNonnegative, saved - radius, saved + radius, by
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Bounds.Square.twice_nonneg radiusNonnegative).trans_eq (by ring1)⟩

/-- Adopting the saved scalar gives the same original cell without evaluating that scalar again. -/
theorem cellOfReading_eq {Payload : Type} (values : Values expressions point admitted) {scale : Nat}
    (bracket : Bracket values scale) (saved : Rational) (original : saved = reading values bracket)
    (payload : Payload) (weight radius : Rational)
    (weightNonnegative : 0 ≤ weight) (radiusNonnegative : 0 ≤ radius) :
    cellOfReading values bracket saved original payload weight radius weightNonnegative radiusNonnegative =
      cell values bracket payload weight radius weightNonnegative radiusNonnegative := by
  cases original
  rfl

/-- The original cell keeps the supplied physical payload and weight literally. -/
theorem cell_original {Payload : Type} (values : Values expressions point admitted) {scale : Nat}
    (bracket : Bracket values scale) (payload : Payload) (weight radius : Rational)
    (weightNonnegative : 0 ≤ weight) (radiusNonnegative : 0 ≤ radius) :
    (cell values bracket payload weight radius weightNonnegative radiusNonnegative).item = payload ∧
      (cell values bracket payload weight radius weightNonnegative radiusNonnegative).weight = weight := ⟨rfl, rfl⟩

/-- A genuine squared reading discrepancy paid by the retained radius gives both signed cell bounds. -/
theorem cell_contains {Payload : Type} (values : Values expressions point admitted) {scale : Nat}
    (bracket : Bracket values scale) (payload : Payload) (weight radius candidate : Rational)
    (weightNonnegative : 0 ≤ weight) (radiusNonnegative : 0 ≤ radius)
    (paid : (candidate - reading values bracket) ^ 2 ≤ radius ^ 2) :
    (cell values bracket payload weight radius weightNonnegative radiusNonnegative).lower ≤ candidate ∧
      candidate ≤ (cell values bracket payload weight radius weightNonnegative radiusNonnegative).upper := by
  change reading values bracket - radius ≤ candidate ∧ candidate ≤ reading values bracket + radius
  have upper := Arithmetic.le_of_sq_le_sq_direct radiusNonnegative paid
  have lower := Arithmetic.neg_le_of_sq_le_sq_direct radiusNonnegative paid
  constructor
  · have shifted := Arithmetic.add_le_add_right_direct lower (reading values bracket)
    exact (show reading values bracket - radius = -radius + reading values bracket by ring1).trans_le
      (shifted.trans_eq (by ring1))
  · have shifted := Arithmetic.add_le_add_right_direct upper (reading values bracket)
    exact (show candidate = candidate - reading values bracket + reading values bracket by ring1).trans_le
      (shifted.trans_eq (by ring1))

/-- The original signed cell has exactly twice the retained radius as its value oscillation. -/
theorem cell_oscillation {Payload : Type} (values : Values expressions point admitted) {scale : Nat}
    (bracket : Bracket values scale) (payload : Payload) (weight radius : Rational)
    (weightNonnegative : 0 ≤ weight) (radiusNonnegative : 0 ≤ radius) :
    (cell values bracket payload weight radius weightNonnegative radiusNonnegative).oscillation = 2 * radius := by
  dsimp only [cell, IntegrationCell.oscillation]
  ring1

/-- Genuine metric and Gaussian variation plus separate bracket and radius payments give both physical cell bounds.

The original candidate and center metric/curvature caches and both actual
root brackets remain supplied. Every premise concerns a determinant floor,
finite coefficient variation, bracket stage error or explicit numerical
payment; the signed curvature-area discrepancy is derived internally.
-/
theorem cell_contains_of_variation {Payload : Type} (center : Values expressions point admitted)
    {otherPoint : Point Rational} {otherAdmitted : metric.Admitted otherPoint}
    (candidate : Values expressions otherPoint otherAdmitted) {centerScale candidateScale : Nat}
    (centerBracket : Bracket center centerScale) (candidateBracket : Bracket candidate candidateScale)
    (payload : Payload) (weight radius floor determinantVariation rootRadius curvatureVariation rootBound
      curvatureBound : Rational)
    (weightNonnegative : 0 ≤ weight) (radiusNonnegative : 0 ≤ radius)
    (floorPositive : 0 < floor) (determinantVariationNonnegative : 0 ≤ determinantVariation)
    (candidateFloor : floor ^ 2 ≤ candidate.data.form.determinant)
    (centerFloor : floor ^ 2 ≤ center.data.form.determinant)
    (forward : candidate.data.form.determinant - center.data.form.determinant ≤ determinantVariation)
    (backward : center.data.form.determinant - candidate.data.form.determinant ≤ determinantVariation)
    (candidatePaid : (determinantVariation + (2 * candidate.data.form.determinant + 3) /
      ((candidateScale + 1 : Nat) : Rational)) / floor ≤ rootRadius)
    (centerPaid : (determinantVariation + (2 * center.data.form.determinant + 3) /
      ((centerScale + 1 : Nat) : Rational)) / floor ≤ rootRadius)
    (curvatureVariationNonnegative : 0 ≤ curvatureVariation)
    (curvatureDifference : (candidate.curvature.gaussian - center.curvature.gaussian) ^ 2 ≤ curvatureVariation)
    (candidateRoot : candidateBracket.upper ^ 2 ≤ rootBound)
    (centerCurvature : center.curvature.gaussian ^ 2 ≤ curvatureBound)
    (paid : 2 * (curvatureVariation * rootBound + curvatureBound * rootRadius ^ 2) ≤ radius ^ 2) :
    (cell center centerBracket payload weight radius weightNonnegative radiusNonnegative).lower ≤
        reading candidate candidateBracket ∧
      reading candidate candidateBracket ≤
        (cell center centerBracket payload weight radius weightNonnegative radiusNonnegative).upper := by
  have roots := root_difference_sq_le candidate center candidateBracket centerBracket floor determinantVariation
    rootRadius floorPositive determinantVariationNonnegative candidateFloor centerFloor forward backward
    candidatePaid centerPaid
  have readings := reading_difference_sq_le candidate center candidateBracket centerBracket curvatureVariation
    (rootRadius ^ 2) rootBound curvatureBound curvatureVariationNonnegative curvatureDifference roots
    candidateRoot centerCurvature
  exact cell_contains center centerBracket payload weight radius (reading candidate candidateBracket)
    weightNonnegative radiusNonnegative (readings.trans paid)

end Purelib.Geometry.Plane.Metric.Curvature.Values.Area
