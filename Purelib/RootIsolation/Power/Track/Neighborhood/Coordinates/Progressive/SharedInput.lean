module

public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.ExactPoint
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# The same moving input in two retained inverse banks

At each sample, the two original coordinate caches provide exact-point
comparisons. The residual allowances in each bank transfer that payment
to a uniform same-stage bound on the two original moving programs.
-/

namespace Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order.Arithmetic
  (add_le_add_direct mul_le_mul_of_nonneg_left_direct mul_le_mul_of_nonneg_right_direct mul_nonneg_direct)
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Sequence.Name.Equivalence (approximationEquivalent_toNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_pos quarterRadius_weighted_sum)
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.RootIsolation.Track.Inverse.Neighborhood (CoordinateSamples)

variable {polynomial : CoefficientPolynomial} {degree : Nat.Positive.RootDegree}
  {count otherCount : Nat} {site : ObservationNeighborhood polynomial count}
  {otherSite : ObservationNeighborhood polynomial otherCount}
  {ambient otherAmbient : Box}
  {track : Power.Track (polynomial.eval site.center) degree ambient}
  {otherTrack : Power.Track (polynomial.eval otherSite.center) degree otherAmbient}
  {neighborhood : Neighborhood polynomial degree site track}
  {otherNeighborhood : Neighborhood polynomial degree otherSite otherTrack}

/-- Read the actual cache of one moving sample at later floors for its exact parameter. -/
private def atSample (coordinates : Coordinates neighborhood) (input : GeometricApproximation)
    (inside : ∀ index, coordinates.box.Contains (input.sample index))
    (samples : Progressive coordinates input inside) (stage : Nat) :
    Progressive coordinates (GeometricApproximation.exact (input.sample stage)) (fun _ => inside stage) := by
  let point := input.sample stage
  let fixed := GeometricApproximation.exact point
  let target := polynomial.eval point - polynomial.eval site.center
  have sampleRead : (coordinates.parameterDelta input).sample stage = target :=
    coordinates.parameterDelta_sample input stage
  let original := ((samples stage).transport
    (otherInside := coordinates.target_inside (inside stage)) sampleRead).1
  have fixedRead (index : Nat) : (coordinates.parameterDelta fixed).sample index = target :=
    (coordinates.parameterDelta_sample fixed index).trans
      (congrArg (fun value => polynomial.eval value - polynomial.eval site.center)
        (GeometricApproximation.exact_sample point index))
  exact CoordinateSamples.ofConstantCoordinate original (coordinates.parameterDelta fixed)
    (coordinates.parameterDelta_inside fixed (fun _ => inside stage)) fixedRead

/-- Two inverse readings at the actual sample's exact parameter pay only their residuals. -/
private theorem sample_to_exact_bound (coordinates : Coordinates neighborhood) (input : GeometricApproximation)
    (inside : ∀ index, coordinates.box.Contains (input.sample index))
    (samples : Progressive coordinates input inside) (stage : Nat)
    (fixed : Progressive coordinates (GeometricApproximation.exact (input.sample stage)) (fun _ => inside stage))
    (paid : Nat) (later : stage ≤ paid) :
    Gaussian.Norm.Basic.normSq (samples.geometric.sample stage - fixed.geometric.sample paid) ≤
      quarterRadius (32 / neighborhood.sourceSeparation.margin) stage := by
  have raw := readings_bound (coordinates := coordinates) (input := input)
    (otherInput := GeometricApproximation.exact (input.sample stage)) samples fixed stage paid
  rewrite [GeometricApproximation.exact_sample, Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero,
    Fraction.Field.mul_zero_direct, Fraction.Field.zero_add] at raw
  have allowance := quarterRadius_antitone (by decide : (0 : Fraction.Rational) ≤ 1) later
  have bounded := mul_le_mul_of_nonneg_right_direct
    (mul_le_mul_of_nonneg_left_direct
      (add_le_add_direct (Fraction.Order.Basic.le_refl (quarterRadius 1 stage))
        allowance) (by decide : (0 : Fraction.Rational) ≤ 16))
    (Fraction.Order.Field.inv_pos_direct neighborhood.sourceSeparation.margin_pos).le
  have scalar : 16 * (quarterRadius 1 stage + quarterRadius 1 stage) /
      neighborhood.sourceSeparation.margin = quarterRadius (32 / neighborhood.sourceSeparation.margin) stage := by
    simp only [quarterRadius_eq_mul_pow, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact raw.trans (bounded.trans_eq scalar)

/-- Retained inverse programs in the same winding box agree on their shared moving input.

Each actual parameter sample gives two exact-target cache views. Their
finite comparison requests both floors above the sample stage. Each
bank then pays its two residual allowances at that same parameter. The
weighted sum gives a uniform scale for comparing the original programs
at independent later stages.
-/
public def equivalent_of_shared_input (coordinates : Coordinates neighborhood)
    (otherCoordinates : Coordinates otherNeighborhood) (input : GeometricApproximation)
    (inside : ∀ index, coordinates.box.Contains (input.sample index))
    (otherInside : ∀ index, otherCoordinates.box.Contains (input.sample index))
    (first : Progressive coordinates input inside) (second : Progressive otherCoordinates input otherInside)
    (sameBox : track.initial.box = otherTrack.initial.box) : NamedEquivalent first.value.name second.value.name := by
  let leftScale : Fraction.Rational := 32 / neighborhood.sourceSeparation.margin
  let rightScale : Fraction.Rational := 32 / otherNeighborhood.sourceSeparation.margin
  let scale := 2 * (leftScale + 2 * (1 + rightScale))
  have leftNonnegative : 0 ≤ leftScale :=
    Fraction.Order.Field.div_nonneg_direct (by decide) neighborhood.sourceSeparation.margin_pos.le
  have rightNonnegative : 0 ≤ rightScale :=
    Fraction.Order.Field.div_nonneg_direct (by decide) otherNeighborhood.sourceSeparation.margin_pos.le
  have sumNonnegative : 0 ≤ 1 + rightScale :=
    (Fraction.Field.zero_add (0 : Fraction.Rational)).symm.trans_le
      (add_le_add_direct (by decide) rightNonnegative)
  have tailNonnegative : 0 ≤ 2 * (1 + rightScale) :=
    mul_nonneg_direct (by decide) sumNonnegative
  have scaleNonnegative : 0 ≤ scale :=
    mul_nonneg_direct (by decide)
      ((Fraction.Field.zero_add (0 : Fraction.Rational)).symm.trans_le
        (add_le_add_direct leftNonnegative tailNonnegative))
  refine approximationEquivalent_toNamed
    (first.geometric.equivalent_of_residual second.geometric scale scaleNonnegative ?_)
  intro stage
  let firstPoint := atSample coordinates input inside first stage
  let secondPoint := atSample otherCoordinates input otherInside second stage
  let pointAgreement := exact_equivalent_of_shared_source_box coordinates otherCoordinates
    (input.sample stage) (inside stage) (otherInside stage) firstPoint secondPoint sameBox
  let compared := (firstPoint.geometric.equivalent_of_named secondPoint.geometric pointAgreement).compare
    stage stage (quarterRadius 1 stage) (quarterRadius_pos (by decide) stage)
  have left := sample_to_exact_bound coordinates input inside first stage firstPoint
    compared.leftIndex compared.left_ge
  have middle : Gaussian.Norm.Basic.normSq
      (firstPoint.geometric.sample compared.leftIndex - secondPoint.geometric.sample compared.rightIndex) ≤
      quarterRadius 1 stage :=
    (compared.close (Nat.le_refl compared.leftIndex) (Nat.le_refl compared.rightIndex)).le
  have right := sample_to_exact_bound otherCoordinates input otherInside second stage secondPoint
    compared.rightIndex compared.right_ge
  rewrite [Gaussian.Norm.Bounds.normSq_sub_symm] at right
  exact (Gaussian.Norm.Bounds.normSq_sub_le_weighted_sum
    (first.geometric.sample stage) (firstPoint.geometric.sample compared.leftIndex)
    (secondPoint.geometric.sample compared.rightIndex) (second.geometric.sample stage)
    (quarterRadius leftScale stage) (quarterRadius 1 stage) (quarterRadius rightScale stage)
    left middle right).trans_eq (quarterRadius_weighted_sum leftScale 1 rightScale stage)

end Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
