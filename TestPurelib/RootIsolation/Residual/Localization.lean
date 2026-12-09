module

import Purelib.RootIsolation.Power.Localization.Frame
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Isolation
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.RootIsolation.Residual.Global.Stability
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Track

/-! # Original cached isolation owners of retained coherent root readings -/

namespace TestPurelib.RootIsolation.Residual.Localization

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.RootIsolation
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.RootContinuation
open Residual.Global.Assignment

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {input : FTA.Squarefree.Input polynomial}

/-- The prepared caches retain the original complete elimination and isolation defining equations. -/
private theorem preparation_original_artifacts :
    (Preparation.ofInput input).elimination = input.elimination ∧
      (Preparation.ofInput input).output = input.isolation := ⟨rfl, rfl⟩

/-- The original automatic localization is the same shared-preparation construction with its original input caches. -/
private theorem automatic_prepared_agreement (sample : Gaussian.Basic.Canonical)
    (inside : (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial).Contains sample)
    {epsilon : Fraction.Rational} (positive : 0 < epsilon)
    (small : Gaussian.Norm.Basic.normSq (polynomial.eval sample) < insideResidualTarget input epsilon) :
    (Preparation.ofInput input).assignInside sample inside positive small =
      assignInside input sample inside positive small :=
  rfl

/-- The cached owner accessor preserves the complete original selected track, including its refinement function. -/
private theorem cached_original_owner (prepared : Preparation input)
    {track : Track.Basic.WindingOneTrack polynomial (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial)}
    (selected : Exact.Ownership.Basic.OwnerSelection input.isolation track) :
    prepared.ownerTrack selected = selected.ownerTrack := prepared.ownerTrack_eq selected

/-- The localized original root program agrees with its selected original owner read from the retained cache. -/
private def localized_original_owner_agreement (prepared : Preparation input)
    {sample : Gaussian.Basic.Canonical} {epsilon : Fraction.Rational} (result : AssignedResult input sample epsilon) :
    Equivalent (CoherentRoot.approximation result.track)
      (CoherentRoot.approximation (prepared.ownerTrack result.owner)) := result.ownerApproximationEquivalent prepared

/-- A coherent-root localization keeps the caller's requested original sample floor. -/
private theorem localized_reading_requested_floor (prepared : Preparation input) (source : GeometricApproximation)
    (zero : Equivalent (Geometric.polynomialEval polynomial source).toApproximation
      (GeometricApproximation.exact 0).toApproximation)
    (start : Nat) {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    start ≤ (prepared.localize source zero start positive).1.val :=
  (prepared.localize source zero start positive).1.property

/-- The chosen source sample has a finite later-reading distance certificate for its original isolation owner. -/
private def localized_reading_owner_distance (prepared : Preparation input) (source : GeometricApproximation)
    (zero : Equivalent (Geometric.polynomialEval polynomial source).toApproximation
      (GeometricApproximation.exact 0).toApproximation)
    (start : Nat) {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    let result := prepared.localize source zero start positive
    result.2.NearOwner prepared :=
  (prepared.localize source zero start positive).2.nearOwner prepared positive

/-- Stateful Horner zero equations localize the same original coherent name's actual canonical reading program. -/
private def coherent_name_localization (prepared : Preparation input) (value : CoherentNamed)
    (zero : NamedEquivalent (Horner.polynomialEval polynomial value).name (Name.Basic.Named.exact 0))
    (start : Nat) {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    LocalizedReading input (GeometricApproximation.ofNamed value.name) start epsilon :=
  prepared.localizeNamed value zero start positive

/-- The original cached isolation computes a positive common squared-distance gap without supplying one externally. -/
private theorem cached_owner_gap_positive (prepared : Preparation input) : 0 < prepared.output.separationGap :=
  prepared.output.separationGap_positive

/-- The common original-owner gap retains the unit cap needed by finite request-radius preparation. -/
private theorem cached_owner_gap_cap (prepared : Preparation input) : prepared.output.separationGap ≤ 1 :=
  prepared.output.separationGap_le_one

/-- Every original cached owner reading keeps its same initial-box containment at arbitrary finite indices. -/
private theorem original_owner_sample_inside (prepared : Preparation input)
    {sample : Gaussian.Basic.Canonical} {epsilon : Fraction.Rational}
    (result : AssignedResult input sample epsilon) (index : Nat) :
    (prepared.ownerTrack result.owner).initial.box.Contains
      ((CoherentRoot.approximation (prepared.ownerTrack result.owner)).sample index) :=
  prepared.ownerSample_inside result.owner index

/-- A paid cross-reading budget preserves the actual bounded indices of both original owner selections. -/
private theorem original_owner_index_stable (prepared : Preparation input)
    {firstSample secondSample : Gaussian.Basic.Canonical} {firstRadius secondRadius : Fraction.Rational}
    (first : AssignedResult input firstSample firstRadius) (second : AssignedResult input secondSample secondRadius)
    (firstPositive : 0 < firstRadius) (secondPositive : 0 < secondRadius)
    (budget : 2 * (38 * firstRadius ^ 2 +
      2 * (Gaussian.Norm.Basic.normSq (firstSample - secondSample) + 38 * secondRadius ^ 2)) <
        prepared.output.separationGap) :
    (prepared.retainedOwner first.owner).owner = (prepared.retainedOwner second.owner).owner :=
  first.sameOwner_of_budget second prepared firstPositive secondPositive budget

/-- The same paid cross-reading budget preserves the complete retained original track and its refinement program. -/
private theorem original_owner_track_stable (prepared : Preparation input)
    {firstSample secondSample : Gaussian.Basic.Canonical} {firstRadius secondRadius : Fraction.Rational}
    (first : AssignedResult input firstSample firstRadius) (second : AssignedResult input secondSample secondRadius)
    (firstPositive : 0 < firstRadius) (secondPositive : 0 < secondRadius)
    (budget : 2 * (38 * firstRadius ^ 2 +
      2 * (Gaussian.Norm.Basic.normSq (firstSample - secondSample) + 38 * secondRadius ^ 2)) <
        prepared.output.separationGap) :
    prepared.ownerTrack first.owner = prepared.ownerTrack second.owner :=
  first.ownerTrack_eq_of_budget second prepared firstPositive secondPositive budget

/-- Whole-program selection computes its original localization and all later owner-comparison budgets. -/
private def original_root_selection (prepared : Preparation input) (source : GeometricApproximation)
    (zero : Equivalent (Geometric.polynomialEval polynomial source).toApproximation
      (GeometricApproximation.exact 0).toApproximation) : prepared.RootSelection source :=
  prepared.selectRoot source zero

/-- The selected original owner agrees with the source program before and after its anchor sample floor. -/
private def selected_root_program_agreement (prepared : Preparation input) (source : GeometricApproximation)
    (selection : prepared.RootSelection source) :
    Equivalent source.toApproximation (CoherentRoot.approximation (prepared.ownerTrack selection.1.2.owner)) :=
  selection.2

/-- An exact selected root remains in the same complete original owner's initial box. -/
private theorem selected_exact_root_inside (prepared : Preparation input) (point : Gaussian.Basic.Canonical)
    (selection : prepared.RootSelection (GeometricApproximation.exact point)) :
    (prepared.ownerTrack selection.1.2.owner).initial.box.Contains point :=
  Preparation.RootSelection.exact_inside selection

/-- Equivalent original source programs retain identical original isolation owner indices. -/
private theorem selected_equivalent_root_owner (prepared : Preparation input)
    (firstSource secondSource : GeometricApproximation)
    (first : prepared.RootSelection firstSource) (second : prepared.RootSelection secondSource)
    (same : Equivalent firstSource.toApproximation secondSource.toApproximation) :
    first.1.2.owner.owner = second.1.2.owner.owner := Preparation.RootSelection.owner_eq_of_equivalent first second same

/-- Every original unit-vertex owner program preserves its complete canonical root program at the same degree index. -/
private def unit_vertex_original_root_agreement (vertex : Geometry.Gaussian.UnitCircle.Basic.UnitVertex)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Preparation
      (Power.Isolation.isolationInput (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one vertex.unit) degree atLeastTwo))
    (index : (vertex.frame degree atLeastTwo).Index) :=
  vertex.track_equivalent_isolation degree atLeastTwo prepared index

/-- The owner-selection radius pays its own squared localization request with its retained positive gap. -/
private theorem computed_owner_radius_cost (prepared : Preparation input) :
    0 < prepared.ownerRadius ∧ prepared.ownerRadius ^ 2 ≤ prepared.ownerRadius :=
  ⟨prepared.ownerRadius_positive, prepared.ownerRadius_square_le⟩

/-- The computed owner floor controls independently chosen later source readings against that same original gap. -/
private theorem computed_owner_floor_readings (prepared : Preparation input) (source : GeometricApproximation)
    {first second : Nat} (firstOrder : prepared.ownerFloor source ≤ first)
    (secondOrder : prepared.ownerFloor source ≤ second) :
    Gaussian.Norm.Basic.normSq (source.sample first - source.sample second) < prepared.output.separationGap / 16 :=
  prepared.ownerFloor_samples_close source firstOrder secondOrder

/-- Retain the actual positive cubic exponent of the power polynomial. -/
private def cubicDegree : Nat.Positive.RootDegree := ⟨3, by decide⟩

/-- The displayed unit parameter of the cubic power polynomial is nonzero. -/
private theorem cubic_nonzero : (1 : Gaussian.Basic.Canonical) ≠ 0 := by decide

/-- Construct the original squarefree input for the actual polynomial Z³ - 1. -/
private def cubicInput := Power.Isolation.isolationInput cubic_nonzero cubicDegree (by decide)

/-- Retain one original elimination and complete isolation of that same cubic. -/
private def cubicPrepared : Preparation cubicInput := Preparation.ofInput cubicInput

/-- Retain the exact geometric source at the displayed cubic root one. -/
private def cubicSource : GeometricApproximation := GeometricApproximation.exact 1

/-- Every original synchronized cubic residual sample is exactly zero.

The polynomial and exact-source readbacks reduce only their displayed
scalar evaluation. The closed equality 1³ - 1 = 0 is checked directly;
no complete preparation or function is unfolded.
-/
private theorem cubic_residual_sample (stage : Nat) :
    (Geometric.polynomialEval (Power.Gaussian.rootPolynomial 1 cubicDegree) cubicSource).sample stage = 0 := by
  have inputReadback : cubicSource.sample stage = 1 := GeometricApproximation.exact_sample 1 stage
  have readback := (Geometric.polynomialEval_sample
    (Power.Gaussian.rootPolynomial 1 cubicDegree) cubicSource stage).trans
      ((congrArg (fun point : Gaussian.Basic.Canonical =>
        (Power.Gaussian.rootPolynomial 1 cubicDegree).eval point) inputReadback).trans
          (Power.Gaussian.rootPolynomial_eval 1 1 cubicDegree))
  have scalar : (1 : Gaussian.Basic.Canonical) ^ cubicDegree.value - 1 = 0 := by
    change (1 : Gaussian.Basic.Canonical) ^ 3 - 1 = 0
    decide
  exact readback.trans scalar

/-- Retain the actual polynomial residual's agreement with the original zero program. -/
private def cubicZero :
    Equivalent (Geometric.polynomialEval (Power.Gaussian.rootPolynomial 1 cubicDegree) cubicSource).toApproximation
      (GeometricApproximation.exact 0).toApproximation :=
  Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (fun stage =>
    (cubic_residual_sample stage).trans (GeometricApproximation.exact_sample 0 stage).symm)

/-- Select one actual original cubic isolation owner from that same saved exact source. -/
private def cubicSelection : cubicPrepared.RootSelection cubicSource :=
  cubicPrepared.selectRoot cubicSource cubicZero

/-- Retain the original occurrence frame of the same already prepared complete cubic isolation. -/
private def cubicFrame : Power.Frame cubic_nonzero cubicDegree := Power.Frame.ofPreparation cubicPrepared

/-- Classify that saved original selection in the supplied actual cubic frame.

The radicand equality is the scalar identity at one. The original selection
and frame remain separate retained values; classification consumes both
without preparing another source isolation.
-/
private def cubicAt := Power.Localization.selectFrame cubicPrepared cubicSelection rfl cubicFrame

/-- The fixed positive comparison tolerance uses the original direct natural-cast law. -/
private theorem cubic_target_positive : (0 : Fraction.Rational) < 1 / 64 :=
  Fraction.Order.Field.div_pos_direct (by decide)
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))

/-- Retain one paid comparison between the original exact source and selected frame program. -/
private def cubicPayment := cubicAt.equivalent.compare 13 29 (1 / 64) cubic_target_positive

/-- Both selected observation indices preserve their distinct original requested starts. -/
private theorem cubic_floors : 13 ≤ cubicPayment.leftIndex ∧ 29 ≤ cubicPayment.rightIndex :=
  ⟨cubicPayment.left_ge, cubicPayment.right_ge⟩

/-- Independently later source and physical-frame readings satisfy the same paid tolerance.

The original named source advances two stages and the actual selected
frame program advances seven. The retained comparison pays both indices
without replacing either program or equating numerical root labels.
-/
private theorem cubic_later :
    Gaussian.Norm.Basic.normSq
      ((Name.Sampling.approximation cubicSource.toApproximation.toNamed).sample (cubicPayment.leftIndex + 2) -
        (Name.Sampling.approximation ((cubicFrame.owners cubicAt.index).value cubic_nonzero).name).sample
          (cubicPayment.rightIndex + 7)) < 1 / 64 :=
  cubicPayment.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)

end TestPurelib.RootIsolation.Residual.Localization
