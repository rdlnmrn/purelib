module

public import Purelib.RootIsolation.Residual.Global.Samples
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational

open Purelib.Approximation
open Purelib.Data.Rat.Fraction

/-!
# Paid refinement radii for original root-owner stability

The retained complete isolation supplies a capped positive owner gap.
Its fixed rational fraction bounds localization radii and their squared
costs before any actual root-reading entry is produced.
-/

public section

namespace Purelib.RootIsolation.Residual.Global.Assignment.Preparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.RootContinuation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {input : FTA.Squarefree.Input polynomial}

/-- A positive localization radius computed from the original retained owner gap. -/
@[expose] def ownerRadius (prepared : Preparation input) : Fraction.Rational :=
  prepared.output.separationGap / 1024

/-- The computed original-owner radius is strictly positive. -/
theorem ownerRadius_positive (prepared : Preparation input) : 0 < prepared.ownerRadius :=
  Fraction.Order.Field.div_pos_direct prepared.output.separationGap_positive
    (Fraction.Cast.Order.natCast_pos_direct (n := 1024) (by decide))

/-- The original-owner radius is at most one because its retained gap is capped at one. -/
theorem ownerRadius_le_one (prepared : Preparation input) : prepared.ownerRadius ≤ 1 := by
  apply (Fraction.Order.Field.div_le_iff_pos
    (Fraction.Cast.Order.natCast_pos_direct (n := 1024) (by decide))).mpr
  calc
    prepared.output.separationGap ≤ 1 := prepared.output.separationGap_le_one
    _ ≤ (1024 : Fraction.Rational) := Fraction.Cast.Order.natCast_le_direct (m := 1) (n := 1024) (by decide)
    _ = 1 * 1024 := (Fraction.Field.one_mul _).symm

/-- The same computed original-owner radius bounds its own squared localization cost. -/
theorem ownerRadius_square_le (prepared : Preparation input) : prepared.ownerRadius ^ 2 ≤ prepared.ownerRadius := by
  rw [pow_two]
  exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct prepared.ownerRadius_le_one
    prepared.ownerRadius_positive.le).trans_eq (Fraction.Field.mul_one_direct _)

/-- The fixed rational displacement coefficient of the owner-stability budget is strictly less than one. -/
private theorem stability_coefficient_lt_one :
    2 * (38 * (1 / 1024 : Fraction.Rational) + 2 * (1 / 16 + 38 * (1 / 1024))) < 1 := by
  change ((2 : Nat) : Fraction.Rational) *
    (((38 : Nat) : Fraction.Rational) * (((1 : Nat) : Fraction.Rational) / ((1024 : Nat) : Fraction.Rational)) +
      ((2 : Nat) : Fraction.Rational) *
        (((1 : Nat) : Fraction.Rational) / ((16 : Nat) : Fraction.Rational) +
          ((38 : Nat) : Fraction.Rational) * (((1 : Nat) : Fraction.Rational) / ((1024 : Nat) : Fraction.Rational)))) <
    ((1 : Nat) : Fraction.Rational)
  simp only [Fraction.Cast.natCast_eq_fromInt]
  decide

/-- Small squared radii and measured displacement pay the exact retained owner-stability budget. -/
private theorem stability_budget (gap firstSquare secondSquare distance : Fraction.Rational)
    (positive : 0 < gap) (first : firstSquare ≤ gap / 1024) (second : secondSquare ≤ gap / 1024)
    (close : distance < gap / 16) :
    2 * (38 * firstSquare + 2 * (distance + 38 * secondSquare)) < gap := by
  have firstBound := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct first
    (Fraction.Cast.Order.natCast_pos_direct (n := 38) (by decide)).le
  have secondBound := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct second
    (Fraction.Cast.Order.natCast_pos_direct (n := 38) (by decide)).le
  have middle : distance + 38 * secondSquare < gap / 16 + 38 * (gap / 1024) :=
    (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl distance) secondBound).trans_lt
      (Order.Arithmetic.add_lt_add_right_direct close _)
  have doubled := Order.Arithmetic.mul_lt_mul_of_pos_left_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)) middle
  have total : 38 * firstSquare + 2 * (distance + 38 * secondSquare) <
      38 * (gap / 1024) + 2 * (gap / 16 + 38 * (gap / 1024)) :=
    (Order.Arithmetic.add_le_add_direct firstBound (Fraction.Order.Basic.le_refl _)).trans_lt
      (Order.Arithmetic.add_lt_add_left_direct doubled _)
  have scalar : 2 * (38 * (gap / 1024) + 2 * (gap / 16 + 38 * (gap / 1024))) =
      gap * (2 * (38 * (1 / 1024) + 2 * (1 / 16 + 38 * (1 / 1024)))) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have paid := Order.Arithmetic.mul_lt_mul_of_pos_left_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)) total
  exact (paid.trans_eq scalar).trans
    ((Order.Arithmetic.mul_lt_mul_of_pos_left_direct positive stability_coefficient_lt_one).trans_eq
      (Fraction.Field.mul_one_direct gap))

/-- The computed owner radius pays stability for two localization requests with small reading displacement.

Both original localized tracks retain their own positive requests. Their
squared costs fit the same computed radius, and a sixteenth-gap displacement
between their actual input readings forces the same original owner track.
-/
theorem ownerTrack_eq_of_small_readings (prepared : Preparation input)
    {firstSample secondSample : Gaussian.Basic.Canonical} {firstRadius secondRadius : Fraction.Rational}
    (first : AssignedResult input firstSample firstRadius) (second : AssignedResult input secondSample secondRadius)
    (firstPositive : 0 < firstRadius) (secondPositive : 0 < secondRadius)
    (firstCost : firstRadius ^ 2 ≤ prepared.ownerRadius) (secondCost : secondRadius ^ 2 ≤ prepared.ownerRadius)
    (close : Gaussian.Norm.Basic.normSq (firstSample - secondSample) < prepared.output.separationGap / 16) :
    prepared.ownerTrack first.owner = prepared.ownerTrack second.owner :=
  first.ownerTrack_eq_of_budget second prepared firstPositive secondPositive
    (stability_budget _ _ _ _ prepared.output.separationGap_positive firstCost secondCost close)

/-- Compute an original sample floor paying every pair of later reading displacements against the retained owner gap. -/
@[expose] def ownerFloor (prepared : Preparation input) (source : GeometricApproximation) : Nat :=
  Rational.Geometric.Search.firstQuarterBelow (4 * source.errorScale) 0
    (prepared.output.separationGap / 16)

/-- Any two original samples beyond the computed owner floor have squared displacement below a sixteenth of its gap. -/
theorem ownerFloor_samples_close (prepared : Preparation input) (source : GeometricApproximation)
    {first second : Nat} (firstOrder : prepared.ownerFloor source ≤ first)
    (secondOrder : prepared.ownerFloor source ≤ second) :
    Gaussian.Norm.Basic.normSq (source.sample first - source.sample second) < prepared.output.separationGap / 16 := by
  have nonnegative : 0 ≤ 4 * source.errorScale := Order.Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)).le source.errorScale_nonneg
  have positive : 0 < prepared.output.separationGap / 16 := Fraction.Order.Field.div_pos_direct
    prepared.output.separationGap_positive (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide))
  have accurate := Rational.Geometric.Search.firstQuarterBelow_accurate (4 * source.errorScale)
    nonnegative 0 (prepared.output.separationGap / 16) positive
  have scalar : 4 * quarterRadius source.errorScale
      (prepared.ownerFloor source) =
      quarterRadius (4 * source.errorScale) (prepared.ownerFloor source) := by
    rw [quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow]
    ring1
  exact ((source.samples_sub_le firstOrder secondOrder).trans_eq scalar).trans_lt accurate

/-- An original localized root reading together with whole-program agreement to its same original isolation owner.

The original geometric source and retained preparation remain indices.
The initial localization keeps its computed sample floor and owner; the
operational comparison uses that owner's complete original track program.
-/
@[expose] def RootSelection (prepared : Preparation input) (source : GeometricApproximation) : Type :=
  (anchor : LocalizedReading input source (prepared.ownerFloor source) prepared.ownerRadius) ×
    Equivalent source.toApproximation
      (CoherentRoot.approximation (prepared.ownerTrack anchor.2.owner))

/-- Transport the same root-selection value through an exact identity of its original input.

The complete retained preparation is transported with the input identity.
The original anchor and comparison procedure are the supplied values;
this operation performs no localization or approximation preparation.
-/
def RootSelection.castInput {otherInput : FTA.Squarefree.Input polynomial}
    {prepared : Preparation input} {source : GeometricApproximation}
    (selected : prepared.RootSelection source) (same : input = otherInput) :
    (Eq.mp (congrArg (fun actual : FTA.Squarefree.Input polynomial => Preparation actual) same)
      prepared).RootSelection source := by
  cases same
  exact selected

/-- Input transport retains the same complete original selected owner track. -/
theorem RootSelection.castInput_ownerTrack {otherInput : FTA.Squarefree.Input polynomial}
    {prepared : Preparation input} {source : GeometricApproximation}
    (selected : prepared.RootSelection source) (same : input = otherInput) :
    prepared.ownerTrack selected.1.2.owner =
      (Eq.mp (congrArg (fun actual : FTA.Squarefree.Input polynomial => Preparation actual) same)
        prepared).ownerTrack (selected.castInput same).1.2.owner := by
  cases same
  rfl

/-- An exact retained root reading lies in its same selected original owner's initial box.

Every original owner sample remains in that box. The selected whole-program
comparison to the same constant reading and the positive outside-side test
prove membership of the displayed exact Gaussian point.
-/
theorem RootSelection.exact_inside {prepared : Preparation input} {point : Gaussian.Basic.Canonical}
    (selected : prepared.RootSelection (GeometricApproximation.exact point)) :
    (prepared.ownerTrack selected.1.2.owner).initial.box.Contains point := by
  have constant : Equivalent (GeometricApproximation.exact point).toApproximation
      (Purelib.Approximation.Gaussian.Sequence.Constant.constantApproximation point) :=
    Purelib.Approximation.Gaussian.Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (fun _ => rfl)
  exact (Equivalent.trans (Equivalent.symm selected.2) constant).exact_inside_box _
    (prepared.ownerSample_inside selected.1.2.owner)

/-- Equivalent original root programs select identical original isolation owner indices.

Each selection keeps its own localization. Their comparisons identify the
two complete original root programs. Separated original owner boxes and
actual sample containment exclude different selected indices.
-/
theorem RootSelection.owner_eq_of_equivalent {prepared : Preparation input}
    {firstSource secondSource : GeometricApproximation}
    (first : prepared.RootSelection firstSource) (second : prepared.RootSelection secondSource)
    (sources : Equivalent firstSource.toApproximation secondSource.toApproximation) :
    first.1.2.owner.owner = second.1.2.owner.owner := by
  by_cases same : first.1.2.owner.owner = second.1.2.owner.owner
  · exact same
  · have separated : (prepared.ownerTrack first.1.2.owner).initial.box.Separated
        (prepared.ownerTrack second.1.2.owner).initial.box := by
      rw [prepared.ownerTrack_eq, prepared.ownerTrack_eq]
      exact input.isolation.indexedSeparated first.1.2.owner.owner second.1.2.owner.owner same
    have roots := Equivalent.trans (Equivalent.symm first.2) (Equivalent.trans sources second.2)
    exact (Equivalent.not_of_separated (prepared.ownerSample_inside first.1.2.owner)
      (prepared.ownerSample_inside second.1.2.owner) separated roots).elim

/-- Compare root readings using an owner-approximation operation at each actual localization request.

The operation runs only after the request's original finer localization.
The same anchor, payments and comparison branches serve both canonical
per-request owner preparation and a previously retained owner value.
-/
private def selectRootWithOwner (prepared : Preparation input) (source : GeometricApproximation)
    (zero : Equivalent (Geometric.polynomialEval polynomial source).toApproximation
      (GeometricApproximation.exact 0).toApproximation)
    (anchor : LocalizedReading input source (prepared.ownerFloor source) prepared.ownerRadius)
    (ownerAt : ∀ {sample : Gaussian.Basic.Canonical} {epsilon : Fraction.Rational}
      (result : AssignedResult input sample epsilon),
      prepared.ownerTrack anchor.2.owner = prepared.ownerTrack result.owner →
        {value : CoherentRoot.Approximation //
          value = CoherentRoot.approximation (prepared.ownerTrack result.owner)}) :
    prepared.RootSelection source := by
  refine ⟨anchor, { compare := ?_ }⟩
  intro firstStart secondStart target positive
  let radius := min prepared.ownerRadius (target / 256)
  have targetPositive : 0 < target / 256 := Fraction.Order.Field.div_pos_direct positive
    (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide))
  have radiusPositive : 0 < radius := Fraction.Order.Basic.lt_min prepared.ownerRadius_positive targetPositive
  have radiusLe : radius ≤ prepared.ownerRadius := Fraction.Order.Basic.min_le_left _ _
  have radiusCap : radius ≤ 1 := radiusLe.trans prepared.ownerRadius_le_one
  have squared : radius ^ 2 ≤ radius := by
    rw [pow_two]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct radiusCap radiusPositive.le).trans_eq
      (Fraction.Field.mul_one_direct _)
  let scale := 4 * source.errorScale
  have scaleNonnegative : 0 ≤ scale := Order.Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)).le source.errorScale_nonneg
  let start := max firstStart (prepared.ownerFloor source)
  let floor := Rational.Geometric.Search.firstQuarterBelow scale start (target / 256)
  have floorOrder := Rational.Geometric.Search.firstQuarterBelow_ge scale start (target / 256)
  have floorAccurate := Rational.Geometric.Search.firstQuarterBelow_accurate scale scaleNonnegative
    start (target / 256) targetPositive
  let reading := prepared.localize source zero floor radiusPositive
  have readingOrder : prepared.ownerFloor source ≤ reading.1.val :=
    (Data.Nat.Order.le_max_right _ _).trans (floorOrder.trans reading.1.property)
  have ownerSame := prepared.ownerTrack_eq_of_small_readings anchor.2 reading.2 prepared.ownerRadius_positive
    radiusPositive prepared.ownerRadius_square_le (squared.trans radiusLe)
      (prepared.ownerFloor_samples_close source anchor.1.property readingOrder)
  let readingOwner := ownerAt reading.2 ownerSame
  let near := reading.2.nearOwner_of_owner_value prepared radiusPositive readingOwner
  refine
    { leftIndex := floor
      rightIndex := max secondStart near.val
      left_ge := (Data.Nat.Order.le_max_left _ _).trans floorOrder
      right_ge := Data.Nat.Order.le_max_left _ _
      close := ?_ }
  intro firstLater secondLater firstOrder secondOrder
  have originalMovement := source.samples_sub_le firstOrder reading.1.property
  have scalar : 4 * quarterRadius source.errorScale floor =
      quarterRadius scale floor := by
    rw [quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow]
    ring1
  have movement := (originalMovement.trans_eq scalar).trans_lt floorAccurate
  have localized := near.property secondLater ((Data.Nat.Order.le_max_right _ _).trans secondOrder)
  have samplesSame := congrArg (fun retained => (CoherentRoot.approximation retained).sample secondLater) ownerSame
  have ownerBound : Gaussian.Norm.Basic.normSq
      ((CoherentRoot.approximation (prepared.ownerTrack anchor.2.owner)).sample secondLater -
        source.sample reading.1.val) ≤ 38 * radius ^ 2 := samplesSame.symm ▸ localized
  have paidSquare : radius ^ 2 ≤ target / 256 := squared.trans (Fraction.Order.Basic.min_le_right _ _)
  have paidOwner := ownerBound.trans (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct paidSquare
    (Fraction.Cast.Order.natCast_pos_direct (n := 38) (by decide)).le)
  have reversed : Gaussian.Norm.Basic.normSq
      (source.sample reading.1.val -
        (CoherentRoot.approximation (prepared.ownerTrack anchor.2.owner)).sample secondLater) ≤
        38 * (target / 256) := by
    rw [Gaussian.Norm.Bounds.normSq_sub_symm]
    exact paidOwner
  have total := (Gaussian.Norm.Bounds.normSq_sub_le_via _ (source.sample reading.1.val) _).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct movement.le reversed) (by decide))
  have coefficient : 2 * ((1 / 256 : Fraction.Rational) + 38 * (1 / 256)) < 1 := by
    change ((2 : Nat) : Fraction.Rational) *
      (((1 : Nat) : Fraction.Rational) / ((256 : Nat) : Fraction.Rational) +
        ((38 : Nat) : Fraction.Rational) * (((1 : Nat) : Fraction.Rational) / ((256 : Nat) : Fraction.Rational))) <
      ((1 : Nat) : Fraction.Rational)
    simp only [Fraction.Cast.natCast_eq_fromInt]
    decide
  have finalScalar : 2 * (target / 256 + 38 * (target / 256)) = target * (2 * (1 / 256 + 38 * (1 / 256))) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact (total.trans_eq finalScalar).trans_lt
    ((Order.Arithmetic.mul_lt_mul_of_pos_left_direct positive coefficient).trans_eq
      (Fraction.Field.mul_one_direct target))

/-- Compare a root reading to the same saved approximation of an already localized owner.

The supplied anchor retains its original floor, radius and nominal owner.
Each request still constructs its finer localization and original common
refinements. Owner stability transports the saved approximation's complete
identity to that request's owner without replacing the numerical cache.
-/
def selectRoot_of_owner_value (prepared : Preparation input) (source : GeometricApproximation)
    (zero : Equivalent (Geometric.polynomialEval polynomial source).toApproximation
      (GeometricApproximation.exact 0).toApproximation)
    (anchor : LocalizedReading input source (prepared.ownerFloor source) prepared.ownerRadius)
    (ownerRetained : {value : CoherentRoot.Approximation //
      value = CoherentRoot.approximation (prepared.ownerTrack anchor.2.owner)}) :
    prepared.RootSelection source :=
  selectRootWithOwner prepared source zero anchor (fun _ same =>
    ⟨ownerRetained.val, ownerRetained.property.trans
      (congrArg (fun actual => CoherentRoot.approximation actual) same)⟩)

/-- The cached comparison retains its supplied original localized reading. -/
theorem selectRoot_of_owner_value_anchor (prepared : Preparation input) (source : GeometricApproximation)
    (zero : Equivalent (Geometric.polynomialEval polynomial source).toApproximation
      (GeometricApproximation.exact 0).toApproximation)
    (anchor : LocalizedReading input source (prepared.ownerFloor source) prepared.ownerRadius)
    (ownerRetained : {value : CoherentRoot.Approximation //
      value = CoherentRoot.approximation (prepared.ownerTrack anchor.2.owner)}) :
    (prepared.selectRoot_of_owner_value source zero anchor ownerRetained).1 = anchor := (rfl)

/-- Select one original root owner and compare it operationally with the complete original root-reading program.

One gap-paid localization fixes the retained owner. Each comparison request
pays a finer localization radius and source-displacement floor. Original
owner stability identifies that localization with the fixed owner, and its
quantitative later-reading certificate supplies the requested comparison.
-/
def selectRoot (prepared : Preparation input) (source : GeometricApproximation)
    (zero : Equivalent (Geometric.polynomialEval polynomial source).toApproximation
      (GeometricApproximation.exact 0).toApproximation) : prepared.RootSelection source := by
  let anchor := prepared.localize source zero (prepared.ownerFloor source) prepared.ownerRadius_positive
  exact selectRootWithOwner prepared source zero anchor (fun result _ =>
    ⟨CoherentRoot.approximation (prepared.ownerTrack result.owner), rfl⟩)

end Purelib.RootIsolation.Residual.Global.Assignment.Preparation
