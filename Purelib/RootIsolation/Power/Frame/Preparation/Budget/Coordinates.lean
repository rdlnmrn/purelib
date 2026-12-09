module

import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Inverse
import Purelib.Data.Gaussian.Norm.Bounds
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.RootIsolation.Track.Inverse
import Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood
import Purelib.RootIsolation.Power.Track.Value
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Monotonicity
import Purelib.Polynomial.Power.Gaussian.Bezout
import Purelib.Polynomial.Power.Gaussian.DerivativeSeparation
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Nat.Order
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Approximation.Rational
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation.Track

/-!
# Inverse coordinates of a scalar-bounded prepared power frame

Each retained Newton square pays the inverse Taylor estimate on its actual
initial state. One common target radius uses the same budget's boundary
clearance and positive radicand floor. Polynomial paths and reciprocal
parameter paths consume the same prepared fibres and inverse banks.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.RootContinuation
open Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric

variable {lowerBound ceiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}

/-- The common inverse-target radius paid by the same retained scalar preparation budget.

The target is clipped by one quarter, the stored boundary-clearance
allowance and the retained positive radicand floor. These are actual
budget values, so no path or polynomial-clearance owner is reconstructed.
-/
@[expose] def coordinateRadius (budget : Budget lowerBound ceiling degree) : Fraction.Rational :=
  min (1 / 4) (min (budget.bound / 4) ((budget.lower / 4) / 8))

/-- The original boundary margin and radicand floor make the common inverse-target radius positive. -/
theorem coordinateRadius_positive (budget : Budget lowerBound ceiling degree) : 0 < budget.coordinateRadius :=
  Basic.lt_min (by decide)
    (Basic.lt_min
      (Field.div_pos_direct budget.bound_positive (by decide))
      (Field.div_pos_direct
        (Field.div_pos_direct budget.lower_positive (by decide)) (by decide)))

/-- The retained target radius has the exact displayed-floor formula.

The scalar equality transports only the stored floor through its original
readback. A polynomial-segment specialization keeps its original target
radius while reading its floor from the same retained generic budget.
-/
theorem coordinateRadius_eq (budget : Budget lowerBound ceiling degree) :
    budget.coordinateRadius = min (1 / 4) (min (budget.bound / 4) ((lowerBound / 4) / 8)) :=
  congrArg (fun floor : Fraction.Rational => min (1 / 4) (min (budget.bound / 4) ((floor / 4) / 8)))
    budget.lower_eq

namespace FibreAt

variable {budget : Budget lowerBound ceiling degree} {parameter : Gaussian.Basic.Canonical}
  {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter}

/-- Prepare an original candidate tail inside the same prepared source box from its paid finite comparison.

The candidate, anchored source and original-track residual scale are supplied
values. Their finite comparison is joined to the source's retained fibre root
cache. One residual request supplies the reference's four uniform strip
margins. Independent starts, the paid residual stage, both composed
observation indices and the same candidate tail are retained.
-/
def prepareSourceTail
    (fibre : FibreAt budget parameter lower) (index : Fin degree.value)
    (certificate : CoherentRoot.CertifiedName (fibre.frame.owners index).2)
    (retainedScale : {value : Fraction.Rational // value = CoherentRoot.residualScale
      (Power.Gaussian.rootPolynomial parameter degree)
      (fibre.frame.owners index).1 (fibre.frame.owners index).2})
    (candidate : GeometricApproximation) (source : CoherentNamed)
    (sourceEquivalent : NamedEquivalent source.name certificate.value.name)
    (candidateStart sourceStart : Nat) {distance : Fraction.Rational}
    (movement : Comparison candidate.toApproximation (Name.Sampling.approximation source.name)
      candidateStart sourceStart distance)
    (paid : distance ≤ budget.sourceStrip ^ 2 / 4) :
    let referenceScale := retainedScale.val
    let accuracy := budget.sourceStrip ^ 2 / 4
    (retainedCandidate : {value : GeometricApproximation // value = candidate}) ×
      (_retainedSource : {value : CoherentNamed // value = source}) ×
        (residualFloor : {stage : Nat // sourceStart ≤ stage ∧
          quarterRadius referenceScale stage < budget.bound / 4}) ×
          (compared : Comparison retainedCandidate.val.toApproximation certificate.approximation
            candidateStart residualFloor.val (2 * (distance + accuracy))) ×
            {tail : GeometricApproximation // tail = retainedCandidate.val.tail compared.leftIndex ∧
              ∀ stage, (fibre.frame.owners index).2.initial.box.Contains (tail.sample stage)} := by
  let polynomial := Power.Gaussian.rootPolynomial parameter degree
  let track := (fibre.frame.owners index).2
  let referenceScale := retainedScale.val
  have scaleNonnegative : 0 ≤ referenceScale :=
    Eq.mpr (congrArg (fun value : Fraction.Rational => 0 ≤ value) retainedScale.property)
      (CoherentRoot.residualScale_nonneg polynomial (fibre.frame.owners index).1 track)
  let accuracy := budget.sourceStrip ^ 2 / 4
  have fourPositive : (0 : Fraction.Rational) < 4 := by decide +kernel
  have accuracyPositive : 0 < accuracy := Field.div_pos_direct
    (Arithmetic.pow_pos_direct budget.sourceStrip_positive 2) fourPositive
  have residualTargetPositive : 0 < budget.bound / 4 :=
    Field.div_pos_direct budget.bound_positive fourPositive
  let residualFloor := Search.firstQuarterBelow referenceScale sourceStart (budget.bound / 4)
  have residualAfter : sourceStart ≤ residualFloor :=
    Search.firstQuarterBelow_ge referenceScale sourceStart (budget.bound / 4)
  have residualPaid : quarterRadius referenceScale residualFloor < budget.bound / 4 :=
    Search.firstQuarterBelow_accurate referenceScale scaleNonnegative
      sourceStart (budget.bound / 4) residualTargetPositive
  have nameRead : certificate.value.name = certificate.approximation.toNamed :=
    congrArg CoherentNamed.name certificate.value_approximation
  let sourceToNamed : NamedEquivalent source.name certificate.approximation.toNamed :=
    sourceEquivalent.transport rfl nameRead
  let sourceToSamples : Equivalent (Name.Sampling.approximation source.name) certificate.approximation :=
    Equivalent.trans sourceToNamed (Equivalent.toNamed_sampling certificate.approximation)
  let sourceComparison := sourceToSamples.compare movement.rightIndex residualFloor accuracy accuracyPositive
  let compared := movement.trans sourceComparison
  let reference := certificate.approximation.sample compared.rightIndex
  have referenceInside : track.initial.box.Contains reference :=
    certificate.sample_initial_inside compared.rightIndex
  have referenceResidual : Gaussian.Norm.Basic.normSq (polynomial.eval reference) ≤
      quarterRadius referenceScale compared.rightIndex := by
    have original := Eq.mpr (congrArg (fun approximation : CoherentRoot.Approximation =>
      Gaussian.Norm.Basic.normSq (polynomial.eval (approximation.sample compared.rightIndex)) ≤
        quarterRadius (CoherentRoot.residualScale polynomial (fibre.frame.owners index).1 track) compared.rightIndex)
      certificate.approximation_eq) (certificate.residual compared.rightIndex)
    exact original.trans_eq (congrArg (fun scale : Fraction.Rational => quarterRadius scale compared.rightIndex)
      retainedScale.property.symm)
  have referenceSmall : Gaussian.Norm.Basic.normSq (polynomial.eval reference) < budget.bound / 4 :=
    referenceResidual.trans_lt
      ((quarterRadius_antitone scaleNonnegative compared.right_ge).trans_lt residualPaid)
  have tolerancePaid : 2 * (distance + accuracy) ≤ budget.sourceStrip ^ 2 := by
    have bounded := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct paid (Fraction.Order.Basic.le_refl accuracy))
      (show (0 : Fraction.Rational) ≤ 2 by decide +kernel)
    have scalar : 2 * (budget.sourceStrip ^ 2 / 4 + accuracy) = budget.sourceStrip ^ 2 := by
      dsimp only [accuracy]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      have coefficient : (4 : Fraction.Rational)⁻¹ * 4 = 1 := by decide
      calc
        _ = budget.sourceStrip ^ 2 * ((4 : Fraction.Rational)⁻¹ * 4) := by ring1
        _ = budget.sourceStrip ^ 2 := by
          rewrite [coefficient, Fraction.Field.mul_one_direct]
          rfl
    exact bounded.trans_eq scalar
  let tail := candidate.tail compared.leftIndex
  have tailInside (stage : Nat) : track.initial.box.Contains (tail.sample stage) := by
    let actual := max compared.leftIndex stage
    have actualAfter : compared.leftIndex ≤ actual := Nat.Order.le_max_left _ _
    have near : Gaussian.Norm.Basic.normSq (candidate.sample actual - reference) ≤ budget.sourceStrip ^ 2 :=
      (compared.close actualAfter (Nat.le_refl compared.rightIndex)).le.trans tolerancePaid
    have contained := (fibre.sourceStrip_strictContains index referenceInside referenceSmall near).contains
    exact Eq.mpr (congrArg (fun value : Gaussian.Basic.Canonical => track.initial.box.Contains value)
      (candidate.tail_sample compared.leftIndex stage)) contained
  exact ⟨⟨candidate, rfl⟩, ⟨source, rfl⟩, ⟨residualFloor, residualAfter, residualPaid⟩,
    compared, ⟨tail, rfl, tailInside⟩⟩

/-- The retained radicand floor supplies derivative separation on the same prepared occurrence's ambient.

The displayed bound is transported through the budget's scalar readback.
The certificate uses that same positive stored floor and the actual frame
owner's ambient, without another owner or root preparation.
-/
@[expose] def inverseSeparation (fibre : Preparation.Budget.FibreAt budget parameter lower) (index : Fin degree.value) :
    Dense.Gaussian.Derivative.Separation.Basic.Certificate
      (Power.Gaussian.rootPolynomial parameter degree) (fibre.frame.owners index).1 :=
  Power.Gaussian.DerivativeSeparation.parameterDerivativeSeparation
    budget.lower budget.lower_positive (budget.lower_eq.trans_le lower) degree (fibre.frame.owners index).1

/-- Every actual prepared occurrence has the same original derivative margin. -/
theorem inverseSeparation_margin (fibre : Preparation.Budget.FibreAt budget parameter lower)
    (index : Fin degree.value) :
    (FibreAt.inverseSeparation fibre index).margin = Preparation.margin budget.lower := rfl

/-- The retained prepared square pays the inverse Taylor estimate on its original track ambient. -/
private theorem source_diagonal (fibre : Preparation.Budget.FibreAt budget parameter lower) (index : Fin degree.value) :
    (fibre.frame.owners index).2.initial.box.diagonalSq ≤
      (FibreAt.inverseSeparation fibre index).margin /
      (4 * Bounds.Box.Taylor.denseTaylorRemainderBound
        (Power.Gaussian.rootPolynomial parameter degree) (fibre.frame.owners index).1) := by
  let remainder := Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial parameter degree) (fibre.frame.owners index).1
  have remainderPositive : 0 < remainder :=
    Bounds.Box.Taylor.denseTaylorRemainderBound_pos _ _
  have ambientRefines : (fibre.frame.owners index).1.Refines budget.ambient := by
    rewrite [fibre.frame_ambient index]
    exact fibre.frame_supported index
  have remainderBound := Bounds.Box.Monotonicity.denseTaylorRemainderBound_le_of_refines
    (Power.Gaussian.rootPolynomial parameter degree) ambientRefines
  rewrite [← budget.taylorAt parameter] at remainderBound
  have squareNonnegative := Arithmetic.sq_nonneg_direct budget.radius
  have paid := (budget.taylorSmallAt parameter lower).trans_eq
    (budget.separationAt_margin parameter lower)
  rewrite [← budget.taylorAt parameter] at paid
  apply (Field.le_div_iff_pos
    (Arithmetic.mul_pos_direct (show (0 : Fraction.Rational) < 4 by decide)
      remainderPositive)).mpr
  calc
    (fibre.frame.owners index).2.initial.box.diagonalSq * (4 * remainder) =
        32 * (remainder * budget.radius ^ 2) := by
      rewrite [fibre.frame_box index,
        Box.Square.Centered.Affine.centeredSquare_diagonalSq]
      ring1
    _ ≤ 32 * (budget.taylor * budget.radius ^ 2) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct remainderBound squareNonnegative)
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 32) (Nat.zero_le 32))
    _ ≤ 72 * (budget.taylor * budget.radius ^ 2) :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Fraction.Cast.Order.natCast_le_direct (m := 32) (n := 72) (by decide))
        (Arithmetic.mul_nonneg_direct budget.taylor_positive.le squareNonnegative)
    _ = 2 * (36 * budget.taylor * budget.radius ^ 2) := by ring1
    _ ≤ (FibreAt.inverseSeparation fibre index).margin :=
      paid.trans_eq (FibreAt.inverseSeparation_margin fibre index).symm

/-- Two actual readings of one saved move obey the original small-box inverse estimate.

The continued track is the same retained row used by the move's target
classification. Its initial box equals the original source box. A finite
residual payment at the source reading supplies the original derivative
margin; both actual residual scales and independent indices remain in the
bound. No inverse coordinate, continuation or frame is prepared here.
-/
theorem move_readings_bound
    {nextParameter : Gaussian.Basic.Canonical}
    {nextLower : lowerBound ≤ Gaussian.Norm.Basic.normSq nextParameter}
    (first : Preparation.Budget.FibreAt budget parameter lower)
    (last : Preparation.Budget.FibreAt budget nextParameter nextLower)
    (move : Move first.frame last.frame) (index : Fin degree.value)
    (firstIndex lastIndex : Nat) (firstReading lastReading : Gaussian.Basic.Canonical)
    (firstSample : firstReading =
      (CoherentRoot.approximation (first.frame.owners index).2).sample firstIndex)
    (lastSample : lastReading =
      (CoherentRoot.approximation (move.row index).continued.2).sample lastIndex)
    (derivativePaid : quarterRadius
      (first.frame.owners index).2.residualScale firstIndex ≤
        (FibreAt.inverseSeparation first index).threshold) :
    Gaussian.Norm.Basic.normSq (firstReading - lastReading) ≤
      16 * (Gaussian.Norm.Basic.normSq (parameter - nextParameter) +
        quarterRadius
          (first.frame.owners index).2.residualScale firstIndex +
        quarterRadius
          (move.row index).continued.2.residualScale lastIndex) /
          (FibreAt.inverseSeparation first index).margin := by
  let original := (first.frame.owners index).2
  let row := move.row index
  let continued := row.continued.2
  let polynomial := Power.Gaussian.rootPolynomial parameter degree
  let nextPolynomial := Power.Gaussian.rootPolynomial nextParameter degree
  let firstResidual := quarterRadius original.residualScale firstIndex
  let lastResidual := quarterRadius continued.residualScale lastIndex
  let difference := Gaussian.Norm.Basic.normSq (parameter - nextParameter)
  let separation := FibreAt.inverseSeparation first index
  have degreePositive : 0 < polynomial.natDegree := by
    rewrite [Power.Gaussian.rootPolynomial_degree]
    exact degree.positive
  have nextDegreePositive : 0 < nextPolynomial.natDegree := by
    rewrite [Power.Gaussian.rootPolynomial_degree]
    exact degree.positive
  have firstResidualBound : Gaussian.Norm.Basic.normSq (polynomial.eval firstReading) ≤ firstResidual :=
    Eq.mpr (congrArg (fun point : Gaussian.Basic.Canonical =>
      Gaussian.Norm.Basic.normSq (polynomial.eval point) ≤ firstResidual) firstSample)
        (CoherentRoot.sample_residual_le original degreePositive firstIndex)
  have lastResidualBound : Gaussian.Norm.Basic.normSq (nextPolynomial.eval lastReading) ≤ lastResidual :=
    Eq.mpr (congrArg (fun point : Gaussian.Basic.Canonical =>
      Gaussian.Norm.Basic.normSq (nextPolynomial.eval point) ≤ lastResidual) lastSample)
        (CoherentRoot.sample_residual_le continued nextDegreePositive lastIndex)
  have firstAnchor := firstSample.trans (CoherentRoot.approximation_sample original firstIndex)
  have firstInside : original.initial.box.Contains firstReading :=
    Eq.mpr (congrArg (fun point : Gaussian.Basic.Canonical => original.initial.box.Contains point) firstAnchor)
      ((CoherentRoot.state_refines_of_le original (Nat.zero_le firstIndex)).contains
        (CoherentRoot.state original firstIndex).box.contains_anchor)
  have lastAnchor := lastSample.trans (CoherentRoot.approximation_sample continued lastIndex)
  have lastInside : continued.initial.box.Contains lastReading :=
    Eq.mpr (congrArg (fun point : Gaussian.Basic.Canonical => continued.initial.box.Contains point) lastAnchor)
      ((CoherentRoot.state_refines_of_le continued (Nat.zero_le lastIndex)).contains
        (CoherentRoot.state continued lastIndex).box.contains_anchor)
  have sameBox : continued.initial.box = original.initial.box :=
    row.initial_eq.trans (congrArg (fun occurrence : Occurrence parameter degree =>
      occurrence.2.initial.box) row.original_eq)
  have continuedInside : original.initial.box.Contains lastReading :=
    Eq.mp (congrArg (fun box : Box => box.Contains lastReading) sameBox) lastInside
  have derivativeLower := separation.lower
    (original.initial.refinesAmbient.contains firstInside) (firstResidualBound.trans derivativePaid)
  have inverse := Bounds.Box.Inverse.normSq_sub_le polynomial original.initial.refinesAmbient
    separation.margin_pos (source_diagonal first index) continuedInside firstInside derivativeLower
  have identity : polynomial.eval lastReading - polynomial.eval firstReading =
      (nextParameter - parameter) + (nextPolynomial.eval lastReading - polynomial.eval firstReading) := by
    change (Power.Gaussian.rootPolynomial parameter degree).eval lastReading -
        (Power.Gaussian.rootPolynomial parameter degree).eval firstReading =
      (nextParameter - parameter) +
        ((Power.Gaussian.rootPolynomial nextParameter degree).eval lastReading -
          (Power.Gaussian.rootPolynomial parameter degree).eval firstReading)
    simp only [Power.Gaussian.rootPolynomial_eval]
    ring1
  have residualBound : Gaussian.Norm.Basic.normSq
      (nextPolynomial.eval lastReading - polynomial.eval firstReading) ≤ 2 * (lastResidual + firstResidual) :=
    (Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct lastResidualBound firstResidualBound) (by decide))
  have values : Gaussian.Norm.Basic.normSq (polynomial.eval lastReading - polynomial.eval firstReading) ≤
      4 * (difference + firstResidual + lastResidual) := by
    calc
      _ = Gaussian.Norm.Basic.normSq
          ((nextParameter - parameter) + (nextPolynomial.eval lastReading - polynomial.eval firstReading)) :=
        congrArg Gaussian.Norm.Basic.normSq identity
      _ ≤ 2 * (Gaussian.Norm.Basic.normSq (nextParameter - parameter) +
          Gaussian.Norm.Basic.normSq (nextPolynomial.eval lastReading - polynomial.eval firstReading)) :=
        Gaussian.Norm.Bounds.normSq_add_le_two _ _
      _ = 2 * (difference +
          Gaussian.Norm.Basic.normSq (nextPolynomial.eval lastReading - polynomial.eval firstReading)) :=
        congrArg (fun value : Fraction.Rational => 2 * (value +
          Gaussian.Norm.Basic.normSq (nextPolynomial.eval lastReading - polynomial.eval firstReading)))
          (Gaussian.Norm.Bounds.normSq_sub_symm nextParameter parameter)
      _ ≤ 2 * (difference + 2 * (lastResidual + firstResidual)) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct (Basic.le_refl difference) residualBound) (by decide)
      _ = 2 * difference + 4 * (lastResidual + firstResidual) := by ring1
      _ ≤ 4 * difference + 4 * (lastResidual + firstResidual) :=
        Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide)
            (Gaussian.Norm.Basic.normSq_nonneg _)) (Basic.le_refl _)
      _ = 4 * (difference + firstResidual + lastResidual) := by ring1
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct values (show (0 : Fraction.Rational) ≤ 4 by decide))
    (Field.inv_pos_direct separation.margin_pos).le
  calc
    Gaussian.Norm.Basic.normSq (firstReading - lastReading) =
        Gaussian.Norm.Basic.normSq (lastReading - firstReading) :=
      Gaussian.Norm.Bounds.normSq_sub_symm firstReading lastReading
    _ ≤ 4 * Gaussian.Norm.Basic.normSq
        (polynomial.eval lastReading - polynomial.eval firstReading) / separation.margin := inverse
    _ ≤ 4 * (4 * (difference + firstResidual + lastResidual)) / separation.margin := scaled
    _ = 16 * (difference + firstResidual + lastResidual) / separation.margin := by
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Two actual operational comparisons transfer one saved move's bound to its retained external readings.

The source and continued programs retain their actual sample readbacks.
Each comparison and each residual observation has its own selected clock.
The source residual pays the original derivative threshold; no equality
between sampler functions, new continuation or inverse preparation is used.
-/
theorem compared_move_readings_bound
    {nextParameter : Gaussian.Basic.Canonical}
    {nextLower : lowerBound ≤ Gaussian.Norm.Basic.normSq nextParameter}
    (first : Preparation.Budget.FibreAt budget parameter lower)
    (last : Preparation.Budget.FibreAt budget nextParameter nextLower)
    (move : Move first.frame last.frame) (index : Fin degree.value)
    (firstActual sourceOutput continuedOutput lastActual : GeometricApproximation)
    {firstStart sourceStart continuedStart lastStart : Nat}
    {firstTolerance lastTolerance : Fraction.Rational}
    (firstCompared : Comparison firstActual.toApproximation sourceOutput.toApproximation
      firstStart sourceStart firstTolerance)
    (lastCompared : Comparison continuedOutput.toApproximation lastActual.toApproximation
      continuedStart lastStart lastTolerance)
    (firstIndex sourceIndex continuedIndex lastIndex : Nat)
    (firstLater : firstCompared.leftIndex ≤ firstIndex)
    (sourceLater : firstCompared.rightIndex ≤ sourceIndex)
    (continuedLater : lastCompared.leftIndex ≤ continuedIndex)
    (lastLater : lastCompared.rightIndex ≤ lastIndex)
    (sourceSample : sourceOutput.sample sourceIndex =
      (CoherentRoot.approximation (first.frame.owners index).2).sample sourceIndex)
    (continuedSample : continuedOutput.sample continuedIndex =
      (CoherentRoot.approximation (move.row index).continued.2).sample continuedIndex)
    (derivativePaid : quarterRadius (first.frame.owners index).2.residualScale sourceIndex ≤
      (FibreAt.inverseSeparation first index).threshold) :
    Gaussian.Norm.Basic.normSq (firstActual.sample firstIndex - lastActual.sample lastIndex) ≤
      2 * (firstTolerance + 2 *
        (16 * (Gaussian.Norm.Basic.normSq (parameter - nextParameter) +
          quarterRadius (first.frame.owners index).2.residualScale sourceIndex +
          quarterRadius (move.row index).continued.2.residualScale continuedIndex) /
            (FibreAt.inverseSeparation first index).margin + lastTolerance)) := by
  have firstBound := (firstCompared.close firstLater sourceLater).le
  have lastBound := (lastCompared.close continuedLater lastLater).le
  have middleBound := move_readings_bound first last move index sourceIndex continuedIndex
    (sourceOutput.sample sourceIndex) (continuedOutput.sample continuedIndex)
    sourceSample continuedSample derivativePaid
  exact Gaussian.Norm.Bounds.normSq_sub_le_weighted_sum
    (firstActual.sample firstIndex) (sourceOutput.sample sourceIndex)
    (continuedOutput.sample continuedIndex) (lastActual.sample lastIndex) _ _ _
    firstBound middleBound lastBound

/-- Original inverse neighborhoods with one retained common target radius and exact original source-state identities.

Each entry belongs to the same prepared frame at its original sheet index.
The source is its entire retained initial state, and every target square
uses the common stored radius. No additional root isolation or shrinking
track is part of this view.
-/
abbrev Coordinates (fibre : Preparation.Budget.FibreAt budget parameter lower) : Type 1 :=
  (radius : { value : Fraction.Rational // value = budget.coordinateRadius }) ×
    Vector.DependentVector fun index =>
      { inverse : Inverse.Neighborhood (fibre.frame.owners index).2
          (FibreAt.inverseSeparation fibre index) //
        inverse.state = (fibre.frame.owners index).2.initial ∧ inverse.fibre.radius = radius.val }

/-- Construct one original inverse neighborhood from the shared polynomial and radius on its unchanged initial state. -/
private def inverseOfRadius (fibre : Preparation.Budget.FibreAt budget parameter lower)
    (reference : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (reference_eq : reference = Power.Gaussian.rootPolynomial parameter degree)
    (atLeastTwo : 2 ≤ degree.value)
    (radius : Fraction.Rational) (radius_eq : radius = budget.coordinateRadius) (index : Fin degree.value) :
    { inverse : Inverse.Neighborhood (fibre.frame.owners index).2
        (FibreAt.inverseSeparation fibre index) //
      inverse.state = (fibre.frame.owners index).2.initial ∧ inverse.fibre.radius = radius } := by
  let track := (fibre.frame.owners index).2
  let separation := FibreAt.inverseSeparation fibre index
  let target : Owner.Local.Fibre.Neighborhood track.initial.localOwner
      (separation.restrict track.initial.refinesAmbient) :=
    { nonzero := Power.Gaussian.Bezout.polynomial_nonzero parameter degree
      degreeAtLeastTwo := by rewrite [Power.Gaussian.rootPolynomial_degree]; exact atLeastTwo
      radius := radius
      radius_positive := radius_eq.symm ▸ budget.coordinateRadius_positive
      radius_quarter := by rewrite [radius_eq]; exact Basic.min_le_left _ _
      radius_clearance := by
        change radius ≤ (fibre.frame.owners index).2.initial.clearance.bound / 4
        rewrite [fibre.bound index, radius_eq]
        exact (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
      radius_derivative := by
        change radius ≤ (budget.lower / 4) / 8
        rewrite [radius_eq]
        exact (Basic.min_le_right _ _).trans (Basic.min_le_right _ _) }
  exact ⟨{
    remainder := Bounds.Box.Taylor.denseTaylorRemainderBound
      reference (fibre.frame.owners index).1
    remainder_eq := congrArg (fun value =>
      Bounds.Box.Taylor.denseTaylorRemainderBound value (fibre.frame.owners index).1) reference_eq
    state := track.initial
    refinesInitial := Box.refines_refl _
    diagonal := by rewrite [reference_eq]; exact source_diagonal fibre index
    fibre := target }, rfl, rfl⟩

namespace Coordinates

variable {fibre : Preparation.Budget.FibreAt budget parameter lower}

/-- Materialize inverse neighborhoods of all original prepared sheets from their same retained initial states.

The defining polynomial and common target radius are computed once outside
the entry constructor.
Every entry consumes its actual stored frame occurrence and keeps the
complete original source state, including its clearance and winding data.
-/
def ofFibre (fibre : Preparation.Budget.FibreAt budget parameter lower)
    (atLeastTwo : 2 ≤ degree.value) : Coordinates fibre :=
  let reference := Power.Gaussian.rootPolynomial parameter degree
  let radius := budget.coordinateRadius
  let entries := Vector.DependentVector.ofFn (inverseOfRadius fibre reference rfl atLeastTwo radius rfl)
  ⟨⟨radius, rfl⟩, entries⟩

/-- Read the same common target radius stored with the original inverse bank. -/
@[expose] def radius (coordinates : Coordinates fibre) : Fraction.Rational := coordinates.1.val

/-- The stored target radius is the same original preparation budget's computed radius. -/
theorem radius_eq (coordinates : Coordinates fibre) : coordinates.radius = budget.coordinateRadius :=
  coordinates.1.property

/-- Every inverse target square has the bank's same positive radius. -/
theorem radius_positive (coordinates : Coordinates fibre) : 0 < coordinates.radius :=
  coordinates.radius_eq.symm ▸ budget.coordinateRadius_positive

/-- Read one stored inverse neighborhood at its original prepared-frame sheet index. -/
@[expose] def inverse (coordinates : Coordinates fibre) (index : Fin degree.value) :
    Inverse.Neighborhood (fibre.frame.owners index).2
      (FibreAt.inverseSeparation fibre index) :=
  (coordinates.2.get index).val

/-- Each inverse retains its original prepared root's entire initial state. -/
theorem source_eq (coordinates : Coordinates fibre) (index : Fin degree.value) :
    (coordinates.inverse index).state = (fibre.frame.owners index).2.initial :=
  (coordinates.2.get index).property.1

/-- Different original sheet indices have separated retained inverse source boxes.

Each inverse retains its original frame owner's complete initial state.
The same prepared frame supplies positive separation between those boxes,
without another root classification or coordinate construction.
-/
theorem source_boxes_separated (coordinates : Coordinates fibre) {first last : Fin degree.value}
    (different : first ≠ last) :
    (coordinates.inverse first).state.box.Separated (coordinates.inverse last).state.box := by
  rewrite [coordinates.source_eq first, coordinates.source_eq last]
  exact fibre.separated first last different

/-- Every stored inverse target square uses the same radius read from the bank. -/
theorem inverse_radius (coordinates : Coordinates fibre) (index : Fin degree.value) :
    (coordinates.inverse index).fibre.radius = coordinates.radius :=
  (coordinates.2.get index).property.2

/-- A displacement paying the stored common quadrance allowance lies in every original inverse target square. -/
theorem target_contains (coordinates : Coordinates fibre) (index : Fin degree.value)
    {target : Gaussian.Basic.Canonical} (paid : Gaussian.Norm.Basic.normSq target ≤ coordinates.radius ^ 2) :
    (coordinates.inverse index).fibre.box.Contains target := by
  apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
    (coordinates.inverse index).fibre.radius_positive.le
  rewrite [Gaussian.Basic.sub_zero, coordinates.inverse_radius index]
  exact paid

/-- Construct finite-request inverse samples on the retained original source from paid displacement samples. -/
@[expose] def samples (coordinates : Coordinates fibre) (index : Fin degree.value) (input : GeometricApproximation)
    (paid : ∀ stage, Gaussian.Norm.Basic.normSq (input.sample stage) ≤ coordinates.radius ^ 2) :
    Inverse.Neighborhood.CoordinateSamples (coordinates.inverse index) input
      (fun stage => coordinates.target_contains index (paid stage)) :=
  Inverse.Neighborhood.CoordinateSamples.ofInput (coordinates.inverse index) input
    (fun stage => coordinates.target_contains index (paid stage))

/-- A constant-target inverse family agrees with an original target occurrence in its same source square.

The target occurrence's own residual bounds compare both actual polynomial
value streams with the same constant displacement. The stored inverse
Taylor estimate identifies their root readings. The original occurrence
and its complete root program are retained throughout the comparison.
The optional output consumes the actual saved geometric program; the
original independent residual and inverse-value requests are unchanged.
-/
def equivalent_of_occurrence (coordinates : Coordinates fibre) (index : Fin degree.value)
    {input : GeometricApproximation}
    {inside : ∀ stage, (coordinates.inverse index).fibre.box.Contains (input.sample stage)}
    (retained : Inverse.Neighborhood.CoordinateSamples (coordinates.inverse index) input inside)
    {target : Gaussian.Basic.Canonical} (nonzero : target ≠ 0) (occurrence : Occurrence target degree)
    (included : occurrence.2.initial.box.Refines (coordinates.inverse index).state.box)
    (constant : ∀ stage, input.sample stage = target - parameter)
    (output : {value : GeometricApproximation // value = retained.geometric} := ⟨retained.geometric, rfl⟩) :
    NamedEquivalent (CoherentNamed.ofApproximation output.val.toApproximation).name
      (occurrence.value nonzero).name := by
  let candidate := CoherentRoot.geometric occurrence.2
  let candidateValues := Geometric.polynomialEval (Power.Gaussian.rootPolynomial parameter degree) candidate
  let inverseValues := Geometric.polynomialEval (Power.Gaussian.rootPolynomial parameter degree)
    output.val
  let targetValue := GeometricApproximation.exact (target - parameter)
  let scale := CoherentRoot.residualScale (Power.Gaussian.rootPolynomial target degree)
    occurrence.1 occurrence.2
  have scaleNonnegative : 0 ≤ scale := CoherentRoot.residualScale_nonneg _ _ _
  have candidateResidual : ∀ stage,
      Gaussian.Norm.Basic.normSq (candidateValues.sample stage - targetValue.sample stage) ≤
        quarterRadius scale stage := by
    intro stage
    rewrite [Geometric.polynomialEval_sample, Power.Gaussian.rootPolynomial_eval]
    change Gaussian.Norm.Basic.normSq
      (candidate.sample stage ^ degree.value - parameter - (target - parameter)) ≤ _
    rewrite [show candidate.sample stage ^ degree.value - parameter - (target - parameter) =
      candidate.sample stage ^ degree.value - target by ring1]
    have original := CoherentRoot.sample_residual_le occurrence.2 (by
      rewrite [Power.Gaussian.rootPolynomial_degree]
      exact degree.positive) stage
    rewrite [Power.Gaussian.rootPolynomial_eval] at original
    exact original
  have inverseResidual : ∀ stage,
      Gaussian.Norm.Basic.normSq (inverseValues.sample stage - targetValue.sample stage) ≤
        quarterRadius 1 stage := by
    intro stage
    rewrite [Geometric.polynomialEval_sample]
    change Gaussian.Norm.Basic.normSq
      ((Power.Gaussian.rootPolynomial parameter degree).eval (output.val.sample stage) -
        (target - parameter)) ≤ _
    have reading : output.val.sample stage = retained.geometric.sample stage :=
      congrArg (fun current : GeometricApproximation => current.sample stage) output.property
    rewrite [reading, ← constant stage]
    exact (retained stage).reading_residual
  have compared := Equivalent.trans
    (candidateValues.equivalent_of_residual targetValue scale scaleNonnegative candidateResidual)
    (Equivalent.symm (inverseValues.equivalent_of_residual targetValue 1 (by decide) inverseResidual))
  have contained : ∀ stage, (coordinates.inverse index).state.box.Contains (candidate.sample stage) := by
    intro stage
    apply included.contains
    rewrite [CoherentRoot.geometric_sample, CoherentRoot.approximation_sample]
    exact (CoherentRoot.state_refines_of_le occurrence.2 (earlier := 0) (Nat.zero_le stage)).contains
      (CoherentRoot.state occurrence.2 stage).box.contains_anchor
  have valuesAtOriginal : Equivalent candidateValues.toApproximation
      (Geometric.polynomialEval (Power.Gaussian.rootPolynomial parameter degree)
        retained.geometric).toApproximation :=
    Eq.mp (congrArg (fun current : GeometricApproximation =>
      Equivalent candidateValues.toApproximation
        (Geometric.polynomialEval (Power.Gaussian.rootPolynomial parameter degree)
          current).toApproximation) output.property) compared
  have same := retained.equivalent_of_values candidate contained valuesAtOriginal output
  exact same.symm.trans ((CoherentRoot.named_equivalent_geometric occurrence.2).symm.trans
    (Power.Track.root_equivalent_named nonzero occurrence.2).symm)

/-- Zero-displacement inverse samples agree with their same original prepared source sheet. -/
def source_equivalent (coordinates : Coordinates fibre) (index : Fin degree.value)
    {input : GeometricApproximation}
    {inside : ∀ stage, (coordinates.inverse index).fibre.box.Contains (input.sample stage)}
    (retained : Inverse.Neighborhood.CoordinateSamples (coordinates.inverse index) input inside)
    (constant : ∀ stage, input.sample stage = 0)
    (output : {value : GeometricApproximation // value = retained.geometric} := ⟨retained.geometric, rfl⟩) :
    NamedEquivalent (CoherentNamed.ofApproximation output.val.toApproximation).name
      ((fibre.frame.owners index).value fibre.original.1).name :=
  coordinates.equivalent_of_occurrence index retained fibre.original.1 (fibre.frame.owners index) (by
    rewrite [coordinates.source_eq index]
    exact Box.refines_refl _) (by
      intro stage
      rewrite [Gaussian.Basic.sub_self]
      exact constant stage) output

/-- Constant target samples reach the exact sheet selected by the original retained frame move.

The stored row supplies both its continued occurrence in the original
source square and its existing target-frame comparison. The inverse
samples consume that same row, without another continuation or sheet
classification.
-/
def move_equivalent (coordinates : Coordinates fibre)
    {target : Gaussian.Basic.Canonical} {nonzero : target ≠ 0} {last : Frame nonzero degree}
    (move : Move fibre.frame last) (index : Fin degree.value) {input : GeometricApproximation}
    {inside : ∀ stage, (coordinates.inverse index).fibre.box.Contains (input.sample stage)}
    (retained : Inverse.Neighborhood.CoordinateSamples (coordinates.inverse index) input inside)
    (constant : ∀ stage, input.sample stage = target - parameter)
    (output : {value : GeometricApproximation // value = retained.geometric} := ⟨retained.geometric, rfl⟩) :
    NamedEquivalent (CoherentNamed.ofApproximation output.val.toApproximation).name
      ((last.owners (move.targetIndex index)).value nonzero).name := by
  let row := move.row index
  have included : row.continued.2.initial.box.Refines (coordinates.inverse index).state.box := by
    rewrite [coordinates.source_eq index, row.initial_eq, row.original_eq]
    exact Box.refines_refl _
  exact (coordinates.equivalent_of_occurrence index retained nonzero row.continued included constant output).trans
    row.selected.equivalent

/-- Prepare the constant-displacement inverse samples for one retained frame move.

The source inverse, target move and sheet index are the supplied values.
The paid displacement constructs one inverse coordinate and one exact
input. Every sample uses that retained coordinate. The sample family,
output and its comparison with the actual moved target occurrence remain
available for later use.
-/
def prepareConstantMove (coordinates : Coordinates fibre)
    {target : Gaussian.Basic.Canonical} {nonzero : target ≠ 0} {last : Frame nonzero degree}
    (move : Move fibre.frame last) (index : Fin degree.value)
    (paid : Gaussian.Norm.Basic.normSq (target - parameter) ≤ coordinates.radius ^ 2) :
    let targetInside := coordinates.target_contains index paid
    (coordinate : Owner.Local.Fibre.Neighborhood.Coordinate (coordinates.inverse index).fibre
      (target - parameter) targetInside) ×
      (input : {value : GeometricApproximation // value = GeometricApproximation.exact (target - parameter)}) ×
        let inside : ∀ stage, (coordinates.inverse index).fibre.box.Contains (input.val.sample stage) := fun stage =>
          coordinates.target_contains index (Eq.mpr (congrArg (fun value : Gaussian.Basic.Canonical =>
            Gaussian.Norm.Basic.normSq value ≤ coordinates.radius ^ 2)
              (congrArg (fun value : GeometricApproximation => value.sample stage) input.property)) paid)
        (retained : {value : Inverse.Neighborhood.CoordinateSamples (coordinates.inverse index) input.val inside
          // ∀ stage, HEq (value stage).1 coordinate}) ×
          (output : {value : GeometricApproximation // value = retained.val.geometric}) ×
            NamedEquivalent (CoherentNamed.ofApproximation output.val.toApproximation).name
              ((last.owners (move.targetIndex index)).value nonzero).name := by
  let inverse := coordinates.inverse index
  let targetInside := coordinates.target_contains index paid
  let coordinate := inverse.fibre.coordinate (target - parameter) targetInside
  let input := GeometricApproximation.exact (target - parameter)
  have samplesPaid : ∀ stage, Gaussian.Norm.Basic.normSq (input.sample stage) ≤ coordinates.radius ^ 2 :=
    fun _ => paid
  let retained := Inverse.Neighborhood.CoordinateSamples.ofConstantCoordinate coordinate input
    (fun stage => coordinates.target_contains index (samplesPaid stage)) (fun _ => rfl)
  let output := retained.geometric
  let compared := coordinates.move_equivalent move index retained (fun _ => rfl) ⟨output, rfl⟩
  exact ⟨coordinate, ⟨input, rfl⟩, ⟨retained, fun _ => HEq.rfl⟩, ⟨output, rfl⟩, compared⟩

/-- Two actual saved inverse outputs retain their constant-target displacement and independent residual clocks.

Both cache families belong to the same original inverse source. Only
pointwise target and output readbacks specialize its original two-stream
bound; the source/target names and any frame move remain separate values.
-/
theorem constant_readings_bound (coordinates : Coordinates fibre) (index : Fin degree.value)
    (margin : Fraction.Rational) (margin_eq : margin = (FibreAt.inverseSeparation fibre index).margin)
    {firstInput lastInput : GeometricApproximation}
    {firstInside : ∀ stage, (coordinates.inverse index).fibre.box.Contains (firstInput.sample stage)}
    {lastInside : ∀ stage, (coordinates.inverse index).fibre.box.Contains (lastInput.sample stage)}
    (firstSamples : Inverse.Neighborhood.CoordinateSamples
      (coordinates.inverse index) firstInput firstInside)
    (lastSamples : Inverse.Neighborhood.CoordinateSamples
      (coordinates.inverse index) lastInput lastInside)
    (firstOutput : {value : GeometricApproximation // value = firstSamples.geometric})
    (lastOutput : {value : GeometricApproximation // value = lastSamples.geometric})
    (firstTarget lastTarget : Gaussian.Basic.Canonical)
    (firstConstant : ∀ stage, firstInput.sample stage = firstTarget - parameter)
    (lastConstant : ∀ stage, lastInput.sample stage = lastTarget - parameter)
    (firstIndex lastIndex : Nat) :
    Gaussian.Norm.Basic.normSq (firstOutput.val.sample firstIndex - lastOutput.val.sample lastIndex) ≤
      16 * (Gaussian.Norm.Basic.normSq (firstTarget - lastTarget) +
        quarterRadius 1 firstIndex +
        quarterRadius 1 lastIndex) / margin := by
  have offset_cancel (first last source : Gaussian.Basic.Canonical) :
      (first - source) - (last - source) = first - last := by ring1
  have inputs := (congrArg₂ (fun first last : Gaussian.Basic.Canonical => first - last)
    (firstConstant firstIndex) (lastConstant lastIndex)).trans
      (offset_cancel firstTarget lastTarget parameter)
  have outputs := congrArg₂ (fun first last : GeometricApproximation =>
      Gaussian.Norm.Basic.normSq (first.sample firstIndex - last.sample lastIndex))
    firstOutput.property lastOutput.property
  have original := Inverse.Neighborhood.CoordinateSamples.readings_bound
    firstSamples lastSamples firstIndex lastIndex
  have targets := congrArg (fun difference : Gaussian.Basic.Canonical =>
      16 * (Gaussian.Norm.Basic.normSq difference +
        quarterRadius 1 firstIndex +
        quarterRadius 1 lastIndex) /
          (FibreAt.inverseSeparation fibre index).margin) inputs
  have denominator := congrArg (fun value : Fraction.Rational =>
      16 * (Gaussian.Norm.Basic.normSq (firstTarget - lastTarget) +
        quarterRadius 1 firstIndex +
        quarterRadius 1 lastIndex) / value) margin_eq.symm
  exact outputs.trans_le (original.trans_eq (targets.trans denominator))

/-- Operational comparisons transfer the actual inverse-output movement bound to both saved external streams.

Each comparison keeps its original two programs, tolerance and independent
selected indices. The two inverse observations retain their own residual
clocks. The scalar weighted triangle law combines these actual payments;
no equality between sample functions or frame indices is assumed.
-/
theorem compared_constant_readings_bound (coordinates : Coordinates fibre) (index : Fin degree.value)
    (margin : Fraction.Rational) (margin_eq : margin = (FibreAt.inverseSeparation fibre index).margin)
    {firstInput lastInput : GeometricApproximation}
    {firstInside : ∀ stage, (coordinates.inverse index).fibre.box.Contains (firstInput.sample stage)}
    {lastInside : ∀ stage, (coordinates.inverse index).fibre.box.Contains (lastInput.sample stage)}
    (firstSamples : Inverse.Neighborhood.CoordinateSamples
      (coordinates.inverse index) firstInput firstInside)
    (lastSamples : Inverse.Neighborhood.CoordinateSamples
      (coordinates.inverse index) lastInput lastInside)
    (firstOutput : {value : GeometricApproximation // value = firstSamples.geometric})
    (lastOutput : {value : GeometricApproximation // value = lastSamples.geometric})
    (firstTarget lastTarget : Gaussian.Basic.Canonical)
    (firstConstant : ∀ stage, firstInput.sample stage = firstTarget - parameter)
    (lastConstant : ∀ stage, lastInput.sample stage = lastTarget - parameter)
    (firstActual lastActual : GeometricApproximation)
    {firstStart firstOutputStart lastOutputStart lastStart : Nat}
    {firstTolerance lastTolerance : Fraction.Rational}
    (firstCompared : Comparison firstActual.toApproximation firstOutput.val.toApproximation
      firstStart firstOutputStart firstTolerance)
    (lastCompared : Comparison lastOutput.val.toApproximation lastActual.toApproximation
      lastOutputStart lastStart lastTolerance)
    (firstIndex firstOutputIndex lastOutputIndex lastIndex : Nat)
    (firstLater : firstCompared.leftIndex ≤ firstIndex)
    (firstOutputLater : firstCompared.rightIndex ≤ firstOutputIndex)
    (lastOutputLater : lastCompared.leftIndex ≤ lastOutputIndex)
    (lastLater : lastCompared.rightIndex ≤ lastIndex) :
    Gaussian.Norm.Basic.normSq (firstActual.sample firstIndex - lastActual.sample lastIndex) ≤
      2 * (firstTolerance + 2 *
        (16 * (Gaussian.Norm.Basic.normSq (firstTarget - lastTarget) +
          quarterRadius 1 firstOutputIndex +
          quarterRadius 1 lastOutputIndex) / margin + lastTolerance)) := by
  have firstBound := (firstCompared.close firstLater firstOutputLater).le
  have lastBound := (lastCompared.close lastOutputLater lastLater).le
  have middleBound := coordinates.constant_readings_bound index margin margin_eq firstSamples lastSamples
    firstOutput lastOutput firstTarget lastTarget firstConstant lastConstant firstOutputIndex lastOutputIndex
  exact Gaussian.Norm.Bounds.normSq_sub_le_weighted_sum
    (firstActual.sample firstIndex) (firstOutput.val.sample firstOutputIndex)
    (lastOutput.val.sample lastOutputIndex) (lastActual.sample lastIndex) _ _ _
    firstBound middleBound lastBound

end Coordinates

end FibreAt

end Purelib.RootIsolation.Power.Frame.Preparation.Budget
