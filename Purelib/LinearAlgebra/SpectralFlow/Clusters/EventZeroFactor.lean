module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventZeroFibre
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.QuadraticEvent
public import Purelib.Polynomial.Ascending.Gaussian.Progressive.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Division.Obstruction.Zero
public import Purelib.Approximation.Gaussian.Enclosure.Residual
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Data.Gaussian.Field
import Purelib.Data.Nat.Order
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
public import Purelib.Data.List.GetD
import Purelib.Data.List.Reverse
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.SpectralFlow.Clusters.MonicShape

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! Operational spectral-coordinate factors from a certified coefficient prefix. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.CoherentEvaluation
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache SpectralSlice)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric
open Purelib.Riemann.RootContinuation
open Purelib.Polynomial.Ascending.Gaussian.Progressive.Basic (TaylorJet)

/-- Evaluate one original polynomial coefficient at its retained algebraic parameter. -/
@[expose] def eventCoefficient {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (coefficient : GaussianPolynomial) : Reading :=
  ⟨Horner.polynomialEval coefficient root.value,
    Evaluation.evaluate coefficient root.geometric,
    evaluate_agrees coefficient root.value root.geometric root.geometric_agrees⟩

/-- Evaluate ascending original spectral coefficients by their actual parameter channels. -/
@[expose] def eventPolynomial {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (spectral : Reading) : List GaussianPolynomial → Reading
  | [] => Reading.exact 0
  | coefficient :: remaining => (eventCoefficient root coefficient).add
      (spectral.mul (eventPolynomial root spectral remaining))

/-- Equivalent spectral readings give equivalent evaluations of the same event polynomial. -/
def eventPolynomial_respects {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (left right : Reading)
    (same : Equivalence.NamedEquivalent left.channel.name right.channel.name) :
    (coefficients : List GaussianPolynomial) → Equivalence.NamedEquivalent
      (eventPolynomial root left coefficients).channel.name (eventPolynomial root right coefficients).channel.name
  | [] => Equivalence.NamedEquivalent.refl _
  | coefficient :: remaining => by
    have product := Product.Congruence.coherentMul_respects
      left.channel right.channel (eventPolynomial root left remaining).channel
      (eventPolynomial root right remaining).channel same (eventPolynomial_respects root left right same remaining)
    exact Sum.Congruence.coherentAdd_respects
      (eventCoefficient root coefficient).channel (eventCoefficient root coefficient).channel
      (left.mul (eventPolynomial root left remaining)).channel
      (right.mul (eventPolynomial root right remaining)).channel (Equivalence.NamedEquivalent.refl _) product

/-- Read the original ascending polynomial coefficients as their same event channels. -/
def eventJet {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (coefficients : List GaussianPolynomial) : TaylorJet :=
  ⟨coefficients.map (fun coefficient => Horner.polynomialEval coefficient root.value)⟩

/-- The event jet retains each original coefficient evaluated at the same parameter channel. -/
theorem eventJet_coefficients {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (coefficients : List GaussianPolynomial) :
    (eventJet root coefficients).coefficients =
      coefficients.map (fun coefficient => Horner.polynomialEval coefficient root.value) := by
  unfold eventJet
  rfl

/-- Read the original characteristic coefficients in ascending spectral order from their retained states.

The progressive table contains the non-leading channels in descending order;
the original normalized leading coefficient supplies the final channel. -/
def cachedEventJet {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (table : CoefficientTable) : TaylorJet :=
  ⟨(table.entries.map (fun state => state.channel)).reverse ++
    [Horner.polynomialEval (normalizedHead view) root.value]⟩

/-- The cached channels have the same original coefficient occurrences as the event jet. -/
theorem cachedEventJet_eq {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (table : CoefficientTable) (tableEq : table = progressiveTail view root.value) :
    cachedEventJet root view table = eventJet root view.table.coeffs.reverse := by
  obtain ⟨head, tail, shape, _, _⟩ := characteristic_outer_monic piece.entries
  have viewShape : view.table.coeffs = head :: tail := by
    rw [view.table_eq, cache.table_eq, shape]
  cases tableEq
  unfold cachedEventJet eventJet
  rw [progressiveTail_channels, normalizedHead_eq, viewShape]
  simp only [List.tail_cons, List.headD_cons]
  rw [Purelib.Data.List.Reverse.reverse_cons, Purelib.Data.List.Map.map_append,
    List.map_singleton, Purelib.Data.List.Reverse.map_reverse]

/-- Prepend the certified zero prefix to the scan's original unresolved event channels. -/
def EventZeroScan.shiftedJet {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients) :
    TaylorJet :=
  ⟨List.replicate scan.count (CoherentNamed.Coherence.exact 0) ++
    (eventJet root scan.unresolvedCoefficients).coefficients⟩

private theorem EventZeroScan.unresolved_eq_drop {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track} :
    {coefficients : List GaussianPolynomial} → (scan : EventZeroScan root coefficients) →
      scan.unresolvedCoefficients = coefficients.drop scan.count
  | _, .nil => rfl
  | _, .unresolved _ _ _ => rfl
  | _ :: _, .zero _ _ _ _ _ _ tail => tail.unresolved_eq_drop

/-- Shift the retained characteristic suffix after the original certified zero prefix. -/
def EventZeroScan.cachedShiftedJet {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (table : CoefficientTable)
    (scan : EventZeroScan root view.table.coeffs.reverse) : TaylorJet :=
  ⟨List.replicate scan.count (CoherentNamed.Coherence.exact 0) ++
    (cachedEventJet root view table).coefficients.drop scan.count⟩

/-- The cached shifted suffix retains the same original occurrences as the scan. -/
theorem EventZeroScan.cachedShiftedJet_eq {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (table : CoefficientTable) (tableEq : table = progressiveTail view root.value)
    (scan : EventZeroScan root view.table.coeffs.reverse) :
    scan.cachedShiftedJet root view table = scan.shiftedJet := by
  unfold EventZeroScan.cachedShiftedJet EventZeroScan.shiftedJet
  rw [cachedEventJet_eq root view table tableEq, scan.unresolved_eq_drop]
  unfold eventJet
  rw [Purelib.Data.List.Map.map_drop]

/-- Every original event coefficient agrees with the same coordinate of the shifted residual jet.

The comparison follows the retained scan and its original zero certificates;
coordinates beyond either finite table use the same exact zero fallback. -/
def EventZeroScan.coefficientShift {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} : {coefficients : List GaussianPolynomial} →
    (scan : EventZeroScan root coefficients) → (degree : Nat) →
      Equivalence.NamedEquivalent
        (Purelib.Data.List.getD (eventJet root coefficients).coefficients degree (CoherentNamed.Coherence.exact 0)).name
        (Purelib.Data.List.getD scan.shiftedJet.coefficients degree (CoherentNamed.Coherence.exact 0)).name
  | _, .nil, _ => Equivalence.NamedEquivalent.refl _
  | _, .unresolved _ _ _, _ => Equivalence.NamedEquivalent.refl _
  | _ :: _, .zero _ _ _ _ _ certificate _, 0 => certificate
  | _ :: _, .zero _ _ _ _ _ _ tail, degree + 1 => tail.coefficientShift degree

/-- Multiply a residual reading by the displayed number of original spectral coordinates. -/
@[expose] def spectralPowerProduct (spectral : Reading) : Nat → Reading → Reading
  | 0, residual => residual
  | count + 1, residual => spectral.mul (spectralPowerProduct spectral count residual)

/-- Equivalent residual readings remain equivalent after the same spectral power. -/
def spectralPowerProduct_respects (spectral : Reading) (left right : Reading)
    (same : Equivalence.NamedEquivalent left.channel.name right.channel.name) : (count : Nat) →
    Equivalence.NamedEquivalent (spectralPowerProduct spectral count left).channel.name
      (spectralPowerProduct spectral count right).channel.name
  | 0 => same
  | count + 1 => Product.Congruence.coherentMul_respects
      spectral.channel spectral.channel (spectralPowerProduct spectral count left).channel
      (spectralPowerProduct spectral count right).channel (Equivalence.NamedEquivalent.refl _)
      (spectralPowerProduct_respects spectral left right same count)

/-- A zero residual remains zero after any number of retained spectral factors.

No separation of the spectral reading from zero is needed, so this also
applies when the residual root coincides with an extracted zero root. -/
def spectralPowerProduct_zero (spectral residual : Reading)
    (zero : Equivalence.Zero.ZeroIdentity residual.channel) : (count : Nat) →
    Equivalence.Zero.ZeroIdentity (spectralPowerProduct spectral count residual).channel
  | 0 => zero
  | count + 1 =>
      (Product.Congruence.coherentMul_respects
        spectral.channel spectral.channel (spectralPowerProduct spectral count residual).channel
        (CoherentNamed.Coherence.exact 0) (Equivalence.NamedEquivalent.refl _)
        (spectralPowerProduct_zero spectral residual zero count)).trans
          (Arithmetic.Mul.coherentMul_zero_right spectral.channel)

/-- Certified coefficient zeros factor the original ascending polynomial reading.

The retained unresolved suffix determines the residual. This comparison makes no
claim that the residual is nonzero or that the extracted multiplicity is exact. -/
def EventZeroScan.factor {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} : {coefficients : List GaussianPolynomial} →
    (scan : EventZeroScan root coefficients) → (spectral : Reading) →
      Equivalence.NamedEquivalent (eventPolynomial root spectral coefficients).channel.name
        (spectralPowerProduct spectral scan.count
          (eventPolynomial root spectral scan.unresolvedCoefficients)).channel.name
  | _, .nil, _ => Equivalence.NamedEquivalent.refl _
  | _, .unresolved _ _ _, _ => Equivalence.NamedEquivalent.refl _
  | _ :: remaining, .zero _ _ _ _ _ certificate tail, spectral => by
    let residual := eventPolynomial root spectral remaining
    let factor := spectralPowerProduct spectral tail.count (eventPolynomial root spectral tail.unresolvedCoefficients)
    have mul := Product.Congruence.coherentMul_respects
      spectral.channel spectral.channel residual.channel factor.channel
      (Equivalence.NamedEquivalent.refl _) (tail.factor spectral)
    have sum := Sum.Congruence.coherentAdd_respects
      _ (CoherentNamed.Coherence.exact 0) (spectral.mul residual).channel (spectral.mul factor).channel
      certificate mul
    exact sum.trans (Arithmetic.Add.coherentAdd_zero_left (spectral.mul factor).channel)

/-- Each geometric sample evaluates the original coefficient table at the same event sample. -/
theorem eventPolynomial_sample {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (spectral : Reading) (sample : Nat) : ∀ coefficients : List GaussianPolynomial,
    (eventPolynomial root spectral coefficients).source.sample sample =
      coefficients.reverse.foldl (fun accumulator coefficient =>
        accumulator * spectral.source.sample sample + coefficient.eval (root.geometric.sample sample)) 0
  | [] => by
    change (GeometricApproximation.exact 0).sample sample = _
    rw [GeometricApproximation.exact_sample]
    rfl
  | coefficient :: remaining => by
    change ((eventCoefficient root coefficient).source.add
      (spectral.source.mul (eventPolynomial root spectral remaining).source)).sample sample = _
    rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample]
    change (Evaluation.evaluate coefficient root.geometric).sample sample + _ = _
    rw [Evaluation.evaluate_sample, eventPolynomial_sample root spectral sample,
      Purelib.Data.List.Reverse.reverse_cons, Purelib.Data.List.Fold.foldl_append]
    change _ = _ * _ + _
    ring1

/-- The coherent root of a monic linear event polynomial.

The root is computed from the same original event and constant coefficient;
it may be non-rational or coincide with an already extracted zero. -/
def eventLinearRoot {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (constant : GaussianPolynomial) : Reading :=
  (eventCoefficient root constant).neg

/-- The computed linear root zeros the original two event-coefficient readings.

The leading coefficient evaluates to one at the original parameter samples.
The claim retains those coefficient owners and needs no root separation. -/
def eventLinearRoot_zero {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (constant leading : GaussianPolynomial)
    (monic : ∀ parameter, leading.eval parameter = 1) :
    Equivalence.Zero.ZeroIdentity
      (eventPolynomial root (eventLinearRoot root constant) [constant, leading]).channel := by
  let reading := eventPolynomial root (eventLinearRoot root constant) [constant, leading]
  let zero := Reading.exact 0
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq reading.source.toApproximation
    zero.source.toApproximation (fun index => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [reading, zero]
      rw [eventPolynomial_sample]
      change ((0 : Canonical) * (Evaluation.evaluate constant root.geometric).neg.sample index +
          leading.eval (root.geometric.sample index)) *
          (Evaluation.evaluate constant root.geometric).neg.sample index +
          constant.eval (root.geometric.sample index) = (GeometricApproximation.exact 0).sample index
      rw [GeometricApproximation.neg_sample, Evaluation.evaluate_sample,
        GeometricApproximation.exact_sample, monic]
      ring1)
  exact reading.agreement.trans (samples.toNamed.trans zero.agreement.symm)

/-- Construct a root when the retained residual is an original monic linear coefficient pair.

The scan's actual unresolved suffix is inspected once. A different suffix
returns none without asserting that it has no root. The successful branch
retains the original coefficient, exact suffix equality and its computed root
equation; it also admits a root coinciding with an extracted zero. -/
def EventZeroScan.linearResidualRoot? {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache)
    (scan : EventZeroScan root view.table.coeffs.reverse) :
    Option ((constant : GaussianPolynomial) ×'
      (scan.unresolvedCoefficients = [constant, normalizedHead view]) ×'
      Equivalence.Zero.ZeroIdentity
        (eventPolynomial root (eventLinearRoot root constant) scan.unresolvedCoefficients).channel) := by
  cases shape : scan.unresolvedCoefficients with
  | nil => exact none
  | cons constant remaining =>
    cases remaining with
    | nil => exact none
    | cons leading tail =>
      cases tail with
      | cons _ _ => exact none
      | nil =>
        if same : leading = normalizedHead view then
          cases same
          exact some ⟨constant, rfl,
            eventLinearRoot_zero root constant (normalizedHead view) (normalizedHead_eval view)⟩
        else
          exact none

/-- Bound an original coefficient at the retained root samples from its separated remainder.

The search uses the original quotient bound, root residual scale and observed
remainder ball. Its output bounds every later original coefficient sample. -/
def eventCoefficientTailBound {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (coefficient : GaussianPolynomial)
    (division : Basic.DensePolynomial.DivResult coefficient q) (computed : division = coefficient.divMod q)
    (state : Geometric.Preparation.State
      (Evaluation.evaluate division.remainder root.geometric))
    (ball : Enclosure.Ball)
    (readback : Geometric.Preparation.Readback
      (Evaluation.evaluate division.remainder root.geometric) state ball)
    (separated : ball.Separated) (start : Nat) :
    let apart := Enclosure.Residual.apartOfCenter ball separated
    let lower := apart.lowerSq / 4
    (stage : Nat) ×' (start ≤ stage) ×' (0 < lower) ×'
      (∀ index, stage ≤ index → lower ≤ Norm.Basic.normSq (coefficient.eval (root.geometric.sample index))) := by
  dsimp only
  let source := Evaluation.evaluate division.remainder root.geometric
  let apart := Enclosure.Residual.apartOfCenter ball separated
  let lower := apart.lowerSq / 4
  have lowerPositive : 0 < lower := Fraction.Order.Field.div_pos_direct apart.positive (by decide)
  let quotientBound := Gaussian.Bounds.Box.denseEvalNormBound division.quotient ambient
  have quotientNonnegative : 0 ≤ quotientBound := (Gaussian.Bounds.Box.denseHornerNormBounds_nonneg _ _).1
  let scale := quotientBound * CoherentRoot.residualScale q ambient track
  have scaleNonnegative : 0 ≤ scale := Fraction.Order.Arithmetic.mul_nonneg_direct quotientNonnegative
    (CoherentRoot.residualScale_nonneg q ambient track)
  let selection := Search.Selection.build scale scaleNonnegative (Nat.max start state.source) lower lowerPositive
  refine ⟨selection.stage, (Purelib.Data.Nat.Order.le_max_left _ _).trans selection.lower, lowerPositive, ?_⟩
  intro index order
  have sourceOrder : (show Nat from state.source) ≤ index :=
    (Purelib.Data.Nat.Order.le_max_right _ _).trans (selection.lower.trans order)
  have inside : ball.Contains (source.sample index) := by
    rw [readback]
    exact source.later_close sourceOrder
  have anchored := apart.lower inside
  have rootBound := root.residual index
  rw [← root.approximation_eq] at rootBound
  have quotientBounded := Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound division.quotient
    (root.sample_inside index)
  have productBound : Norm.Basic.normSq (q.eval (root.geometric.sample index) *
      division.quotient.eval (root.geometric.sample index)) ≤ quarterRadius scale index := by
    rw [Norm.Basic.normSq_mul]
    calc
      _ ≤ Norm.Basic.normSq (q.eval (root.geometric.sample index)) * quotientBound :=
        Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct quotientBounded (Norm.Basic.normSq_nonneg _)
      _ ≤ quarterRadius (CoherentRoot.residualScale q ambient track) index * quotientBound :=
        Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct rootBound quotientNonnegative
      _ = quarterRadius scale index := by
        rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        dsimp only [scale]
        ring1
  have identity := Gaussian.Division.division_evaluation_equation coefficient q (root.geometric.sample index)
  rw [← computed] at identity
  have difference : source.sample index - coefficient.eval (root.geometric.sample index) =
      -(q.eval (root.geometric.sample index) * division.quotient.eval (root.geometric.sample index)) := by
    rw [show source.sample index = division.remainder.eval (root.geometric.sample index) from
      Evaluation.evaluate_sample _ _ _, ← identity]
    ring1
  have close : Norm.Basic.normSq (source.sample index - coefficient.eval (root.geometric.sample index)) ≤
      Norm.Basic.normSq (source.sample index) / 4 := by
    rw [difference, Norm.Basic.normSq_neg]
    exact (productBound.trans (selection.later_accurate order).le).trans
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct anchored
        (by decide : (0 : Fraction.Rational) ≤ (4 : Fraction.Rational)⁻¹))
  exact (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct anchored
    (by decide : (0 : Fraction.Rational) ≤ (4 : Fraction.Rational)⁻¹)).trans
      (Norm.Bounds.quarter_normSq_le_of_close _ _ close)

/-- Bound the original zero-coordinate residual from its retained separated observation.

The successful branch searches using the exact unresolved division and original
root residual. Exhaustion remains distinct and yields no separation claim. -/
def EventZeroScan.directResidualTail {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} : {coefficients : List GaussianPolynomial} →
    (scan : EventZeroScan root coefficients) →
    match scan.residualReading with
    | none => PUnit
    | some reading =>
      (state : Geometric.Preparation.State reading.source) → (ball : Enclosure.Ball) →
      Geometric.Preparation.Readback reading.source state ball → (separated : ball.Separated) → (start : Nat) →
      let lower := (Enclosure.Residual.apartOfCenter ball separated).lowerSq / 4
      (stage : Nat) ×' (start ≤ stage) ×' (0 < lower) ×'
        (∀ index, stage ≤ index → lower ≤
          Norm.Basic.normSq ((eventPolynomial root (Reading.exact 0) scan.unresolvedCoefficients).source.sample index))
  | _, .nil => PUnit.unit
  | _, .zero _ _ _ _ _ _ tail => tail.directResidualTail
  | coefficient :: remaining, .unresolved division computed _ => by
    intro state ball readback separated start
    let bound := eventCoefficientTailBound root coefficient division computed state ball readback separated start
    refine ⟨bound.1, bound.2.1, bound.2.2.1, ?_⟩
    intro index order
    have sample : (eventPolynomial root (Reading.exact 0) (coefficient :: remaining)).source.sample index =
        coefficient.eval (root.geometric.sample index) := by
      change ((eventCoefficient root coefficient).source.add
        ((Reading.exact 0).source.mul (eventPolynomial root (Reading.exact 0) remaining).source)).sample index = _
      rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample]
      change (Evaluation.evaluate coefficient root.geometric).sample index +
        (GeometricApproximation.exact 0).sample index * _ = _
      rw [GeometricApproximation.exact_sample, Evaluation.evaluate_sample]
      ring1
    change (Enclosure.Residual.apartOfCenter ball separated).lowerSq / 4 ≤
      Norm.Basic.normSq ((eventPolynomial root (Reading.exact 0) (coefficient :: remaining)).source.sample index)
    rw [sample]
    exact bound.2.2.2 index order

/-- The prefix factorization applies to the original cached characteristic reading. -/
def EventZeroScan.characteristic_factor {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (table : CoefficientTable) (tableEq : table = progressiveTail view root.value)
    (scan : EventZeroScan root view.table.coeffs.reverse) (spectral : Reading) :
    Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq spectral).channel.name
      (spectralPowerProduct spectral scan.count
        (eventPolynomial root spectral scan.unresolvedCoefficients)).channel.name := by
  let original := characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq spectral
  let ascending := eventPolynomial root spectral view.table.coeffs.reverse
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq original.source.toApproximation
    ascending.source.toApproximation (fun index => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [original, ascending]
      rw [characteristicReadingAt_sample, eventPolynomial_sample, Purelib.Data.List.Reverse.reverse_reverse]
      rfl)
  exact original.agreement.trans (samples.toNamed.trans (ascending.agreement.symm.trans (scan.factor spectral)))

/-- A zero of the retained residual is a zero of the same original characteristic.

The scan supplies the actual extracted spectral power. This implication does
not construct a residual root and does not require it to be distinct from zero. -/
def EventZeroScan.characteristic_zero_of_residual {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (scan : EventZeroScan root view.table.coeffs.reverse)
    (spectral : Reading)
    (zero : Equivalence.Zero.ZeroIdentity (eventPolynomial root spectral scan.unresolvedCoefficients).channel) :
    Equivalence.Zero.ZeroIdentity
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq spectral).channel :=
  (scan.characteristic_factor root view table tableEq spectral).trans
    (spectralPowerProduct_zero spectral (eventPolynomial root spectral scan.unresolvedCoefficients) zero scan.count)

/-- At the exact spectral coordinate zero the same characteristic reading is the retained zero slice. -/
def characteristicAt_zeroSlice {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (slice : SpectralSlice cache 0)
    (table : CoefficientTable) (tableEq : table = progressiveTail view root.value) :
    Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees
        table tableEq (Reading.exact 0)).channel.name (slice.coherent root.value).name := by
  let original := characteristicReadingAt view root.value root.geometric root.geometric_agrees
    table tableEq (Reading.exact 0)
  let static := characteristicReading view root.value root.geometric root.geometric_agrees table tableEq 0
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq original.source.toApproximation
    static.source.toApproximation (fun index => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [original, static]
      rw [characteristicReadingAt_sample, characteristicReading_sample]
      change Purelib.Polynomial.Dense.Bivariate.Basic.eval view.table
        ((GeometricApproximation.exact 0).sample index) (root.geometric.sample index) = _
      rw [GeometricApproximation.exact_sample])
  exact original.agreement.trans (samples.toNamed.trans (static.agreement.symm.trans
    (characteristicReading_zeroSlice view slice root.value root.geometric root.geometric_agrees table tableEq)))

/-- A zero of the original characteristic and an apart residual force a nonempty certified prefix. -/
theorem EventZeroScan.count_positive {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (table : CoefficientTable) (tableEq : table = progressiveTail view root.value)
    (scan : EventZeroScan root view.table.coeffs.reverse)
    (prepared : Division.Prepared (eventPolynomial root (Reading.exact 0) scan.unresolvedCoefficients).channel)
    (zero : Equivalence.Zero.ZeroIdentity
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees
        table tableEq (Reading.exact 0)).channel) : 0 < scan.count := by
  cases countEq : scan.count with
  | zero =>
    have factor := scan.characteristic_factor root view table tableEq (Reading.exact 0)
    rw [countEq] at factor
    have contradiction := Division.Obstruction.Zero.ZeroIdentity.incompatible_prepared
      (factor.symm.trans zero) prepared
    exact contradiction.elim
  | succ count =>
    exact Nat.zero_lt_succ count

/-- Construct a certified zero slot and characteristic-zero comparison from the original determinant root.

The returned slot indexes the certified zero prefix. It does not identify an original
spectral-root isolation index or claim complete spectral-root coverage. -/
def trackedFactor_zeroSlot {n : Nat} {piece : RawPiece n} (inventory : PieceDeterminantInventory piece)
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length)
    (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
    (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
    (branch : (factors.get factor).result = .higher boxes degree)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree)
    (cache : CoefficientCache piece) (view : NormalizedCache cache) (slice : SpectralSlice cache 0) :
    let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
    let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
    (table : CoefficientTable) → (tableEq : table = progressiveTail view root.value) →
    (scan : EventZeroScan root view.table.coeffs.reverse) →
    Division.Prepared (eventPolynomial root (Reading.exact 0) scan.unresolvedCoefficients).channel →
    (Fin scan.count) ×' Equivalence.Zero.ZeroIdentity
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees
        table tableEq (Reading.exact 0)).channel := by
  dsimp only
  intro table tableEq scan prepared
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
  have sliceZero := trackedFactor_slice_zero inventory observed factor boxes degree branch index cache slice
  have characteristicZero := (characteristicAt_zeroSlice root view slice table tableEq).trans sliceZero
  exact ⟨⟨0, scan.count_positive root view table tableEq prepared characteristicZero⟩, characteristicZero⟩

/-- The retained residual polynomial at zero is its first unresolved original coefficient. -/
def EventZeroScan.residual_at_zero {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} : {coefficients : List GaussianPolynomial} →
    (scan : EventZeroScan root coefficients) →
      match scan.residualReading with
      | none => PUnit
      | some reading => Equivalence.NamedEquivalent
          (eventPolynomial root (Reading.exact 0) scan.unresolvedCoefficients).channel.name reading.channel.name
  | _, .nil => PUnit.unit
  | _, .zero _ _ _ _ _ _ tail => tail.residual_at_zero
  | coefficient :: remaining, .unresolved _ _ _ => by
    let residual := eventPolynomial root (Reading.exact 0) remaining
    let first := (eventCoefficient root coefficient).channel
    have vanished := Arithmetic.Mul.coherentMul_zero_left residual.channel
    have sum := Sum.Congruence.coherentAdd_respects
      first first ((Reading.exact 0).mul residual).channel (CoherentNamed.Coherence.exact 0)
      (Equivalence.NamedEquivalent.refl first.name) vanished
    exact sum.trans (Arithmetic.Add.coherentAdd_zero_right first)

/-- Locate the first unresolved reading at its original ascending coefficient index.

The position is computed from the retained scan and its channel is exactly the
original coefficient evaluated at the same named event root. Exhaustion has no
such position. -/
def EventZeroScan.residualPosition {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} : {coefficients : List GaussianPolynomial} →
    (scan : EventZeroScan root coefficients) →
    match scan.residualReading with
    | none => PUnit
    | some reading =>
      (position : Fin coefficients.length) ×' (position.val = scan.count) ×'
        (reading.channel = Horner.polynomialEval (coefficients.get position) root.value)
  | _, .nil => PUnit.unit
  | _, .zero _ _ _ _ _ _ tail => by
    simp only [EventZeroScan.residualReading]
    cases found : tail.residualReading with
    | none => exact PUnit.unit
    | some reading =>
      have previous := tail.residualPosition
      rw [found] at previous
      exact ⟨previous.1.succ, congrArg Nat.succ previous.2.1, previous.2.2⟩
  | _ :: _, .unresolved _ _ _ => ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, rfl⟩

/-- A prepared residual fixes the unique coefficientwise zero order at the original event.

Any other original coefficient position with all earlier coefficients
operationally zero and a nonzero channel has the same index.
This is a coefficient-order theorem; it does not select a spectral-root owner. -/
theorem EventZeroScan.coefficientOrder_unique {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track} {coefficients : List GaussianPolynomial}
    (scan : EventZeroScan root coefficients) (reading : Reading) (found : scan.residualReading = some reading)
    (prepared : Division.Prepared reading.channel) (candidate : Fin coefficients.length)
    (earlier : ∀ position : Fin coefficients.length, position.val < candidate.val →
      Equivalence.Zero.ZeroIdentity (Horner.polynomialEval (coefficients.get position) root.value))
    (candidateNonzero : Equivalence.Zero.ZeroIdentity
      (Horner.polynomialEval (coefficients.get candidate) root.value) → False) :
    candidate.val = scan.count := by
  have position := scan.residualPosition
  rw [found] at position
  have positionPrepared : Division.Prepared (Horner.polynomialEval (coefficients.get position.1) root.value) :=
    position.2.2 ▸ prepared
  by_cases smaller : candidate.val < scan.count
  · have zero := scan.zeroAt ⟨candidate.val, smaller⟩
    have same : Equivalence.Zero.ZeroIdentity (Horner.polynomialEval (coefficients.get candidate) root.value) := zero
    exact (candidateNonzero same).elim
  · have ordered : scan.count ≤ candidate.val := Nat.le_of_not_gt smaller
    by_cases equal : scan.count = candidate.val
    · exact equal.symm
    · have strict : position.1.val < candidate.val := by
        rw [position.2.1]
        exact Nat.lt_of_le_of_ne ordered equal
      exact (Division.Obstruction.Zero.ZeroIdentity.incompatible_prepared (earlier position.1 strict)
        positionPrepared).elim

set_option genInjectivity false in
/-- The original characteristic's coefficientwise zero-order data at one retained event.

The position is in the original table, with operationally zero earlier entries,
an operationally nonzero entry, uniqueness and the original factorization.
This coefficient order does not identify a spectral-isolation index. -/
structure EventZeroScan.CharacteristicCoefficientOrder {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value)
    (scan : EventZeroScan root view.table.coeffs.reverse) where
  /-- The first operationally nonzero coefficient position in the reversed characteristic table. -/
  position : Fin view.table.coeffs.reverse.length
  /-- The position equals the scan's certified zero-prefix count. -/
  position_eq : position.val = scan.count
  /-- Every earlier coefficient in the reversed characteristic table is operationally zero at `root`. -/
  earlierZero : ∀ index : Fin view.table.coeffs.reverse.length, index.val < position.val →
    Equivalence.Zero.ZeroIdentity (Horner.polynomialEval (view.table.coeffs.reverse.get index) root.value)
  /-- The coefficient at `position` is operationally nonzero at `root`. -/
  nonzero : Equivalence.Zero.ZeroIdentity
    (Horner.polynomialEval (view.table.coeffs.reverse.get position) root.value) → False
  /-- Any candidate position with earlier zeros and a nonzero entry agrees with `position`. -/
  unique : ∀ candidate : Fin view.table.coeffs.reverse.length,
    (∀ index : Fin view.table.coeffs.reverse.length, index.val < candidate.val →
      Equivalence.Zero.ZeroIdentity (Horner.polynomialEval (view.table.coeffs.reverse.get index) root.value)) →
    (Equivalence.Zero.ZeroIdentity
      (Horner.polynomialEval (view.table.coeffs.reverse.get candidate) root.value) → False) →
      candidate.val = position.val
  /-- The original characteristic fibre factors by `scan.count` spectral coordinates. -/
  factor : (spectral : Reading) → Equivalence.NamedEquivalent
    (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq spectral).channel.name
    (spectralPowerProduct spectral scan.count
      (eventPolynomial root spectral scan.unresolvedCoefficients)).channel.name

/-- Construct the exact coefficientwise zero order from a prepared original event reading. -/
def EventZeroScan.characteristicCoefficientOrder {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (table : CoefficientTable) (tableEq : table = progressiveTail view root.value)
    (scan : EventZeroScan root view.table.coeffs.reverse) (reading : Reading)
    (found : scan.residualReading = some reading) (prepared : Division.Prepared reading.channel) :
    scan.CharacteristicCoefficientOrder root view table tableEq := by
  have located := scan.residualPosition
  rw [found] at located
  have originalPrepared : Division.Prepared
      (Horner.polynomialEval (view.table.coeffs.reverse.get located.1) root.value) := located.2.2 ▸ prepared
  refine ⟨located.1, located.2.1, ?_, ?_, ?_, scan.characteristic_factor root view table tableEq⟩
  · intro index earlier
    have before : index.val < scan.count := by rwa [← located.2.1]
    exact scan.zeroAt ⟨index.val, before⟩
  · intro zero
    exact Division.Obstruction.Zero.ZeroIdentity.incompatible_prepared zero originalPrepared
  · intro candidate earlier nonzero
    exact (scan.coefficientOrder_unique reading found prepared candidate earlier nonzero).trans located.2.1.symm

private theorem eventJet_getD {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) : ∀ (coefficients : List GaussianPolynomial) (index : Fin coefficients.length),
    Purelib.Data.List.getD (eventJet root coefficients).coefficients index.val (CoherentNamed.Coherence.exact 0) =
      Horner.polynomialEval (coefficients.get index) root.value
  | [], index => Fin.elim0 index
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: remaining, ⟨index + 1, bound⟩ =>
      eventJet_getD root remaining ⟨index, Nat.lt_of_succ_lt_succ bound⟩

private theorem getD_zeroPrefix (zero : CoherentNamed) :
    ∀ (count index : Nat) (remaining : List CoherentNamed), index < count →
      Purelib.Data.List.getD (List.replicate count zero ++ remaining) index zero = zero
  | 0, _, _, impossible => (Nat.not_lt_zero _ impossible).elim
  | _ + 1, 0, _, _ => rfl
  | count + 1, index + 1, remaining, bound =>
      getD_zeroPrefix zero count index remaining (Nat.lt_of_succ_lt_succ bound)

/-- No strictly higher zero shift can represent a characteristic with this prepared coefficient order.

The contradiction uses the actual original coefficient position and the
proposed higher shift's zero at that same coordinate. It does not assume a
spectral-root multiplicity or use equality of coherent channels. -/
theorem EventZeroScan.noHigherCoefficientShift {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (table : CoefficientTable) (tableEq : table = progressiveTail view root.value)
    (scan : EventZeroScan root view.table.coeffs.reverse)
    (order : scan.CharacteristicCoefficientOrder root view table tableEq) (exponent : Nat) (other : TaylorJet)
    (higher : order.position.val < exponent)
    (comparison : ∀ degree : Nat, Equivalence.NamedEquivalent
      (Purelib.Data.List.getD (eventJet root view.table.coeffs.reverse).coefficients degree
        (CoherentNamed.Coherence.exact 0)).name
      (Purelib.Data.List.getD (List.replicate exponent (CoherentNamed.Coherence.exact 0) ++ other.coefficients)
        degree (CoherentNamed.Coherence.exact 0)).name) : False := by
  have atPosition := comparison order.position.val
  rw [eventJet_getD root view.table.coeffs.reverse order.position,
    getD_zeroPrefix (CoherentNamed.Coherence.exact 0) exponent order.position.val other.coefficients higher]
    at atPosition
  exact order.nonzero atPosition

set_option genInjectivity false in
/-- Coefficientwise shift and maximality for the original characteristic at one retained event. -/
structure EventZeroScan.CharacteristicDivisibility {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (table : CoefficientTable) (tableEq : table = progressiveTail view root.value)
    (scan : EventZeroScan root view.table.coeffs.reverse) where
  /-- The underlying coefficientwise zero-order certificate. -/
  order : scan.CharacteristicCoefficientOrder root view table tableEq
  /-- The cached event jet agrees coefficientwise with the cached shifted jet. -/
  coefficientShift : (degree : Nat) → Equivalence.NamedEquivalent
    (Purelib.Data.List.getD (cachedEventJet root view table).coefficients degree
      (CoherentNamed.Coherence.exact 0)).name
    (Purelib.Data.List.getD (scan.cachedShiftedJet root view table).coefficients degree
      (CoherentNamed.Coherence.exact 0)).name
  /-- No strictly higher zero shift can match the cached event jet coefficientwise. -/
  maximal : (exponent : Nat) → (other : TaylorJet) → order.position.val < exponent →
    (∀ degree : Nat, Equivalence.NamedEquivalent
      (Purelib.Data.List.getD (cachedEventJet root view table).coefficients degree
        (CoherentNamed.Coherence.exact 0)).name
      (Purelib.Data.List.getD (List.replicate exponent (CoherentNamed.Coherence.exact 0) ++ other.coefficients)
        degree (CoherentNamed.Coherence.exact 0)).name) → False

/-- Derive the original characteristic's coefficient shift and its maximality from the computed order. -/
def EventZeroScan.characteristicDivisibility {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (table : CoefficientTable) (tableEq : table = progressiveTail view root.value)
    (scan : EventZeroScan root view.table.coeffs.reverse)
    (order : scan.CharacteristicCoefficientOrder root view table tableEq) :
    scan.CharacteristicDivisibility root view table tableEq :=
  ⟨order, by rw [cachedEventJet_eq root view table tableEq, scan.cachedShiftedJet_eq root view table tableEq];
             exact scan.coefficientShift,
    by rw [cachedEventJet_eq root view table tableEq];
       exact scan.noHigherCoefficientShift root view table tableEq order⟩

/-- Transport an actual prepared coefficient to the residual polynomial at zero. -/
def EventZeroScan.prepareResidualAtZero {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients) :
    match scan.residualReading with
    | none => PUnit
    | some reading => Division.Prepared reading.channel →
        Division.Prepared (eventPolynomial root (Reading.exact 0) scan.unresolvedCoefficients).channel := by
  cases found : scan.residualReading with
  | none => exact PUnit.unit
  | some reading =>
    have comparison := scan.residual_at_zero
    rw [found] at comparison
    intro prepared
    exact prepared.transport comparison.symm

/-- A prepared original coefficient rules out an operational zero residual at zero. -/
theorem EventZeroScan.residual_not_zero {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients) :
    match scan.residualReading with
    | none => True
    | some reading => Division.Prepared reading.channel →
        Equivalence.Zero.ZeroIdentity (eventPolynomial root (Reading.exact 0) scan.unresolvedCoefficients).channel →
          False := by
  cases found : scan.residualReading with
  | none => trivial
  | some reading =>
    have prepare := scan.prepareResidualAtZero
    rw [found] at prepare
    intro prepared zero
    exact Division.Obstruction.Zero.ZeroIdentity.incompatible_prepared zero (prepare prepared)

/-- A separated residual cannot have another spectral-coordinate factor.

The contradiction uses its actual value at zero and any proposed further factor's
zero-coordinate identity. No root multiplicity is inferred from a determinant factor. -/
theorem EventZeroScan.residual_no_extra_factor {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} {root : CertifiedName track} {coefficients : List GaussianPolynomial}
    (scan : EventZeroScan root coefficients) :
    match scan.residualReading with
    | none => True
    | some reading => Division.Prepared reading.channel → (other : Reading) →
        Equivalence.NamedEquivalent
          (eventPolynomial root (Reading.exact 0) scan.unresolvedCoefficients).channel.name
          ((Reading.exact 0).mul other).channel.name → False := by
  cases found : scan.residualReading with
  | none => trivial
  | some reading =>
    have obstruction := scan.residual_not_zero
    rw [found] at obstruction
    intro prepared other further
    exact obstruction prepared (further.trans (Arithmetic.Mul.coherentMul_zero_left other.channel))

/-- Inspect one original residual observation and construct the corresponding zero-fibre evidence.

Successful preparation supplies the original characteristic factorization and an apart
residual at zero. An inconclusive observation retains its original ball and failed test. -/
def EventZeroScan.attemptZeroFibre {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient} (root : CertifiedName track)
    (view : NormalizedCache cache) (table : CoefficientTable) (tableEq : table = progressiveTail view root.value)
    (scan : EventZeroScan root view.table.coeffs.reverse) :
    match scan.residualReading with
    | none => PUnit
    | some reading => (state : Geometric.Preparation.State reading.source) →
        (observation : Geometric.Preparation.Observation reading.source reading.channel reading.agreement state) ×'
          match observation.outcome with
          | .inconclusive _ => PUnit
          | .prepared _ _ _ =>
              Division.Prepared (eventPolynomial root (Reading.exact 0) scan.unresolvedCoefficients).channel ×'
              scan.CharacteristicDivisibility root view table tableEq := by
  cases found : scan.residualReading with
  | none => exact PUnit.unit
  | some reading =>
    intro state
    have inspect := scan.inspectResidual
    have prepare := scan.prepareResidualAtZero
    rw [found] at inspect prepare
    let observation := inspect state
    refine ⟨observation, ?_⟩
    cases outcome : observation.outcome with
    | inconclusive _ => exact PUnit.unit
    | prepared _ prepared _ =>
      let order := scan.characteristicCoefficientOrder root view table tableEq reading found prepared
      exact ⟨prepare prepared, scan.characteristicDivisibility root view table tableEq order⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
