module

import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Collar.Meridian.Roots
import Purelib.Curves.Legendre.Degeneration.UnitRoot.Transport
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Rat.Fraction
import Purelib.System.IO
import Purelib.Curves.Legendre.Degeneration.UnitRoot.Stream
import Purelib.Roots.Continuation.FixedRootBoxBudget.Stream
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Power.Gaussian
import Purelib.Roots.Coherent.CoherentRoot
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Residual
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.Roots.Coherent.CoherentRoot.Comparison
import Purelib.Roots.SquareRoot.Continuation.SquareRootReconditioning
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.Newton.Search.Dyadic
import Purelib.Roots.SquareRoot.Clearance.QuadraticAxisElimination
import Purelib.Roots.SquareRoot.Clearance.QuadraticLineClearance
import Purelib.Roots.Track.Transport
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Process.Apart.Preparation
import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Clearance.Factors
import Purelib.Data.Gaussian.Norm.SquareResidual
import Purelib.Data.Rat.Fraction.Field
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Geometry.Rational.Box.Bounds

-- Reduce the original query only to identify its whole retained owner and selection.
import Purelib.Roots.Continuation.FixedRootBoxBudget.Query

open Purelib.Roots.Coherent
open Purelib.Roots.Continuation
open Purelib.Roots.SquareRoot.Continuation

/-! # Checked cubic readings of the original named and exact meridian lifts -/

namespace Purelib.Examples.Curves.Legendre.Degeneration.MeridianRelift

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Legendre.Degeneration
open Purelib.Curves.Legendre.Degeneration.Conic
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow quarterRadius_pos)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Rat.Bounds.AccuracyRadius (accuracyRadius accuracyRadius_sq_lt)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
  (add_le_add_direct mul_le_mul_direct mul_le_mul_of_nonneg_left_direct)
open Purelib.Polynomial
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Roots
open Purelib.Roots.SquareRoot.Clearance
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- The original nonzero-ordinate point on the outer annulus boundary is rational and exact. -/
private def original : Point 0 (1 / 8 : Canonical) :=
  { plus := 1 / 8
    minus := 1 / 32
    equation := by decide +kernel }

/-- The strict node exclusion holds at the original rational parameter. -/
private theorem regular : (1 / 8 : Canonical) ≠ criticalValue 0 := by
  decide +kernel

/-- The actual parameter pays the fixed local meridian-radius condition. -/
private theorem localBound : Norm.Basic.normSq ((1 / 8 : Canonical) - criticalValue 0) ≤ (1 / 64 : Rational) := by
  decide +kernel

/-- The original point lies on the computed annulus. -/
private theorem admitted : Contains 0 (1 / 8 : Canonical) original.plus :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- One exact retained lifted chart point at the start of the actual meridian. -/
private def started : Lift original (UnitRoot.owner 0 original.base (by decide +kernel)) :=
  Lift.build original (by decide +kernel)

/-- Quarter time applies to both actual phase names and the retained fixed-box reading. -/
private theorem quarterTime : FixedRootBoxPath.Inside (1 / 4) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Write a finite sampling checkpoint before continuing the original comparison. -/
private def checkpoint (message : String) : IO Unit := do
  Purelib.System.IO.println message
  (← IO.getStdout).flush

/-- Read the exact original sequence index through the retained coherent-name equation. -/
private def sequenceIndex {named : CoherentNamed} {source : Sequence.ApproximationData}
    (same : named = CoherentNamed.ofApproximation source)
    (state : named.name.process.State) : Nat :=
  Eq.mp (congrArg (fun value : CoherentNamed => value.name.process.State) same) state

/-- The original selected stage supplies its squared-diagonal allowance. -/
private def stageDiagonal {parameter : Canonical} (owner : Owner parameter) (stage : Nat) : Rational :=
  quarterRadius (CoherentRoot.scale owner.track) stage

/-- The original stage allowance supplies its original accuracy radius. -/
private def stageRadius {parameter : Canonical} (owner : Owner parameter) (stage : Nat) : Rational :=
  accuracyRadius (stageDiagonal owner stage)

/-- The scale used by the original fixed-box residual selection. -/
private def selectionScale {parameter : Canonical} (owner : Owner parameter) : Rational :=
  CoherentRoot.residualScale (QuadraticAxisElimination.rootPolynomial parameter) owner.ambient owner.track

/-- Try one full checked quadratic refinement of the original initial state at the selected stage accuracy. -/
private def stageAttempt {parameter : Canonical} (owner : Owner parameter) (stage : Nat) :
    Option (Refinement owner.track.initial.raw (stageRadius owner stage)) :=
  Newton.Search.Dyadic.attempt (QuadraticAxisElimination.quadraticAxisElimination parameter)
    owner.track.initial.raw (stageRadius owner stage)
    (QuadraticLineClearance.Owner.quadraticAxisClearances parameter)

/-- At the selected original stage, the accepted alternate anchor pays the original residual bound. -/
private theorem stageResidual {parameter : Canonical} (owner : Owner parameter) (stage : Nat)
    (accepted : Refinement owner.track.initial.raw (stageRadius owner stage)) :
    Norm.Basic.normSq (accepted.state.box.anchor * accepted.state.box.anchor - parameter) ≤
      quarterRadius (selectionScale owner) stage := by
  let polynomial := QuadraticAxisElimination.rootPolynomial parameter
  have positive : 0 < stageDiagonal owner stage := quarterRadius_pos (CoherentRoot.scale_positive owner.track) stage
  have diagonal : accepted.state.box.diagonalSq ≤ stageDiagonal owner stage :=
    accepted.accurate.trans (accuracyRadius_sq_lt positive).le
  have bounded := Winding.Box.Residual.anchor_residual_le_of_quadrupledBoxWinding_ne_zero
    polynomial (FixedRootBoxBudget.Budget.degree_positive parameter) accepted.state.refinesAmbient
    accepted.state.proper (by rw [accepted.state.rawWindingFour]; decide +kernel)
  change Norm.Basic.normSq ((Power.Gaussian.rootPolynomial parameter SquareRootDegree.degreeTwo).eval
    accepted.state.box.anchor) ≤ _ at bounded
  rw [Power.Gaussian.rootPolynomial_eval, SquareRootDegree.degreeTwo_value, pow_two] at bounded
  calc
    _ ≤ Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial owner.ambient * accepted.state.box.diagonalSq :=
      bounded
    _ ≤ Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial owner.ambient * stageDiagonal owner stage :=
      mul_le_mul_of_nonneg_left_direct diagonal (Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos _ _).le
    _ = _ := by
      unfold stageDiagonal selectionScale CoherentRoot.residualScale
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      ring1

/-- The original allowance readback pays the accepted anchor's strict residual request. -/
private theorem selectedResidual {parameter : Canonical} (owner : Owner parameter)
    {floor : Nat} {target : Rational} (selected : Selection (selectionScale owner) floor target)
    (accepted : Refinement owner.track.initial.raw (stageRadius owner selected.stage)) :
    Norm.Basic.normSq (accepted.state.box.anchor * accepted.state.box.anchor - parameter) < target := by
  have allowance : quarterRadius (selectionScale owner) selected.stage < target :=
    selected.later_accurate (Nat.le_refl selected.stage)
  have bound : Norm.Basic.normSq (accepted.state.box.anchor * accepted.state.box.anchor - parameter) ≤
      quarterRadius (selectionScale owner) selected.stage :=
    stageResidual owner selected.stage accepted
  exact bound.trans_lt allowance

/-- Retain a checked refinement of the original box with its actual acceptance and residual. -/
private abbrev PaidRefinement {parameter : Canonical} (owner : Owner parameter)
    (stage : Nat) (target : Rational) :=
  { refined : Refinement owner.track.initial.raw (stageRadius owner stage) //
    stageAttempt owner stage = some refined ∧
      owner.track.initial.box.Contains refined.state.box.anchor ∧
      Norm.Basic.normSq (refined.state.box.anchor * refined.state.box.anchor - parameter) < target }

/-- The original bounded attempt returns an exact paid refinement or its finite miss. -/
private abbrev StageOutcome {parameter : Canonical} (owner : Owner parameter)
    (stage : Nat) (target : Rational) :=
  Except { _stopped : Unit // stageAttempt owner stage = none } (PaidRefinement owner stage target)

/-- Check one dyadic refinement using the selected stage and unchanged original target. -/
private def readAtSelection {parameter : Canonical} (owner : Owner parameter)
    {floor : Nat} {target : Rational} (selected : Selection (selectionScale owner) floor target) :
    StageOutcome owner selected.stage target :=
  (match (motive := (result : Option (Refinement owner.track.initial.raw (stageRadius owner selected.stage))) →
      stageAttempt owner selected.stage = result → StageOutcome owner selected.stage target)
      stageAttempt owner selected.stage with
  | none => fun attempted => .error ⟨(), attempted⟩
  | some accepted => fun attempted =>
      let inside := (Geometry.Rational.Box.Refinement.StrictInterior.refines accepted.strict).contains
        accepted.state.box.contains_anchor
      let paid := selectedResidual owner selected accepted
      .ok ⟨accepted, attempted, inside, paid⟩) rfl

/-- The retained signed boxes and two actual residuals pay the original pair request. -/
private theorem cofactorPairBound {site : Fin 2}
    {first last firstParameter lastParameter : Canonical} {firstRequest lastRequest : Rational}
    (firstInside : (UnitRoot.box site).Contains first) (lastInside : (UnitRoot.box site).Contains last)
    (firstResidual : Norm.Basic.normSq (first * first - firstParameter) < firstRequest)
    (lastResidual : Norm.Basic.normSq (last * last - lastParameter) < lastRequest)
    (movement : Norm.Basic.normSq (firstParameter - lastParameter) ≤ (1 / 64 : Rational))
    (requestPaid : 4 * (firstRequest + lastRequest) + 2 * (1 / 64 : Rational) < 1 / 16) :
    Norm.Basic.normSq (first - last) < (1 / 16 : Rational) := by
  have paid := Norm.SquareResidual.distance_mul_le
    (UnitRoot.box_sum_lower site firstInside lastInside) firstResidual.le lastResidual.le movement
  rewrite [Purelib.Data.Rat.Fraction.Field.mul_one_direct] at paid
  exact paid.trans_lt requestPaid

/-- Read the actual exact-lift cofactor state through its whole certificate equation. -/
private def exactRawIndex {parameter : Canonical} (owner : Owner parameter)
    (certificate : CertifiedSquareRoot.Certificate parameter)
    (same : certificate = owner.certificate owner.parameterNonzero) (index : Nat) : Nat :=
  let state := Process.Sampling.stateAt certificate.value.name.process certificate.value.name.state index
  let original : (CertifiedSquareRoot.root owner.parameterNonzero owner.track).name.process.State :=
    Eq.mp (congrArg (fun root : CertifiedSquareRoot.Certificate parameter => root.value.name.process.State) same) state
  Nat.max (CertifiedSquareRoot.baseIndex owner.track) original.source

/-- The two retained cofactor readings and the two original ordinate readings pay the cubic request. -/
private theorem cubicPairBound {site : Fin 2} {firstRoot lastRoot firstOrdinate lastOrdinate : Canonical}
    (firstInside : (UnitRoot.box site).Contains firstRoot)
    (rootsClose : Norm.Basic.normSq (firstRoot - lastRoot) < (1 / 16 : Rational))
    (ordinatesClose : Norm.Basic.normSq (firstOrdinate - lastOrdinate) < (1 / 1024 : Rational))
    (paid : 2 * ((1 / 1024 : Rational) * (UnitRoot.box site).normSqBound +
      Norm.Basic.normSq lastOrdinate * (1 / 16)) < 1 / 16) :
    Norm.Basic.normSq (firstOrdinate * firstRoot - lastRoot * lastOrdinate) < (1 / 16 : Rational) := by
  have magnitude := Purelib.Geometry.Rational.Box.normSq_le_normSqBound firstInside
  have firstTerm := mul_le_mul_direct ordinatesClose.le magnitude
    (Norm.Basic.normSq_nonneg firstRoot) (by decide +kernel : (0 : Rational) ≤ 1 / 1024)
  have lastTerm := mul_le_mul_of_nonneg_left_direct rootsClose.le (Norm.Basic.normSq_nonneg lastOrdinate)
  have product := Norm.Bounds.normSq_mul_sub_mul_le firstOrdinate firstRoot lastOrdinate lastRoot
  rewrite [Purelib.Data.Gaussian.Basic.mul_comm lastRoot lastOrdinate]
  exact (product.trans (mul_le_mul_of_nonneg_left_direct (add_le_add_direct firstTerm lastTerm)
    (by decide +kernel))).trans_lt paid

/-- Read both original normalized ordinate names once and pair them with the saved cofactor readings. -/
private def compareCubic {site : Fin 2} (normalized : CoherentNamed) (exactOrdinate : Canonical)
    (normalAgreement : NamedEquivalent normalized.name (Named.exact exactOrdinate))
    (firstCofactor lastCofactor firstCubic lastCubic : CoherentNamed)
    (firstEq : firstCubic = normalized.mul firstCofactor)
    (lastEq : lastCubic = lastCofactor.mul (CoherentNamed.Coherence.exact exactOrdinate))
    (cubicAgreement : NamedEquivalent firstCubic.name lastCubic.name)
    (firstRoot lastRoot : Canonical) (firstInside : (UnitRoot.box site).Contains firstRoot)
    (rootsClose : Norm.Basic.normSq (firstRoot - lastRoot) < (1 / 16 : Rational)) : IO Unit := do
  let _products := NamedEquivalent.transport (congrArg CoherentNamed.name firstEq)
    (congrArg CoherentNamed.name lastEq) cubicAgreement
  let normal := normalAgreement.compare 0 0 (1 / 1024) (by decide +kernel)
  let first := (Name.Sampling.approximation normalized.name).sample normal.leftIndex
  let last := (Name.Sampling.approximation (Named.exact exactOrdinate)).sample normal.rightIndex
  have _exact : last = exactOrdinate :=
    Sequence.Name.Exact.exactNamedSample exactOrdinate normal.rightIndex
  have ordinatesClose : Norm.Basic.normSq (first - last) < (1 / 1024 : Rational) :=
    normal.close (Nat.le_refl normal.leftIndex) (Nat.le_refl normal.rightIndex)
  let allocation := 2 * ((1 / 1024 : Rational) * (UnitRoot.box site).normSqBound +
    Norm.Basic.normSq last * (1 / 16))
  if paid : allocation < 1 / 16 then
    have _cubicDistance : Norm.Basic.normSq (first * firstRoot - lastRoot * last) < (1 / 16 : Rational) :=
      cubicPairBound firstInside rootsClose ordinatesClose paid
    let firstValue := first * firstRoot
    let lastValue := lastRoot * last
    let distance := Norm.Basic.normSq (firstValue - lastValue)
    unless decide (distance < (1 / 16 : Rational)) do
      throw (IO.userError "the checked cubic distance exceeds the original request")
    Purelib.System.IO.println "The quarter-time cofactor and cubic readings agree within 1/16 squared distance."
  else
    throw (IO.userError "the retained factor bounds did not pay the original cubic comparison")

/-- Read the independent exact lift once and compare its accepted anchor with the retained left anchor. -/
private def compareExactCofactor {site : Fin 2} {firstParameter lastParameter : Canonical}
    (owner : Owner lastParameter) (certificate : CertifiedSquareRoot.Certificate lastParameter)
    (same : certificate = owner.certificate owner.parameterNonzero)
    (signed : owner.track.initial.box.Refines (UnitRoot.box site))
    (index : Nat) (first : Canonical) (firstRequest : Rational)
    (firstInside : (UnitRoot.box site).Contains first)
    (firstResidual : Norm.Basic.normSq (first * first - firstParameter) < firstRequest)
    (movement : Norm.Basic.normSq (firstParameter - lastParameter) ≤ (1 / 64 : Rational))
    (finish : (first last : Canonical) → (UnitRoot.box site).Contains first →
      Norm.Basic.normSq (first - last) < (1 / 16 : Rational) → IO Unit) : IO Unit := do
  let floor := exactRawIndex owner certificate same index
  let target := Process.Sampling.refinementTarget index
  let positive := Process.Sampling.refinementTarget_pos index
  let scale := selectionScale owner
  let selected := Selection.build scale
    (CoherentRoot.residualScale_nonneg (QuadraticAxisElimination.rootPolynomial lastParameter)
      owner.ambient owner.track) floor target positive
  match readAtSelection owner selected with
  | .error _ =>
      throw (IO.userError "the checked exact-lift cofactor refinement was inconclusive")
  | .ok accepted =>
      let last := accepted.val.state.box.anchor
      let inside := signed.contains accepted.property.2.1
      let numerical := owner.track.atState accepted.val.state
      let compared := SquareRootTrackEquivalence.rootEquivalent_of_initial_strict owner.parameterNonzero
        owner.track numerical accepted.val.strict
      let _onOriginal := NamedEquivalent.transport
        (congrArg (fun value : CertifiedSquareRoot.Certificate lastParameter => value.value.name) same.symm)
        rfl compared
      let allocation := 4 * (firstRequest + target) + 2 * (1 / 64 : Rational)
      if paid : allocation < 1 / 16 then
        have distancePaid : Norm.Basic.normSq (first - last) < (1 / 16 : Rational) :=
          cofactorPairBound firstInside inside firstResidual accepted.property.2.2 movement paid
        let distance := Norm.Basic.normSq (first - last)
        unless decide (distance < (1 / 16 : Rational)) do
          throw (IO.userError "the checked cofactor distance exceeds the original request")
        finish first last firstInside distancePaid
      else
        throw (IO.userError "the retained component requests did not pay the original cofactor comparison")

/-- Read the original left query and the independent exact-lift cofactor at their retained schedules. -/
private def readCofactorState {site : Fin 2} {base radicand : GeometricApproximation}
    {inside : ∀ index, (spatialBox site).Contains (base.sample index)}
    {samples : ∀ index, radicand.sample index = (unitPolynomial site).eval (base.sample index)}
    (patch : UnitRoot.Transport.PatchStream site base radicand inside samples)
    {lastParameter : Canonical} (right : Owner lastParameter)
    (rightRoot : CertifiedSquareRoot.Certificate lastParameter)
    (rightRootEq : rightRoot = right.certificate right.parameterNonzero)
    (rightSigned : right.track.initial.box.Refines (UnitRoot.box site))
    (radicandsClose : ∀ index, Norm.Basic.normSq (radicand.sample index - lastParameter) ≤ (1 / 64 : Rational))
    (finish : (first last : Canonical) → (UnitRoot.box site).Contains first →
      Norm.Basic.normSq (first - last) < (1 / 16 : Rational) → IO Unit)
    (state : patch.root.name.process.State) (rightIndex : Nat) : IO Unit := do
  let stream := patch.stream.val
  let channel := stream.channel
  let index := sequenceIndex channel.property state
  let budget := patch.paid.val
  let within := UnitRoot.Transport.samples_movement site base radicand inside samples patch.reference patch.paid
  let separated := UnitRoot.Transport.separated site patch.reference patch.paid
  let parameter := radicand.sample index
  let cached : { value : Canonical // value = radicand.sample index } := ⟨parameter, rfl⟩
  let nonzero := FixedRootBoxBudget.Budget.sample_nonzero budget radicand within separated index cached
  let movement := FixedRootBoxBudget.Budget.sample_movement budget radicand within index cached
  let tolerance := Process.Sampling.refinementTarget index
  let positive := Process.Sampling.refinementTarget_pos index
  let owner := budget.ownerAt nonzero movement
  let root := CoherentRoot.certifiedName owner.track (FixedRootBoxBudget.Budget.degree_positive cached.val)
  let scale := selectionScale owner
  let selected := Selection.build scale
    (CoherentRoot.residualScale_nonneg (QuadraticAxisElimination.rootPolynomial parameter)
      owner.ambient owner.track) index tolerance positive
  have _owner : (FixedRootBoxBudget.Budget.query budget cached.val nonzero movement index tolerance positive).owner =
      owner := rfl
  have _root : (FixedRootBoxBudget.Budget.query budget cached.val nonzero movement index tolerance positive).root =
      root := rfl
  have _selected :
      (FixedRootBoxBudget.Budget.query budget cached.val nonzero movement index tolerance positive).selected =
        selected := rfl
  match readAtSelection owner selected with
  | .error _ =>
      throw (IO.userError "the checked one-shot cofactor refinement was inconclusive")
  | .ok result =>
      let accepted := result.val.state
      let box := accepted.box
      let anchor := box.anchor
      let actualResidual := Norm.Basic.normSq (anchor * anchor - parameter)
      unless decide (actualResidual < tolerance) do
        throw (IO.userError "the accepted anchor exceeds the original residual request")
      let numerical := CoherentRoot.certifiedName (owner.track.atState accepted) root.degreePositive
      let _comparison := root.equivalent_nested (SquareRootReconditioning.isolationInput owner.parameterNonzero)
        numerical result.val.strict
      have ownerBox : owner.track.initial.box = UnitRoot.box site :=
        (budget.ownerAt_box nonzero movement).trans (UnitRoot.Transport.reference_box site patch.reference)
      have signed : (UnitRoot.box site).Contains anchor :=
        Eq.mp (congrArg (fun region : Purelib.Geometry.Rational.Box => region.Contains anchor) ownerBox)
          result.property.2.1
      compareExactCofactor right rightRoot rightRootEq rightSigned rightIndex anchor tolerance signed
        result.property.2.2 (radicandsClose index) finish

/-- Select the two original cofactor comparison indices and use both retained schedules. -/
private def observe {left right : Named} (agreement : NamedEquivalent left right)
    (readPair : left.process.State → Nat → IO Unit) : IO Unit := do
  let compared := agreement.compare 0 0 (1 / 16) (by decide +kernel)
  let leftState := Process.Sampling.stateAt left.process left.state compared.leftIndex
  readPair leftState compared.rightIndex

/-- Check the cofactor and cubic readings of the original quarter-time meridian lift. -/
public def run : IO Unit := do
  checkpoint "Preparing the signed endpoint caches."
  let profile := started.coordinates.profile localBound
  let reference := UnitRoot.Transport.source 0
  let budget := UnitRoot.Transport.budget 0
  let planned := largeTransport.plan original regular localBound admitted reference budget
    (UnitRoot.Transport.budget_movement 0)
  checkpoint s!"Cofactor plan depth {planned.2.depth}."
  let reading := largeTransport.readNamedRelift regular localBound admitted reference rfl budget
    (UnitRoot.Transport.budget_movement 0) planned.1.property started profile planned.2 quarterTime 0
  let compared := reading.2.2
  let signed := reading.1.2.lifted.val
  let patch := signed.roots.val
  let exactLift := compared.1.val
  let native := reading.1.2.native.val
  let enclosing := native.2.val
  let target := largeTransport (1 / 4) original
  have exactSigned : exactLift.unitOwner.track.initial.box.Refines (UnitRoot.box 0) := by
    rewrite [exactLift.unitOwner_eq, ← UnitRoot.Transport.source_box 0]
    exact largeTransport.unit_refines original regular localBound admitted reference budget
      (UnitRoot.Transport.budget_movement 0) planned.1.property (1 / 4) reading.2.1.val
  have radicandsClose (index : Nat) :
      Norm.Basic.normSq (signed.cofactor.val.source.sample index - Lift.cofactor target) ≤ (1 / 64 : Rational) := by
    change Norm.Basic.normSq
      (signed.cofactor.val.source.sample index - (unitPolynomial 0).eval target.base) ≤ (1 / 64 : Rational)
    rewrite [NamedReconstruction.cofactor_samples reading.1.1.val enclosing signed.cofactor index,
      Radial.Clearance.cofactor_distance]
    have contains := enclosing.contains index
    change enclosing.ball.Contains (enclosing.source.sample index) at contains
    rewrite [native.2.property.2] at contains
    exact contains
  let actual := reading.1.1.val
  let prepared := reading.1.2
  let finish := compareCubic (site := 0) actual.ordinate.val target.ordinate prepared.onOrdinate
    patch.root exactLift.unitRoot.value signed.ordinate.val exactLift.value
    signed.ordinate.property exactLift.value_eq compared.2.2
  checkpoint "Checking the cofactor comparison."
  observe (left := patch.root.name) compared.2.1
    (readCofactorState patch exactLift.unitOwner exactLift.unitRoot exactLift.unitRoot_eq
      exactSigned radicandsClose finish)

end Purelib.Examples.Curves.Legendre.Degeneration.MeridianRelift
