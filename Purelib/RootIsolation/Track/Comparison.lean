module
public import Purelib.RootIsolation.FTA.Squarefree.Input
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

public import Purelib.RootIsolation.Track.Basic
public import Purelib.RootIsolation.State.WindingOne.Count
public import Purelib.RootIsolation.Newton.Search.Extraction
import Purelib.RootIsolation.FTA.Squarefree.Prepare
public import Purelib.Riemann.RootContinuation.CoherentRoot
public import Purelib.Approximation.Gaussian.Sequence.Tail
public import Purelib.Approximation.Gaussian.Geometric.Tail
public import Purelib.RootIsolation.Track.Separation.Separated
import Purelib.Approximation.Gaussian.Equivalence.Sampling
public import Purelib.Geometry.Rational.Box.Interior
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rational.Box
open Purelib.Polynomial.Dense.Gaussian

/-!
# Operational comparison of original winding-one tracks

Strict nesting or a common derivative-small box identifies original winding
tracks. Nonseparated later boxes have a rational overlap point that bounds
their original cached samples. Both tail indices remain part of the
construction; the strict comparison also retains its axis-clearance provider.
-/

public section

namespace Purelib.RootIsolation

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational
open Purelib.Riemann.RootContinuation
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Rat
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)

namespace State.WindingOne

/-- Extract an inner winding-one state with clearances supported throughout the displayed outer box.

The original inner clearance and winding witness form the raw extraction
input. The supplied eliminant and line-clearance provider determine the same
checked refinement, including its strict containment in the original inner box. -/
@[expose] def supportedInside
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Clearance.Box.Line.Elimination.Provider.AxisClearances elimination)
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneState polynomial outerAmbient)
    (inner : WindingOneState polynomial innerAmbient)
    (refines : inner.box.Refines outer.box) : WindingOneState polynomial outer.box := by
  let raw : State.Raw.RawWindingState polynomial outer.box :=
    { box := inner.box
      refinesAmbient := refines
      proper := inner.proper
      clearance := inner.clearance
      rawWinding_ne := by
        intro zero
        have fourZero : (4 : Int) = 0 := by
          rw [← inner.rawWindingFour]
          exact zero
        exact (by decide : (4 : Int) ≠ 0) fourZero }
  exact (Newton.Search.Extraction.extract input.degreeAtLeastTwo input.squarefree
    elimination raw (epsilon := (1 : Fraction.Rational)) (by decide) clearances).state

/-- The supported extraction remains a refinement of its original inner winding box. -/
theorem supportedInside_refines_inner
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Clearance.Box.Line.Elimination.Provider.AxisClearances elimination)
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneState polynomial outerAmbient)
    (inner : WindingOneState polynomial innerAmbient)
    (refines : inner.box.Refines outer.box) :
    (supportedInside input elimination clearances outer inner refines).box.Refines inner.box := by
  change (Newton.Search.Extraction.extract input.degreeAtLeastTwo input.squarefree elimination
    _ (epsilon := (1 : Fraction.Rational)) (by decide) clearances).state.box.Refines inner.box
  exact Box.Refinement.StrictInterior.refines
    (Newton.Search.Extraction.extract input.degreeAtLeastTwo input.squarefree elimination
      _ (epsilon := (1 : Fraction.Rational)) (by decide) clearances).strict

end State.WindingOne

namespace Track.Comparison

/-- Every positive-index winding-track state lies strictly inside its original initial box.

The first retained refinement is strict. Every later state refines that first
state, so the claim uses the original nesting certificates without changing the
track's cached state sequence. -/
theorem state_strict_initial_of_pos
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} (track : WindingOneTrack polynomial ambient)
    {index : Nat} (positive : 0 < index) :
    (CoherentRoot.state track index).box.StrictInterior
      track.initial.box := by
  cases index with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ index =>
      have firstStrict :
          (CoherentRoot.state track 1).box.StrictInterior
            track.initial.box := by
        change
          (track.refine track.initial
            (Bounds.AccuracyRadius.accuracyRadius
              (CoherentRoot.stepTarget track 0))
            (Bounds.AccuracyRadius.accuracyRadius_pos
              (CoherentRoot.stepTarget_positive track 0))).box.StrictInterior
            track.initial.box
        exact track.strict _ _ _
      exact (Box.Refinement.StrictInterior.of_refines firstStrict)
        (CoherentRoot.state_refines_of_le track
          (Nat.succ_le_succ (Nat.zero_le index)))

/-- A paid finite comparison places every later candidate sample in the original track box.

The retained comparison uses the first strictly interior track state and
keeps its own candidate floor. Its later candidate samples lie in the
original initial box without requiring an equivalence at other tolerances.
-/
theorem sample_inside_initial_of_comparison
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} (track : WindingOneTrack polynomial ambient)
    (candidate : Geometric.GeometricApproximation) {start : Nat}
    (comparison : Equivalence.Comparison candidate.toApproximation (CoherentRoot.approximation track) start 1
      ((Box.Interior.strictBoxGap (CoherentRoot.state track 1).box track.initial.box / 2) ^ 2))
    {index : Nat} (later : comparison.leftIndex ≤ index) :
    track.initial.box.Contains (candidate.sample index) := by
  let first := CoherentRoot.state track 1
  have strict := state_strict_initial_of_pos track (show (0 : Nat) < 1 by decide)
  have referenceInside : first.box.Contains ((CoherentRoot.approximation track).sample comparison.rightIndex) := by
    rewrite [CoherentRoot.approximation_sample]
    exact (CoherentRoot.state_refines_of_le track comparison.right_ge).contains
      (CoherentRoot.state track comparison.rightIndex).box.contains_anchor
  exact Box.Interior.contains_of_normSq_sub_le_halfGap strict referenceInside
    (comparison.close later (Nat.le_refl comparison.rightIndex)).le

/-- Compute an original geometric program's cofinal tail inside its equivalent winding track's initial box.

The first retained refinement gives a positive gap from every original
box side. One operational comparison pays half that gap at a positive
root-sample index. Its actual left index is retained as the floor, and
every later sample belongs to the same original initial box.
-/
def tail_inside_initial
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} (track : WindingOneTrack polynomial ambient)
    (candidate : Geometric.GeometricApproximation)
    (equivalent : Equivalence.NamedEquivalent candidate.toApproximation.toNamed (CoherentRoot.named track).name)
    (start : Nat) :
    { floor : Nat // start ≤ floor ∧
      ∀ index, track.initial.box.Contains ((candidate.tail floor).sample index) } := by
  have values : Equivalence.Equivalent candidate.toApproximation (CoherentRoot.approximation track) :=
    Equivalence.Equivalent.trans
      (Equivalence.Equivalent.symm (Equivalence.Equivalent.toNamed_sampling candidate.toApproximation))
      (Equivalence.Equivalent.trans equivalent
        (Equivalence.Equivalent.toNamed_sampling (CoherentRoot.approximation track)))
  let first := CoherentRoot.state track 1
  have strict := state_strict_initial_of_pos track (show (0 : Nat) < 1 by decide)
  let radius := Box.Interior.strictBoxGap first.box track.initial.box / 2
  have radiusPositive : 0 < radius := Fraction.Order.Field.div_pos_direct
    (Box.Interior.strictBoxGap_pos strict) (by decide)
  let comparison := values.compare start 1 (radius ^ 2)
    (Order.Arithmetic.pow_pos_direct radiusPositive 2)
  have referenceInside : first.box.Contains ((CoherentRoot.approximation track).sample comparison.rightIndex) := by
    rw [CoherentRoot.approximation_sample]
    exact (CoherentRoot.state_refines_of_le track comparison.right_ge).contains
      (CoherentRoot.state track comparison.rightIndex).box.contains_anchor
  refine ⟨comparison.leftIndex, comparison.left_ge, ?_⟩
  intro index
  have later : comparison.leftIndex ≤ max comparison.leftIndex index :=
    (Data.Nat.Order.max_eq_natMax comparison.leftIndex index).symm ▸
      Data.Nat.Order.le_max_left comparison.leftIndex index
  exact Box.Interior.contains_of_normSq_sub_le_halfGap strict referenceInside
    (comparison.close later (Nat.le_refl comparison.rightIndex)).le

/-- A paid two-stream movement bound places the actual candidate in the same original root source box.

The supplied anchor comparison retains both approximation owners and its
independent clocks. The original track supplies its strict state-one box
and an actual root sample in that box. One quarter-gap payment controls
movement to the anchor, and the retained comparison pays the other one.
The initial root state, its ambient and the preparation radius are unchanged.
-/
theorem sample_inside_initial_of_bound
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} (track : WindingOneTrack polynomial ambient)
    (anchor : Sequence.ApproximationData) {anchorStart : Nat}
    (comparison : Equivalence.Comparison anchor (CoherentRoot.approximation track) anchorStart 1
      ((Box.Interior.strictBoxGap (CoherentRoot.state track 1).box track.initial.box / 4) ^ 2))
    {spaceScale residualScale : Fraction.Rational} {start : Nat}
    (payment : Geometric.Search.Selection (spaceScale + 2 * residualScale) start
      ((Box.Interior.strictBoxGap (CoherentRoot.state track 1).box track.initial.box / 4) ^ 2))
    (spaceNonnegative : 0 ≤ spaceScale) (residualNonnegative : 0 ≤ residualScale)
    {candidate : Gaussian.Basic.Canonical} {distanceSquared : Fraction.Rational}
    {depth candidateIndex anchorIndex : Nat}
    (movement : Norm.Basic.normSq (candidate - anchor.sample anchorIndex) ≤
      spaceScale * distanceSquared + residualScale *
        (quarterRadius 1 candidateIndex + quarterRadius 1 anchorIndex))
    (depthLater : payment.stage ≤ depth)
    (spatial : distanceSquared ≤ quarterRadius 1 depth)
    (candidateLater : payment.stage ≤ candidateIndex) (anchorLater : payment.stage ≤ anchorIndex)
    (comparedLater : comparison.leftIndex ≤ anchorIndex) : track.initial.box.Contains candidate := by
  let first := CoherentRoot.state track 1
  let gap := Box.Interior.strictBoxGap first.box track.initial.box
  let tolerance := (gap / 4) ^ 2
  have strict := state_strict_initial_of_pos track (show (0 : Nat) < 1 by decide)
  have referenceInside : first.box.Contains
      ((CoherentRoot.approximation track).sample comparison.rightIndex) := by
    rewrite [CoherentRoot.approximation_sample]
    exact (CoherentRoot.state_refines_of_le track comparison.right_ge).contains
      (CoherentRoot.state track comparison.rightIndex).box.contains_anchor
  have paid : Norm.Basic.normSq (candidate - anchor.sample anchorIndex) ≤ tolerance :=
    movement.trans (payment.spatial_pair_bound spaceNonnegative residualNonnegative
      depthLater spatial candidateLater anchorLater).le
  have anchorPaid := comparison.close comparedLater (Nat.le_refl comparison.rightIndex)
  have distance := Norm.Bounds.normSq_sub_le_via candidate (anchor.sample anchorIndex)
    ((CoherentRoot.approximation track).sample comparison.rightIndex)
  have budget := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct paid anchorPaid.le) (show (0 : Fraction.Rational) ≤ 2 by decide)
  have scalar : 2 * (tolerance + tolerance) = (gap / 2) ^ 2 := by
    unfold tolerance
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, pow_two, pow_two]
    rewrite [show (2 : Fraction.Rational)⁻¹ = 2 * (4 : Fraction.Rational)⁻¹ by decide]
    ring1
  exact Box.Interior.contains_of_normSq_sub_le_halfGap strict referenceInside
    (distance.trans (budget.trans_eq scalar))

/-- Strictly nested winding-one tracks of the same squarefree polynomial have nonseparated later boxes.

The outer state has positive index. Rebased refinements inside the original
outer owner would force winding at least eight if separated, contradicting its
retained quadrupled winding four. -/
private theorem states_not_separated_of_initial_strict
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Clearance.Box.Line.Elimination.Provider.AxisClearances elimination)
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneTrack polynomial outerAmbient)
    (inner : WindingOneTrack polynomial innerAmbient)
    (innerStrict : inner.initial.box.StrictInterior outer.initial.box)
    {outerIndex : Nat} (outerIndexPositive : 0 < outerIndex) (innerIndex : Nat) :
    ¬(CoherentRoot.state outer outerIndex).box.Separated
      (CoherentRoot.state inner innerIndex).box := by
  intro separated
  let outerState := CoherentRoot.state outer outerIndex
  let innerState := CoherentRoot.state inner innerIndex
  have outerStrict : outerState.box.StrictInterior outer.initial.box :=
    state_strict_initial_of_pos outer outerIndexPositive
  have innerRefinesInitial : innerState.box.Refines inner.initial.box :=
    CoherentRoot.state_refines_of_le inner (Nat.zero_le innerIndex)
  have innerStrictOuter : innerState.box.StrictInterior outer.initial.box :=
    (Refinement.StrictInterior.of_refines innerStrict) innerRefinesInitial
  let outerSupported := State.WindingOne.supportedInside input elimination clearances outer.initial
    outerState (Refinement.StrictInterior.refines outerStrict)
  let innerSupported := State.WindingOne.supportedInside input elimination clearances outer.initial
    innerState (Refinement.StrictInterior.refines innerStrictOuter)
  have outerSupportedRefines : outerSupported.box.Refines outerState.box :=
    State.WindingOne.supportedInside_refines_inner input elimination clearances outer.initial outerState
      (Refinement.StrictInterior.refines outerStrict)
  have innerSupportedRefines : innerSupported.box.Refines innerState.box :=
    State.WindingOne.supportedInside_refines_inner input elimination clearances outer.initial innerState
      (Refinement.StrictInterior.refines innerStrictOuter)
  have supportedSeparated : outerSupported.box.Separated innerSupported.box :=
    separated.of_refines outerSupportedRefines innerSupportedRefines
  have outerSupportedStrict :
      outerSupported.box.StrictInterior outer.initial.box :=
    (Refinement.StrictInterior.of_refines outerStrict) outerSupportedRefines
  have innerSupportedStrict :
      innerSupported.box.StrictInterior outer.initial.box :=
    (Refinement.StrictInterior.of_refines innerStrictOuter) innerSupportedRefines
  let region : Clearance.Box.Region.ClearRegion polynomial outer.initial.box :=
    { box := outer.initial.box
      refinesAmbient := Box.refines_refl _
      proper := outer.initial.proper
      clearance := outer.initial.clearance }
  have atLeastEight := State.WindingOne.Count.region_rawWinding_ge_eight_of_separated
    input.degreeAtLeastTwo input.squarefree input.elimination region
      outerSupported innerSupported outerSupportedStrict innerSupportedStrict
        supportedSeparated
  have exactlyFour := outer.initial.rawWindingFour
  dsimp only [region] at atLeastEight
  rw [exactlyFour] at atLeastEight
  omega0

/-- Compare retained original winding-track tails whose later boxes cannot be separated.

The complete approximation equalities keep both original tracks and tail
floors as owners. Both supplied approximation values provide the actual
refinement procedures. Scalar radius and sample readbacks reuse the
original nonseparation proof without preparing another approximation or
changing either requested starting index.
-/
@[expose] def approximationEquivalent_of_states_not_separated_of_values
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneTrack polynomial outerAmbient)
    (inner : WindingOneTrack polynomial innerAmbient)
    (notSeparated : ∀ outerIndex, 0 < outerIndex → ∀ innerIndex,
      ¬(CoherentRoot.state outer outerIndex).box.Separated
        (CoherentRoot.state inner innerIndex).box)
    (outerBase innerBase : Nat)
    (outerRetained : {value : CoherentRoot.Approximation //
      value = (CoherentRoot.approximation outer).tail outerBase})
    (innerRetained : {value : CoherentRoot.Approximation //
      value = (CoherentRoot.approximation inner).tail innerBase}) :
    Equivalence.Equivalent outerRetained.val innerRetained.val where
  compare := by
    intro outerStart innerStart target targetPositive
    let smallTarget := target / 4
    have smallPositive : 0 < smallTarget :=
      Fraction.Order.Field.div_pos_direct targetPositive (by decide)
    let outerApprox := outerRetained.val
    let innerApprox := innerRetained.val
    let outerIndex := outerApprox.refineIndex (max outerStart 1)
      smallTarget smallPositive
    let innerIndex := innerApprox.refineIndex innerStart
      smallTarget smallPositive
    have close {outerLater innerLater : Nat} (outerOrder : outerIndex ≤ outerLater)
        (innerOrder : innerIndex ≤ innerLater) :
        Norm.Basic.normSq (outerApprox.sample outerLater - innerApprox.sample innerLater) < target := by
      let outerRawIndex := max
        outerBase outerLater
      let innerRawIndex := max
        innerBase innerLater
      have outerIndexPositive : 0 < outerRawIndex := by
        have oneLeOuterIndex : 1 ≤ outerIndex :=
          (show 1 ≤ max outerStart 1 from by
            rewrite [Nat.Order.max_eq_natMax]
            exact Nat.Order.le_max_right outerStart 1).trans
            (outerApprox.refineIndex_ge (max outerStart 1)
              smallTarget smallPositive)
        have oneLeLater : 1 ≤ outerLater := oneLeOuterIndex.trans outerOrder
        exact oneLeLater.trans (by
          dsimp only [outerRawIndex]
          rewrite [Nat.Order.max_eq_natMax]
          exact Nat.Order.le_max_right _ _)
      have laterNotSeparated := notSeparated outerRawIndex outerIndexPositive innerRawIndex
      let overlap := Box.overlapPoint
        (CoherentRoot.state outer outerRawIndex).box
        (CoherentRoot.state inner innerRawIndex).box
      have overlapInside :=
        Box.contains_overlapPoint_of_not_separated laterNotSeparated
      have outerDistance :
          normSq
            ((CoherentRoot.state outer outerRawIndex).box.anchor -
              overlap) ≤
            (CoherentRoot.state outer
              outerRawIndex).box.diagonalSq :=
        by
          rw [← Norm.Basic.normSq_eq_canonical]
          exact (CoherentRoot.state outer
          outerRawIndex).box.normSq_sub_le_diagonalSq
            (CoherentRoot.state outer
              outerRawIndex).box.contains_anchor overlapInside.1
      have innerDistance :
          normSq
            (overlap -
              (CoherentRoot.state inner
                innerRawIndex).box.anchor) ≤
            (CoherentRoot.state inner
              innerRawIndex).box.diagonalSq :=
        by
          rw [← Norm.Basic.normSq_eq_canonical]
          exact (CoherentRoot.state inner
          innerRawIndex).box.normSq_sub_le_diagonalSq overlapInside.2
            (CoherentRoot.state inner
              innerRawIndex).box.contains_anchor
      have outerRawOrder :
          max outerBase outerIndex ≤
            outerRawIndex := by
        dsimp only [outerRawIndex]
        rewrite [Nat.Order.max_eq_natMax,
          Nat.Order.max_eq_natMax]
        exact Nat.Order.max_le_max (Nat.le_refl _) outerOrder
      have innerRawOrder :
          max innerBase innerIndex ≤
            innerRawIndex := by
        dsimp only [innerRawIndex]
        rewrite [Nat.Order.max_eq_natMax,
          Nat.Order.max_eq_natMax]
        exact Nat.Order.max_le_max (Nat.le_refl _) innerOrder
      have outerDiagonalSmall :
          (CoherentRoot.state outer
            outerRawIndex).box.diagonalSq < smallTarget := by
        calc
          (CoherentRoot.state outer
              outerRawIndex).box.diagonalSq ≤
              quarterRadius
                (CoherentRoot.scale outer) outerRawIndex :=
            CoherentRoot.state_diagonal_le outer outerRawIndex
          _ ≤ quarterRadius
                (CoherentRoot.scale outer)
                (max outerBase
                  outerIndex) :=
            quarterRadius_antitone
              (CoherentRoot.scale_positive outer).le
              outerRawOrder
          _ < smallTarget := by
            have radiusRead := congrArg (fun actual : CoherentRoot.Approximation =>
              actual.radiusSq outerIndex) outerRetained.property
            change outerApprox.radiusSq outerIndex =
              quarterRadius (CoherentRoot.scale outer)
                (max outerBase outerIndex) at radiusRead
            exact radiusRead.symm.trans_lt (outerApprox.refineIndex_accurate
              (max outerStart 1) smallTarget smallPositive)
      have innerDiagonalSmall :
          (CoherentRoot.state inner
            innerRawIndex).box.diagonalSq < smallTarget := by
        calc
          (CoherentRoot.state inner
              innerRawIndex).box.diagonalSq ≤
              quarterRadius
                (CoherentRoot.scale inner) innerRawIndex :=
            CoherentRoot.state_diagonal_le inner innerRawIndex
          _ ≤ quarterRadius
                (CoherentRoot.scale inner)
                (max innerBase
                  innerIndex) :=
            quarterRadius_antitone
              (CoherentRoot.scale_positive inner).le
              innerRawOrder
          _ < smallTarget := by
            have radiusRead := congrArg (fun actual : CoherentRoot.Approximation =>
              actual.radiusSq innerIndex) innerRetained.property
            change innerApprox.radiusSq innerIndex =
              quarterRadius (CoherentRoot.scale inner)
                (max innerBase innerIndex) at radiusRead
            exact radiusRead.symm.trans_lt (innerApprox.refineIndex_accurate innerStart smallTarget
              smallPositive)
      have outerSample : outerApprox.sample outerLater =
          (CoherentRoot.approximation outer).sample (max outerBase outerLater) :=
        (congrArg (fun actual : CoherentRoot.Approximation => actual.sample outerLater)
          outerRetained.property).trans
            (Sequence.ApproximationData.tail_sample (CoherentRoot.approximation outer)
              outerBase outerLater)
      have innerSample : innerApprox.sample innerLater =
          (CoherentRoot.approximation inner).sample (max innerBase innerLater) :=
        (congrArg (fun actual : CoherentRoot.Approximation => actual.sample innerLater)
          innerRetained.property).trans
            (Sequence.ApproximationData.tail_sample (CoherentRoot.approximation inner)
              innerBase innerLater)
      have outerAnchor := outerSample.trans (CoherentRoot.approximation_sample outer outerRawIndex)
      have innerAnchor := innerSample.trans (CoherentRoot.approximation_sample inner innerRawIndex)
      have anchorDifference :=
        congrArg₂ (fun left right : Gaussian.Basic.Canonical => left - right) outerAnchor innerAnchor
      have samples := (congrArg Norm.Basic.normSq anchorDifference).trans (Norm.Basic.normSq_eq_canonical _)
      refine samples.trans_lt ?_
      calc
        normSq
            ((CoherentRoot.state outer
                outerRawIndex).box.anchor -
              (CoherentRoot.state inner
                innerRawIndex).box.anchor) ≤
            2 * (normSq
                ((CoherentRoot.state outer
                  outerRawIndex).box.anchor - overlap) +
              normSq (overlap -
                (CoherentRoot.state inner
                  innerRawIndex).box.anchor)) :=
          by
            have scalar := Norm.Bounds.normSq_sub_le_via
              (CoherentRoot.state outer outerRawIndex).box.anchor overlap
              (CoherentRoot.state inner innerRawIndex).box.anchor
            simpa only [Norm.Basic.normSq_eq_canonical] using scalar
        _ ≤ 2 *
            ((CoherentRoot.state outer
                outerRawIndex).box.diagonalSq +
              (CoherentRoot.state inner
                innerRawIndex).box.diagonalSq) :=
          Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Order.Arithmetic.add_le_add_direct outerDistance innerDistance) (by decide)
        _ < 2 * (smallTarget + smallTarget) :=
          Order.Arithmetic.mul_lt_mul_of_pos_left_direct
            (by decide)
            (Order.Arithmetic.add_lt_add_direct
              outerDiagonalSmall innerDiagonalSmall)
        _ = target := Fraction.Compatibility.two_quarter_sums target
    exact
      { leftIndex := outerIndex
        rightIndex := innerIndex
        left_ge := (show outerStart ≤ max outerStart 1 from by
          rewrite [Nat.Order.max_eq_natMax]
          exact Nat.Order.le_max_left outerStart 1).trans
          (outerApprox.refineIndex_ge (max outerStart 1)
            smallTarget smallPositive)
        right_ge := innerApprox.refineIndex_ge innerStart
          smallTarget smallPositive
        close := close }

/-- Compare original tailed winding-track approximations whose later boxes cannot be separated.

Each comparison respects both requested starting indices and both retained tail
floors. Quarter-target diagonal bounds and an explicit rational overlap point
provide the requested distance for every permitted later sample pair. -/
@[expose] def approximationEquivalent_of_states_not_separated
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneTrack polynomial outerAmbient)
    (inner : WindingOneTrack polynomial innerAmbient)
    (notSeparated : ∀ outerIndex, 0 < outerIndex → ∀ innerIndex,
      ¬(CoherentRoot.state outer outerIndex).box.Separated
        (CoherentRoot.state inner innerIndex).box)
    (outerBase innerBase : Nat) :
    Equivalence.Equivalent ((CoherentRoot.approximation outer).tail outerBase)
      ((CoherentRoot.approximation inner).tail innerBase) :=
  approximationEquivalent_of_states_not_separated_of_values outer inner notSeparated outerBase innerBase
    ⟨(CoherentRoot.approximation outer).tail outerBase, rfl⟩
    ⟨(CoherentRoot.approximation inner).tail innerBase, rfl⟩

/-- Compare retained original winding-track tails through strict initial-box containment.

The supplied approximation values retain the complete original tracks and
both tail floors. The original strict-containment proof supplies the same
nonseparation law to the retained-value comparison without changing its
independent starts, target payment or refinement procedures.
-/
@[expose] def approximationEquivalent_of_initial_strict_of_values
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Clearance.Box.Line.Elimination.Provider.AxisClearances elimination)
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneTrack polynomial outerAmbient)
    (inner : WindingOneTrack polynomial innerAmbient)
    (innerStrict : inner.initial.box.StrictInterior outer.initial.box)
    (outerBase innerBase : Nat)
    (outerRetained : {value : CoherentRoot.Approximation //
      value = (CoherentRoot.approximation outer).tail outerBase})
    (innerRetained : {value : CoherentRoot.Approximation //
      value = (CoherentRoot.approximation inner).tail innerBase}) :
    Equivalence.Equivalent outerRetained.val innerRetained.val :=
  approximationEquivalent_of_states_not_separated_of_values outer inner
    (by
      intro index positive other
      exact states_not_separated_of_initial_strict input elimination clearances
        outer inner innerStrict positive other) outerBase innerBase outerRetained innerRetained

/-- Compare the original tailed root approximations of strictly nested winding-one tracks.

Finite winding additivity excludes separated later states. The shared
operational comparison retains both original tail floors and pays arbitrary
requested starting indices through those same cached state sequences.
-/
@[expose] def approximationEquivalent_of_initial_strict
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial) {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate polynomial degreeBound)
    (clearances : Clearance.Box.Line.Elimination.Provider.AxisClearances elimination)
    {outerAmbient innerAmbient : Box}
    (outer : WindingOneTrack polynomial outerAmbient)
    (inner : WindingOneTrack polynomial innerAmbient)
    (innerStrict : inner.initial.box.StrictInterior outer.initial.box)
    (outerBase innerBase : Nat) :
    Equivalence.Equivalent ((CoherentRoot.approximation outer).tail outerBase)
      ((CoherentRoot.approximation inner).tail innerBase) := by
  exact approximationEquivalent_of_states_not_separated outer inner
    (by
      intro index positive other
      exact states_not_separated_of_initial_strict input elimination clearances
        outer inner innerStrict positive other) outerBase innerBase

/-- A common box below a retained derivative-uniqueness threshold identifies original winding-track tails.

Every later state refines its own initial box. Their retained support in the
derivative ambient and common small box prevents separation, so the original
sample programs supply arbitrary comparison requests without a new root owner.
-/
@[expose] def approximationEquivalent_of_initial_commonSmall
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (degreePositive : 0 < polynomial.natDegree) {ambient : Box}
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient)
    {leftAmbient rightAmbient : Box}
    (left : WindingOneTrack polynomial leftAmbient) (right : WindingOneTrack polynomial rightAmbient)
    (leftSupported : left.initial.box.Refines ambient) (rightSupported : right.initial.box.Refines ambient)
    (common : Box) (leftCommon : left.initial.box.Refines common) (rightCommon : right.initial.box.Refines common)
    (small : common.diagonalSq <
      Dense.Gaussian.Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold ambient separation)
    (leftBase rightBase : Nat) :
    Equivalence.Equivalent ((CoherentRoot.approximation left).tail leftBase)
      ((CoherentRoot.approximation right).tail rightBase) :=
  approximationEquivalent_of_states_not_separated left right (fun leftIndex _ rightIndex separated =>
    let leftRefines := CoherentRoot.state_refines_of_le left (Nat.zero_le leftIndex)
    let rightRefines := CoherentRoot.state_refines_of_le right (Nat.zero_le rightIndex)
    Separation.Separated.separated_tracks_not_supported_in_small_common_box_of_refines
      degreePositive separation left right (CoherentRoot.state left leftIndex) (CoherentRoot.state right rightIndex)
      (leftRefines.trans leftSupported) (rightRefines.trans rightSupported) separated common
      (leftRefines.trans leftCommon) (rightRefines.trans rightCommon) small) leftBase rightBase

end Track.Comparison

end Purelib.RootIsolation
