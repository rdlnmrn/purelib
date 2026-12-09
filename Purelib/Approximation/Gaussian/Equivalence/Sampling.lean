module
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Approximation.Gaussian.Sequence.Process
public import Purelib.Approximation.Gaussian.Sequence.Name
import Purelib.Data.Rat.Fraction
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Init.Prelude
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Enclosure.Ball.Basic
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Subtraction

open Purelib.Data.Rat.Fraction

/-!
# Sampling readback and operational comparison transport

Canonical process sampling retains the approximation's selected natural indices.
Tail comparisons transport through those exact indices and observations to the
CCL names constructed from the original approximation owners.
-/

namespace Purelib.Approximation.Gaussian.Equivalence

open Purelib
open Purelib.Approximation
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_add quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Nat

/-- Pay two quarter-radius residuals in a finite pairwise movement bound.

The displayed samples, spatial term and independent residual scales are kept
unchanged. One computed floor retains the requested start and pays both
residuals for every independently later pair of observations.
-/
public def Comparison.quarterMovementFloor
    (left right : ApproximationData) (leftScale rightScale factor spatial : Fraction.Rational)
    (leftNonnegative : 0 ≤ leftScale) (rightNonnegative : 0 ≤ rightScale)
    (factorNonnegative : 0 ≤ factor)
    (bounded : ∀ leftStage rightStage,
      Data.Gaussian.Norm.Basic.normSq (left.sample leftStage - right.sample rightStage) ≤
        factor * (spatial + quarterRadius leftScale leftStage +
          quarterRadius rightScale rightStage))
    (start : Nat) {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    {floor : Nat // start ≤ floor ∧ ∀ leftStage rightStage, floor ≤ leftStage → floor ≤ rightStage →
      Data.Gaussian.Norm.Basic.normSq (left.sample leftStage - right.sample rightStage) <
        factor * spatial + epsilon} := by
  let scale := factor * (leftScale + rightScale)
  have sumNonnegative : 0 ≤ leftScale + rightScale :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct leftNonnegative rightNonnegative)
  have scaleNonnegative : 0 ≤ scale :=
    Order.Arithmetic.mul_nonneg_direct factorNonnegative sumNonnegative
  let floor := Search.firstQuarterBelow scale start epsilon
  have floorAfter : start ≤ floor := Search.firstQuarterBelow_ge scale start epsilon
  have paid : quarterRadius scale floor < epsilon :=
    Search.firstQuarterBelow_accurate scale scaleNonnegative start epsilon positive
  refine ⟨floor, floorAfter, ?_⟩
  intro leftLater rightLater leftOrder rightOrder
  have bound := bounded leftLater rightLater
  have leftBound := quarterRadius_antitone leftNonnegative leftOrder
  have rightBound := quarterRadius_antitone rightNonnegative rightOrder
  have residualBound := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct leftBound rightBound) factorNonnegative
  have scaleRead : factor * (quarterRadius leftScale floor +
      quarterRadius rightScale floor) =
      quarterRadius scale floor := by
    simp only [quarterRadius_eq_mul_pow]
    dsimp only [scale]
    ring1
  have split : factor *
      (spatial + quarterRadius leftScale leftLater +
        quarterRadius rightScale rightLater) =
      factor * spatial + factor *
        (quarterRadius leftScale leftLater + quarterRadius rightScale rightLater) := by
    ring1
  have boundedResidual := (bound.trans_eq split).trans
    (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) (residualBound.trans_eq scaleRead))
  exact boundedResidual.trans_lt (Order.Arithmetic.add_lt_add_left_direct paid (factor * spatial))

/-- The index of the original approximation selected by the canonical sampling path of the CCL name generated from it.

The canonical sampling trajectory starts the original approximation process
at index zero. This readback returns its exact selected natural state,
retaining the original refinement requests and index cache. -/
@[expose] public def Sampling.emittedSampleIndex (approximation : ApproximationData)
  (index : Nat) : Nat :=
  Process.Sampling.stateAt approximation.toProcess
    (show approximation.toProcess.State from (0 : Nat)) index

/-- A lower bound on the emitted radius forces its raw index past the requested stage, up to a shift.

Only the actual emitted state needs a radius floor. The strict sampling target
also excludes equality at the shifted index.
-/
public theorem Sampling.index_lt_emitted_add (approximation : ApproximationData) (index shift : Nat)
    (floor : quarterRadius (quarterRadius 1 shift) (Sampling.emittedSampleIndex approximation index) ≤
      approximation.radiusSq (Sampling.emittedSampleIndex approximation index)) :
    index < Sampling.emittedSampleIndex approximation index + shift := by
  let emitted := Sampling.emittedSampleIndex approximation index
  have accurate : approximation.radiusSq emitted < quarterRadius 1 index :=
    Process.Sampling.stateAt_accurate approximation.toProcess (show approximation.toProcess.State from (0 : Nat)) index
  apply Nat.lt_of_not_ge
  intro ordered
  have bound := quarterRadius_antitone (by decide +kernel : (0 : Fraction.Rational) ≤ 1) ordered
  rw [Nat.add_comm emitted shift, quarterRadius_add] at bound
  exact accurate.2 (bound.trans floor)

/-- The original approximation index selected by canonical resampling does not decrease at the next sample.

The next canonical state calls the original refinement-index function
with the next sampling request. Its retained start-bound certificate gives
the displayed monotonicity without selecting another state. -/
public theorem Sampling.emittedSampleIndex_step (approximation : ApproximationData)
  (index : Nat) :
    Sampling.emittedSampleIndex approximation index ≤
      Sampling.emittedSampleIndex approximation (index + 1) := by
  change Sampling.emittedSampleIndex approximation index ≤
    approximation.refineIndex (Sampling.emittedSampleIndex approximation index)
      (Process.Sampling.refinementTarget (index + 1))
      (Process.Sampling.refinementTarget_pos (index + 1))
  exact approximation.refineIndex_ge _ _ _

/-- The original approximation indices selected by canonical resampling are monotone.

The retained natural stage order gives an explicit finite difference.
Induction across that many original successor refinements relates the
exact earlier and later approximation indices. -/
public theorem Sampling.emittedSampleIndex_mono (approximation : ApproximationData)
    {earlier later : Nat} (order : earlier ≤ later) :
    Sampling.emittedSampleIndex approximation earlier ≤
      Sampling.emittedSampleIndex approximation later := by
  have extended : ∀ extra : Nat,
      Sampling.emittedSampleIndex approximation earlier ≤
        Sampling.emittedSampleIndex approximation (earlier + extra) := by
    intro extra
    induction extra with
    | zero => exact Nat.le_refl _
    | succ extra inductionHypothesis =>
        exact inductionHypothesis.trans (by
          simpa only [Nat.add_assoc] using
            Sampling.emittedSampleIndex_step approximation (earlier + extra))
  have atExtended := extended (later - earlier)
  rw [Subtraction.add_sub_of_le order] at atExtended
  exact atExtended

/-- The canonical sample of an emitted name is the original approximation sample at its retained selected index.

The controller uses the original approximation process, whose witness
at each selected natural state is the original sample. Both readbacks
therefore use that same retained index and sample function. -/
public theorem Sampling.emittedSample_eq (approximation : ApproximationData) (index :
  Nat) :
    (Sampling.approximation
      approximation.toNamed).sample index =
        approximation.sample (Sampling.emittedSampleIndex approximation index) := by
  change approximation.sample
      (Process.Sampling.stateAt approximation.toProcess
        (show approximation.toProcess.State from (0 : Nat)) index) =
    approximation.sample (Sampling.emittedSampleIndex approximation index)
  rfl

/-- Passing a finite approximation through the ordinary productive CCL controller and then sampling that CCL name
preserves its operational value. The controller may choose different displayed indices, but all comparisons remain
finite and are synchronized through one explicitly accurate emitted index.

The comparison refines the canonical sampling trajectory at the displayed
quarter tolerance, reads its retained approximation index, and retains the
maximum of that index and the original right start for the other comparison index. -/
@[expose] public def Equivalent.toNamed_sampling (approximation : ApproximationData) :
    Equivalent
      (Sampling.approximation
        approximation.toNamed)
      approximation where
  compare := by
    intro leftStart rightStart target positive
    let smallTarget := target / 4
    have smallPositive : 0 < smallTarget := Bounds.Quarter.quarter_pos positive
    let leftIndex := Search.firstQuarterBelow
      1 leftStart smallTarget
    let baseIndex := Sampling.emittedSampleIndex approximation leftIndex
    let rightIndex := max rightStart baseIndex
    have rightMaximum : rightStart ≤ rightIndex := by
      change rightStart ≤ max rightStart baseIndex
      rw [Order.max_eq_natMax]
      exact Order.le_max_left _ _
    have baseMaximum : baseIndex ≤ rightIndex := by
      change baseIndex ≤ max rightStart baseIndex
      rw [Order.max_eq_natMax]
      exact Order.le_max_right _ _
    have emittedRadius :
        approximation.radiusSq baseIndex <
          Process.Sampling.refinementTarget leftIndex := by
      exact Process.Sampling.stateAt_accurate
        approximation.toProcess
          (show approximation.toProcess.State from (0 : Nat)) leftIndex
    have targetRadius :
        Process.Sampling.refinementTarget leftIndex <
          smallTarget := by
      exact Search.firstQuarterBelow_accurate
        1 (by decide) leftStart smallTarget smallPositive
    have radiusSmall : approximation.radiusSq baseIndex < smallTarget :=
      emittedRadius.trans targetRadius
    exact
      { leftIndex := leftIndex
        rightIndex := rightIndex
        left_ge := Search.firstQuarterBelow_ge
          1 leftStart smallTarget
        right_ge := rightMaximum
        close := by
          intro leftLater rightLater leftOrder rightOrder
          have baseToLeft : baseIndex ≤
              Sampling.emittedSampleIndex approximation leftLater :=
            Sampling.emittedSampleIndex_mono approximation leftOrder
          have baseToRight : baseIndex ≤ rightLater :=
            baseMaximum.trans rightOrder
          have leftClose := approximation.later_close baseToLeft
          have rightCloseForward := approximation.later_close baseToRight
          have rightClose :
              Norm.Basic.normSq
                  (approximation.sample baseIndex -
                    approximation.sample rightLater) ≤
                approximation.radiusSq baseIndex := by
            have identity :
                approximation.sample baseIndex -
                    approximation.sample rightLater =
                  -(approximation.sample rightLater -
                    approximation.sample baseIndex) := by
              apply Basic.ext <;>
                simp only [Basic.sub_re, Basic.sub_im, Basic.neg_re, Basic.neg_im] <;> ring1
            rw [identity, Norm.Basic.normSq_neg]
            exact rightCloseForward
          rw [Sampling.emittedSample_eq]
          calc
            Norm.Basic.normSq
                (approximation.sample
                    (Sampling.emittedSampleIndex approximation leftLater) -
                  approximation.sample rightLater) ≤
              2 * (Norm.Basic.normSq
                  (approximation.sample
                      (Sampling.emittedSampleIndex approximation leftLater) -
                    approximation.sample baseIndex) +
                Norm.Basic.normSq
                  (approximation.sample baseIndex -
                    approximation.sample rightLater)) :=
                Norm.Bounds.normSq_sub_le_via _ _ _
            _ ≤ 2 * (approximation.radiusSq baseIndex +
                approximation.radiusSq baseIndex) :=
              Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
                (add_le_add leftClose rightClose) (by decide)
            _ < 2 * (smallTarget + smallTarget) :=
              Order.Arithmetic.mul_lt_mul_of_pos_left_direct
                (by decide)
                (Order.Arithmetic.add_lt_add_direct
                  radiusSmall radiusSmall)
            _ = target := by
              dsimp only [smallTarget]
              have quarterSum : target / 4 + target / 4 = target / 2 := by
                apply Fraction.Field.mul_right_cancel_of_ne
                  (show (4 : Fraction.Rational) ≠ 0 by decide)
                calc
                  (target / 4 + target / 4) * 4 =
                      (target / 4) * 4 + (target / 4) * 4 := by rw [add_mul]
                  _ = target + target := by
                    rw [show target / 4 * 4 = target from
                      Fraction.Field.div_mul_cancel_of_ne target 4 (by decide)]
                  _ = target * 2 := by ring1
                  _ = ((target / 2) * 2) * 2 := by
                    rw [show target / 2 * 2 = target from
                      Fraction.Field.div_mul_cancel_of_ne target 2 (by decide)]
                  _ = (target / 2) * (2 * 2) :=
                    Fraction.Field.mul_assoc (target / 2) 2 2
                  _ = (target / 2) * 4 := by
                    rw [show (2 : Fraction.Rational) * 2 = 4 by decide]
              rw [quarterSum, Fraction.Field.mul_comm]
              exact Fraction.Field.div_mul_cancel_of_ne target 2 (by decide) }

/-- Choose a named comparison candidate from one original paid raw-stage radius.

The named pair-error radius has four times the original process target's
scale. The candidate tries four times the paid raw radius at that process
scale, so the named sampler receives sixteen times the retained raw radius.
A nonpositive allowance keeps the original floor. Actual emitted-index
coverage is checked separately; no monotone raw-radius assumption is used.
-/
@[expose] public def Sampling.comparisonIndex (approximation : ApproximationData)
    (start rawIndex : Nat) : Nat :=
  let allowance := 4 * (4 * approximation.radiusSq rawIndex)
  if positive : 0 < allowance then
    (Sampling.approximation approximation.toNamed).refineIndex start allowance positive
  else start

/-- A radius-derived named candidate retains its original requested stage floor. -/
public theorem Sampling.comparisonIndex_ge (approximation : ApproximationData) (start rawIndex : Nat) :
    start ≤ Sampling.comparisonIndex approximation start rawIndex := by
  unfold Sampling.comparisonIndex
  dsimp only
  split
  · exact (Sampling.approximation approximation.toNamed).refineIndex_ge _ _ _
  · exact Nat.le_refl _

/-- Consume one original paid comparison at actual covered canonical sampling indices.

The two named stages retain their original requested floors. Their actual
emitted raw indices must cover the supplied comparison's paid thresholds;
monotonicity and scalar sample readbacks transfer its same tail bound without
another numerical comparison or refinement request.
-/
@[expose] public def Comparison.toNamedAt {left right : ApproximationData}
    {rawLeftStart rawRightStart leftStart rightStart : Nat} {target : Fraction.Rational}
    (comparison : Comparison left right rawLeftStart rawRightStart target)
    (leftIndex rightIndex : Nat) (leftFloor : leftStart ≤ leftIndex) (rightFloor : rightStart ≤ rightIndex)
    (leftCovered : comparison.leftIndex ≤ Sampling.emittedSampleIndex left leftIndex)
    (rightCovered : comparison.rightIndex ≤ Sampling.emittedSampleIndex right rightIndex) :
    Comparison (Sampling.approximation left.toNamed) (Sampling.approximation right.toNamed)
      leftStart rightStart target where
  leftIndex := leftIndex
  rightIndex := rightIndex
  left_ge := leftFloor
  right_ge := rightFloor
  close := by
    intro leftLater rightLater leftOrder rightOrder
    rewrite [Sampling.emittedSample_eq, Sampling.emittedSample_eq]
    exact comparison.close
      (leftCovered.trans (Sampling.emittedSampleIndex_mono left leftOrder))
      (rightCovered.trans (Sampling.emittedSampleIndex_mono right rightOrder))

/-- Pay one original named comparison request from its retained numeric relation and actual sampling indices.

Covered emitted indices consume the same numeric comparison directly. Failed
coverage keeps both paid raw thresholds and attempted named floors in the
original sampler-composition procedure; no payment is silently restarted.
-/
@[expose] public def Equivalent.compareNamed {left right : ApproximationData}
    (equivalent : Equivalent left right) (leftStart rightStart : Nat)
    (target : Fraction.Rational) (positive : 0 < target) :
    Comparison (Sampling.approximation left.toNamed) (Sampling.approximation right.toNamed)
      leftStart rightStart target := by
  let leftRaw := Sampling.emittedSampleIndex left leftStart
  let rightRaw := Sampling.emittedSampleIndex right rightStart
  let comparison := equivalent.compare leftRaw rightRaw target positive
  let leftIndex := Sampling.comparisonIndex left leftStart comparison.leftIndex
  let rightIndex := Sampling.comparisonIndex right rightStart comparison.rightIndex
  have leftFloor := Sampling.comparisonIndex_ge left leftStart comparison.leftIndex
  have rightFloor := Sampling.comparisonIndex_ge right rightStart comparison.rightIndex
  if covered : comparison.leftIndex ≤ Sampling.emittedSampleIndex left leftIndex ∧
      comparison.rightIndex ≤ Sampling.emittedSampleIndex right rightIndex then
    exact comparison.toNamedAt leftIndex rightIndex leftFloor rightFloor covered.1 covered.2
  else
    let fallback := (Equivalent.trans (Equivalent.toNamed_sampling left)
      (Equivalent.trans (equivalent.withFloors comparison.leftIndex comparison.rightIndex)
        (Equivalent.symm (Equivalent.toNamed_sampling right)))).compare
          leftIndex rightIndex target positive
    exact
      { leftIndex := fallback.leftIndex
        rightIndex := fallback.rightIndex
        left_ge := leftFloor.trans fallback.left_ge
        right_ge := rightFloor.trans fallback.right_ge
        close := fallback.close }

/-- Lift an operational equivalence between two finite approximations through their ordinary productive CCL wrappers.
This bridge belongs to the core operational layer: it uses only the two sampler equivalences and does not depend on any
transcendental operation.

Each original approximation is related to its own canonical resampling.
Those two retained round-trip comparisons compose with the supplied
finite approximation equivalence through the same original owners. The optional
checked request first consumes actual emitted indices and one original paid
comparison. Covered indices transfer that same bound directly. Otherwise its
actual paid thresholds become floors of the original sampler-composition route. -/
@[expose] public def Equivalent.toNamed {left right : ApproximationData}
    (equivalent : Equivalent left right) (inspect : Bool := false) :
    NamedEquivalent left.toNamed right.toNamed :=
  if inspect then ⟨equivalent.compareNamed⟩
  else
    Equivalent.trans
      (Equivalent.toNamed_sampling left)
      (Equivalent.trans equivalent
        (Equivalent.symm (Equivalent.toNamed_sampling right)))

/-- The default conversion is the entire original two-sampler operational relation. -/
public theorem Equivalent.toNamed_false {left right : ApproximationData} (equivalent : Equivalent left right) :
    equivalent.toNamed false =
      Equivalent.trans (Equivalent.toNamed_sampling left)
        (Equivalent.trans equivalent (Equivalent.symm (Equivalent.toNamed_sampling right))) := rfl

/-- Covered actual emitted indices consume the same entire original paid comparison record. -/
public theorem Equivalent.toNamed_true_covered {left right : ApproximationData}
    (equivalent : Equivalent left right) (leftStart rightStart : Nat)
    (target : Fraction.Rational) (positive : 0 < target) :
    let comparison := equivalent.compare
      (Sampling.emittedSampleIndex left leftStart) (Sampling.emittedSampleIndex right rightStart) target positive
    let leftIndex := Sampling.comparisonIndex left leftStart comparison.leftIndex
    let rightIndex := Sampling.comparisonIndex right rightStart comparison.rightIndex
    ∀ (covered : comparison.leftIndex ≤ Sampling.emittedSampleIndex left leftIndex ∧
      comparison.rightIndex ≤ Sampling.emittedSampleIndex right rightIndex),
    (equivalent.toNamed true).compare leftStart rightStart target positive =
      comparison.toNamedAt leftIndex rightIndex
        (Sampling.comparisonIndex_ge left leftStart comparison.leftIndex)
        (Sampling.comparisonIndex_ge right rightStart comparison.rightIndex) covered.1 covered.2 := by
  dsimp only
  intro covered
  change equivalent.compareNamed leftStart rightStart target positive = _
  unfold compareNamed
  dsimp only
  rewrite [dite_eq_left covered]
  rfl

/-- Failed coverage retains both paid raw thresholds and both attempted named floors in the complete fallback result. -/
public theorem Equivalent.toNamed_true_fallback {left right : ApproximationData}
    (equivalent : Equivalent left right) (leftStart rightStart : Nat)
    (target : Fraction.Rational) (positive : 0 < target) :
    let comparison := equivalent.compare
      (Sampling.emittedSampleIndex left leftStart) (Sampling.emittedSampleIndex right rightStart) target positive
    let leftIndex := Sampling.comparisonIndex left leftStart comparison.leftIndex
    let rightIndex := Sampling.comparisonIndex right rightStart comparison.rightIndex
    ∀ (_missing : ¬ (comparison.leftIndex ≤ Sampling.emittedSampleIndex left leftIndex ∧
      comparison.rightIndex ≤ Sampling.emittedSampleIndex right rightIndex)),
    (equivalent.toNamed true).compare leftStart rightStart target positive =
      let fallback := (Equivalent.trans (Equivalent.toNamed_sampling left)
        (Equivalent.trans (equivalent.withFloors comparison.leftIndex comparison.rightIndex)
          (Equivalent.symm (Equivalent.toNamed_sampling right)))).compare leftIndex rightIndex target positive
      { leftIndex := fallback.leftIndex
        rightIndex := fallback.rightIndex
        left_ge := (Sampling.comparisonIndex_ge left leftStart comparison.leftIndex).trans fallback.left_ge
        right_ge := (Sampling.comparisonIndex_ge right rightStart comparison.rightIndex).trans fallback.right_ge
        close := fallback.close } := by
  dsimp only
  intro missing
  change equivalent.compareNamed leftStart rightStart target positive = _
  unfold compareNamed
  dsimp only
  rewrite [dite_eq_right missing]
  rfl

end Purelib.Approximation.Gaussian.Equivalence

public section

namespace Purelib.Approximation.Gaussian.Equivalence

open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Sequence (ApproximationData)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat
open Purelib.Data.Gaussian

/-- Read the emitted approximation index from the same supplied productive name and its retained initial state.

The exact original factory equation transports only the type of the
actual sampled state. The executable reader consumes the supplied process
and state; it constructs no name, process or comparison controller.
-/
@[expose] def Sampling.emittedSampleIndexOfName (approximation : ApproximationData)
    (named : Named) (original : named = approximation.toNamed) (index : Nat) : Nat :=
  cast (congrArg (fun value : Named => value.process.State) original)
    (Process.Sampling.stateAt named.process named.state index)

/-- The retained original name has the same complete emitted-index readback as its original approximation. -/
theorem Sampling.emittedSampleIndexOfName_eq (approximation : ApproximationData)
    (named : Named) (original : named = approximation.toNamed) (index : Nat) :
    emittedSampleIndexOfName approximation named original index = emittedSampleIndex approximation index := by
  cases original
  rfl

/-- The original canonical factory specializes the supplied-name reader without changing any emitted state. -/
theorem Sampling.emittedSampleIndexOfName_original (approximation : ApproximationData) (index : Nat) :
    emittedSampleIndexOfName approximation approximation.toNamed rfl index =
      emittedSampleIndex approximation index := by rfl

/-- Adopt the same retained productive name in its finite comparison with its original approximation.

The source index is computed from that name's actual process and initial
state. The original comparison supplies only erased validity evidence;
neither its controller nor the original name factory runs in this adopter.
Both independent starts and the original quarter-tolerance rule remain.
-/
def Equivalent.toNamed_sampling_ofName (approximation : ApproximationData)
    (named : Named) (original : named = approximation.toNamed) :
    Equivalent (Name.Sampling.approximation named) approximation where
  compare := by
    intro leftStart rightStart target positive
    let leftIndex := Search.firstQuarterBelow 1 leftStart (target / 4)
    let baseIndex := Sampling.emittedSampleIndexOfName approximation named original leftIndex
    let rightIndex := max rightStart baseIndex
    let previous := (Equivalent.toNamed_sampling approximation).compare leftStart rightStart target positive
    have leftSame : leftIndex = previous.leftIndex := rfl
    have rightSame : rightIndex = previous.rightIndex := by
      change max rightStart (Sampling.emittedSampleIndexOfName approximation named original leftIndex) =
        max rightStart (Sampling.emittedSampleIndex approximation leftIndex)
      rewrite [Sampling.emittedSampleIndexOfName_eq]
      rfl
    exact
      { leftIndex := leftIndex
        rightIndex := rightIndex
        left_ge := leftSame.symm ▸ previous.left_ge
        right_ge := rightSame.symm ▸ previous.right_ge
        close := by
          intro leftLater rightLater leftOrder rightOrder
          have paid := previous.close (leftSame ▸ leftOrder) (rightSame ▸ rightOrder)
          have same := congrArg (fun name : Named => (Name.Sampling.approximation name).sample leftLater) original
          rewrite [same]
          exact paid }

/-- The complete request result retains the actual supplied-name sampling indices and all original starts.

The displayed validity proofs may be any witnesses of the same paid
indices. The actual comparison computes those indices from the supplied
process and state, without exposing its proof implementation.
-/
theorem Equivalent.toNamed_sampling_ofName_compare_original (approximation : ApproximationData)
    (named : Named) (original : named = approximation.toNamed)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    let leftIndex := Search.firstQuarterBelow 1 leftStart (target / 4)
    let rightIndex := max rightStart (Sampling.emittedSampleIndexOfName approximation named original leftIndex)
    ∀ (leftPaid : leftStart ≤ leftIndex) (rightPaid : rightStart ≤ rightIndex)
      (close : ∀ {leftLater rightLater : Nat}, leftIndex ≤ leftLater → rightIndex ≤ rightLater →
        Norm.Basic.normSq ((Name.Sampling.approximation named).sample leftLater -
          approximation.sample rightLater) < target),
      (toNamed_sampling_ofName approximation named original).compare leftStart rightStart target positive =
        ({ leftIndex := leftIndex, rightIndex := rightIndex, left_ge := leftPaid,
           right_ge := rightPaid, close := close } :
          Comparison (Name.Sampling.approximation named) approximation leftStart rightStart target) := by
  intro leftIndex rightIndex leftPaid rightPaid close
  rfl

/-- Adopting the original canonical name preserves the entire original sampling controller value. -/
theorem Equivalent.toNamed_sampling_ofName_original (approximation : ApproximationData) :
    toNamed_sampling_ofName approximation approximation.toNamed rfl = toNamed_sampling approximation := by
  rfl

end Purelib.Approximation.Gaussian.Equivalence
