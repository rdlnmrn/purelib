module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Linear
import Purelib.RootIsolation.Power.Frame.Move.Linear
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Comparison
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Moves
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Independent-budget comparison of retained traces

A whole-subinterval image bound compares one original local move with a
retained trace through independently prepared fibres. The comparison uses
the actual source and terminal root programs and preserves their labels;
it changes neither budget, target word, fibre nor local move.
-/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.RootIsolation.Power.Frame
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.RootContinuation.RootOwnerFrames.OccurrenceFrame (Comparison)

variable {lowerBound upperCeiling otherLowerBound otherCeiling : Fraction.Rational}
  {degree : Nat.Positive.RootDegree}
  {budget : Preparation.Budget lowerBound upperCeiling degree}
  {other : Preparation.Budget otherLowerBound otherCeiling degree}

namespace FibreAt

/-- Comparing two preparations of the same original realization preserves each original label.

Both cached preparation agreements meet at the same original root program.
Distinguishability of the retained target frame identifies its actual
selected index, without another preparation or classification.
-/
public theorem comparison_target_of_original_eq
    {parameter : Canonical} {paid : lowerBound ≤ normSq parameter}
    {otherPaid : otherLowerBound ≤ normSq parameter}
    (first : FibreAt budget parameter paid) (last : FibreAt other parameter otherPaid)
    (same : original first = original last)
    (comparison : Comparison (frame first) (frame last)) (index : Fin degree.value) :
    comparison.target index = index := by
  have nameRead := congrArg (fun value : Frame.Realization parameter degree =>
    ((value.2.val.owners index).value value.1).name) same
  have prepared := (original_equivalent first index).symm.trans
    ((original_equivalent last index).transport nameRead.symm rfl)
  exact (frame last).distinguish _ _ ((comparison.equivalent index).symm.trans prepared)

end FibreAt

variable {parameterAt : Fraction.Rational → Canonical}
  {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time)}
  {otherParameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → otherLowerBound ≤ normSq (parameterAt time)}

namespace Trace

/-- Ordered retained nodes put the same source parameter before their actual terminal parameter. -/
private theorem source_le_endpoint {left : Subdivision.Endpoint}
    {first : Fibre other parameterAt otherParameterLower left}
    (trace : Trace other parameterAt otherParameterLower left first) :
    left.parameter ≤ trace.endpoint.parameter := by
  induction trace with
  | nil endpoint _ => exact Fraction.Order.Basic.le_refl endpoint.parameter
  | cons _ _ ordered _ _ _ inductionHypothesis => exact ordered.trans inductionHypothesis

/-- A retained trace inside one original image-small interval agrees with its anchored direct move.

Each actual next fibre is read from that same trace. The original whole
interval pays only comparison moves from the fixed original anchor, and
independent-budget two-step agreement composes each stored local move.
-/
private theorem matching_comp_anchor (atLeastTwo : 2 ≤ degree.value)
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper)
    (otherParameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ other.upper)
    {anchorEndpoint : Subdivision.Endpoint} (anchor : Fibre budget parameterAt parameterLower anchorEndpoint)
    (right : Subdivision.Endpoint) (whole : ImageSmall budget parameterAt anchorEndpoint right) :
    ∀ {left : Subdivision.Endpoint} {first : Fibre other parameterAt otherParameterLower left}
      (trace : Trace other parameterAt otherParameterLower left first),
      anchorEndpoint.parameter ≤ left.parameter → trace.endpoint.parameter ≤ right.parameter →
      (initial : Move (Fibre.frame anchor) (Fibre.frame first)) →
      (direct : Move (Fibre.frame anchor) (Fibre.frame trace.lastFibre)) → ∀ index,
      trace.matching.forward (initial.targetIndex index) = direct.targetIndex index := by
  intro left first trace
  induction trace with
  | nil _ _ =>
      intro _ _ initial direct index
      rewrite [matching_nil]
      exact Move.targetIndex_eq atLeastTwo initial direct index
  | @cons left first next nextFibre ordered _small move remaining inductionHypothesis =>
      intro startsAfter endsBefore initial direct index
      have nextBefore := (source_le_endpoint remaining).trans endsBefore
      let toNext := Move.ofFrames atLeastTwo (Fibre.frame anchor) (Fibre.frame nextFibre)
        (Fibre.separated anchor) (fun label =>
          (whole next.parameter (startsAfter.trans ordered) nextBefore).trans_eq
            (Fibre.bound anchor label).symm)
      have composed := FibreAt.move_targetIndex_comp_independent anchor first nextFibre initial move toNext
        (parameterLower next.parameter next.inside)
        (otherParameterUpper anchorEndpoint.parameter anchorEndpoint.inside)
        (parameterUpper left.parameter left.inside) index
      have tail := inductionHypothesis (startsAfter.trans ordered) endsBefore toNext direct index
      rewrite [matching_cons]
      have firstStep := congrArg remaining.matching.forward composed
      exact firstStep.trans tail

/-- A retained trace commutes with the actual endpoint comparisons of one original image-small move.

The two preparation budgets and all endpoint frames remain independent.
The supplied comparisons retain their actual root-program agreements and
selected indices. The original whole-edge bound pays the same anchored
comparison proof through every retained trace node.
-/
public theorem matching_imageSmall_comparison
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper)
    (otherParameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ other.upper)
    {left : Subdivision.Endpoint} {fineFirst : Fibre other parameterAt otherParameterLower left}
    (trace : Trace other parameterAt otherParameterLower left fineFirst)
    (first : Fibre budget parameterAt parameterLower left)
    (last : Fibre budget parameterAt parameterLower trace.endpoint)
    (whole : ImageSmall budget parameterAt left trace.endpoint)
    (move : Move (Fibre.frame first) (Fibre.frame last))
    (source : Comparison (Fibre.frame first) (Fibre.frame fineFirst))
    (target : Comparison (Fibre.frame last) (Fibre.frame trace.lastFibre)) (index : Fin degree.value) :
    trace.matching.forward (source.target index) = target.target (move.targetIndex index) := by
  cases (inferInstance : Decidable (2 ≤ degree.value)) with
  | isTrue atLeastTwo =>
    have ordered := source_le_endpoint trace
    let initial := Move.ofFrames atLeastTwo (Fibre.frame first) (Fibre.frame fineFirst)
      (Fibre.separated first) (fun label =>
        (whole left.parameter (Fraction.Order.Basic.le_refl _) ordered).trans_eq
          (Fibre.bound first label).symm)
    let direct := Move.ofFrames atLeastTwo (Fibre.frame first) (Fibre.frame trace.lastFibre)
      (Fibre.separated first) (fun label =>
        (whole trace.endpoint.parameter ordered (Fraction.Order.Basic.le_refl _)).trans_eq
          (Fibre.bound first label).symm)
    have within := matching_comp_anchor atLeastTwo parameterUpper otherParameterUpper first trace.endpoint whole
      trace (Fraction.Order.Basic.le_refl _) (Fraction.Order.Basic.le_refl _) initial direct index
    have initialSame := Move.stationary_targetIndex_comparison atLeastTwo initial source index
    have terminalSame := Move.targetIndex_comparison atLeastTwo move direct target index
    have sourceRead := congrArg trace.matching.forward initialSame
    exact sourceRead.symm.trans (within.trans terminalSame.symm)
  | isFalse notTwo =>
      apply Fin.ext
      have upper : degree.value ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge notTwo)
      have sourceZero : (trace.matching.forward (source.target index)).val = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
          (Nat.lt_of_lt_of_le (trace.matching.forward (source.target index)).isLt upper))
      have targetZero : (target.target (move.targetIndex index)).val = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
          (Nat.lt_of_lt_of_le (target.target (move.targetIndex index)).isLt upper))
      exact sourceZero.trans targetZero.symm

/-- A finer retained trace and one original image-small move preserve the same supplied endpoint labels.

The two preparation budgets may differ. The actual source and terminal
fibres retain the same original endpoint realizations, so their operational
root comparisons preserve those original indices. The original whole-edge
bound controls every intermediate trace point; no numerical target, fibre,
preparation or local move in the supplied trace is replaced.
-/
public theorem matching_imageSmall_of_original
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper)
    (otherParameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ other.upper)
    {left : Subdivision.Endpoint} {fineFirst : Fibre other parameterAt otherParameterLower left}
    (trace : Trace other parameterAt otherParameterLower left fineFirst)
    (first : Fibre budget parameterAt parameterLower left)
    (last : Fibre budget parameterAt parameterLower trace.endpoint)
    (whole : ImageSmall budget parameterAt left trace.endpoint)
    (move : Move (Fibre.frame first) (Fibre.frame last))
    (sourceOriginal : Fibre.original first = Fibre.original fineFirst)
    (targetOriginal : Fibre.original last = Fibre.original trace.lastFibre)
    (index : Fin degree.value) : trace.matching.forward index = move.targetIndex index := by
  let source : Comparison (Fibre.frame first) (Fibre.frame fineFirst) :=
    Comparison.ofFrames (Fibre.frame first) (Fibre.frame fineFirst)
  let target : Comparison (Fibre.frame last) (Fibre.frame trace.lastFibre) :=
    Comparison.ofFrames (Fibre.frame last) (Fibre.frame trace.lastFibre)
  have compared := matching_imageSmall_comparison parameterUpper otherParameterUpper
    trace first last whole move source target index
  have starts := FibreAt.comparison_target_of_original_eq first fineFirst sourceOriginal source index
  have finishes := FibreAt.comparison_target_of_original_eq last trace.lastFibre targetOriginal target
    (move.targetIndex index)
  have sourceRead := congrArg trace.matching.forward starts
  exact sourceRead.symm.trans (compared.trans finishes)

/-- Two original traces with the same complete target word have the same actual terminal Endpoint record. -/
public theorem endpoint_of_targets_eq {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    {otherFirst : Fibre other parameterAt otherParameterLower left}
    (coarse : Trace budget parameterAt parameterLower left first)
    (fine : Trace other parameterAt otherParameterLower left otherFirst) (word : fine.targets = coarse.targets) :
    fine.endpoint = coarse.endpoint :=
  (endpoint_eq_finalTarget other parameterAt otherParameterLower fine).trans
    ((congrArg (Subdivision.finalTarget left) word).trans
      (endpoint_eq_finalTarget budget parameterAt parameterLower coarse).symm)

/-- The actual matching of two retained equal-word traces commutes with their independent endpoint comparisons.

The two preparation budgets and all original owner frames remain distinct.
Each interior comparison is constructed once from the two actual next
fibres and shared by the adjacent recursive steps. Original move comparison
identifies their selected labels; no fibre, move or root is prepared again.
-/
public theorem matching_targets_comparison
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper)
    (otherParameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ other.upper) :
    ∀ {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
      {otherFirst : Fibre other parameterAt otherParameterLower left}
      (coarse : Trace budget parameterAt parameterLower left first)
      (fine : Trace other parameterAt otherParameterLower left otherFirst) (word : fine.targets = coarse.targets)
      (source : Comparison first.frame otherFirst.frame)
      (target : Comparison coarse.lastFibre.frame
        (fine.fibreAt coarse.endpoint (endpoint_of_targets_eq coarse fine word)).frame) (index : Fin degree.value),
      fine.matching.forward (source.target index) = target.target (coarse.matching.forward index) := by
  intro left first otherFirst coarse
  induction coarse with
  | nil left first =>
      intro fine word source target index
      cases fine with
      | nil =>
          rewrite [matching_nil, matching_nil]
          exact otherFirst.frame.distinguish _ _
            ((source.equivalent index).symm.trans (target.equivalent index))
      | cons next nextFibre ordered small move remaining =>
          change next :: remaining.targets = [] at word
          nomatch word
  | @cons left first next nextFibre ordered small move remaining inductionHypothesis =>
      intro fine word source target index
      cases fine with
      | nil =>
          change [] = next :: remaining.targets at word
          nomatch word
      | cons otherNext otherNextFibre otherOrdered otherSmall otherMove otherRemaining =>
          change otherNext :: otherRemaining.targets = next :: remaining.targets at word
          have parts := List.cons.inj word
          have sameNext := parts.1
          cases sameNext
          have tailWord : otherRemaining.targets = remaining.targets := parts.2
          let middle : Comparison nextFibre.frame otherNextFibre.frame :=
            Comparison.ofFrames nextFibre.frame otherNextFibre.frame
          have step := FibreAt.move_targetIndex_comparison first nextFibre otherFirst otherNextFibre
            move otherMove source middle (parameterUpper left.parameter left.inside)
            (otherParameterUpper left.parameter left.inside) index
          have tail := inductionHypothesis otherRemaining tailWord middle target
            (move.targetIndex index)
          rewrite [matching_cons, matching_cons]
          have reading := congrArg otherRemaining.matching.forward step.symm
          exact reading.trans tail

/-- Equal-word traces using the same original endpoint realizations preserve their original endpoint labels.

Only the two whole original endpoint-value identities remove the retained
comparison maps. Independently prepared interior fibres remain distinct
and are compared by their actual stored root programs.
-/
public theorem matching_targets_of_original
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper)
    (otherParameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ other.upper)
    {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
    {otherFirst : Fibre other parameterAt otherParameterLower left}
    (coarse : Trace budget parameterAt parameterLower left first)
    (fine : Trace other parameterAt otherParameterLower left otherFirst) (word : fine.targets = coarse.targets)
    (sourceOriginal : first.original = otherFirst.original)
    (targetOriginal : coarse.lastFibre.original =
      (fine.fibreAt coarse.endpoint (endpoint_of_targets_eq coarse fine word)).original) (index : Fin degree.value) :
    fine.matching.forward index = coarse.matching.forward index := by
  let last := fine.fibreAt coarse.endpoint (endpoint_of_targets_eq coarse fine word)
  let source : Comparison first.frame otherFirst.frame := Comparison.ofFrames first.frame otherFirst.frame
  let target : Comparison coarse.lastFibre.frame last.frame := Comparison.ofFrames coarse.lastFibre.frame last.frame
  have compared := matching_targets_comparison parameterUpper otherParameterUpper coarse fine word source target index
  have starts := FibreAt.comparison_target_of_original_eq first otherFirst sourceOriginal source index
  have finishes := FibreAt.comparison_target_of_original_eq coarse.lastFibre last targetOriginal target
    (coarse.matching.forward index)
  have sourceRead := congrArg fine.matching.forward starts
  exact sourceRead.symm.trans (compared.trans finishes)

/-- The exact retained trace product prepared from one original trace under a distinct budget.

The source and terminal fibres retain the supplied trace's original
realizations. The same ordered target word and complete forward action
are part of the returned value's invariant.
-/
@[expose] public def InBudget
    (other : Preparation.Budget otherLowerBound otherCeiling degree)
    (otherParameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → otherLowerBound ≤ normSq (parameterAt time))
    {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) : Type 1 :=
  (source : {value : Fibre other parameterAt otherParameterLower left // value.original = first.original}) ×
    {actual : Trace other parameterAt otherParameterLower left source.val //
      actual.targets = trace.targets ∧ actual.endpoint = trace.endpoint ∧
      (∀ same : actual.endpoint = trace.endpoint,
        (actual.fibreAt trace.endpoint same).original = trace.lastFibre.original) ∧
      ∀ index, actual.matching.forward index = trace.matching.forward index}

/-- Prepare the original retained trace nodes under a second supplied budget.

Every new prepared fibre retains the corresponding supplied original
realization. The target occurrences and their order are read from the
original trace, while the second whole-image allowance pays its own moves.
-/
private def prepareNodesInBudget
    (otherParameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ other.upper)
    (ceiling : Fraction.Rational) (ceilingSmall : ceiling < other.bound) :
    (left : Subdivision.Endpoint) → (first : Fibre budget parameterAt parameterLower left) →
    (trace : Trace budget parameterAt parameterLower left first) →
    (otherFirst : Fibre other parameterAt otherParameterLower left) →
    otherFirst.original = first.original → TargetsBounded parameterAt ceiling left trace.targets →
      {actual : Trace other parameterAt otherParameterLower left otherFirst //
        actual.targets = trace.targets ∧ actual.endpoint = trace.endpoint ∧
        ∀ same : actual.endpoint = trace.endpoint,
          (actual.fibreAt trace.endpoint same).original = trace.lastFibre.original}
  | left, _first, .nil _ _, otherFirst, sourceOriginal, _bounded =>
      ⟨.nil left otherFirst, rfl, rfl, fun _same => sourceOriginal⟩
  | left, _first, .cons next nextFibre ordered _small _move remaining,
      otherFirst, _sourceOriginal, bounded =>
      let otherNext := FibreAt.ofPositiveOriginal other (parameterAt next.parameter)
        (otherParameterLower next.parameter next.inside)
        (otherParameterUpper next.parameter next.inside) nextFibre.original
      have nextOriginal : otherNext.original = nextFibre.original :=
        FibreAt.ofPositiveOriginal_original other (parameterAt next.parameter)
          (otherParameterLower next.parameter next.inside)
          (otherParameterUpper next.parameter next.inside) nextFibre.original
      have imageSmall : ImageSmall other parameterAt left next := fun time before after =>
        (bounded.2.1 time before after).trans_lt ceilingSmall
      let move := Move.ofPositiveFrames
        (source := parameterAt left.parameter) (target := parameterAt next.parameter) (degree := degree)
        (Fibre.frame (endpoint := left) otherFirst) (Fibre.frame (endpoint := next) otherNext)
        (Fibre.separated (endpoint := left) otherFirst) (fun index => by
          rewrite [Fibre.bound (endpoint := left) otherFirst index]
          exact imageSmall next.parameter ordered (Fraction.Order.Basic.le_refl _))
      let tail := prepareNodesInBudget otherParameterUpper ceiling ceilingSmall
        next nextFibre remaining otherNext nextOriginal bounded.2.2
      ⟨.cons next otherNext ordered imageSmall move tail.val,
        congrArg (List.cons next) tail.property.1, tail.property.2.1, tail.property.2.2⟩

/-- Prepare a second-budget trace on the same original word and retain its exact label agreement.

The original trace is consumed as a value. Its source and every target
realization are forwarded to the positive-degree preparation constructor
exactly once. Both budgets and prepared frames remain distinct. The
original equal-word comparison law identifies the endpoint indices from
the retained original realizations, including at genuine degree one.
-/
public def prepareInBudget
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper)
    (otherParameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ other.upper)
    (ceiling : Fraction.Rational) (ceilingSmall : ceiling < other.bound)
    {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first)
    (bounded : TargetsBounded parameterAt ceiling left trace.targets) :
    InBudget other otherParameterLower trace := by
  let source := FibreAt.ofPositiveOriginal other (parameterAt left.parameter)
    (otherParameterLower left.parameter left.inside)
    (otherParameterUpper left.parameter left.inside) first.original
  have sourceOriginal : source.original = first.original :=
    FibreAt.ofPositiveOriginal_original other (parameterAt left.parameter)
      (otherParameterLower left.parameter left.inside)
      (otherParameterUpper left.parameter left.inside) first.original
  let actual := prepareNodesInBudget (otherParameterLower := otherParameterLower)
    otherParameterUpper ceiling ceilingSmall
    left first trace source sourceOriginal bounded
  have matching := matching_targets_of_original parameterUpper otherParameterUpper trace actual.val
    actual.property.1 sourceOriginal.symm (actual.property.2.2 actual.property.2.1).symm
  exact ⟨⟨source, sourceOriginal⟩, actual.val, actual.property.1, actual.property.2.1,
    actual.property.2.2, matching⟩

end Trace

end Purelib.RootIsolation.Power.Frame.Preparation.Budget
