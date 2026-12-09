module

import Purelib.RootIsolation.Power.Frame.TraceComparison
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Cut
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Moves
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Refinement
import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison

/-!
# Comparison of retained traces on exact refined words

Each original coarse edge selects one complete dyadic block of the actual
fine trace. The cut retains its complete middle fibre and original suffix.
One operational comparison at that middle fibre is shared by both steps,
and the producer's terminal-fibre identity preserves the final comparison.
-/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget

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
  {parameterAt : Fraction.Rational → Canonical}
  {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time)}
  {otherParameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → otherLowerBound ≤ normSq (parameterAt time)}

namespace FibreAt

/-- Retag the target of the same stored comparison along equality of its complete prepared fibre.

Only the supplied fibre equality changes the target type. Every retained
classification row and selected label remains the same value.
-/
private def comparisonAtTarget {parameter : Canonical}
    {paid : lowerBound ≤ normSq parameter} {otherPaid : otherLowerBound ≤ normSq parameter}
    (first : FibreAt budget parameter paid) (last : FibreAt other parameter otherPaid)
    (comparison : Comparison first.frame last.frame) (target : FibreAt other parameter otherPaid)
    (same : last = target) :
    {value : Comparison first.frame target.frame // ∀ index, value.target index = comparison.target index} := by
  cases same
  exact ⟨comparison, fun _ => rfl⟩

end FibreAt

namespace Trace

/-- Successive endpoint transports preserve the same complete terminal fibre value. -/
private theorem fibreAt_trans {left : Subdivision.Endpoint}
    {first : Fibre other parameterAt otherParameterLower left}
    (fine : Trace other parameterAt otherParameterLower left first)
    (middle last : Subdivision.Endpoint) (same : fine.endpoint = middle) (ends : middle = last) :
    fine.fibreAt last (same.trans ends) =
      Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
        Fibre other parameterAt otherParameterLower endpoint) ends) (fine.fibreAt middle same) := by
  cases ends
  rfl

/-- The actual initial terminal fibre transports to the same complete source fibre of the retained suffix. -/
public theorem cut_initial_fibre {left : Subdivision.Endpoint}
    {first : Fibre other parameterAt otherParameterLower left}
    {fine : Trace other parameterAt otherParameterLower left first} {count : Nat}
    (saved : Cut fine count) (right : Subdivision.Endpoint) (same : saved.middle = right) :
    saved.initial.fibreAt right (saved.prefix_endpoint.trans same) =
      Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
        Fibre other parameterAt otherParameterLower endpoint) same) saved.fibre := by
  cases same
  exact saved.prefix_terminal

/-- Retagging the actual word-selected suffix preserves its whole original terminal fibre.

The two endpoint equalities transport complete fibre types only. The
cutWord producer's terminal identity identifies the actual final value;
an arbitrary Cut certificate or equal final coordinates would not suffice.
-/
private theorem cutWord_reindex_terminal {left : Subdivision.Endpoint}
    {first : Fibre other parameterAt otherParameterLower left}
    (fine : Trace other parameterAt otherParameterLower left first)
    (initial remaining : List Subdivision.Endpoint) (word : fine.targets = initial ++ remaining)
    (right : Subdivision.Endpoint) (same : (cutWord fine initial remaining word).middle = right)
    (last : Subdivision.Endpoint) (ends : fine.endpoint = last) :
    (reindexSource (cutWord fine initial remaining word).suffix right same).fibreAt last
        ((reindexSource_endpoint (cutWord fine initial remaining word).suffix right same).trans
          ((cutWord fine initial remaining word).suffix_endpoint.trans ends)) =
      fine.fibreAt last ends := by
  cases ends
  let saved := cutWord fine initial remaining word
  let suffix := reindexSource saved.suffix right same
  have transported := fibreAt_trans suffix saved.suffix.endpoint fine.endpoint
    (reindexSource_endpoint saved.suffix right same) saved.suffix_endpoint
  have retained := congrArg (fun value : Fibre other parameterAt otherParameterLower saved.suffix.endpoint =>
    Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
      Fibre other parameterAt otherParameterLower endpoint) saved.suffix_endpoint) value)
        (reindexSource_terminal saved.suffix right same)
  have original := fibreAt_trans saved.suffix saved.suffix.endpoint fine.endpoint rfl saved.suffix_endpoint
  exact transported.trans (retained.trans (original.symm.trans (cutWord_terminal fine initial remaining word)))

/-- An image-small original move compares to a retained trace at an explicitly identified final Endpoint.

The complete supplied target fibre stays at its original endpoint. Only
the displayed equality retags the fine trace's actual terminal fibre;
neither move nor either endpoint comparison is constructed again.
-/
public theorem matching_imageSmall_comparison_at
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper)
    (otherParameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ other.upper)
    {left : Subdivision.Endpoint} {fineFirst : Fibre other parameterAt otherParameterLower left}
    (fine : Trace other parameterAt otherParameterLower left fineFirst)
    (first : Fibre budget parameterAt parameterLower left) (right : Subdivision.Endpoint)
    (last : Fibre budget parameterAt parameterLower right) (same : fine.endpoint = right)
    (whole : ImageSmall budget parameterAt left right) (move : Move first.frame last.frame)
    (source : Comparison first.frame fineFirst.frame)
    (target : Comparison last.frame (fine.fibreAt right same).frame) (index : Fin degree.value) :
    fine.matching.forward (source.target index) = target.target (move.targetIndex index) := by
  cases same
  exact matching_imageSmall_comparison parameterUpper otherParameterUpper fine first last whole move source target index

/-- Refining every original consecutive edge preserves the same complete final Endpoint record. -/
public theorem endpoint_of_refinedTargets_eq {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    {otherFirst : Fibre other parameterAt otherParameterLower left}
    (coarse : Trace budget parameterAt parameterLower left first)
    (fine : Trace other parameterAt otherParameterLower left otherFirst) (additional : Nat)
    (word : fine.targets = (Subdivision.parameterEdgesFrom left coarse.targets).flatMap
      (fun edge => Subdivision.dyadicTargets additional edge.left edge.right)) :
    fine.endpoint = coarse.endpoint :=
  (endpoint_eq_finalTarget other parameterAt otherParameterLower fine).trans
    ((congrArg (Subdivision.finalTarget left) word).trans
      ((Subdivision.refinedTargets_finalTarget additional left coarse.targets).trans
        (endpoint_eq_finalTarget budget parameterAt parameterLower coarse).symm))

/-- Exact dyadic refinement of a retained trace commutes with its actual endpoint comparisons.

The original coarse move pays each fine block by its whole-image bound.
One actual word cut retains the block and suffix at every step. A single
middle comparison is shared by the block and recursive suffix, while the
actual cut producer preserves the original terminal fibre. Both budgets,
all root programs, repeated occurrences and stored local moves remain
independent and unchanged, for every positive retained root degree.
-/
public theorem matching_refinedTargets_comparison
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper)
    (otherParameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ other.upper)
    (additional : Nat) :
    ∀ {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
      {otherFirst : Fibre other parameterAt otherParameterLower left}
      (coarse : Trace budget parameterAt parameterLower left first)
      (fine : Trace other parameterAt otherParameterLower left otherFirst)
      (word : fine.targets = (Subdivision.parameterEdgesFrom left coarse.targets).flatMap
        (fun edge => Subdivision.dyadicTargets additional edge.left edge.right))
      (source : Comparison first.frame otherFirst.frame)
      (target : Comparison coarse.lastFibre.frame
        (fine.fibreAt coarse.endpoint (endpoint_of_refinedTargets_eq coarse fine additional word)).frame)
      (index : Fin degree.value),
      fine.matching.forward (source.target index) = target.target (coarse.matching.forward index) := by
  intro left first otherFirst coarse
  induction coarse with
  | nil left first =>
      intro fine word source target index
      change fine.targets = [] at word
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
      let block := Subdivision.dyadicTargets additional left next
      let later := (Subdivision.parameterEdgesFrom next remaining.targets).flatMap
        (fun edge => Subdivision.dyadicTargets additional edge.left edge.right)
      have words : fine.targets = block ++ later := word
      let saved := cutWord fine block later words
      have middlePoint : saved.middle = next :=
        (cutWord_middle fine block later words).trans
          (Subdivision.dyadicTargets_finalTarget additional left next)
      let fineNext : Fibre other parameterAt otherParameterLower next :=
        Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
          Fibre other parameterAt otherParameterLower endpoint) middlePoint) saved.fibre
      let suffix := reindexSource saved.suffix next middlePoint
      have suffixWord : suffix.targets = later :=
        (reindexSource_targets saved.suffix next middlePoint).trans (cutWord_suffix fine block later words)
      let middle : Comparison nextFibre.frame fineNext.frame := Comparison.ofFrames nextFibre.frame fineNext.frame
      have initialPoint : saved.initial.endpoint = next := saved.prefix_endpoint.trans middlePoint
      have initialFibre : saved.initial.fibreAt next initialPoint = fineNext :=
        cut_initial_fibre saved next middlePoint
      let initialComparison := FibreAt.comparisonAtTarget nextFibre fineNext middle
        (saved.initial.fibreAt next initialPoint) initialFibre.symm
      have step := matching_imageSmall_comparison_at parameterUpper otherParameterUpper
        saved.initial first next nextFibre initialPoint small move source initialComparison.val index
      have stepRead := step.trans (initialComparison.property (move.targetIndex index))
      have lastPoint : fine.endpoint = remaining.endpoint :=
        endpoint_of_refinedTargets_eq (.cons next nextFibre ordered small move remaining) fine additional word
      have terminalFibre :
          suffix.fibreAt remaining.endpoint (endpoint_of_refinedTargets_eq remaining suffix additional suffixWord) =
            fine.fibreAt remaining.endpoint lastPoint :=
        cutWord_reindex_terminal fine block later words next middlePoint remaining.endpoint lastPoint
      let terminalComparison := FibreAt.comparisonAtTarget remaining.lastFibre
        (fine.fibreAt remaining.endpoint lastPoint) target
        (suffix.fibreAt remaining.endpoint
          (endpoint_of_refinedTargets_eq remaining suffix additional suffixWord)) terminalFibre.symm
      have tail := inductionHypothesis suffix suffixWord middle terminalComparison.val (move.targetIndex index)
      have middleRead := congrArg saved.suffix.matching.forward stepRead
      have suffixRead := reindexSource_matching saved.suffix next middlePoint
        (middle.target (move.targetIndex index))
      have lastRead := terminalComparison.property (remaining.matching.forward (move.targetIndex index))
      rewrite [matching_cons]
      exact (saved.matching (source.target index)).trans
        (middleRead.trans (suffixRead.symm.trans (tail.trans lastRead)))

/-- Exact refinement preserves original labels at explicitly displayed original endpoint realizations.

The two budgets, actual fibres and stored Moves remain independent.
Their original source and terminal realizations remove the original
endpoint comparison maps after the retained refined-word law.
-/
public theorem matching_refinedTargets_of_original_at
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ budget.upper)
    (otherParameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (parameterAt time) ≤ other.upper)
    {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
    {otherFirst : Fibre other parameterAt otherParameterLower left}
    (coarse : Trace budget parameterAt parameterLower left first)
    (fine : Trace other parameterAt otherParameterLower left otherFirst) (additional : Nat)
    (word : fine.targets = (Subdivision.parameterEdgesFrom left coarse.targets).flatMap
      (fun edge => Subdivision.dyadicTargets additional edge.left edge.right))
    (right : Subdivision.Endpoint) (coarseEnd : coarse.endpoint = right) (fineEnd : fine.endpoint = right)
    (sourceOriginal : first.original = otherFirst.original)
    (targetOriginal : (coarse.fibreAt right coarseEnd).original = (fine.fibreAt right fineEnd).original)
    (index : Fin degree.value) : fine.matching.forward index = coarse.matching.forward index := by
  cases coarseEnd
  let last := fine.fibreAt coarse.endpoint (endpoint_of_refinedTargets_eq coarse fine additional word)
  let source : Comparison first.frame otherFirst.frame := Comparison.ofFrames first.frame otherFirst.frame
  let target : Comparison coarse.lastFibre.frame last.frame :=
    Comparison.ofFrames coarse.lastFibre.frame last.frame
  have compared := matching_refinedTargets_comparison parameterUpper otherParameterUpper additional
    coarse fine word source target index
  have starts := FibreAt.comparison_target_of_original_eq first otherFirst sourceOriginal source index
  have finishes := FibreAt.comparison_target_of_original_eq coarse.lastFibre last targetOriginal target
    (coarse.matching.forward index)
  exact (congrArg fine.matching.forward starts).symm.trans (compared.trans finishes)

end Trace

end Purelib.RootIsolation.Power.Frame.Preparation.Budget
