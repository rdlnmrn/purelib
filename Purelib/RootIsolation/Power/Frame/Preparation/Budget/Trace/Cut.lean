module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Moves
import Purelib.Data.List.Append

/-!
# Bounded cuts of retained traces

A cut retains the actual intermediate endpoint and complete fibre. Its
initial wraps the original stored moves, and its suffix is the same retained
tail. Typed fibre identity and ordered matching composition preserve the
original labels without selecting an endpoint from its coordinates.
-/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.RootIsolation.Power.Frame
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {lowerBound upperCeiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
  {budget : Budget lowerBound upperCeiling degree}
  {parameterAt : Fraction.Rational → Canonical}
  {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time)}

namespace Trace

/-- Concatenate original retained traces at their same complete intermediate fibre.

The first trace is traversed structurally, retaining every original node,
fibre and Move. Its actual terminal fibre is the supplied second trace's
source, so no comparison, root preparation or endpoint selection is needed.
-/
public def append {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left} :
    (initial : Trace budget parameterAt parameterLower left source) →
    Trace budget parameterAt parameterLower initial.endpoint initial.lastFibre →
      Trace budget parameterAt parameterLower left source
  | .nil _ _, suffix => suffix
  | .cons next nextFibre ordered small move remaining, suffix =>
      .cons next nextFibre ordered small move (append remaining suffix)

/-- Concatenation preserves the complete original target words in their supplied order. -/
public theorem append_targets {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left} :
    (initial : Trace budget parameterAt parameterLower left source) →
    (suffix : Trace budget parameterAt parameterLower initial.endpoint initial.lastFibre) →
    (append initial suffix).targets = initial.targets ++ suffix.targets
  | .nil _ _, _suffix => rfl
  | .cons next _nextFibre _ordered _small _move remaining, suffix =>
      congrArg (List.cons next) (append_targets remaining suffix)

/-- Concatenation reaches the supplied suffix's original final Endpoint record. -/
public theorem append_endpoint {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left} :
    (initial : Trace budget parameterAt parameterLower left source) →
    (suffix : Trace budget parameterAt parameterLower initial.endpoint initial.lastFibre) →
    (append initial suffix).endpoint = suffix.endpoint
  | .nil _ _, _suffix => rfl
  | .cons _next _nextFibre _ordered _small _move remaining, suffix => append_endpoint remaining suffix

/-- Concatenation retains the suffix's whole original final prepared fibre. -/
public theorem append_terminal {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left} :
    (initial : Trace budget parameterAt parameterLower left source) →
    (suffix : Trace budget parameterAt parameterLower initial.endpoint initial.lastFibre) →
    (append initial suffix).fibreAt suffix.endpoint (append_endpoint initial suffix) = suffix.lastFibre
  | .nil _ _, _suffix => rfl
  | .cons _next _nextFibre _ordered _small _move remaining, suffix => append_terminal remaining suffix

/-- Concatenation applies the same retained prefix action before the same retained suffix action. -/
public theorem append_matching {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left} :
    (initial : Trace budget parameterAt parameterLower left source) →
    (suffix : Trace budget parameterAt parameterLower initial.endpoint initial.lastFibre) →
    (index : Fin degree.value) →
    (append initial suffix).matching.forward index = suffix.matching.forward (initial.matching.forward index)
  | .nil _ _, _suffix, _index => by
      rewrite [matching_nil]
      rfl
  | .cons next nextFibre ordered small move remaining, suffix, index => by
      change (Trace.cons next nextFibre ordered small move (append remaining suffix)).matching.forward index =
        suffix.matching.forward ((Trace.cons next nextFibre ordered small move remaining).matching.forward index)
      rewrite [matching_cons, matching_cons]
      exact append_matching remaining suffix (move.targetIndex index)

/-- Concatenate actual traces using their displayed Endpoint and complete middle-fibre identity.

The prefix terminal is the suffix source after the supplied scalar type
transport. Equality elimination exposes precisely the original append
contract and retains both original trace values.
-/
public def appendAt {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left}
    (initial : Trace budget parameterAt parameterLower left source)
    (right : Subdivision.Endpoint) (middle : Fibre budget parameterAt parameterLower right)
    (point : initial.endpoint = right) (fibre : initial.fibreAt right point = middle)
    (suffix : Trace budget parameterAt parameterLower right middle) :
    Trace budget parameterAt parameterLower left source := by
  cases point
  cases fibre
  exact append initial suffix

/-- Concatenation at a whole shared fibre retains the original ordered words. -/
public theorem appendAt_targets {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left}
    (initial : Trace budget parameterAt parameterLower left source)
    (right : Subdivision.Endpoint) (middle : Fibre budget parameterAt parameterLower right)
    (point : initial.endpoint = right) (fibre : initial.fibreAt right point = middle)
    (suffix : Trace budget parameterAt parameterLower right middle) :
    (appendAt initial right middle point fibre suffix).targets = initial.targets ++ suffix.targets := by
  cases point
  cases fibre
  exact append_targets initial suffix

/-- Concatenation at a whole shared fibre reaches the suffix's actual final Endpoint. -/
public theorem appendAt_endpoint {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left}
    (initial : Trace budget parameterAt parameterLower left source)
    (right : Subdivision.Endpoint) (middle : Fibre budget parameterAt parameterLower right)
    (point : initial.endpoint = right) (fibre : initial.fibreAt right point = middle)
    (suffix : Trace budget parameterAt parameterLower right middle) :
    (appendAt initial right middle point fibre suffix).endpoint = suffix.endpoint := by
  cases point
  cases fibre
  exact append_endpoint initial suffix

/-- Concatenation at a whole shared fibre retains the suffix's actual terminal fibre. -/
public theorem appendAt_terminal {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left}
    (initial : Trace budget parameterAt parameterLower left source)
    (right : Subdivision.Endpoint) (middle : Fibre budget parameterAt parameterLower right)
    (point : initial.endpoint = right) (fibre : initial.fibreAt right point = middle)
    (suffix : Trace budget parameterAt parameterLower right middle) :
    (appendAt initial right middle point fibre suffix).fibreAt suffix.endpoint
      (appendAt_endpoint initial right middle point fibre suffix) = suffix.lastFibre := by
  cases point
  cases fibre
  exact append_terminal initial suffix

/-- Concatenation at a whole shared fibre applies prefix then suffix in the original order. -/
public theorem appendAt_matching {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left}
    (initial : Trace budget parameterAt parameterLower left source)
    (right : Subdivision.Endpoint) (middle : Fibre budget parameterAt parameterLower right)
    (point : initial.endpoint = right) (fibre : initial.fibreAt right point = middle)
    (suffix : Trace budget parameterAt parameterLower right middle) (index : Fin degree.value) :
    (appendAt initial right middle point fibre suffix).matching.forward index =
      suffix.matching.forward (initial.matching.forward index) := by
  cases point
  cases fibre
  exact append_matching initial suffix index

set_option genInjectivity false in
/-- Two original trace pieces with their retained shared endpoint, complete fibre and ordered composition laws.

The initial endpoint is the cached middle point, and its typed terminal
fibre is the exact source of the suffix. The complete target word and
pointwise matching split in the same order at the supplied node count.
-/
public structure Cut {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left source) (count : Nat) : Type 1 where
  /-- The actual intermediate endpoint retained by the original cut. -/
  middle : Subdivision.Endpoint
  /-- The same complete original intermediate fibre retained by both trace pieces. -/
  fibre : Fibre budget parameterAt parameterLower middle
  /-- The initial trace piece and its retained intermediate endpoint equality. -/
  initialData : {value : Trace budget parameterAt parameterLower left source // value.endpoint = middle}
  /-- The retained suffix trace and its terminal-fibre, target-word, length and matching laws. -/
  suffixData : {suffix : Trace budget parameterAt parameterLower middle fibre //
    initialData.val.fibreAt middle initialData.property = fibre ∧
    initialData.val.targets ++ suffix.targets = trace.targets ∧
    initialData.val.length = count ∧
    ∀ label, trace.matching.forward label = suffix.matching.forward (initialData.val.matching.forward label)}

namespace Cut

variable {left : Subdivision.Endpoint} {source : Fibre budget parameterAt parameterLower left}
  {trace : Trace budget parameterAt parameterLower left source} {count : Nat}

/-- Read the initial built only from the original stored continuation nodes and moves. -/
@[expose] public def initial (saved : Cut trace count) : Trace budget parameterAt parameterLower left source :=
  saved.initialData.val

/-- The initial reaches the same cached intermediate endpoint. -/
public theorem prefix_endpoint (saved : Cut trace count) : saved.initial.endpoint = saved.middle :=
  saved.initialData.property

/-- Read the actual retained tail from the same original intermediate fibre. -/
@[expose] public def suffix (saved : Cut trace count) :
    Trace budget parameterAt parameterLower saved.middle saved.fibre := saved.suffixData.val

/-- The typed initial terminal fibre is the whole actual source fibre of the suffix. -/
public theorem prefix_terminal (saved : Cut trace count) :
    saved.initial.fibreAt saved.middle saved.prefix_endpoint = saved.fibre := saved.suffixData.property.1

/-- The two retained target words concatenate to the original target word with every occurrence unchanged. -/
public theorem targets (saved : Cut trace count) :
    saved.initial.targets ++ saved.suffix.targets = trace.targets := saved.suffixData.property.2.1

/-- The initial contains exactly the supplied bounded count of original nodes. -/
public theorem prefix_length (saved : Cut trace count) : saved.initial.length = count :=
  saved.suffixData.property.2.2.1

/-- Prefix then suffix applies the original trace matching at each same retained root label. -/
public theorem matching (saved : Cut trace count) (label : Fin degree.value) :
    trace.matching.forward label = saved.suffix.matching.forward (saved.initial.matching.forward label) :=
  saved.suffixData.property.2.2.2 label

/-- The initial cut word is the actual bounded take of the same original trace word. -/
public theorem initial_targets (saved : Cut trace count) : saved.initial.targets = trace.targets.take count := by
  have size := (length_eq_targets_length saved.initial).symm.trans saved.prefix_length
  have taken := (Append.take_length_append saved.initial.targets saved.suffix.targets).symm
  have word := congrArg (fun values : List Subdivision.Endpoint => values.take saved.initial.targets.length)
    saved.targets
  have countRead := congrArg (fun size : Nat => trace.targets.take size) size
  exact taken.trans (word.trans countRead)

/-- The suffix cut word is the actual bounded drop of the same original trace word. -/
public theorem suffix_targets (saved : Cut trace count) : saved.suffix.targets = trace.targets.drop count := by
  have size := (length_eq_targets_length saved.initial).symm.trans saved.prefix_length
  have dropped := (Append.drop_length_append saved.initial.targets saved.suffix.targets).symm
  have word := congrArg (fun values : List Subdivision.Endpoint => values.drop saved.initial.targets.length)
    saved.targets
  have countRead := congrArg (fun size : Nat => trace.targets.drop size) size
  exact dropped.trans (word.trans countRead)

/-- The actual retained middle point is the final endpoint of the exact original initial word. -/
public theorem middle_eq_finalTarget (saved : Cut trace count) :
    saved.middle = Subdivision.finalTarget left (trace.targets.take count) :=
  saved.prefix_endpoint.symm.trans
    ((endpoint_eq_finalTarget budget parameterAt parameterLower saved.initial).trans
      (congrArg (Subdivision.finalTarget left) saved.initial_targets))

/-- Both cut pieces reach the original final endpoint through the same complete concatenated word. -/
public theorem suffix_endpoint (saved : Cut trace count) : saved.suffix.endpoint = trace.endpoint := by
  have middle := saved.prefix_endpoint.symm.trans
    (endpoint_eq_finalTarget budget parameterAt parameterLower saved.initial)
  have ends := endpoint_eq_finalTarget budget parameterAt parameterLower saved.suffix
  have starts := congrArg (fun first : Subdivision.Endpoint => Subdivision.finalTarget first saved.suffix.targets)
    middle
  have joined := (Subdivision.finalTarget_append left saved.initial.targets saved.suffix.targets).symm
  have word := congrArg (Subdivision.finalTarget left) saved.targets
  exact ends.trans (starts.trans (joined.trans
    (word.trans (endpoint_eq_finalTarget budget parameterAt parameterLower trace).symm)))

end Cut

/-- Split an original trace at an actual bounded node count, retaining both pieces and their shared fibre.

Zero retains the original entire trace as its suffix. A successor reuses
the original next fibre and move and cuts the same stored tail. Only Trace
constructors wrap initial nodes; no fibre, move, root program or endpoint
classification is prepared again. A count beyond the actual length has no
bound witness and supplies no fallback branch.
-/
public def cutAt (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time)) :
    (left : Subdivision.Endpoint) → (source : Fibre budget parameterAt parameterLower left) →
    (trace : Trace budget parameterAt parameterLower left source) →
    (count : Nat) → count ≤ trace.length → Cut trace count
  | left, source, trace, 0, _ =>
      ⟨left, source, ⟨Trace.nil left source, rfl⟩, ⟨trace, rfl, rfl, rfl, fun label => by
        rewrite [matching_nil]
        rfl⟩⟩
  | _left, _source, .nil _ _, _count + 1, impossible => nomatch impossible
  | _left, _source, .cons next nextFibre ordered small move remaining, count + 1, bounded =>
      let tail := cutAt budget parameterAt parameterLower next nextFibre remaining count
        (Nat.le_of_succ_le_succ bounded)
      let initial := Trace.cons next nextFibre ordered small move tail.initial
      have endpoint : initial.endpoint = tail.middle := tail.prefix_endpoint
      ⟨tail.middle, tail.fibre, ⟨initial, endpoint⟩,
        ⟨tail.suffix, tail.prefix_terminal,
          congrArg (List.cons next) tail.targets,
          congrArg Nat.succ tail.prefix_length, fun label => by
            rewrite [matching_cons, matching_cons]
            exact tail.matching (move.targetIndex label)⟩⟩

/-- Cutting the actual retained producer preserves its whole original final fibre under the suffix endpoint identity.

The result concerns cutAt itself, not an arbitrary Cut value. Structural
induction follows the same original suffix and passes its complete cached
terminal fibre through every discarded initial node. The endpoint proof
only transports its type; it neither identifies nor prepares another owner.
-/
public theorem cutAt_terminal (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time)) :
    ∀ (left : Subdivision.Endpoint) (source : Fibre budget parameterAt parameterLower left)
      (trace : Trace budget parameterAt parameterLower left source) (count : Nat) (bounded : count ≤ trace.length)
      (same : (cutAt budget parameterAt parameterLower left source trace count bounded).suffix.endpoint =
        trace.endpoint),
      (cutAt budget parameterAt parameterLower left source trace count bounded).suffix.fibreAt trace.endpoint same =
        trace.lastFibre := by
  intro left source trace
  induction trace with
  | nil =>
      intro count bounded _same
      cases count with
      | zero => rfl
      | succ count => nomatch bounded
  | cons _next _nextFibre _ordered _small _move _remaining inductionHypothesis =>
      intro count bounded same
      cases count with
      | zero => rfl
      | succ count => exact inductionHypothesis count (Nat.le_of_succ_le_succ bounded) same

/-- A displayed original target-word initial segment has a genuine bound in that same trace. -/
private theorem word_count_le {left : Subdivision.Endpoint} {source : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left source) (initial remaining : List Subdivision.Endpoint)
    (word : trace.targets = initial ++ remaining) : initial.length ≤ trace.length := by
  have size := (length_eq_targets_length trace).trans (congrArg List.length word)
  exact (Nat.le_add_right initial.length remaining.length).trans_eq
    ((Append.length_append initial remaining).symm.trans size.symm)

/-- Cut the original trace at a displayed complete initial word without a supplied numerical length certificate.

The actual word equality derives the bounded count internally. The same
cutAt constructor retains the original middle fibre and actual suffix;
no target, root, comparison or move is prepared by this operation.
-/
public def cutWord {left : Subdivision.Endpoint} {source : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left source) (initial remaining : List Subdivision.Endpoint)
    (word : trace.targets = initial ++ remaining) : Cut trace initial.length :=
  cutAt budget parameterAt parameterLower left source trace initial.length (word_count_le trace initial remaining word)

/-- The word-selected actual cut contains exactly the supplied complete original initial word. -/
public theorem cutWord_initial {left : Subdivision.Endpoint} {source : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left source) (initial remaining : List Subdivision.Endpoint)
    (word : trace.targets = initial ++ remaining) : (cutWord trace initial remaining word).initial.targets = initial :=
  (cutWord trace initial remaining word).initial_targets.trans
    ((congrArg (fun values : List Subdivision.Endpoint => values.take initial.length) word).trans
      (Append.take_length_append initial remaining))

/-- The word-selected actual cut retains exactly the supplied complete original remaining word. -/
public theorem cutWord_suffix {left : Subdivision.Endpoint} {source : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left source) (initial remaining : List Subdivision.Endpoint)
    (word : trace.targets = initial ++ remaining) : (cutWord trace initial remaining word).suffix.targets = remaining :=
  (cutWord trace initial remaining word).suffix_targets.trans
    ((congrArg (fun values : List Subdivision.Endpoint => values.drop initial.length) word).trans
      (Append.drop_length_append initial remaining))

/-- The actual word-selected middle is the original final endpoint of that exact supplied initial word. -/
public theorem cutWord_middle {left : Subdivision.Endpoint} {source : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left source) (initial remaining : List Subdivision.Endpoint)
    (word : trace.targets = initial ++ remaining) :
    (cutWord trace initial remaining word).middle = Subdivision.finalTarget left initial :=
  (cutWord trace initial remaining word).prefix_endpoint.symm.trans
    ((endpoint_eq_finalTarget budget parameterAt parameterLower (cutWord trace initial remaining word).initial).trans
      (congrArg (Subdivision.finalTarget left) (cutWord_initial trace initial remaining word)))

/-- The actual word-selected suffix retains the whole original terminal fibre at its same typed final endpoint.

This uses the actual cutAt producer's complete-value law. Equal words or
equal final coordinates alone do not identify independently stored fibres.
-/
public theorem cutWord_terminal {left : Subdivision.Endpoint} {source : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left source) (initial remaining : List Subdivision.Endpoint)
    (word : trace.targets = initial ++ remaining) :
    (cutWord trace initial remaining word).suffix.fibreAt trace.endpoint
        (cutWord trace initial remaining word).suffix_endpoint = trace.lastFibre :=
  cutAt_terminal budget parameterAt parameterLower left source trace initial.length
    (word_count_le trace initial remaining word) (cutWord trace initial remaining word).suffix_endpoint

/-- Appending at the retained terminal fibre preserves the same original leading continuation node. -/
private theorem appendAt_cons {left next : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left}
    {nextFibre : Fibre budget parameterAt parameterLower next}
    (ordered : left.parameter ≤ next.parameter) (small : ImageSmall budget parameterAt left next)
    (move : Move source.frame nextFibre.frame)
    (initial : Trace budget parameterAt parameterLower next nextFibre)
    (right : Subdivision.Endpoint) (middle : Fibre budget parameterAt parameterLower right)
    (endpoint : initial.endpoint = right) (fibre : initial.fibreAt right endpoint = middle)
    (suffix : Trace budget parameterAt parameterLower right middle) :
    appendAt (.cons next nextFibre ordered small move initial) right middle endpoint fibre suffix =
      Trace.cons next nextFibre ordered small move (appendAt initial right middle endpoint fibre suffix) := by
  cases endpoint
  cases fibre
  rfl

/-- Reassembling the actual bounded cut retains the complete original trace value.

The proof follows the same stored tail as cutAt. Appending the retained
pieces restores every original fibre, continuation and selection; equal
words or equal matching maps alone are not used to identify those values.
-/
public theorem cutAt_append (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time)) :
    ∀ (left : Subdivision.Endpoint) (source : Fibre budget parameterAt parameterLower left)
      (trace : Trace budget parameterAt parameterLower left source) (count : Nat) (bounded : count ≤ trace.length),
      let saved := cutAt budget parameterAt parameterLower left source trace count bounded
      appendAt saved.initial saved.middle saved.fibre saved.prefix_endpoint saved.prefix_terminal saved.suffix =
        trace := by
  intro left source trace
  induction trace with
  | nil =>
      intro count bounded
      cases count with
      | zero => rfl
      | succ count => nomatch bounded
  | cons next nextFibre ordered small move remaining inductionHypothesis =>
      intro count bounded
      cases count with
      | zero => rfl
      | succ count =>
          let saved := cutAt budget parameterAt parameterLower next nextFibre remaining count
            (Nat.le_of_succ_le_succ bounded)
          change appendAt (.cons next nextFibre ordered small move saved.initial)
              saved.middle saved.fibre saved.prefix_endpoint saved.prefix_terminal saved.suffix =
            Trace.cons next nextFibre ordered small move remaining
          exact (appendAt_cons ordered small move saved.initial saved.middle saved.fibre
            saved.prefix_endpoint saved.prefix_terminal saved.suffix).trans
              (congrArg (fun tail : Trace budget parameterAt parameterLower next nextFibre =>
                Trace.cons next nextFibre ordered small move tail)
                (inductionHypothesis count (Nat.le_of_succ_le_succ bounded)))

/-- Reassembling a retained word-selected cut gives its same complete original trace.

The supplied value and factory identity let callers consume the actual
cached cut. Only the original cutWord constructor is unfolded in this
proof; callers need neither a new cut nor access to its implementation.
-/
public theorem cutWord_append {left : Subdivision.Endpoint}
    {source : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left source)
    (prefixTargets suffixTargets : List Subdivision.Endpoint)
    (word : trace.targets = prefixTargets ++ suffixTargets)
    (saved : Cut trace prefixTargets.length) (same : saved = cutWord trace prefixTargets suffixTargets word) :
    appendAt saved.initial saved.middle saved.fibre saved.prefix_endpoint saved.prefix_terminal saved.suffix =
      trace := by
  cases same
  exact cutAt_append budget parameterAt parameterLower left source trace prefixTargets.length
    (word_count_le trace prefixTargets suffixTargets word)

end Trace

end Purelib.RootIsolation.Power.Frame.Preparation.Budget
