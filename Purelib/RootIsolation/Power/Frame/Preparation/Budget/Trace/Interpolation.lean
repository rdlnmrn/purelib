module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Interval
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words
import Purelib.RootIsolation.Power.Frame.Move

/-!
# Affine push-forward of retained power-root traces

An exact affine clock identity retags the original complete fibres and
moves. The same stored trace spine is traversed once; no numerical target,
root frame, continuation row or classification is prepared again. Positive
parameter width transports its whole-subinterval bounds in both clocks.
-/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.RootIsolation.Power.Frame
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {lowerBound upperCeiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
  {budget : Budget lowerBound upperCeiling degree}
  {parameterAt otherParameterAt : Fraction.Rational → Canonical}
  {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time)}
  {otherParameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (otherParameterAt time)}

namespace FibreAt

variable {firstParameter lastParameter : Canonical}
  {firstPaid : lowerBound ≤ normSq firstParameter} {lastPaid : lowerBound ≤ normSq lastParameter}

/-- Retag an actual complete prepared fibre along equality of two independent scalar parameters. -/
public def atValue (first : FibreAt budget firstParameter firstPaid)
    (parameter : Canonical) (same : firstParameter = parameter) (paid : lowerBound ≤ normSq parameter) :
    FibreAt budget parameter paid := by
  cases same
  exact first

/-- Scalar retagging preserves the complete proof-bearing original fibre value under the same transport. -/
public theorem atValue_data (first : FibreAt budget firstParameter firstPaid)
    (parameter : Canonical) (same : firstParameter = parameter) (paid : lowerBound ≤ normSq parameter) :
    (⟨paid, atValue first parameter same paid⟩ :
      PSigma fun lower : lowerBound ≤ normSq parameter => FibreAt budget parameter lower) =
      Eq.mp (congrArg (fun value : Canonical =>
        PSigma fun lower : lowerBound ≤ normSq value => FibreAt budget value lower) same) ⟨firstPaid, first⟩ := by
  cases same
  rfl

/-- Scalar retagging preserves the complete original point, lower proof and prepared fibre tuple. -/
public theorem atValue_packed_data (first : FibreAt budget firstParameter firstPaid)
    (parameter : Canonical) (same : firstParameter = parameter) (paid : lowerBound ≤ normSq parameter) :
    (⟨parameter, paid, atValue first parameter same paid⟩ :
      (point : Canonical) × PSigma fun lower : lowerBound ≤ normSq point => FibreAt budget point lower) =
      ⟨firstParameter, firstPaid, first⟩ := by
  cases same
  exact congrArg (fun value : PSigma fun lower : lowerBound ≤ normSq firstParameter =>
    FibreAt budget firstParameter lower =>
      (⟨firstParameter, value⟩ :
        (point : Canonical) × PSigma fun lower : lowerBound ≤ normSq point => FibreAt budget point lower))
    (atValue_data first firstParameter rfl paid)

/-- The whole original realization is the same supplied realization transported at its scalar parameter. -/
public theorem atValue_original (first : FibreAt budget firstParameter firstPaid)
    (parameter : Canonical) (same : firstParameter = parameter) (paid : lowerBound ≤ normSq parameter) :
    original (atValue first parameter same paid) =
      Eq.mp (congrArg (fun value : Canonical => Frame.Realization value degree) same) (original first) := by
  cases same
  rfl

/-- Retag the same original move between independent scalar fibre views, preserving its entire matching value.

Both equalities end at free scalar parameters. Equality elimination only
transports those point indices and their actual bound proofs; neither
parameter function nor endpoint constructor is rewritten.
-/
private def moveAtValues (first : FibreAt budget firstParameter firstPaid)
    (last : FibreAt budget lastParameter lastPaid) (a b : Canonical)
    (firstRead : firstParameter = a) (lastRead : lastParameter = b)
    (aPaid : lowerBound ≤ normSq a) (bPaid : lowerBound ≤ normSq b) (move : Move (frame first) (frame last)) :
    {value : Move (frame (atValue first a firstRead aPaid)) (frame (atValue last b lastRead bPaid)) //
      value.matching = move.matching} := by
  cases firstRead
  cases lastRead
  exact ⟨move, rfl⟩

/-- Whole point/fibre data at the same parameter determine the same retained prepared fibre. -/
public theorem eq_of_packed_data {parameter : Canonical}
    {paid otherPaid : lowerBound ≤ normSq parameter}
    (first : FibreAt budget parameter paid) (last : FibreAt budget parameter otherPaid)
    (same : (⟨parameter, paid, first⟩ :
      (point : Canonical) × PSigma fun lower : lowerBound ≤ normSq point => FibreAt budget point lower) =
        ⟨parameter, otherPaid, last⟩) : first = last := by
  have sigmaSnd {α : Type _} {β : α → Type _} {a b : Sigma β} (read : a = b) : HEq a.2 b.2 := by
    cases read
    rfl
  have psigmaSnd {α : Sort _} {β : α → Sort _} {a b : PSigma β} (read : a = b) : HEq a.2 b.2 := by
    cases read
    rfl
  have pairHEq := @sigmaSnd Canonical
    (fun point => PSigma fun lower : lowerBound ≤ normSq point => FibreAt budget point lower)
    ⟨parameter, paid, first⟩ ⟨parameter, otherPaid, last⟩ same
  have valueHEq := @psigmaSnd (lowerBound ≤ normSq parameter)
    (fun lower => FibreAt budget parameter lower) ⟨paid, first⟩ ⟨otherPaid, last⟩ (eq_of_heq pairHEq)
  exact eq_of_heq valueHEq

end FibreAt

namespace Fibre

/-- Retag the same complete prepared fibre by a scalar equality of its displayed parameter. -/
private def atEndpoint
    (targetLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (otherParameterAt time))
    {left : Subdivision.Endpoint}
    (first : Fibre budget parameterAt parameterLower left) (right : Subdivision.Endpoint)
    (same : parameterAt left.parameter = otherParameterAt right.parameter) :
    Fibre budget otherParameterAt targetLower right :=
  FibreAt.atValue first (otherParameterAt right.parameter) same (targetLower right.parameter right.inside)

/-- Scalar retagging transports the same complete prepared fibre together with its actual lower-bound proof. -/
private theorem atEndpoint_data {left : Subdivision.Endpoint}
    (first : Fibre budget parameterAt parameterLower left) (right : Subdivision.Endpoint)
    (same : parameterAt left.parameter = otherParameterAt right.parameter) :
    (⟨otherParameterLower right.parameter right.inside, atEndpoint otherParameterLower first right same⟩ :
      PSigma fun paid : lowerBound ≤ normSq (otherParameterAt right.parameter) =>
        FibreAt budget (otherParameterAt right.parameter) paid) =
      Eq.mp (congrArg (fun parameter : Canonical =>
        PSigma fun paid : lowerBound ≤ normSq parameter => FibreAt budget parameter paid) same)
          ⟨parameterLower left.parameter left.inside, first⟩ :=
  FibreAt.atValue_data first (otherParameterAt right.parameter) same
    (otherParameterLower right.parameter right.inside)

/-- Scalar retagging preserves the complete original realization, not just its parameter value. -/
private theorem atEndpoint_original {left : Subdivision.Endpoint}
    (first : Fibre budget parameterAt parameterLower left) (right : Subdivision.Endpoint)
    (same : parameterAt left.parameter = otherParameterAt right.parameter) :
    (atEndpoint otherParameterLower first right same).original =
      Eq.mp (congrArg (fun parameter : Canonical => Frame.Realization parameter degree) same) first.original :=
  FibreAt.atValue_original first (otherParameterAt right.parameter) same
    (otherParameterLower right.parameter right.inside)

/-- Retag the supplied actual move while preserving its whole original matching record. -/
private def moveAtEndpoints {left right : Subdivision.Endpoint}
    (first : Fibre budget parameterAt parameterLower left) (last : Fibre budget parameterAt parameterLower right)
    (mappedLeft mappedRight : Subdivision.Endpoint)
    (firstRead : parameterAt left.parameter = otherParameterAt mappedLeft.parameter)
    (lastRead : parameterAt right.parameter = otherParameterAt mappedRight.parameter)
    (move : Move first.frame last.frame) :
    {value : Move (atEndpoint otherParameterLower first mappedLeft firstRead).frame
      (atEndpoint otherParameterLower last mappedRight lastRead).frame // value.matching = move.matching} :=
  FibreAt.moveAtValues first last (otherParameterAt mappedLeft.parameter) (otherParameterAt mappedRight.parameter)
    firstRead lastRead (otherParameterLower mappedLeft.parameter mappedLeft.inside)
    (otherParameterLower mappedRight.parameter mappedRight.inside) move

/-- Retain the same complete original fibre at its exact interpolated parameter endpoint.

The operational parameter functions agree by the supplied scalar clock
identity. Only that point index and its proof are transported; all original
root programs, prepared owners and selected labels remain the same values.
-/
public def interpolate
    (targetLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (otherParameterAt time))
    (edge : Subdivision.ParameterEdge)
    (reading : ∀ time, parameterAt time =
      otherParameterAt ((1 - time) * edge.left.parameter + time * edge.right.parameter))
    {left : Subdivision.Endpoint} (first : Fibre budget parameterAt parameterLower left) :
    Fibre budget otherParameterAt targetLower (edge.interpolate left.parameter left.inside) :=
  atEndpoint targetLower first (edge.interpolate left.parameter left.inside)
    ((reading left.parameter).trans (congrArg otherParameterAt
      (edge.interpolate_parameter left.parameter left.inside).symm))

/-- The affine fibre view is the whole original cached preparation under scalar transport of its actual point.

The displayed dependent pair retains both its original lower-bound proof
and complete fibre value. Thus the comparison identifies the numerical
preparation and frame data, rather than only the same parameter or degree.
-/
public theorem interpolate_data (edge : Subdivision.ParameterEdge)
    (reading : ∀ time, parameterAt time =
      otherParameterAt ((1 - time) * edge.left.parameter + time * edge.right.parameter))
    {left : Subdivision.Endpoint} (first : Fibre budget parameterAt parameterLower left) :
    (⟨otherParameterLower (edge.interpolate left.parameter left.inside).parameter
        (edge.interpolate left.parameter left.inside).inside,
      Fibre.interpolate otherParameterLower edge reading first⟩ :
      PSigma fun paid : lowerBound ≤ normSq
        (otherParameterAt (edge.interpolate left.parameter left.inside).parameter) =>
          FibreAt budget (otherParameterAt (edge.interpolate left.parameter left.inside).parameter) paid) =
      Eq.mp (congrArg (fun parameter : Canonical =>
        PSigma fun paid : lowerBound ≤ normSq parameter => FibreAt budget parameter paid)
          ((reading left.parameter).trans (congrArg otherParameterAt
            (edge.interpolate_parameter left.parameter left.inside).symm)))
        ⟨parameterLower left.parameter left.inside, first⟩ :=
  atEndpoint_data (otherParameterLower := otherParameterLower) first _ _

/-- Affine retagging preserves the complete original point, lower proof and prepared fibre together.

The scalar parameter equality transports the original dependent fibre
pair. Packing its point alongside that pair removes the type transport
without replacing the retained frame or preparation.
-/
public theorem interpolate_packed_data (edge : Subdivision.ParameterEdge)
    (reading : ∀ time, parameterAt time =
      otherParameterAt ((1 - time) * edge.left.parameter + time * edge.right.parameter))
    {left : Subdivision.Endpoint} (first : Fibre budget parameterAt parameterLower left) :
    (⟨otherParameterAt (edge.interpolate left.parameter left.inside).parameter,
      otherParameterLower (edge.interpolate left.parameter left.inside).parameter
        (edge.interpolate left.parameter left.inside).inside,
      Fibre.interpolate otherParameterLower edge reading first⟩ :
      (parameter : Canonical) × PSigma fun paid : lowerBound ≤ normSq parameter => FibreAt budget parameter paid) =
      ⟨parameterAt left.parameter, parameterLower left.parameter left.inside, first⟩ := by
  let target := otherParameterAt (edge.interpolate left.parameter left.inside).parameter
  let family := fun parameter : Canonical =>
    PSigma fun paid : lowerBound ≤ normSq parameter => FibreAt budget parameter paid
  have pointRead : parameterAt left.parameter = target :=
    (reading left.parameter).trans (congrArg otherParameterAt
      (edge.interpolate_parameter left.parameter left.inside).symm)
  have pairRead := interpolate_data (otherParameterLower := otherParameterLower) edge reading first
  have packed := congrArg (fun values : family target =>
    (⟨target, values⟩ : (parameter : Canonical) × family parameter)) pairRead
  have packedTransport {a b : Canonical} (same : a = b) (values : family a) :
      (⟨b, Eq.mp (congrArg family same) values⟩ : (parameter : Canonical) × family parameter) = ⟨a, values⟩ := by
    cases same
    rfl
  exact packed.trans (packedTransport pointRead ⟨parameterLower left.parameter left.inside, first⟩)

/-- The affine fibre view retains the complete original realization under its exact scalar point transport. -/
public theorem interpolate_original (edge : Subdivision.ParameterEdge)
    (reading : ∀ time, parameterAt time =
      otherParameterAt ((1 - time) * edge.left.parameter + time * edge.right.parameter))
    {left : Subdivision.Endpoint} (first : Fibre budget parameterAt parameterLower left) :
    (Fibre.interpolate otherParameterLower edge reading first).original =
      Eq.mp (congrArg (fun parameter : Canonical => Frame.Realization parameter degree)
        ((reading left.parameter).trans (congrArg otherParameterAt
          (edge.interpolate_parameter left.parameter left.inside).symm))) first.original :=
  atEndpoint_original (otherParameterLower := otherParameterLower) first _ _

/-- Read the same actual move at the affine fibre views without recomputing its continuation or matching. -/
private def moveInterpolate
    (targetLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (otherParameterAt time))
    (edge : Subdivision.ParameterEdge)
    (reading : ∀ time, parameterAt time =
      otherParameterAt ((1 - time) * edge.left.parameter + time * edge.right.parameter))
    {left right : Subdivision.Endpoint}
    (first : Fibre budget parameterAt parameterLower left) (last : Fibre budget parameterAt parameterLower right)
    (move : Move first.frame last.frame) :
    {value : Move (Fibre.interpolate targetLower edge reading first).frame
      (Fibre.interpolate targetLower edge reading last).frame //
      value.matching = move.matching} :=
  moveAtEndpoints (otherParameterLower := targetLower) first last
    (edge.interpolate left.parameter left.inside)
    (edge.interpolate right.parameter right.inside)
    ((reading left.parameter).trans (congrArg otherParameterAt
      (edge.interpolate_parameter left.parameter left.inside).symm))
    ((reading right.parameter).trans (congrArg otherParameterAt
      (edge.interpolate_parameter right.parameter right.inside).symm)) move

/-- Endpoint transport retains the whole original point, lower proof and prepared fibre. -/
public theorem transport_data {left right : Subdivision.Endpoint} (same : left = right)
    (first : Fibre budget parameterAt parameterLower left) :
    (⟨parameterAt right.parameter, parameterLower right.parameter right.inside,
      Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint => Fibre budget parameterAt parameterLower endpoint)
        same) first⟩ :
      (parameter : Canonical) × PSigma fun paid : lowerBound ≤ normSq parameter => FibreAt budget parameter paid) =
        ⟨parameterAt left.parameter, parameterLower left.parameter left.inside, first⟩ := by
  cases same
  rfl

end Fibre

namespace ImageSmall

/-- Push a whole-image move bound forward along the same strictly positive affine parameter edge.

For every actual target time, the original inverse clock lies between the
same two source clocks. The original ImageSmall reading then applies at
that clock, and scalar program equalities transport its exact bound.
-/
public theorem interpolate (edge : Subdivision.ParameterEdge)
    (positive : edge.left.parameter < edge.right.parameter)
    (reading : ∀ time, parameterAt time =
      otherParameterAt ((1 - time) * edge.left.parameter + time * edge.right.parameter))
    {left right : Subdivision.Endpoint} (small : ImageSmall budget parameterAt left right) :
    ImageSmall budget otherParameterAt (edge.interpolate left.parameter left.inside)
      (edge.interpolate right.parameter right.inside) := by
  intro time firstTime timeLast
  have firstInside := edge.interpolate_between positive.le left.parameter left.inside
  have lastInside := edge.interpolate_between positive.le right.parameter right.inside
  have inside : edge.left.parameter ≤ time ∧ time ≤ edge.right.parameter :=
    ⟨firstInside.1.trans firstTime, timeLast.trans lastInside.2⟩
  let clock := edge.inverseClock positive time inside
  have between := edge.inverseClock_between positive left right time inside ⟨firstTime, timeLast⟩
  have bounded := small clock.parameter between.1 between.2
  have firstRead := (reading left.parameter).trans (congrArg otherParameterAt
    (edge.interpolate_parameter left.parameter left.inside).symm)
  have clockRead := (reading clock.parameter).trans (congrArg otherParameterAt
    ((edge.interpolate_parameter clock.parameter clock.inside).symm.trans
      (edge.interpolate_inverseClock positive time inside)))
  have displacement := congrArg₂ (fun first last : Canonical => normSq (first - last)) firstRead clockRead
  exact displacement.symm.trans_lt bounded

end ImageSmall

namespace Trace

/-- Push the same retained trace through an exact positive affine change of its parameter clock.

The source and each target fibre are retagged by scalar point equality.
Each stored move is reused with its whole matching record. Structural
recursion follows the original retained tail without preparing any roots,
fibres, continuations, inverse classifications or numerical target words.
-/
public def interpolate
    (targetLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (otherParameterAt time))
    (edge : Subdivision.ParameterEdge)
    (positive : edge.left.parameter < edge.right.parameter)
    (reading : ∀ time, parameterAt time =
      otherParameterAt ((1 - time) * edge.left.parameter + time * edge.right.parameter)) :
    (left : Subdivision.Endpoint) → (first : Fibre budget parameterAt parameterLower left) →
    Trace budget parameterAt parameterLower left first →
      Trace budget otherParameterAt targetLower (edge.interpolate left.parameter left.inside)
        (Fibre.interpolate targetLower edge reading first)
  | left, first, .nil _ _ =>
      .nil (edge.interpolate left.parameter left.inside) (Fibre.interpolate targetLower edge reading first)
  | left, first, .cons next nextFibre ordered small move remaining =>
      let nextMapped := Fibre.interpolate targetLower edge reading nextFibre
      let moved := Fibre.moveInterpolate targetLower edge reading first nextFibre move
      .cons (edge.interpolate next.parameter next.inside) nextMapped
        (edge.interpolate_ordered positive.le left next ordered) (ImageSmall.interpolate edge positive reading small)
        moved.val (interpolate targetLower edge positive reading next nextFibre remaining)

variable (edge : Subdivision.ParameterEdge) (positive : edge.left.parameter < edge.right.parameter)
  (reading : ∀ time, parameterAt time =
    otherParameterAt ((1 - time) * edge.left.parameter + time * edge.right.parameter))

/-- The pushed trace retains the exact ordered image of every original target occurrence. -/
public theorem interpolate_targets {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) :
    (interpolate otherParameterLower edge positive reading left first trace).targets =
      trace.targets.map (fun clock => edge.interpolate clock.parameter clock.inside) := by
  induction trace with
  | nil => rfl
  | cons next _ _ _ _ _ inductionHypothesis =>
      exact congrArg (List.cons (edge.interpolate next.parameter next.inside)) inductionHypothesis

/-- The pushed trace reaches the affine image of the same original final endpoint. -/
public theorem interpolate_endpoint {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) :
    (interpolate otherParameterLower edge positive reading left first trace).endpoint =
      edge.interpolate trace.endpoint.parameter trace.endpoint.inside := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ inductionHypothesis => exact inductionHypothesis

/-- The pushed terminal fibre is the whole original terminal fibre under the same scalar parameter transport. -/
public theorem interpolate_terminal {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) :
    (interpolate otherParameterLower edge positive reading left first trace).fibreAt
        (edge.interpolate trace.endpoint.parameter trace.endpoint.inside)
        (interpolate_endpoint (otherParameterLower := otherParameterLower) edge positive reading trace) =
      Fibre.interpolate otherParameterLower edge reading trace.lastFibre := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ inductionHypothesis => exact inductionHypothesis

/-- Affine push-forward preserves the actual original ordered move action at every same root label. -/
public theorem interpolate_matching {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) (label : Fin degree.value) :
    (interpolate otherParameterLower edge positive reading left first trace).matching.forward label =
      trace.matching.forward label := by
  induction trace generalizing label with
  | nil left first =>
      change (Trace.nil (edge.interpolate left.parameter left.inside)
        (Fibre.interpolate otherParameterLower edge reading first)).matching.forward label =
          (Trace.nil left first).matching.forward label
      rewrite [matching_nil, matching_nil]
      rfl
  | @cons left first next nextFibre ordered small move remaining inductionHypothesis =>
      let moved := Fibre.moveInterpolate otherParameterLower edge reading first nextFibre move
      change (Trace.cons (edge.interpolate next.parameter next.inside)
        (Fibre.interpolate otherParameterLower edge reading nextFibre)
        (edge.interpolate_ordered positive.le left next ordered)
        (ImageSmall.interpolate edge positive reading small) moved.val
        (interpolate otherParameterLower edge positive reading next nextFibre remaining)).matching.forward label =
          (Trace.cons next nextFibre ordered small move remaining).matching.forward label
      rewrite [matching_cons, matching_cons]
      have stored := congrArg (fun value : Fin.Bijection degree.value degree.value => value.forward label)
        moved.property
      have selected := (Move.matching_forward moved.val label).symm.trans
        (stored.trans (Move.matching_forward move label))
      have same := congrArg
        (fun index =>
          (interpolate otherParameterLower edge positive reading next nextFibre remaining).matching.forward index)
        selected
      exact same.trans (inductionHypothesis (move.targetIndex label))

/-- An original dyadic trace pushes to the same-depth dyadic word between its actual endpoint images. -/
public theorem interpolate_dyadicTargets {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) (depth : Nat) (right : Subdivision.Endpoint)
    (word : trace.targets = Subdivision.dyadicTargets depth left right) :
    (interpolate otherParameterLower edge positive reading left first trace).targets =
      Subdivision.dyadicTargets depth (edge.interpolate left.parameter left.inside)
        (edge.interpolate right.parameter right.inside) :=
  (interpolate_targets (otherParameterLower := otherParameterLower) edge positive reading trace).trans
    ((congrArg (fun values : List Subdivision.Endpoint =>
      values.map (fun clock => edge.interpolate clock.parameter clock.inside)) word).trans
      (edge.interpolate_dyadicTargets depth left right))

/-- Retag the source endpoint of the same original trace along a complete Endpoint equality.

The complete supplied source fibre is transported at its same retained
endpoint, and the original Trace value is returned. No target node, move,
program, original frame or selected label is changed or reconstructed.
-/
public def reindexSource {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) (right : Subdivision.Endpoint) (same : left = right) :
    Trace budget parameterAt parameterLower right
      (Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint => Fibre budget parameterAt parameterLower endpoint)
        same) first) := by
  cases same
  exact trace

/-- Source-endpoint retagging retains the complete original ordered target word. -/
public theorem reindexSource_targets {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) (right : Subdivision.Endpoint) (same : left = right) :
    (reindexSource trace right same).targets = trace.targets := by
  cases same
  rfl

/-- Source-endpoint retagging reaches the same complete original terminal Endpoint record. -/
public theorem reindexSource_endpoint {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) (right : Subdivision.Endpoint) (same : left = right) :
    (reindexSource trace right same).endpoint = trace.endpoint := by
  cases same
  rfl

/-- Source-endpoint retagging preserves the whole same original terminal fibre under its typed endpoint identity. -/
public theorem reindexSource_terminal {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) (right : Subdivision.Endpoint) (same : left = right) :
    (reindexSource trace right same).fibreAt trace.endpoint (reindexSource_endpoint trace right same) =
      trace.lastFibre := by
  cases same
  rfl

/-- Source-endpoint retagging preserves each original root label's same actual continuation action. -/
public theorem reindexSource_matching {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) (right : Subdivision.Endpoint) (same : left = right)
    (index : Fin degree.value) : (reindexSource trace right same).matching.forward index =
      trace.matching.forward index := by
  cases same
  rfl

/-- Retag a retained trace at an equal source Endpoint and the same complete source fibre.

Both equalities concern its original stored values. Equality elimination
changes only their dependent indices; no node, Move or classification is
prepared or replaced.
-/
public def reindexStart {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first)
    (right : Subdivision.Endpoint) (source : Fibre budget parameterAt parameterLower right)
    (point : left = right)
    (fibre : Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
      Fibre budget parameterAt parameterLower endpoint) point) first = source) :
    Trace budget parameterAt parameterLower right source := by
  cases point
  cases fibre
  exact trace

/-- Source retagging retains every original target occurrence. -/
public theorem reindexStart_targets {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first)
    (right : Subdivision.Endpoint) (source : Fibre budget parameterAt parameterLower right)
    (point : left = right)
    (fibre : Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
      Fibre budget parameterAt parameterLower endpoint) point) first = source) :
    (reindexStart trace right source point fibre).targets = trace.targets := by
  cases point
  cases fibre
  rfl

/-- Source retagging retains the original final Endpoint. -/
public theorem reindexStart_endpoint {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first)
    (right : Subdivision.Endpoint) (source : Fibre budget parameterAt parameterLower right)
    (point : left = right)
    (fibre : Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
      Fibre budget parameterAt parameterLower endpoint) point) first = source) :
    (reindexStart trace right source point fibre).endpoint = trace.endpoint := by
  cases point
  cases fibre
  rfl

/-- Source retagging retains the whole original terminal point/fibre data. -/
public theorem reindexStart_terminal_data {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first)
    (right : Subdivision.Endpoint) (source : Fibre budget parameterAt parameterLower right)
    (point : left = right)
    (fibre : Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
      Fibre budget parameterAt parameterLower endpoint) point) first = source) :
    let actual := reindexStart trace right source point fibre
    (⟨parameterAt actual.endpoint.parameter, parameterLower actual.endpoint.parameter actual.endpoint.inside,
      actual.lastFibre⟩ : (parameter : Canonical) ×
        PSigma fun paid : lowerBound ≤ normSq parameter => FibreAt budget parameter paid) =
          ⟨parameterAt trace.endpoint.parameter,
            parameterLower trace.endpoint.parameter trace.endpoint.inside, trace.lastFibre⟩ := by
  cases point
  cases fibre
  rfl

/-- Source retagging retains each original forward matching value. -/
public theorem reindexStart_matching {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first)
    (right : Subdivision.Endpoint) (source : Fibre budget parameterAt parameterLower right)
    (point : left = right)
    (fibre : Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
      Fibre budget parameterAt parameterLower endpoint) point) first = source) (index : Fin degree.value) :
    (reindexStart trace right source point fibre).matching.forward index = trace.matching.forward index := by
  cases point
  cases fibre
  rfl

/-- Retag the same complete trace by pointwise equality of its parameter values.

The endpoint clocks and target word stay unchanged. Scalar transport
retains every whole fibre and original Move matching; no frame, root
preparation, continuation or classification is repeated.
-/
public def atValues
    (targetLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (otherParameterAt time))
    (sameValue : ∀ time, parameterAt time = otherParameterAt time) :
    (left : Subdivision.Endpoint) → (first : Fibre budget parameterAt parameterLower left) →
    Trace budget parameterAt parameterLower left first →
      Trace budget otherParameterAt targetLower left
        (FibreAt.atValue first (otherParameterAt left.parameter) (sameValue left.parameter)
          (targetLower left.parameter left.inside))
  | left, first, .nil _ _ =>
      .nil left (FibreAt.atValue first (otherParameterAt left.parameter) (sameValue left.parameter)
        (targetLower left.parameter left.inside))
  | left, first, .cons next nextFibre ordered small move remaining =>
      let mapped := FibreAt.atValue nextFibre (otherParameterAt next.parameter) (sameValue next.parameter)
        (targetLower next.parameter next.inside)
      let moved := FibreAt.moveAtValues first nextFibre
        (otherParameterAt left.parameter) (otherParameterAt next.parameter)
        (sameValue left.parameter) (sameValue next.parameter)
        (targetLower left.parameter left.inside) (targetLower next.parameter next.inside) move
      have bounded : ImageSmall budget otherParameterAt left next := fun time before after =>
        (congrArg₂ (fun first last : Canonical => normSq (first - last))
          (sameValue left.parameter).symm (sameValue time).symm).trans_lt (small time before after)
      .cons next mapped ordered bounded moved.val (atValues targetLower sameValue next nextFibre remaining)

/-- Pointwise parameter retagging retains the complete original target word. -/
public theorem atValues_targets
    (targetLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (otherParameterAt time))
    (sameValue : ∀ time, parameterAt time = otherParameterAt time)
    {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) :
    (atValues targetLower sameValue left first trace).targets = trace.targets := by
  induction trace with
  | nil => rfl
  | cons next _ _ _ _ _ inductionHypothesis => exact congrArg (List.cons next) inductionHypothesis

/-- Pointwise parameter retagging retains the original final Endpoint record. -/
public theorem atValues_endpoint
    (targetLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (otherParameterAt time))
    (sameValue : ∀ time, parameterAt time = otherParameterAt time)
    {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) :
    (atValues targetLower sameValue left first trace).endpoint = trace.endpoint := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ inductionHypothesis => exact inductionHypothesis

/-- Pointwise scalar retagging retains the complete original terminal point and fibre data. -/
public theorem atValues_terminal_data
    (targetLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (otherParameterAt time))
    (sameValue : ∀ time, parameterAt time = otherParameterAt time)
    {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) :
    let mapped := atValues targetLower sameValue left first trace
    (⟨otherParameterAt mapped.endpoint.parameter,
      targetLower mapped.endpoint.parameter mapped.endpoint.inside, mapped.lastFibre⟩ :
      (point : Canonical) × PSigma fun paid : lowerBound ≤ normSq point => FibreAt budget point paid) =
      ⟨parameterAt trace.endpoint.parameter,
        parameterLower trace.endpoint.parameter trace.endpoint.inside, trace.lastFibre⟩ := by
  induction trace with
  | nil left first =>
      change (⟨otherParameterAt left.parameter, targetLower left.parameter left.inside,
        FibreAt.atValue first (otherParameterAt left.parameter) (sameValue left.parameter)
          (targetLower left.parameter left.inside)⟩ :
        (point : Canonical) × PSigma fun paid : lowerBound ≤ normSq point => FibreAt budget point paid) = _
      exact FibreAt.atValue_packed_data first (otherParameterAt left.parameter)
        (sameValue left.parameter) (targetLower left.parameter left.inside)
  | cons _ _ _ _ _ _ inductionHypothesis => exact inductionHypothesis

/-- Pointwise parameter retagging retains every original forward matching value. -/
public theorem atValues_matching
    (targetLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (otherParameterAt time))
    (sameValue : ∀ time, parameterAt time = otherParameterAt time)
    {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) (index : Fin degree.value) :
    (atValues targetLower sameValue left first trace).matching.forward index = trace.matching.forward index := by
  induction trace generalizing index with
  | nil left first =>
      let mapped : Fibre budget otherParameterAt targetLower left :=
        FibreAt.atValue first (otherParameterAt left.parameter)
          (sameValue left.parameter) (targetLower left.parameter left.inside)
      exact (matching_nil (parameterAt := otherParameterAt) (parameterLower := targetLower)
        left mapped index).trans
          (matching_nil (parameterAt := parameterAt) (parameterLower := parameterLower) left first index).symm
  | @cons left first next nextFibre ordered small move remaining inductionHypothesis =>
      let mapped := FibreAt.atValue nextFibre (otherParameterAt next.parameter) (sameValue next.parameter)
        (targetLower next.parameter next.inside)
      let moved := FibreAt.moveAtValues first nextFibre
        (otherParameterAt left.parameter) (otherParameterAt next.parameter)
        (sameValue left.parameter) (sameValue next.parameter)
        (targetLower left.parameter left.inside) (targetLower next.parameter next.inside) move
      have bounded : ImageSmall budget otherParameterAt left next := fun time before after =>
        (congrArg₂ (fun first last : Canonical => normSq (first - last))
          (sameValue left.parameter).symm (sameValue time).symm).trans_lt (small time before after)
      have selected := (Move.matching_forward moved.val index).symm.trans
        ((congrArg (fun value : Fin.Bijection degree.value degree.value => value.forward index) moved.property).trans
          (Move.matching_forward move index))
      let mappedFirst : Fibre budget otherParameterAt targetLower left :=
        FibreAt.atValue first (otherParameterAt left.parameter)
          (sameValue left.parameter) (targetLower left.parameter left.inside)
      let tail := atValues targetLower sameValue next nextFibre remaining
      have mappedStep := matching_cons (parameterAt := otherParameterAt) (parameterLower := targetLower)
        (first := left) (fibre := mappedFirst) next mapped ordered bounded moved.val tail index
      have originalStep := matching_cons (parameterAt := parameterAt) (parameterLower := parameterLower)
        (first := left) (fibre := first) next nextFibre ordered small move remaining index
      exact mappedStep.trans ((congrArg tail.matching.forward selected).trans
        ((inductionHypothesis (move.targetIndex index)).trans originalStep.symm))

end Trace

end Purelib.RootIsolation.Power.Frame.Preparation.Budget
