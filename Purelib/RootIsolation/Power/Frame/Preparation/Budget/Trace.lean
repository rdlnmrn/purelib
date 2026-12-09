module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Endpoints
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Init.Data.Nat.Log2
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.BitWidth
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Finite power-frame traces with scalar variation bounds

Dyadic subdivision pays the common prepared-root clearance on every actual
parameter image subedge. Each sampled fibre is materialized once, and the
consecutive local transports share those same retained prepared frames.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Rational
open Purelib.Riemann.Branches

variable {lowerBound upperCeiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
  {parameterAt : Fraction.Rational → Gaussian.Basic.Canonical}
  {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
    lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time)}

namespace Budget

/-- A sampled parameter with its original complete frame and its same materialized prepared root bank. -/
@[expose] def Fibre (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (endpoint : ClearSheetContinuation.Subdivision.Endpoint) : Type 1 :=
  FibreAt budget (parameterAt endpoint.parameter)
    (parameterLower endpoint.parameter endpoint.inside)

namespace Fibre

variable {budget : Budget lowerBound upperCeiling degree} {endpoint : ClearSheetContinuation.Subdivision.Endpoint}

/-- Read the original complete isolation frame retained at the actual sample parameter. -/
@[expose] def original (fibre : Fibre budget parameterAt parameterLower endpoint) :
    Frame.Realization (parameterAt endpoint.parameter) degree := fibre.1

/-- Read the same prepared root bank of the retained original sample frame. -/
@[expose] def prepared (fibre : Fibre budget parameterAt parameterLower endpoint) :
    RealizationAt budget (parameterAt endpoint.parameter)
      (parameterLower endpoint.parameter endpoint.inside) fibre.original.2.val := fibre.2.1

/-- Read the complete prepared sample frame without repeating isolation or preparation. -/
@[expose] def frame (fibre : Fibre budget parameterAt parameterLower endpoint) : Frame fibre.original.1 degree
    := fibre.2.2.val

/-- The cached sample frame is the complete frame of those same retained prepared root programs. -/
theorem frame_eq (fibre : Fibre budget parameterAt parameterLower endpoint) : fibre.frame =
    fibre.prepared.roots.toFrame := fibre.2.2.property

/-- The retained prepared sample frame has positively separated root boxes. -/
theorem separated (fibre : Fibre budget parameterAt parameterLower endpoint) : InitialSeparated fibre.frame := by
  rewrite [fibre.frame_eq]
  exact fibre.prepared.roots.toFrame_separated fibre.original.separated

/-- Every stored sample occurrence has the same original segment's common boundary clearance. -/
theorem bound (fibre : Fibre budget parameterAt parameterLower endpoint) (index : Fin degree.value) :
    (fibre.frame.owners index).2.initial.clearance.bound = budget.bound := by
  rewrite [fibre.frame_eq]
  exact fibre.prepared.root_bound index

/-- Prepare the supplied original frame at the same displayed parameter value.

The original endpoint frame and its labels are retained. Both scalar bounds
are the supplied path's pointwise readbacks; no endpoint isolation is repeated.
-/
@[expose] def ofOriginal (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (atLeastTwo : 2 ≤ degree.value) (endpoint : ClearSheetContinuation.Subdivision.Endpoint)
    (original : Frame.Realization (parameterAt endpoint.parameter) degree) :
    Fibre budget parameterAt parameterLower endpoint :=
  FibreAt.ofOriginal budget (parameterAt endpoint.parameter)
    (parameterLower endpoint.parameter endpoint.inside)
    (parameterUpper endpoint.parameter endpoint.inside) original atLeastTwo

/-- Preparing an original endpoint retains the identical supplied frame and labels. -/
theorem ofOriginal_original (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (atLeastTwo : 2 ≤ degree.value) (endpoint : ClearSheetContinuation.Subdivision.Endpoint)
    (original : Frame.Realization (parameterAt endpoint.parameter) degree) :
    (ofOriginal budget parameterAt parameterLower parameterUpper atLeastTwo endpoint original).original = original :=
  rfl

/-- Materialize one intermediate fibre at its actual retained parameter reading.

The parameter value is computed once before its original complete frame
and same common-radius preparation. The lower scalar bound proves that
this actual radicand is nonzero without a caller root or nonvanishing certificate.
-/
def ofEndpoint (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (atLeastTwo : 2 ≤ degree.value) (endpoint : ClearSheetContinuation.Subdivision.Endpoint) :
    Fibre budget parameterAt parameterLower endpoint :=
  let parameter := parameterAt endpoint.parameter
  have positive : 0 < Gaussian.Norm.Basic.normSq parameter :=
    budget.lower_positive.trans_le (budget.lower_eq.trans_le (parameterLower endpoint.parameter endpoint.inside))
  have nonzero : parameter ≠ 0 := fun zero =>
    (ne_of_gt positive) ((congrArg Gaussian.Norm.Basic.normSq zero).trans Gaussian.Norm.Basic.normSq_zero)
  let original := Frame.Realization.ofParameter nonzero degree atLeastTwo
  FibreAt.ofOriginal budget parameter (parameterLower endpoint.parameter endpoint.inside)
    (parameterUpper endpoint.parameter endpoint.inside) original atLeastTwo

/-- Reuse a supplied fibre at its exact parameter, constructing other sample fibres with the supplied builder. -/
def withEndpoint (endpoint : ClearSheetContinuation.Subdivision.Endpoint) (fibre : Fibre budget parameterAt
    parameterLower endpoint)
    (make : ∀ other, Fibre budget parameterAt parameterLower other) (other :
      ClearSheetContinuation.Subdivision.Endpoint) : Fibre budget parameterAt parameterLower other :=
  if same : other.parameter = endpoint.parameter then
    have endpoints : other = endpoint := by
      cases other
      cases endpoint
      dsimp only at same
      cases same
      rfl
    endpoints.symm ▸ fibre
  else make other

/-- The parameter-selected fibre builder returns the same retained fibre at its original endpoint. -/
theorem withEndpoint_self (endpoint : ClearSheetContinuation.Subdivision.Endpoint) (fibre : Fibre budget
    parameterAt parameterLower endpoint)
    (make : ∀ other, Fibre budget parameterAt parameterLower other) : withEndpoint endpoint fibre make
      endpoint = fibre := by
  unfold withEndpoint
  rw [dite_eq_left rfl]

end Fibre

/-- Every actual parameter value of one ordered subinterval lies within the retained move allowance. -/
@[expose] def ImageSmall (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (left right : ClearSheetContinuation.Subdivision.Endpoint) : Prop :=
  ∀ time, left.parameter ≤ time → time ≤ right.parameter →
    Gaussian.Norm.Basic.normSq (parameterAt left.parameter - parameterAt time) < budget.bound

/-- A finite ordered target list retains one common whole-subinterval image ceiling.

This proposition records the actual parameter function at each retained
left endpoint and every rational time before its next target. Ordered
occurrences, repeated endpoints and the unchanged tail are preserved.
-/
@[expose] def TargetsBounded (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (ceiling : Fraction.Rational) : ClearSheetContinuation.Subdivision.Endpoint →
      List ClearSheetContinuation.Subdivision.Endpoint → Prop
  | _, [] => True
  | first, next :: remaining => first.parameter ≤ next.parameter ∧
      (∀ time, first.parameter ≤ time → time ≤ next.parameter →
        Gaussian.Norm.Basic.normSq (parameterAt first.parameter - parameterAt time) ≤ ceiling) ∧
          TargetsBounded parameterAt ceiling next remaining

namespace TargetsBounded

/-- Consecutive-edge whole-image bounds certify the same original target list. -/
private theorem of_edges (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (ceiling : Fraction.Rational) (first : ClearSheetContinuation.Subdivision.Endpoint)
    (targets : List ClearSheetContinuation.Subdivision.Endpoint)
    (bounded : ∀ edge, edge ∈ ClearSheetContinuation.Subdivision.parameterEdgesFrom first targets →
      edge.left.parameter ≤ edge.right.parameter ∧
        ∀ time, edge.left.parameter ≤ time → time ≤ edge.right.parameter →
          Gaussian.Norm.Basic.normSq (parameterAt edge.left.parameter - parameterAt time) ≤ ceiling) :
    TargetsBounded parameterAt ceiling first targets := by
  induction targets generalizing first with
  | nil => trivial
  | cons next remaining ih =>
      have head := bounded ⟨first, next⟩ (List.Mem.head _)
      exact ⟨head.1, head.2, ih next (fun edge member => bounded edge (List.Mem.tail _ member))⟩

/-- The original dyadic targets pay a quadratic whole-parameter variation bound.

The existing consecutive-edge identity, interval order and exact quartered
displacement laws retain the original target order and multiplicity. No
new dyadic word or source reading is materialized by this proof.
-/
theorem dyadic (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      Gaussian.Norm.Basic.normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
    (depth : Nat) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) :
    TargetsBounded parameterAt
      (quarterRadius (coefficient * (left.parameter - right.parameter) ^ 2) depth)
      left (ClearSheetContinuation.Subdivision.dyadicTargets depth left right) := by
  apply of_edges parameterAt _ left _
  intro edge member
  have originalMember : edge ∈ ClearSheetContinuation.Subdivision.dyadicEdges depth left right :=
    Eq.mp (congrArg (fun edges => edge ∈ edges)
      (ClearSheetContinuation.Subdivision.parameterEdgesFrom_dyadicTargets depth left right)) member
  have between := ClearSheetContinuation.Subdivision.dyadicEdges_between depth left right ordered originalMember
  refine ⟨between.2.1, ?_⟩
  intro time firstTime timeLast
  have inside : 0 ≤ time ∧ time ≤ 1 :=
    ⟨edge.left.inside.1.trans firstTime, timeLast.trans edge.right.inside.2⟩
  have reading := variation edge.left.parameter time edge.left.inside inside
  have subinterval := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (edge.squared_displacement_le time firstTime timeLast) nonnegative
  have displacement := ClearSheetContinuation.Subdivision.dyadicEdges_displacement depth left right originalMember
  have scale : coefficient * quarterRadius ((left.parameter - right.parameter) ^ 2) depth =
      quarterRadius (coefficient * (left.parameter - right.parameter) ^ 2) depth :=
    (congrArg (fun value => coefficient * value) (quarterRadius_eq_mul_pow _ depth)).trans
      ((Fraction.Field.mul_assoc _ _ _).symm.trans (quarterRadius_eq_mul_pow _ depth).symm)
  exact (reading.trans subinterval).trans_eq
    ((congrArg (fun value => coefficient * value) displacement).trans scale)

end TargetsBounded

set_option genInjectivity false in
/-- A finite chain of actual sample frames, whole-subedge budgets and retained local matching rows.

The next fibre in each node is the same nominal object used by its local
transport and by the remaining chain. Thus neighbouring transports reuse
the materialized intermediate fibre rather than rebuilding it.
-/
inductive Trace (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time)) :
    (endpoint : ClearSheetContinuation.Subdivision.Endpoint) → Fibre budget parameterAt parameterLower endpoint → Type 1
  /-- The empty trace retains its same current fibre as the terminal fibre. -/
  | nil (endpoint) (fibre : Fibre budget parameterAt parameterLower endpoint) : Trace budget parameterAt
    parameterLower endpoint fibre
  /-- One actual subedge transport followed by a trace from its same retained target fibre. -/
  | cons {endpoint} {fibre : Fibre budget parameterAt parameterLower endpoint}
      (next : ClearSheetContinuation.Subdivision.Endpoint) (nextFibre : Fibre budget parameterAt parameterLower next)
      (ordered : endpoint.parameter ≤ next.parameter) (imageSmall : ImageSmall budget parameterAt endpoint next)
      (move : Move fibre.frame nextFibre.frame) (remaining : Trace budget parameterAt parameterLower next
        nextFibre) : Trace budget parameterAt parameterLower endpoint fibre

constructive_injectivity Trace

namespace Trace

variable {budget : Budget lowerBound upperCeiling degree}

/-- Read the actual terminal sample of the retained finite chain. -/
@[expose] def endpoint {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget parameterAt
    parameterLower first} :
    Trace budget parameterAt parameterLower first fibre → ClearSheetContinuation.Subdivision.Endpoint
  | .nil last _ => last
  | .cons _ _ _ _ _ remaining => remaining.endpoint

/-- Read the same materialized terminal fibre retained by the finite chain. -/
@[expose] def lastFibre {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget
    parameterAt parameterLower first}
    (trace : Trace budget parameterAt parameterLower first fibre) : Fibre budget parameterAt parameterLower
      trace.endpoint :=
  match trace with
  | .nil _ last => last
  | .cons _ _ _ _ _ remaining => remaining.lastFibre

/-- Read the retained terminal fibre at the same explicitly identified requested endpoint. -/
@[expose] def fibreAt {left : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget parameterAt
    parameterLower left}
    (trace : Trace budget parameterAt parameterLower left source) (right : ClearSheetContinuation.Subdivision.Endpoint)
    (same : trace.endpoint = right) : Fibre budget parameterAt parameterLower right := same ▸ trace.lastFibre

/-- Transport an exact terminal-fibre identity along equality of its retained endpoint. -/
theorem fibreAt_eq_of_endpoint {left : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget
    parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left source) (make : ∀ endpoint, Fibre budget parameterAt
      parameterLower endpoint)
    (middle right : ClearSheetContinuation.Subdivision.Endpoint) (same : trace.endpoint = middle)
    (sameRight : middle = right) (agreement : trace.fibreAt middle same = make middle) :
    trace.fibreAt right (same.trans sameRight) = make right := by
  cases sameRight
  exact agreement

/-- Read the ordered target samples of the retained finite chain. -/
@[expose] def targets {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget parameterAt
    parameterLower first} :
    Trace budget parameterAt parameterLower first fibre → List ClearSheetContinuation.Subdivision.Endpoint
  | .nil _ _ => []
  | .cons next _ _ _ _ remaining => next :: remaining.targets

/-- Compose the actual stored consecutive matchings into one finite endpoint bijection. -/
def matching {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget parameterAt
    parameterLower first} :
    Trace budget parameterAt parameterLower first fibre → Fin.Bijection degree.value degree.value
  | .nil _ _ => Fin.Bijection.identity degree.value
  | .cons _ _ _ _ move remaining => Fin.Bijection.comp remaining.matching move.matching

/-- The empty actual trace keeps every original sheet index. -/
theorem matching_nil (first : ClearSheetContinuation.Subdivision.Endpoint) (fibre : Fibre budget parameterAt
    parameterLower first)
    (sheet : Fin degree.value) : (Trace.nil first fibre).matching.forward sheet = sheet := by rfl

/-- One actual retained node transports its selected original label into the same tail's complete matching. -/
theorem matching_cons {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget parameterAt
    parameterLower first}
    (next : ClearSheetContinuation.Subdivision.Endpoint) (nextFibre : Fibre budget parameterAt parameterLower next)
    (ordered : first.parameter ≤ next.parameter) (imageSmall : ImageSmall budget parameterAt first next)
    (move : Move fibre.frame nextFibre.frame) (remaining : Trace budget parameterAt parameterLower next
      nextFibre) (sheet : Fin degree.value) :
    (Trace.cons next nextFibre ordered imageSmall move remaining).matching.forward sheet =
      remaining.matching.forward (move.targetIndex sheet) := by rfl

/-- Count the actual retained continuation nodes without materializing a second endpoint list. -/
@[expose] def length {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget parameterAt
    parameterLower first} :
    Trace budget parameterAt parameterLower first fibre → Nat
  | .nil _ _ => 0
  | .cons _ _ _ _ _ remaining => remaining.length + 1

/-- The original node count is the length of the same retained ordered sample word. -/
theorem length_eq_targets_length {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget
    parameterAt parameterLower first}
    (trace : Trace budget parameterAt parameterLower first fibre) : trace.length = trace.targets.length := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

/-- Read the binary logarithm of the original continuation-node count.

This operation reads the actual retained trace without another numerical
budget search. On the automatic dyadic construction it recovers the
selected subdivision depth; arbitrary traces retain their own binary
length reading.
-/
@[expose] def binaryDepth {first : ClearSheetContinuation.Subdivision.Endpoint} {fibre : Fibre budget
    parameterAt parameterLower first}
    (trace : Trace budget parameterAt parameterLower first fibre) : Nat := Nat.log2 trace.length

/-- Stored prepared fibres at the original bounded occurrences of one target word.

Each entry belongs to the exact retained target endpoint at its original
finite index. The dependent vector stores values rather than a point maker.
-/
@[expose] def TargetFibres (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (targets : List ClearSheetContinuation.Subdivision.Endpoint) :=
  Vector.DependentVector (fun index : Fin targets.length =>
    Fibre budget parameterAt parameterLower (targets[index.val]'index.isLt))

namespace TargetFibres

/-- Materialize one original target fibre per retained list occurrence.

The list head is passed directly to the supplied maker. Structural recursion
stores the original list tail without bounded-index lookup or endpoint search.
-/
@[expose] def ofFn (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time)) :
    (targets : List ClearSheetContinuation.Subdivision.Endpoint) →
    (make : ∀ endpoint, Fibre budget parameterAt parameterLower endpoint) →
      TargetFibres budget parameterAt parameterLower targets
  | [], _make => .nil
  | next :: remaining, make =>
      let nextFibre := make next
      let entries := ofFn budget parameterAt parameterLower remaining make
      .cons nextFibre entries

/-- A stored target fibre is the original maker's value at that same bounded occurrence.

The proof follows the retained list and dependent-vector spine together.
It compares one entry at a time, without identifying whole maker functions.
-/
theorem ofFn_get (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time)) :
    (targets : List ClearSheetContinuation.Subdivision.Endpoint) →
    (make : ∀ endpoint, Fibre budget parameterAt parameterLower endpoint) →
    (index : Fin targets.length) →
    Vector.DependentVector.get (ofFn budget parameterAt parameterLower targets make) index =
      make (targets[index.val]'index.isLt)
  | [], _make, index => Fin.elim0 index
  | _next :: _remaining, _make, ⟨0, _bound⟩ => rfl
  | _next :: remaining, make, ⟨index + 1, bound⟩ =>
      ofFn_get budget parameterAt parameterLower remaining make
        ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read the terminal fibre from the same retained target vector.

The empty word keeps the supplied source. Each nonempty step reads the
stored head and passes the actual successor-family vector tail onward.
-/
@[expose] def final (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time)) :
    (first : ClearSheetContinuation.Subdivision.Endpoint) →
    Fibre budget parameterAt parameterLower first →
    (targets : List ClearSheetContinuation.Subdivision.Endpoint) →
    TargetFibres budget parameterAt parameterLower targets →
    Fibre budget parameterAt parameterLower
      (ClearSheetContinuation.Subdivision.finalTarget first targets)
  | _first, fibre, [], .nil => fibre
  | _first, _fibre, next :: remaining, .cons nextFibre entries =>
      final budget parameterAt parameterLower next nextFibre remaining entries

/-- The final entry of a nonempty materialized word is its original maker's final value.

Only the same dependent-vector spine is traversed. This pointwise readback
requires no equality between maker functions or sampled root programs.
-/
theorem final_ofFn (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time)) :
    (first : ClearSheetContinuation.Subdivision.Endpoint) →
    (fibre : Fibre budget parameterAt parameterLower first) →
    (targets : List ClearSheetContinuation.Subdivision.Endpoint) →
    (make : ∀ endpoint, Fibre budget parameterAt parameterLower endpoint) → targets ≠ [] →
    final budget parameterAt parameterLower first fibre targets
      (ofFn budget parameterAt parameterLower targets make) =
      make (ClearSheetContinuation.Subdivision.finalTarget first targets)
  | _first, _fibre, [], _make, nonempty => False.elim (nonempty rfl)
  | _first, _fibre, [_next], _make, _nonempty => rfl
  | _first, _fibre, next :: after :: remaining, make, _nonempty =>
      final_ofFn budget parameterAt parameterLower next (make next) (after :: remaining) make
        (by intro empty; cases empty)

end TargetFibres

/-- Build every consecutive transport from one ordered word's retained prepared fibres.

The supplied source is retained. Each target value is read from the stored
vector head before its original frame move, then passed unchanged with the
same vector tail into the recursive construction. The common ceiling pays
every point of each original subedge image. No point maker is invoked.
-/
def ofTargets (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (atLeastTwo : 2 ≤ degree.value)
    (ceiling : Fraction.Rational) (ceilingSmall : ceiling < budget.bound) :
    (first : ClearSheetContinuation.Subdivision.Endpoint) →
    (fibre : Fibre budget parameterAt parameterLower first) →
    (targets : List ClearSheetContinuation.Subdivision.Endpoint) →
    TargetFibres budget parameterAt parameterLower targets →
    TargetsBounded parameterAt ceiling first targets → Trace budget parameterAt parameterLower first fibre
  | first, fibre, [], .nil, _bounded => .nil first fibre
  | first, fibre, next :: remaining, .cons nextFibre entries, bounded =>
      have imageSmall : ImageSmall budget parameterAt first next := fun time firstTime timeNext =>
        (bounded.2.1 time firstTime timeNext).trans_lt ceilingSmall
      let move := Move.ofFrames atLeastTwo fibre.frame nextFibre.frame fibre.separated (fun index => by
        rewrite [fibre.bound index]
        exact imageSmall next.parameter bounded.1 (le_refl _))
      .cons next nextFibre bounded.1 imageSmall move
        (ofTargets budget parameterAt parameterLower atLeastTwo ceiling ceilingSmall next nextFibre
          remaining entries bounded.2.2)

/-- The saved-fibre tracer retains exactly the supplied sample order and multiplicities. -/
theorem ofTargets_targets (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (atLeastTwo : 2 ≤ degree.value)
    (ceiling : Fraction.Rational) (ceilingSmall : ceiling < budget.bound) :
    (first : ClearSheetContinuation.Subdivision.Endpoint) →
    (fibre : Fibre budget parameterAt parameterLower first) →
    (targets : List ClearSheetContinuation.Subdivision.Endpoint) →
    (entries : TargetFibres budget parameterAt parameterLower targets) →
    (bounded : TargetsBounded parameterAt ceiling first targets) →
    (ofTargets budget parameterAt parameterLower atLeastTwo ceiling ceilingSmall first fibre targets
      entries bounded).targets = targets
  | _first, _fibre, [], .nil, _bounded => rfl
  | _first, _fibre, next :: remaining, .cons nextFibre entries, bounded =>
      congrArg (List.cons next)
        (ofTargets_targets budget parameterAt parameterLower atLeastTwo ceiling ceilingSmall next nextFibre
          remaining entries bounded.2.2)

/-- The saved-fibre tracer ends at the exact original list's terminal parameter. -/
theorem ofTargets_endpoint (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (atLeastTwo : 2 ≤ degree.value)
    (ceiling : Fraction.Rational) (ceilingSmall : ceiling < budget.bound) :
    (first : ClearSheetContinuation.Subdivision.Endpoint) →
    (fibre : Fibre budget parameterAt parameterLower first) →
    (targets : List ClearSheetContinuation.Subdivision.Endpoint) →
    (entries : TargetFibres budget parameterAt parameterLower targets) →
    (bounded : TargetsBounded parameterAt ceiling first targets) →
    (ofTargets budget parameterAt parameterLower atLeastTwo ceiling ceilingSmall first fibre targets
      entries bounded).endpoint = ClearSheetContinuation.Subdivision.finalTarget first targets
  | _first, _fibre, [], .nil, _bounded => rfl
  | _first, _fibre, next :: remaining, .cons nextFibre entries, bounded =>
      ofTargets_endpoint budget parameterAt parameterLower atLeastTwo ceiling ceilingSmall next nextFibre
        remaining entries bounded.2.2

/-- The trace's terminal fibre is the same final value of its retained target vector.

This includes the empty word, whose final value is the supplied source.
No total endpoint maker or reclassification is needed for the readback.
-/
theorem ofTargets_terminal (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (atLeastTwo : 2 ≤ degree.value)
    (ceiling : Fraction.Rational) (ceilingSmall : ceiling < budget.bound) :
    (first : ClearSheetContinuation.Subdivision.Endpoint) →
    (fibre : Fibre budget parameterAt parameterLower first) →
    (targets : List ClearSheetContinuation.Subdivision.Endpoint) →
    (entries : TargetFibres budget parameterAt parameterLower targets) →
    (bounded : TargetsBounded parameterAt ceiling first targets) →
    (ofTargets budget parameterAt parameterLower atLeastTwo ceiling ceilingSmall first fibre targets
      entries bounded).fibreAt
      (ClearSheetContinuation.Subdivision.finalTarget first targets)
      (ofTargets_endpoint budget parameterAt parameterLower atLeastTwo ceiling ceilingSmall first fibre
        targets entries bounded) = TargetFibres.final budget parameterAt parameterLower first fibre targets entries
  | _first, _fibre, [], .nil, _bounded => rfl
  | _first, _fibre, _next :: remaining, .cons nextFibre entries, bounded =>
      ofTargets_terminal budget parameterAt parameterLower atLeastTwo ceiling ceilingSmall _ nextFibre
        remaining entries bounded.2.2

end Trace

/-- Choose one finite dyadic depth from an actual quadratic variation coefficient and common clearance. -/
@[expose] def depth (budget : Budget lowerBound upperCeiling degree) (coefficient : Fraction.Rational)
    (left right : ClearSheetContinuation.Subdivision.Endpoint) : Nat :=
  Geometric.Search.firstQuarterBelow (coefficient * (left.parameter - right.parameter) ^ 2) 0 budget.bound

/-- The selected depth pays the same common clearance for a nonnegative variation coefficient. -/
theorem depth_small (budget : Budget lowerBound upperCeiling degree) (coefficient : Fraction.Rational)
    (nonnegative : 0 ≤ coefficient) (left right : ClearSheetContinuation.Subdivision.Endpoint) :
    quarterRadius (coefficient * (left.parameter - right.parameter) ^ 2)
      (budget.depth coefficient left right) < budget.bound :=
  Geometric.Search.firstQuarterBelow_accurate _
    (Fraction.Order.Arithmetic.mul_nonneg_direct nonnegative
      (Fraction.Order.Arithmetic.sq_nonneg_direct (left.parameter - right.parameter)))
    0 budget.bound budget.bound_positive

/-- Every larger common depth keeps the same original quadratic variation payment below the stored bound. -/
private theorem depth_max_small (budget : Budget lowerBound upperCeiling degree) (coefficient : Fraction.Rational)
    (nonnegative : 0 ≤ coefficient) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (minimumDepth : Nat) :
    quarterRadius (coefficient * (left.parameter - right.parameter) ^ 2)
      (Nat.max minimumDepth (budget.depth coefficient left right)) < budget.bound :=
  (quarterRadius_antitone
    (Fraction.Order.Arithmetic.mul_nonneg_direct nonnegative
      (Fraction.Order.Arithmetic.sq_nonneg_direct (left.parameter - right.parameter)))
    (Nat.Order.le_max_right minimumDepth (budget.depth coefficient left right))).trans_lt
      (budget.depth_small coefficient nonnegative left right)

/-- Construct the original finite trace along an actual quadratically bounded parameter program.

The retained source is used unchanged. The maximum of the supplied minimum
and the original variation depth is chosen before materializing dyadic
targets. All target fibres are materialized once before the move fold,
which passes each stored next fibre unchanged into the tail. The default
minimum zero preserves the original polynomial sampling word.
-/
def traceOfQuadratic (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      Gaussian.Norm.Basic.normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget parameterAt parameterLower left)
    (make : ∀ endpoint, Fibre budget parameterAt parameterLower endpoint :=
      Fibre.ofEndpoint budget parameterAt parameterLower parameterUpper atLeastTwo)
    (minimumDepth : Nat := 0) :
    Trace budget parameterAt parameterLower left source :=
  let depth := Nat.max minimumDepth (budget.depth coefficient left right)
  let ceiling := quarterRadius (coefficient * (left.parameter - right.parameter) ^ 2) depth
  let targets := ClearSheetContinuation.Subdivision.dyadicTargets depth left right
  let entries : Trace.TargetFibres budget parameterAt parameterLower targets :=
    Trace.TargetFibres.ofFn budget parameterAt parameterLower targets make
  Trace.ofTargets budget parameterAt parameterLower atLeastTwo ceiling
    (depth_max_small budget coefficient nonnegative left right minimumDepth) left source targets entries
    (TargetsBounded.dyadic parameterAt coefficient nonnegative variation depth left right ordered)

/-- The automatic quadratic trace ends at the same requested unit parameter. -/
theorem traceOfQuadratic_endpoint (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      Gaussian.Norm.Basic.normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget parameterAt parameterLower left)
    (make : ∀ endpoint, Fibre budget parameterAt parameterLower endpoint :=
      Fibre.ofEndpoint budget parameterAt parameterLower parameterUpper atLeastTwo)
    (minimumDepth : Nat := 0) :
    (budget.traceOfQuadratic parameterAt parameterLower parameterUpper coefficient nonnegative variation
      atLeastTwo left right ordered source make minimumDepth).endpoint = right :=
  (Trace.ofTargets_endpoint budget parameterAt parameterLower atLeastTwo _
    (depth_max_small budget coefficient nonnegative left right minimumDepth) left source _ _ _).trans
      (ClearSheetContinuation.Subdivision.dyadicTargets_finalTarget _ left right)

/-- The automatic quadratic trace retains the original ordered dyadic target word. -/
theorem traceOfQuadratic_targets (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      Gaussian.Norm.Basic.normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget parameterAt parameterLower left)
    (make : ∀ endpoint, Fibre budget parameterAt parameterLower endpoint :=
      Fibre.ofEndpoint budget parameterAt parameterLower parameterUpper atLeastTwo)
    (minimumDepth : Nat := 0) :
    (budget.traceOfQuadratic parameterAt parameterLower parameterUpper coefficient nonnegative variation
      atLeastTwo left right ordered source make minimumDepth).targets =
      ClearSheetContinuation.Subdivision.dyadicTargets
        (Nat.max minimumDepth (budget.depth coefficient left right)) left right :=
  Trace.ofTargets_targets budget parameterAt parameterLower atLeastTwo _
    (depth_max_small budget coefficient nonnegative left right minimumDepth) left source _ _ _

/-- The automatic quadratic trace has one retained node for every original dyadic target. -/
theorem traceOfQuadratic_length (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      Gaussian.Norm.Basic.normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget parameterAt parameterLower left)
    (make : ∀ endpoint, Fibre budget parameterAt parameterLower endpoint :=
      Fibre.ofEndpoint budget parameterAt parameterLower parameterUpper atLeastTwo)
    (minimumDepth : Nat := 0) :
    (budget.traceOfQuadratic parameterAt parameterLower parameterUpper coefficient nonnegative variation
      atLeastTwo left right ordered source make minimumDepth).length =
      2 ^ Nat.max minimumDepth (budget.depth coefficient left right) :=
  (Trace.length_eq_targets_length _).trans
    ((congrArg List.length (budget.traceOfQuadratic_targets parameterAt parameterLower parameterUpper
      coefficient nonnegative variation
      atLeastTwo left right ordered source make minimumDepth)).trans
        (ClearSheetContinuation.Subdivision.dyadicTargets_length _ left right))

/-- The automatic quadratic trace's actual node count recovers its same selected depth. -/
theorem traceOfQuadratic_binaryDepth (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      Gaussian.Norm.Basic.normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget parameterAt parameterLower left)
    (make : ∀ endpoint, Fibre budget parameterAt parameterLower endpoint :=
      Fibre.ofEndpoint budget parameterAt parameterLower parameterUpper atLeastTwo)
    (minimumDepth : Nat := 0) :
    (budget.traceOfQuadratic parameterAt parameterLower parameterUpper coefficient nonnegative variation
      atLeastTwo left right ordered source make minimumDepth).binaryDepth =
      Nat.max minimumDepth (budget.depth coefficient left right) :=
  (congrArg Nat.log2 (budget.traceOfQuadratic_length parameterAt parameterLower parameterUpper coefficient
    nonnegative variation
      atLeastTwo left right ordered source make minimumDepth)).trans
        (Nat.BitWidth.log2_two_pow _)

/-- The automatic quadratic trace retains the builder's exact supplied terminal fibre. -/
theorem traceOfQuadratic_terminal (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Gaussian.Basic.Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      lowerBound ≤ Gaussian.Norm.Basic.normSq (parameterAt time))
    (parameterUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (parameterAt time) ≤ budget.upper)
    (coefficient : Fraction.Rational) (nonnegative : 0 ≤ coefficient)
    (variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      Gaussian.Norm.Basic.normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2)
    (atLeastTwo : 2 ≤ degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (ordered : left.parameter ≤ right.parameter) (source : Fibre budget parameterAt parameterLower left)
    (make : ∀ endpoint, Fibre budget parameterAt parameterLower endpoint :=
      Fibre.ofEndpoint budget parameterAt parameterLower parameterUpper atLeastTwo)
    (minimumDepth : Nat := 0) :
    (budget.traceOfQuadratic parameterAt parameterLower parameterUpper coefficient nonnegative variation
      atLeastTwo left right ordered source make minimumDepth).fibreAt right
      (budget.traceOfQuadratic_endpoint parameterAt parameterLower parameterUpper coefficient nonnegative variation
      atLeastTwo left right ordered source make minimumDepth) = make right := by
  have nonempty :
      ClearSheetContinuation.Subdivision.dyadicTargets
        (Nat.max minimumDepth (budget.depth coefficient left right)) left right ≠ [] := by
    intro empty
    have length := ClearSheetContinuation.Subdivision.dyadicTargets_length
      (Nat.max minimumDepth (budget.depth coefficient left right)) left right
    rewrite [empty] at length
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))).symm length
  let targets := ClearSheetContinuation.Subdivision.dyadicTargets
    (Nat.max minimumDepth (budget.depth coefficient left right)) left right
  let entries : Trace.TargetFibres budget parameterAt parameterLower targets :=
    Trace.TargetFibres.ofFn budget parameterAt parameterLower targets make
  have terminal := (Trace.ofTargets_terminal budget parameterAt parameterLower atLeastTwo _
    (depth_max_small budget coefficient nonnegative left right minimumDepth) left source targets entries
    (TargetsBounded.dyadic parameterAt coefficient nonnegative variation
      (Nat.max minimumDepth (budget.depth coefficient left right)) left right ordered)).trans
        (Trace.TargetFibres.final_ofFn budget parameterAt parameterLower left source targets make nonempty)
  have endpoint := ClearSheetContinuation.Subdivision.dyadicTargets_finalTarget
    (Nat.max minimumDepth (budget.depth coefficient left right)) left right
  exact Trace.fibreAt_eq_of_endpoint _ make _ right _ endpoint terminal

end Budget

end Purelib.RootIsolation.Power.Frame.Preparation

end
