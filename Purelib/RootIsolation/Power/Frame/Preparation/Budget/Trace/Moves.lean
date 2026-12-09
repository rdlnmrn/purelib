module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.RootIsolation.Power.Frame.Move.Linear

/-!
# Traces from retained move words

An original endpoint word, its stored fibres and its stored consecutive
moves are packed into the original Trace. The finite positions determine
both endpoints of each supplied move, including repeated endpoint values.
No root, fibre or local move is prepared by this operation.
-/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.RootIsolation.Power.Frame
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {lowerBound upperCeiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}

namespace TargetsBounded

/-- Read order and the original whole-image bound at a retained consecutive word position.

The structural proof follows the same target tail and bounded finite
index. Its two list occurrences are the original neighboring endpoints;
no word, search or independent variation estimate is introduced.
-/
public theorem consecutive (parameterAt : Fraction.Rational → Canonical) (ceiling : Fraction.Rational) :
    ∀ (left : Subdivision.Endpoint) (targets : List Subdivision.Endpoint),
      TargetsBounded parameterAt ceiling left targets → (index : Fin targets.length) →
      ((left :: targets)[index.castSucc.val]'index.castSucc.isLt).parameter ≤
        ((left :: targets)[index.succ.val]'index.succ.isLt).parameter ∧
      ∀ time, ((left :: targets)[index.castSucc.val]'index.castSucc.isLt).parameter ≤ time →
        time ≤ ((left :: targets)[index.succ.val]'index.succ.isLt).parameter →
        normSq (parameterAt ((left :: targets)[index.castSucc.val]'index.castSucc.isLt).parameter -
          parameterAt time) ≤ ceiling
  | _left, [], _bounded, index => Fin.elim0 index
  | _left, _next :: _remaining, bounded, ⟨0, _bound⟩ => ⟨bounded.1, bounded.2.1⟩
  | _left, next :: remaining, bounded, ⟨index + 1, bound⟩ =>
      consecutive parameterAt ceiling next remaining bounded.2.2 ⟨index, Nat.lt_of_succ_lt_succ bound⟩

end TargetsBounded

namespace Trace

namespace TargetFibres

/-- Materialize one positive-degree move on each actual retained consecutive fibre pair.

The supplied complete vector, same budget and original whole-image bounds
determine each move. Preparation follows the original head and tail order,
reading the existing source and target frames once per original edge.
-/
public def prepareMoves (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time))
    (ceiling : Fraction.Rational) (ceilingSmall : ceiling < budget.bound) :
    (left : Subdivision.Endpoint) → (targets : List Subdivision.Endpoint) →
    (nodes : TargetFibres budget parameterAt parameterLower (left :: targets)) →
    TargetsBounded parameterAt ceiling left targets →
      DependentVector fun index : Fin targets.length =>
        Move (Fibre.frame (nodes.get index.castSucc)) (Fibre.frame (nodes.get index.succ))
  | _left, [], .cons _first .nil, _bounded => .nil
  | left, next :: remaining, .cons first (.cons nextFibre entries), bounded =>
      have imageSmall : ImageSmall budget parameterAt left next := fun time firstTime timeNext =>
        (bounded.2.1 time firstTime timeNext).trans_lt ceilingSmall
      let move := Move.ofPositiveFrames
        (source := parameterAt left.parameter) (target := parameterAt next.parameter) (degree := degree)
        (Fibre.frame (endpoint := left) first) (Fibre.frame (endpoint := next) nextFibre)
        (Fibre.separated (endpoint := left) first) (fun index => by
          rewrite [Fibre.bound (endpoint := left) first index]
          exact imageSmall next.parameter bounded.1 (Fraction.Order.Basic.le_refl _))
      let moves := prepareMoves budget parameterAt parameterLower ceiling ceilingSmall next remaining
        (.cons nextFibre entries) bounded.2.2
      .cons move moves

/-- The final complete fibre in a nonempty retained vector is its same final bounded entry.

The displayed point and actual lower-bound proof travel with the whole
FibreAt value. Structural recursion reads only the original dependent
vector tails and never selects an endpoint from its coordinates.
-/
public theorem final_data (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time)) :
    ∀ (left : Subdivision.Endpoint) (targets : List Subdivision.Endpoint)
      (nodes : TargetFibres budget parameterAt parameterLower (left :: targets)),
      (⟨parameterAt (Subdivision.finalTarget left targets).parameter,
        parameterLower (Subdivision.finalTarget left targets).parameter (Subdivision.finalTarget left targets).inside,
        final budget parameterAt parameterLower left (nodes.get 0) (left :: targets) nodes⟩ :
        (parameter : Canonical) × PSigma fun paid : lowerBound ≤ normSq parameter => FibreAt budget parameter paid) =
      ⟨parameterAt ((left :: targets)[(Fin.last targets.length).val]'(Fin.last targets.length).isLt).parameter,
        parameterLower ((left :: targets)[(Fin.last targets.length).val]'(Fin.last targets.length).isLt).parameter
          ((left :: targets)[(Fin.last targets.length).val]'(Fin.last targets.length).isLt).inside,
        nodes.get (Fin.last targets.length)⟩ := by
  intro left targets
  induction targets generalizing left with
  | nil =>
      intro nodes
      cases nodes with
      | cons first rest =>
          cases rest
          rfl
  | cons next remaining inductionHypothesis =>
      intro nodes
      cases nodes with
      | cons first rest =>
          cases rest with
          | cons nextFibre entries => exact inductionHypothesis next (.cons nextFibre entries)

end TargetFibres

/-- Terminal endpoint transport preserves the complete actual point, bound and prepared fibre value.

Only the requested endpoint index changes along its equality. The same
original trace terminal value remains in the dependent numerical tuple.
-/
public theorem fibreAt_data (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time))
    {left : Subdivision.Endpoint} {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) (right : Subdivision.Endpoint)
    (same : trace.endpoint = right) :
    (⟨parameterAt right.parameter, parameterLower right.parameter right.inside, trace.fibreAt right same⟩ :
      (parameter : Canonical) × PSigma fun paid : lowerBound ≤ normSq parameter => FibreAt budget parameter paid) =
      ⟨parameterAt trace.endpoint.parameter, parameterLower trace.endpoint.parameter trace.endpoint.inside,
        trace.lastFibre⟩ := by
  cases same
  rfl

/-- Pack the same ordered endpoint, fibre and move caches into their original trace constructors.

The node vector includes the supplied initial endpoint. Each bounded move
joins its castSucc and succ node entries; structural recursion consumes the
same original vector tails. Ordering and whole-subedge ImageSmall are the
original Trace conditions, supplied at those exact occurrence positions.
-/
@[expose] public def ofMoves (budget : Budget lowerBound upperCeiling degree)
    (parameterAt : Fraction.Rational → Canonical)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time)) :
    (left : Subdivision.Endpoint) → (targets : List Subdivision.Endpoint) →
    (nodes : TargetFibres budget parameterAt parameterLower (left :: targets)) →
    (moves : DependentVector fun index : Fin targets.length =>
      Move (Fibre.frame (nodes.get index.castSucc)) (Fibre.frame (nodes.get index.succ))) →
    (ordered : ∀ index : Fin targets.length,
      ((left :: targets)[index.castSucc.val]'index.castSucc.isLt).parameter ≤
        ((left :: targets)[index.succ.val]'index.succ.isLt).parameter) →
    (small : ∀ index : Fin targets.length,
      ImageSmall budget parameterAt ((left :: targets)[index.castSucc.val]'index.castSucc.isLt)
        ((left :: targets)[index.succ.val]'index.succ.isLt)) →
      Trace budget parameterAt parameterLower left (nodes.get 0)
  | left, [], .cons first .nil, .nil, _ordered, _small => .nil left first
  | _left, next :: remaining, .cons _first (.cons nextFibre entries), .cons move moves, ordered, small =>
      .cons next nextFibre (ordered 0) (small 0) move
        (ofMoves budget parameterAt parameterLower next remaining (.cons nextFibre entries) moves
          (fun index => ordered index.succ) (fun index => small index.succ))

variable (budget : Budget lowerBound upperCeiling degree)
  (parameterAt : Fraction.Rational → Canonical)
  (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → lowerBound ≤ normSq (parameterAt time))

/-- Packing cached moves retains the exact supplied ordered targets and their multiplicities. -/
public theorem ofMoves_targets :
    (left : Subdivision.Endpoint) → (targets : List Subdivision.Endpoint) →
    (nodes : TargetFibres budget parameterAt parameterLower (left :: targets)) →
    (moves : DependentVector fun index : Fin targets.length =>
      Move (Fibre.frame (nodes.get index.castSucc)) (Fibre.frame (nodes.get index.succ))) →
    (ordered : ∀ index : Fin targets.length,
      ((left :: targets)[index.castSucc.val]'index.castSucc.isLt).parameter ≤
        ((left :: targets)[index.succ.val]'index.succ.isLt).parameter) →
    (small : ∀ index : Fin targets.length,
      ImageSmall budget parameterAt ((left :: targets)[index.castSucc.val]'index.castSucc.isLt)
        ((left :: targets)[index.succ.val]'index.succ.isLt)) →
    (ofMoves budget parameterAt parameterLower left targets nodes moves ordered small).targets = targets
  | _left, [], .cons _first .nil, .nil, _ordered, _small => rfl
  | _left, next :: remaining, .cons _first (.cons nextFibre entries), .cons _move moves, ordered, small =>
      congrArg (List.cons next)
        (ofMoves_targets next remaining (.cons nextFibre entries) moves
          (fun index => ordered index.succ) (fun index => small index.succ))

/-- The terminal endpoint of an original trace is the final entry of its same actual target word. -/
public theorem endpoint_eq_finalTarget {left : Subdivision.Endpoint}
    {first : Fibre budget parameterAt parameterLower left}
    (trace : Trace budget parameterAt parameterLower left first) :
    trace.endpoint = Subdivision.finalTarget left trace.targets := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ inductionHypothesis => exact inductionHypothesis

/-- Packing cached moves retains the final endpoint of the same supplied target word. -/
public theorem ofMoves_endpoint (left : Subdivision.Endpoint) (targets : List Subdivision.Endpoint)
    (nodes : TargetFibres budget parameterAt parameterLower (left :: targets))
    (moves : DependentVector fun index : Fin targets.length =>
      Move (Fibre.frame (nodes.get index.castSucc)) (Fibre.frame (nodes.get index.succ)))
    (ordered : ∀ index : Fin targets.length,
      ((left :: targets)[index.castSucc.val]'index.castSucc.isLt).parameter ≤
        ((left :: targets)[index.succ.val]'index.succ.isLt).parameter)
    (small : ∀ index : Fin targets.length,
      ImageSmall budget parameterAt ((left :: targets)[index.castSucc.val]'index.castSucc.isLt)
        ((left :: targets)[index.succ.val]'index.succ.isLt)) :
    (ofMoves budget parameterAt parameterLower left targets nodes moves ordered small).endpoint =
      Subdivision.finalTarget left targets :=
  (endpoint_eq_finalTarget budget parameterAt parameterLower _).trans
    (congrArg (Subdivision.finalTarget left)
      (ofMoves_targets budget parameterAt parameterLower left targets nodes moves ordered small))

/-- The packed trace retains the exact final fibre from its same complete node vector.

The original TargetFibres.final reads the complete saved vector, including
its initial entry. The endpoint equality transports the trace's terminal
fibre to that same original final parameter; the result is a typed equality
of the whole original fibre, not merely a scalar or heterogeneous equality.
-/
public theorem ofMoves_terminal :
    (left : Subdivision.Endpoint) → (targets : List Subdivision.Endpoint) →
    (nodes : TargetFibres budget parameterAt parameterLower (left :: targets)) →
    (moves : DependentVector fun index : Fin targets.length =>
      Move (Fibre.frame (nodes.get index.castSucc)) (Fibre.frame (nodes.get index.succ))) →
    (ordered : ∀ index : Fin targets.length,
      ((left :: targets)[index.castSucc.val]'index.castSucc.isLt).parameter ≤
        ((left :: targets)[index.succ.val]'index.succ.isLt).parameter) →
    (small : ∀ index : Fin targets.length,
      ImageSmall budget parameterAt ((left :: targets)[index.castSucc.val]'index.castSucc.isLt)
        ((left :: targets)[index.succ.val]'index.succ.isLt)) →
    (ofMoves budget parameterAt parameterLower left targets nodes moves ordered small).fibreAt
      (Subdivision.finalTarget left targets)
      (ofMoves_endpoint budget parameterAt parameterLower left targets nodes moves ordered small) =
        TargetFibres.final budget parameterAt parameterLower left (nodes.get 0) (left :: targets) nodes
  | _left, [], .cons _first .nil, .nil, _ordered, _small => rfl
  | _left, next :: remaining, .cons _first (.cons nextFibre entries), .cons _move moves, ordered, small =>
      ofMoves_terminal next remaining (.cons nextFibre entries) moves
        (fun index => ordered index.succ) (fun index => small index.succ)

/-- The packed trace applies the same retained move matchings in their original finite order.

The original matching_cons and matching_nil readbacks expose one node at
a time. The materialized word reads each stored move at its original
bounded position; no move classification or inverse is recomputed here.
-/
public theorem ofMoves_matching :
    (left : Subdivision.Endpoint) → (targets : List Subdivision.Endpoint) →
    (nodes : TargetFibres budget parameterAt parameterLower (left :: targets)) →
    (moves : DependentVector fun index : Fin targets.length =>
      Move (Fibre.frame (nodes.get index.castSucc)) (Fibre.frame (nodes.get index.succ))) →
    (ordered : ∀ index : Fin targets.length,
      ((left :: targets)[index.castSucc.val]'index.castSucc.isLt).parameter ≤
        ((left :: targets)[index.succ.val]'index.succ.isLt).parameter) →
    (small : ∀ index : Fin targets.length,
      ImageSmall budget parameterAt ((left :: targets)[index.castSucc.val]'index.castSucc.isLt)
        ((left :: targets)[index.succ.val]'index.succ.isLt)) → ∀ index,
    (ofMoves budget parameterAt parameterLower left targets nodes moves ordered small).matching.forward index =
      (Fin.Bijection.along id (List.ofFn (fun position => (moves.get position).matching))).forward index
  | left, [], .cons first .nil, .nil, _ordered, _small, index => by
      change (Trace.nil left first).matching.forward index = _
      rewrite [matching_nil, List.ofFn_zero]
      rfl
  | left, next :: remaining, .cons first (.cons nextFibre entries), .cons move moves, ordered, small, index => by
      let tail := ofMoves budget parameterAt parameterLower next remaining (.cons nextFibre entries) moves
        (fun index => ordered index.succ) (fun index => small index.succ)
      refine (matching_cons (parameterAt := parameterAt) (parameterLower := parameterLower)
        (first := left) (fibre := first) next nextFibre (ordered 0) (small 0) move tail index).trans ?_
      rewrite [OfFn.Basic.ofFn_succ]
      let word := List.ofFn (fun position => (moves.get position).matching)
      change tail.matching.forward (move.targetIndex index) =
        (Fin.Bijection.along id word).forward (move.matching.forward index)
      exact (ofMoves_matching next remaining (.cons nextFibre entries) moves
        (fun index => ordered index.succ) (fun index => small index.succ) (move.targetIndex index)).trans
          (congrArg (Fin.Bijection.along id word).forward (Move.matching_forward move index).symm)

end Trace

end Purelib.RootIsolation.Power.Frame.Preparation.Budget
