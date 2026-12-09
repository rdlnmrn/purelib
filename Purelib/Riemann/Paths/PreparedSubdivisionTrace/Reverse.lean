module

public import Purelib.Riemann.Paths.PreparedSubdivisionTrace
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Subtype
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.PreparedSheetContinuation
import Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance

/-! # Reverse operations on a retained prepared subdivision

The forward path and its reverse operations share each original source
and target handoff. The target handoff transports the retained prepared
owner and supplies the exact factory equality to the original trace.
-/

public section

namespace Purelib.Riemann.Paths.PreparedSubdivisionTrace.PreparedTraceBudget

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Riemann.Paths
open Purelib.Riemann.Paths.OwnerTracePath (OwnerPath OwnerLink)
open Purelib.Riemann.Paths.OwnerTraceReadings (Owner OwnerJoin OwnerTail)
open Purelib.Riemann.Branches
open PreparedSheetContinuation (Endpoint StepRequest CachedSource Subdivision advance prepared transported)
open Purelib.RootIsolation.SquareRoot.Preparation
open Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance (reservedTransport)

variable {polynomial : CoefficientPolynomial} {ambient : Box}
    {start finish : Canonical} {segment : ClearSegment polynomial ambient start finish}
    {left right : Endpoint}

set_option genInjectivity false in
/-- The actual transported and retained owners and the whole original target handoff. -/
structure TargetHandoff {parameter : Canonical} (owner : Owner parameter) (reserve : Rational) : Type where
  /-- The transported owner matching the supplied owner. -/
  moved : Owner parameter
  /-- The transported owner equals the supplied owner. -/
  moved_eq : moved = owner
  /-- The reserve-retained owner matching the canonical retention factory. -/
  retained : Owner parameter
  /-- The retained owner equals the canonical reserve-retained owner. -/
  retained_eq : retained = PreparedSheetContinuation.retainedAtReserve owner reserve
  /-- The stationary join connecting the transported and retained owners. -/
  join : OwnerJoin moved retained
  /-- The join equals the canonical retained-trace join heterogeneously. -/
  join_heq : HEq join (Handoff.Trace.retainedTraceJoin owner reserve)

/-- The canonical target handoff, used to certify the entire forward path. -/
private def TargetHandoff.original {parameter : Canonical} (owner : Owner parameter) (reserve : Rational) :
    TargetHandoff owner reserve :=
  ⟨owner, rfl, PreparedSheetContinuation.retainedAtReserve owner reserve, rfl,
    Handoff.Trace.retainedTraceJoin owner reserve, HEq.rfl⟩

/-- The cached target data retains the original owners and the original complete join. -/
private theorem TargetHandoff.eq_original {parameter : Canonical} {owner : Owner parameter} {reserve : Rational}
    (target : TargetHandoff owner reserve) : target = TargetHandoff.original owner reserve := by
  rcases target with ⟨moved, movedEq, retained, retainedEq, join, joinEq⟩
  subst moved
  subst retained
  cases eq_of_heq joinEq
  rfl

/-- The actual target handoff has the common lower target of the original stationary join. -/
private theorem TargetHandoff.lower_eq {parameter : Canonical} {owner : Owner parameter} {reserve : Rational}
    (target : TargetHandoff owner reserve) :
    target.join.leftTail.lower = target.join.rightTail.lower := by
  rw [target.eq_original]
  exact Handoff.Trace.retainedTraceJoin_lower_eq owner reserve

/-- Use the exact already retained owner in the original reserve join. -/
private def joinRetained {parameter : Canonical} (moved retained : Owner parameter) (reserve : Rational)
    (same : PreparedSheetContinuation.retainedAtReserve moved reserve = retained) : OwnerJoin moved retained := by
  by_cases enough : reserve ≤ moved.track.initial.clearance.bound
  · exact cast (congrArg (OwnerJoin moved) (
      (PreparedSheetContinuation.retainedAtReserve_eq_self moved reserve enough).symm.trans same))
      (OwnerJoin.reflexive moved)
  · exact OwnerJoin.acquire moved retained (by
      rw [← same]
      exact PreparedSheetContinuation.retainedAtReserveRootEquivalent moved reserve)

/-- Reindexing a retained value preserves it heterogeneously. -/
private theorem mpr_heq {α β : Type} (equal : α = β) (value : β) : HEq (equal.mpr value) value := by
  cases equal
  rfl

attribute [local irreducible] PreparedSheetContinuation.retainedAtReserve in
/-- The cached reserve join is the literal original join after exact owner transport. -/
private theorem joinRetained_heq {parameter : Canonical} (moved retained : Owner parameter) (reserve : Rational)
    (same : PreparedSheetContinuation.retainedAtReserve moved reserve = retained) :
    HEq (joinRetained moved retained reserve same) (Handoff.Trace.retainedTraceJoin moved reserve) := by
  cases same
  apply heq_of_eq
  unfold joinRetained Handoff.Trace.retainedTraceJoin
  by_cases enough : reserve ≤ moved.track.initial.clearance.bound
  · rw [dite_eq_left enough, dite_eq_left enough]
    exact eq_of_heq ((cast_heq _ _).trans (mpr_heq _ (OwnerJoin.reflexive moved)).symm)
  · rw [dite_eq_right enough, dite_eq_right enough]
    rfl

/-- Use the supplied transported owner and supplied retained owner to build the original synchronized join. -/
def TargetHandoff.ofOwners {parameter : Canonical} {owner : Owner parameter} (reserve : Rational)
    (moved : {value : Owner parameter // value = owner})
    (retained : {value : Owner parameter // value = PreparedSheetContinuation.retainedAtReserve owner reserve}) :
    TargetHandoff owner reserve := by
  have retainedEq : PreparedSheetContinuation.retainedAtReserve moved.val reserve = retained.val :=
    (congrArg (fun value => PreparedSheetContinuation.retainedAtReserve value reserve) moved.property).trans
      retained.property.symm
  let join := joinRetained moved.val retained.val reserve retainedEq
  refine ⟨moved.val, moved.property, retained.val, retained.property, join, ?_⟩
  exact (joinRetained_heq moved.val retained.val reserve retainedEq).trans
    (by
      have same := moved.property
      generalize moved.val = actual at same ⊢
      cases same
      rfl)

/-- Transport the exact prepared owner stored in the original accepted step. -/
def moveCached (within : segment.WithinAmbient) (current : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt current.parameter))) (request : StepRequest)
    (cached : CachedSource segment current owner request)
    (safe : ClearSheetContinuation.variationBound segment current.parameter request.endpoint.parameter <
      (prepared segment current owner request).track.initial.clearance.bound) :
    {moved : Owner (polynomial.eval (segment.pointAt request.endpoint.parameter)) //
      moved = transported segment within current owner request safe} := by
  have cachedSafe : ClearSheetContinuation.variationBound segment current.parameter request.endpoint.parameter <
      cached.preparedOwner.track.initial.clearance.bound := by
    rw [cached.preparedOwner_eq]
    exact safe
  let moved := reservedTransport cached.preparedOwner
    (segment.pointAt_eval_ne_zero request.endpoint.parameter request.endpoint.inside)
    ((ClearSheetContinuation.evaluation_variation_le segment within current.parameter request.endpoint.parameter
      current.inside request.endpoint.inside).trans_lt cachedSafe)
    (PreparedSheetContinuation.transportReserve segment current request)
  refine ⟨moved, ?_⟩
  dsimp only [moved, transported]
  have source := cached.preparedOwner_eq
  cases cached
  dsimp at source ⊢
  cases source
  rfl

/-- The original forward path with reverse operations on its exact ordered links. -/
private def PathPair (budget : PreparedTraceBudget segment left right)
    {within : segment.WithinAmbient} {current : Endpoint}
    {owner : Owner (polynomial.eval (segment.pointAt current.parameter))}
    (subdivision : Subdivision segment within current owner)
    (fits : budget.RequestsFit current subdivision.requests) : Type :=
  (forward : {value : OwnerPath polynomial (segment.pointAt current.parameter) owner
    (segment.pointAt subdivision.endpoint.parameter) subdivision.terminalOwner //
      value = ownerPath budget subdivision fits}) × OwnerPath.Reversals forward.val

attribute [local irreducible] transported TargetHandoff.original in
/-- Prepend the two original handoffs and their moving link in both directions. -/
private def prependStep (budget : PreparedTraceBudget segment left right)
    {within : segment.WithinAmbient} (current : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt current.parameter))) (request : StepRequest)
    (cached : CachedSource segment current owner request)
    (ordered : current.parameter ≤ request.endpoint.parameter)
    (safe : ClearSheetContinuation.variationBound segment current.parameter request.endpoint.parameter <
      (prepared segment current owner request).track.initial.clearance.bound)
    (remaining : Subdivision segment within request.endpoint (advance segment within current owner request safe))
    (diameter : request.rootDiameter ≤ budget.rootDiameter)
    (variation : ClearSheetContinuation.variationBound segment current.parameter request.endpoint.parameter ≤
      budget.movementBudget)
    (tailFits : budget.RequestsFit request.endpoint remaining.requests)
    (rest : PathPair budget remaining tailFits) :
    PathPair budget (.next current owner request cached ordered safe remaining) ⟨diameter, variation, tailFits⟩ := by
  let sourceJoin := Handoff.Trace.CachedSource.traceJoin cached
  let reserve := PreparedSheetContinuation.preparedClearanceLower segment current request
  let targetOwner := transported segment within current owner request safe
  let advancedOwner := advance segment within current owner request safe
  have retained : remaining.sourceOwner = PreparedSheetContinuation.retainedAtReserve targetOwner reserve :=
    remaining.sourceOwner_eq
  let target : TargetHandoff targetOwner reserve :=
    TargetHandoff.ofOwners (owner := targetOwner) reserve (moveCached within current owner request cached safe)
      ⟨remaining.sourceOwner, retained⟩
  let startPoint := segment.pointAt current.parameter
  let middlePoint := segment.pointAt request.endpoint.parameter
  let finishPoint := segment.pointAt remaining.endpoint.parameter
  let finishOwner := remaining.terminalOwner
  let movingLink (movingTail : OwnerTail targetOwner) :
      OwnerLink polynomial startPoint middlePoint cached.preparedOwner targetOwner :=
    { leftSide := ⟨sourceJoin.rightTail, sourceJoin.rightTail.first, Nat.le_refl _⟩
      rightSide := ⟨movingTail, movingTail.first, Nat.le_refl _⟩
      realize := fun first last _ _ =>
        PreparedTraceEdges.PreparedTraceBudget.edge
          budget within current owner request cached ordered safe diameter variation first last }
  let assemble (target : TargetHandoff targetOwner reserve)
      (tail : (path : OwnerPath polynomial middlePoint advancedOwner finishPoint finishOwner) ×
        OwnerPath.Reversals path) :
      (path : OwnerPath polynomial startPoint owner finishPoint finishOwner) × OwnerPath.Reversals path := by
    let join := target.join
    let movingTail := cast (congrArg OwnerTail target.moved_eq) join.leftTail
    let originalMoving := movingLink movingTail
    let originalReverse : OwnerLink.ReverseData originalMoving := fun first last _ _ forward =>
      PreparedTraceEdges.PreparedTraceBudget.reverseEdge budget within current owner request cached
        ordered safe diameter variation first last forward
    let moving := cast (congrArg (fun moved =>
      (link : OwnerLink polynomial startPoint middlePoint cached.preparedOwner moved) ×
        OwnerLink.ReverseData link) target.moved_eq.symm) ⟨originalMoving, originalReverse⟩
    let after := cast (congrArg (fun retained =>
      (path : OwnerPath polynomial middlePoint retained finishPoint finishOwner) ×
        OwnerPath.Reversals path) target.retained_eq.symm) tail
    have sourceLower : sourceJoin.leftTail.lower = sourceJoin.rightTail.lower :=
      Handoff.Trace.CachedSource.traceJoin_lower_eq cached
    have targetLower : join.leftTail.lower = join.rightTail.lower := target.lower_eq
    let sourceLink := OwnerLink.stationary polynomial startPoint sourceJoin
    let targetLink := OwnerLink.stationary polynomial middlePoint join
    let sourceReverse := OwnerLink.stationaryReverseData (polynomial := polynomial)
      startPoint sourceJoin sourceLower (Data.Subtype.withEq (sourceJoin.symm sourceLower))
    let targetReverse := OwnerLink.stationaryReverseData (polynomial := polynomial)
      middlePoint join targetLower (Data.Subtype.withEq (join.symm targetLower))
    refine ⟨.cons sourceLink (.cons moving.1 (.cons targetLink after.1)), ?_⟩
    dsimp only [OwnerPath.Reversals]
    exact ⟨sourceReverse, moving.2, targetReverse, after.2⟩
  let result := assemble target ⟨rest.1.val, rest.2⟩
  refine ⟨⟨result.1, ?_⟩, result.2⟩
  have canonical := congrArg (fun handoff => (assemble handoff ⟨rest.1.val, rest.2⟩).1) target.eq_original
  unfold TargetHandoff.original at canonical
  refine canonical.trans ?_
  exact congrArg (fun tail : OwnerPath polynomial middlePoint advancedOwner finishPoint finishOwner =>
    OwnerPath.cons (OwnerLink.stationary polynomial startPoint sourceJoin)
      (.cons
        (movingLink (Handoff.Trace.advanceTraceJoin segment within current owner request safe).leftTail)
        (.cons (OwnerLink.stationary polynomial middlePoint
          (Handoff.Trace.advanceTraceJoin segment within current owner request safe)) tail)))
    rest.1.property

/-- Build the exact original forward owner path together with its executable reverse operations.

The stopped path contributes no links. Each accepted step shares one
source handoff and one target handoff between the three original forward
links and their reverse operations. The forward factory equality retains
the original subdivision, budget, and terminal owner.
-/
def ownerPathWithReversals (budget : PreparedTraceBudget segment left right)
    {within : segment.WithinAmbient} {current : Endpoint}
    {owner : Owner (polynomial.eval (segment.pointAt current.parameter))}
    (subdivision : Subdivision segment within current owner)
    (fits : budget.RequestsFit current subdivision.requests) :
    (forward : {value : OwnerPath polynomial (segment.pointAt current.parameter) owner
      (segment.pointAt subdivision.endpoint.parameter) subdivision.terminalOwner //
      value = ownerPath budget subdivision fits}) × OwnerPath.Reversals forward.val :=
  Subdivision.casesOn
    (motive := fun current _ subdivision => (fits : budget.RequestsFit current subdivision.requests) →
      PathPair budget subdivision fits) subdivision
    (fun current owner _ => ⟨⟨.nil (segment.pointAt current.parameter) owner, rfl⟩, PUnit.unit⟩)
    (fun current owner request cached ordered safe remaining fits =>
      prependStep budget current owner request cached ordered safe remaining fits.1 fits.2.1 fits.2.2
        (ownerPathWithReversals budget remaining fits.2.2))
    fits
termination_by structural subdivision

end Purelib.Riemann.Paths.PreparedSubdivisionTrace.PreparedTraceBudget

end
