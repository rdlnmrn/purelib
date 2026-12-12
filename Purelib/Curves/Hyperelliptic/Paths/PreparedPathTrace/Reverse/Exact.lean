module

public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace.Lineage
public import Purelib.Roots.OwnerTracePath.Reverse.Acquired
import Purelib.Roots.Continuation.PreparedSubdivisionTrace.Reverse
import Purelib.Roots.SquareRoot.Owner.Transport

open Purelib.Roots
open Purelib.Roots.Continuation

/-! # Exact reverse payments for retained prepared traces -/

public section

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace.CompleteSegment

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
  (CompleteSegment ownerAtStart zeroEndpoint oneEndpoint)
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)

variable {polynomial : CoefficientPolynomial} {ambient : Box} {start finish : Canonical}
    {segment : ClearSegment polynomial ambient start finish} {within : segment.WithinAmbient}
    {owner : Owner (polynomial.eval start)}

/-- Materialize the complete original subdivision once with its exact reverse operations.

The two exact endpoint transports act on the retained forward path and
its reverse payments together. The original subdivision factory occurs
only in the forward readback proof.
-/
def withReversals (prepared : CompleteSegment segment within owner)
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (fits : budget.RequestsFit zeroEndpoint prepared.subdivision.requests) :
    OwnerPath.WithReversals (ownerPath prepared budget fits) := by
  let raw := PreparedSubdivisionTrace.PreparedTraceBudget.ownerPathWithReversals budget prepared.subdivision fits
  have startOwner : HEq (ownerAtStart segment owner) owner := by
    unfold ownerAtStart
    exact Purelib.Roots.SquareRoot.Owner.Transport.castOwnerParameter_heq _ _
  let forward := raw.1.val.castEndpoints prepared.start_eq prepared.finish_eq
    startOwner prepared.finishOwner_heq_terminalOwner.symm
  let paid := OwnerPath.Reversals.castEndpoints raw.1.val prepared.start_eq prepared.finish_eq
    startOwner prepared.finishOwner_heq_terminalOwner.symm raw.2
  have forwardEq : forward = ownerPath prepared budget fits :=
    congrArg (fun path => path.castEndpoints prepared.start_eq prepared.finish_eq
      startOwner prepared.finishOwner_heq_terminalOwner.symm) raw.1.property
  exact ⟨⟨forward, forwardEq⟩, paid⟩

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace.CompleteSegment

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace.TracedSegment

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
  (CompleteSegment ownerAtStart zeroEndpoint oneEndpoint)
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)

variable {polynomial : CoefficientPolynomial} {ambient : Box} {start finish : Canonical}
    {segment : ClearSegment polynomial ambient start finish} {within : segment.WithinAmbient}
    {owner : Owner (polynomial.eval start)}

/-- A materialized owner path with its executable reversals and equality to the original deferred trace. -/
abbrev WithReversals (traced : TracedSegment segment within owner) :=
  OwnerPath.WithReversals traced.trace.get

/-- Materialize the original prepared trace and its reverse operations from one subdivision traversal.

The start, finish and owner equalities transport both results together.
The ordinary traced segment retains its deferred trace and request cache.
-/
def ofPreparedWithReversals
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (prepared : CompleteSegment segment within owner)
    (fits : budget.RequestsFit zeroEndpoint prepared.subdivision.requests)
    (requests : List PreparedSheetContinuation.StepRequest) (requestsEq : requests = prepared.subdivision.requests)
    (last : Owner (polynomial.eval finish)) (lastEq : last = prepared.finishOwner) :
    WithReversals (ofPrepared budget prepared fits requests requestsEq last lastEq) := by
  exact (CompleteSegment.withReversals prepared budget fits).reindexOwners rfl lastEq.symm

/-- Materialize the original canonical segment and its paired executable reversal. -/
def canonicalReversals (traced : TracedSegment segment within owner) :
    OwnerPath.WithReversals traced.canonicalTrace :=
  (CompleteSegment.withReversals traced.prepared traced.budget traced.fits).reindexOwners rfl
    traced.finishOwner_eq.symm

attribute [local irreducible] CompleteSegment.ownerPath OwnerPath.reindexOwners in
/-- Materialize the original coherent trace and its reverse payments from the stored preparation.

The supplied segment keeps its selected request cache, trace budget and
terminal owner. The original deferred path is read only in the
specification, and the finite execution reuses the stored subdivision.
-/
def withReversals (traced : TracedSegment segment within owner) (coherent : traced.Coherent) :
    WithReversals traced := by
  let kept := traced.canonicalReversals
  exact ⟨⟨kept.1.val, kept.1.property.trans coherent.symm⟩, kept.2⟩

/-- Every link of the exact deferred owner path of an accepted segment has a reverse payment.

The original request fits pay both directions. Transport only changes the
nominal endpoint indices to those of the existing prepared trace.
-/
theorem ofPrepared_reversible
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (prepared : CompleteSegment segment within owner)
    (fits : budget.RequestsFit zeroEndpoint prepared.subdivision.requests)
    (requests : List PreparedSheetContinuation.StepRequest) (requestsEq : requests = prepared.subdivision.requests)
    (last : Owner (polynomial.eval finish)) (lastEq : last = prepared.finishOwner) :
    Nonempty (OwnerPath.Reversals (ofPrepared budget prepared fits requests requestsEq last lastEq).trace.get) := by
  let saved := ofPreparedWithReversals budget prepared fits requests requestsEq last lastEq
  exact ⟨Eq.mp (congrArg OwnerPath.Reversals saved.1.property) saved.2⟩

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace.TracedSegment

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace.PreparedPath.TraceLineage

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels (PreparedPath)
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)

/-- Attach the exact reverse operations to the original whole canonical path.

The retained cons reads the original complete head, appends the same
following lineage and transports its literal endpoint Owner. Both
directions use the same forward materialization of each saved segment.
-/
@[expose] def withReversals {polynomial : CoefficientPolynomial} {ambient : Box} :
    {start finish : Canonical} → {path : ClearPath polynomial ambient start finish} →
    {owner : Owner (polynomial.eval start)} → {prepared : PreparedPath path owner} →
    (lineage : PreparedPath.TraceLineage prepared) → OwnerPath.WithReversals lineage.ownerPath
  | _, _, _, _, _, .nil point owner => ⟨⟨.nil point owner, rfl⟩, ()⟩
  | _, _, _, _, _, .cons (first := first) (rest := rest) budget fits finishOwnerEq remaining =>
      let front := CompleteSegment.withReversals first budget fits
      let following := (withReversals remaining).reindexOwners finishOwnerEq rfl
      (front.append following).reindexOwners rfl (PreparedPath.castOwner_finishOwner finishOwnerEq rest).symm

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace.PreparedPath.TraceLineage

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace.TracedPath

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)

variable {polynomial : CoefficientPolynomial} {ambient : Box} {start middle finish : Canonical}
    {owner : Owner (polynomial.eval start)}

/-- A materialized path with its executable reversals and equality to the original deferred path trace. -/
abbrev WithReversals {path : ClearPath polynomial ambient start finish} (traced : TracedPath path owner) :=
  OwnerPath.WithReversals traced.trace.get

/-- Materialize the original whole canonical trace and its paired reverse operations. -/
def canonicalReversals {path : ClearPath polynomial ambient start finish} (traced : TracedPath path owner) :
    OwnerPath.WithReversals traced.canonicalTrace :=
  (PreparedPath.TraceLineage.withReversals traced.lineage).reindexOwners rfl traced.finishOwner_eq.symm

/-- Retain the exact public whole trace and its executable paired reverse operations.

Coherence identifies the original deferred path with the materialized
same-lineage path. The original cached endpoint and every original link
and reverse operation are carried through that equality.
-/
def withReversals {path : ClearPath polynomial ambient start finish} (traced : TracedPath path owner)
    (coherent : traced.Coherent) : traced.WithReversals :=
  let kept := traced.canonicalReversals
  ⟨⟨kept.1.val, kept.1.property.trans coherent.symm⟩, kept.2⟩

/-- Join the exact materialized paths and executable reverse operations of the original head and tail.

The preparations and meeting owner are the same ones used by the deferred
trace constructor. The computed pair reads the two supplied paths directly.
-/
def consWithReversals {head : ClearSegment polynomial ambient start middle}
    {tail : ClearPath polynomial ambient middle finish} {within : head.WithinAmbient}
    {first : TracedSegment head within owner} {rest : TracedPath tail first.finishOwner}
    (front : first.WithReversals) (back : rest.WithReversals) : (cons first rest).WithReversals :=
  OwnerPath.WithReversals.append front back

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace.TracedPath

end
