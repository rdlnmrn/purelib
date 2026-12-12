module

import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding
public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace.Reverse.Exact
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Roots.Continuation.PreparedTraceBudget

/-! # Reverse reachability of the actual prepared trace

The original subdivision fits already pay both directed native edges.
The reverse walk reads those stored preparations and retains the original
endpoint Owners. Its computed links also certify the opposite winding.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open _root_.Purelib.Polynomial.Geometry (ClearPath)
open _root_.Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Polynomial.Winding.Polygon.Basic (chainRaw chainRaw_append)
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
  (CompleteSegment PreparedPath ownerAtStart zeroEndpoint oneEndpoint)
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)

namespace CompleteSegment

variable {polynomial : CoefficientPolynomial} {ambient : Box} {start finish : Canonical}
    {segment : ClearSegment polynomial ambient start finish} {within : segment.WithinAmbient}
    {owner : Owner (polynomial.eval start)}

/-- The original complete preparation has a reverse trace with the opposite moving-word winding.

Every reverse link uses the prepared owners and fit certificates of the
forward walk. The original nominal endpoints bound the actual returned
finite walk.
-/
def reverseWithWinding (prepared : CompleteSegment segment within owner)
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (fits : budget.RequestsFit zeroEndpoint prepared.subdivision.requests) :
    {backward : OwnerPath polynomial finish prepared.finishOwner start owner //
      chainRaw polynomial finish backward.vertices = -chainRaw polynomial start (movingVertices prepared)} := by
  let kept := withReversals prepared budget fits
  refine ⟨kept.reversePath, ?_⟩
  exact (OwnerPath.reversePath_winding kept.1.val kept.2).trans
    ((congrArg (fun path => -chainRaw polynomial start path.vertices) kept.1.property).trans
      (congrArg (fun value : Int => -value) (ownerPath_chainRaw prepared budget fits)))

/-- The original winding receipt uses its exact paired reverse operations. -/
theorem reverseWithWinding_val (prepared : CompleteSegment segment within owner)
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (fits : budget.RequestsFit zeroEndpoint prepared.subdivision.requests) :
    (reverseWithWinding prepared budget fits).val = (withReversals prepared budget fits).reversePath := (rfl)

/-- The original segment admits a backwards walk with the opposite winding. -/
theorem reverse_winding (prepared : CompleteSegment segment within owner)
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (fits : budget.RequestsFit zeroEndpoint prepared.subdivision.requests) :
    ∃ backward : OwnerPath polynomial finish prepared.finishOwner start owner,
      chainRaw polynomial finish backward.vertices = -chainRaw polynomial start (movingVertices prepared) :=
  let backward := reverseWithWinding prepared budget fits
  ⟨backward.val, backward.property⟩

end CompleteSegment

namespace TracedSegment

/-- The actual complete segment has a reverse owner trace using the same two endpoint owners. -/
def reverseWithWinding {polynomial : CoefficientPolynomial} {ambient : Box} {start finish : Canonical}
    {segment : ClearSegment polynomial ambient start finish} {within : segment.WithinAmbient}
    {owner : Owner (polynomial.eval start)} (traced : TracedSegment segment within owner) :
    {backward : OwnerPath polynomial finish traced.finishOwner start owner //
      chainRaw polynomial finish backward.vertices = -chainRaw polynomial start traced.trace.get.vertices} := by
  let kept := traced.canonicalReversals
  refine ⟨kept.reversePath, (OwnerPath.reversePath_winding kept.1.val kept.2).trans ?_⟩
  rw [kept.1.property, canonicalTrace, OwnerPath.reindexOwners_vertices]
  exact congrArg (fun value : Int => -value)
    ((CompleteSegment.ownerPath_chainRaw traced.prepared traced.budget traced.fits).trans traced.winding_eq.symm)

/-- The original segment's reverse receipt is exactly the paired reversal of its saved path. -/
theorem reverseWithWinding_val {polynomial : CoefficientPolynomial} {ambient : Box} {start finish : Canonical}
    {segment : ClearSegment polynomial ambient start finish} {within : segment.WithinAmbient}
    {owner : Owner (polynomial.eval start)} (traced : TracedSegment segment within owner) :
    traced.reverseWithWinding.val = traced.canonicalReversals.reversePath := (rfl)

/-- The exact endpoint Owners admit the original traced segment in reverse. -/
theorem reverse_winding {polynomial : CoefficientPolynomial} {ambient : Box} {start finish : Canonical}
    {segment : ClearSegment polynomial ambient start finish} {within : segment.WithinAmbient}
    {owner : Owner (polynomial.eval start)} (traced : TracedSegment segment within owner) :
    ∃ backward : OwnerPath polynomial finish traced.finishOwner start owner,
      chainRaw polynomial finish backward.vertices = -chainRaw polynomial start traced.trace.get.vertices :=
  let backward := traced.reverseWithWinding
  ⟨backward.val, backward.property⟩

end TracedSegment

namespace PreparedPath.TraceLineage

/-- The forward native lineage retains the winding of its original prepared moving word. -/
theorem ownerPath_winding {polynomial : CoefficientPolynomial} {ambient : Box} :
    ∀ {start finish : Canonical} {path : ClearPath polynomial ambient start finish}
      {owner : Owner (polynomial.eval start)} {prepared : PreparedPath path owner}
      (lineage : PreparedPath.TraceLineage prepared),
        chainRaw polynomial start lineage.ownerPath.vertices =
          chainRaw polynomial start (PreparedPath.movingVertices prepared)
  | _, _, _, _, _, .nil _ _ => rfl
  | start, _, _, _, _, .cons (first := first) (rest := rest) budget fits finishOwnerEq remaining => by
      let front := CompleteSegment.ownerPath first budget fits
      let tail := remaining.ownerPath
      change chainRaw polynomial start
          ((front.append (tail.reindexOwners finishOwnerEq rfl)).reindexOwners rfl
            (PreparedPath.castOwner_finishOwner finishOwnerEq rest).symm).vertices =
        chainRaw polynomial start
          (CompleteSegment.movingVertices first ++ PreparedPath.movingVertices (PreparedPath.castOwner
            finishOwnerEq rest))
      rewrite [OwnerPath.reindexOwners_vertices, OwnerPath.append_vertices, OwnerPath.reindexOwners_vertices,
        chainRaw_append, front.vertices_terminal, CompleteSegment.ownerPath_chainRaw, ownerPath_winding remaining,
        PreparedPath.castOwner_movingVertices, chainRaw_append,
        CompleteSegment.movingVertices_terminal first budget fits]
      rfl
termination_by structural _ _ _ _ _ lineage => lineage

/-- Traverse the original saved lineage backwards and retain its opposite winding. -/
def reverseWithWinding {polynomial : CoefficientPolynomial} {ambient : Box} {start finish : Canonical}
    {path : ClearPath polynomial ambient start finish} {owner : Owner (polynomial.eval start)}
    {prepared : PreparedPath path owner} (lineage : PreparedPath.TraceLineage prepared) :
    {backward : OwnerPath polynomial finish (PreparedPathGluing.finishOwner prepared) start owner //
      chainRaw polynomial finish backward.vertices =
        -chainRaw polynomial start (PreparedPath.movingVertices prepared)} :=
  let kept := withReversals lineage
  ⟨kept.reversePath, (OwnerPath.reversePath_winding kept.1.val kept.2).trans
    ((congrArg (fun value => -chainRaw polynomial start value.vertices) kept.1.property).trans
      (congrArg (fun value : Int => -value) (ownerPath_winding lineage)))⟩

/-- The original lineage's reverse receipt traverses the exact paired reverse operations. -/
theorem reverseWithWinding_val {polynomial : CoefficientPolynomial} {ambient : Box}
    {start finish : Canonical} {path : ClearPath polynomial ambient start finish}
    {owner : Owner (polynomial.eval start)} {prepared : PreparedPath path owner}
    (lineage : PreparedPath.TraceLineage prepared) :
    (reverseWithWinding lineage).val = (withReversals lineage).reversePath := (rfl)

/-- The stored lineage certifies backwards reachability with its literal opposite winding. -/
theorem reverse_winding {polynomial : CoefficientPolynomial} {ambient : Box}
    {start finish : Canonical} {path : ClearPath polynomial ambient start finish}
    {owner : Owner (polynomial.eval start)} {prepared : PreparedPath path owner}
    (lineage : PreparedPath.TraceLineage prepared) :
    ∃ backward : OwnerPath polynomial finish (PreparedPathGluing.finishOwner prepared) start owner,
      chainRaw polynomial finish backward.vertices =
        -chainRaw polynomial start (PreparedPath.movingVertices prepared) :=
  let backward := lineage.reverseWithWinding
  ⟨backward.val, backward.property⟩

end PreparedPath.TraceLineage

namespace TracedPath

/-- Reverse the retained lineage using the actual cached terminal owner.

The finite walk follows the original accepted moving and stationary
links backwards. Its exact winding is the opposite of the same path.
-/
def reverseWithWinding {polynomial : CoefficientPolynomial} {ambient : Box} {start finish : Canonical}
    {path : ClearPath polynomial ambient start finish} {owner : Owner (polynomial.eval start)}
    (traced : TracedPath path owner) :
    {backward : OwnerPath polynomial finish traced.finishOwner start owner //
      chainRaw polynomial finish backward.vertices = -PreparedPathWinding.ClearPath.rawWinding path} := by
  let kept := traced.canonicalReversals
  refine ⟨kept.reversePath, (OwnerPath.reversePath_winding kept.1.val kept.2).trans ?_⟩
  rw [kept.1.property, canonicalTrace, OwnerPath.reindexOwners_vertices,
    PreparedPath.TraceLineage.ownerPath_winding]
  exact congrArg (fun value : Int => -value)
    (PreparedPathWinding.PreparedClearPathModels.PreparedPath.moving_winding traced.prepared)

/-- The retained whole reverse receipt is exactly the paired reversal of its saved lineage. -/
theorem reverseWithWinding_val {polynomial : CoefficientPolynomial} {ambient : Box} {start finish : Canonical}
    {path : ClearPath polynomial ambient start finish} {owner : Owner (polynomial.eval start)}
    (traced : TracedPath path owner) :
    traced.reverseWithWinding.val = traced.canonicalReversals.reversePath := (rfl)

/-- The retained actual path admits a traversal with opposite winding between the same cached owners. -/
theorem reverse_winding {polynomial : CoefficientPolynomial} {ambient : Box} {start finish : Canonical}
    {path : ClearPath polynomial ambient start finish} {owner : Owner (polynomial.eval start)}
    (traced : TracedPath path owner) :
    ∃ backward : OwnerPath polynomial finish traced.finishOwner start owner,
      chainRaw polynomial finish backward.vertices = -PreparedPathWinding.ClearPath.rawWinding path :=
  let backward := traced.reverseWithWinding
  ⟨backward.val, backward.property⟩

end TracedPath

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
