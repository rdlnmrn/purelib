module

public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Prepared.Trace.Physical.Spine.Assembly
public import Purelib.Curves.Hyperelliptic.Paths.ClearBoxPathWinding
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.Acquisition.Parents.Grid
import Purelib.Data.List.Membership

open Purelib.Data.Rat (AccuracyRequest)
/-! # Actual source-parent support through a retained physical path

The original paid Segment parents preserve any common rectangle containing
that Segment's endpoints. The fold consumes the same physical path, original
paid heads and stored sources; no request, center or source is rebuilt.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels.CoveredTracedPath
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2} {ambient : Box}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}

/-- Every actual assembled source parent stays in a common box containing the original path vertices.

Both endpoint certificates come from the same retained paid Segment and its
whole original Parents factory. Appending only transports membership in
the literal original parent lists, preserving all empty and repeated roles.
-/
theorem assemble_endpoints_inside (box : Box)
    (width : {start finish : Canonical} → ClearSegment (Paths.polynomial parameter) ambient start finish →
      AccuracyRequest) :
    ∀ {start finish : Canonical} (path : ClearPath (Paths.polynomial parameter) ambient start finish)
      (within : path.WithinAmbient) (owner : Owner ((Paths.polynomial parameter).eval start))
      (retained : Acquisition.Spine width path within owner)
      (sources : Sources (frame := frame) (basis := basis) (count := count) (floor := floor) (sheet := sheet)
        (targets := targets) width path within owner retained),
      ClearPath.InBox box path →
      ∀ parent ∈ (assemble width path within owner retained sources).geometry.parents,
        box.Contains (parent.edge.point 0) ∧ box.Contains (parent.edge.point 1) := by
  intro _start _finish path
  induction path with
  | nil point =>
      intro within owner retained sources _inside parent member
      have empty : (assemble width (.nil point) within owner retained sources).geometry.parents = [] :=
        assemble_parents width (.nil point) within owner retained sources
      exact (List.not_mem_nil (empty ▸ member)).elim
  | @cons _start _middle _finish head tail ih =>
      intro within owner retained sources inside parent member
      have words := assemble_parents width (.cons head tail) within owner retained sources
      have tailWords := assemble_parents width tail within.tail retained.1.traced.finishOwner retained.2 sources.2.2
      have joined : parent ∈ sources.1.covered.parents ++
          (parentWords width tail within.tail retained.1.traced.finishOwner retained.2 sources.2.2).flatten :=
        Eq.mp (congrArg (fun word : List (CenteredEdge (Fibre.frameCurve frame) basis) => parent ∈ word) words)
          member
      rcases Data.List.Membership.mem_append.mp joined with first | following
      · exact sources.1.endpoints_inside inside.1 inside.2.start parent first
      · exact ih within.tail retained.1.traced.finishOwner retained.2 sources.2.2 inside.2 parent
          (tailWords.symm ▸ following)

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources
