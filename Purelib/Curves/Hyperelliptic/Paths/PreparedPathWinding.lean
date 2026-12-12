module
public import Purelib.Polynomial.Geometry.ClearPath.Winding
import Purelib.Data.Int.Arithmetic
import Purelib.Roots.PreparedSheetContinuation
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Data.Rat.Fraction
import Purelib.Roots.OwnerTraceReadings
import Purelib.Roots.SquareRoot.Continuation.SquareRootReconditioning
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Path.Box.Sides
import Purelib.Polynomial.Dense.Gaussian.Path.Pair
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Subdivision
import Purelib.Roots.SquareRoot.Continuation.SquareRootTrackEquivalence
import Purelib.Roots.State.WindingOne.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Roots.Track.Basic
import Purelib.Polynomial.ClearSheetContinuation
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Roots.Exact.Ownership.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Roots.OwnerTracePath
import Purelib.Roots.Residual.Global.Assignment
import Purelib.Polynomial.Dense.Basic
import Purelib.Roots.FTA.Squarefree.Prepare
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Roots.Exact.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Roots

open Purelib.Roots.SquareRoot.Continuation

/-!
# Winding of actual prepared paths and branch-boundary nonreturn

Every accepted subdivision has exactly the Cauchy index of its original
clear segment.  This uses the actual retained request list and its dependent
endpoint thread, not a claim about a geometrically similar polygon.  The
four-side branch boundary consequently has raw winding four after automatic
trace preparation, and cannot return operationally to its initial square root.
-/

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding

open Purelib.Data
open Purelib.Polynomial.Geometry.ClearPath.ClearSegment (pointAt_eq_line)

public section

namespace Subdivision

open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Roots.PreparedSheetContinuation (Endpoint Owner Subdivision)
open Purelib.Roots.Winding

variable {polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient :
  Geometry.Rational.Box} {start finish : Gaussian.Basic.Canonical}
  {segment : ClearSegment polynomial ambient start finish} {within :
    segment.WithinAmbient}

open Purelib.Geometry.Rational in
/-- The ordered original subdivision request endpoints terminate at its exact stored endpoint. -/
theorem requests_terminal : ∀ {current : Endpoint}
    {owner : Owner (polynomial.eval (segment.pointAt current.parameter))}
    (subdivision : Subdivision segment within current owner),
    Polygon.Chain.terminal (segment.pointAt current.parameter)
      (subdivision.requests.map fun request => segment.pointAt request.endpoint.parameter) =
        segment.pointAt subdivision.endpoint.parameter
  | _, _, .stop _ _ => rfl
  | _, _, .next _ _ _ _ _ _ remaining => requests_terminal remaining

open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The original subdivision request polygon has the same raw winding as its unsplit affine polynomial edge.

Each retained request splits the original parameter interval, and finite Cauchy-index additivity combines the exact
remaining edges. -/
theorem requests_winding : ∀ {current : Endpoint}
    {owner : Owner (polynomial.eval (segment.pointAt current.parameter))}
    (subdivision : Subdivision segment within current owner),
    Winding.Polygon.Basic.chainRaw polynomial (segment.pointAt current.parameter)
      (subdivision.requests.map fun request => segment.pointAt request.endpoint.parameter) =
        (Dense.Rational.Pair.Path.Basic.PolynomialEdge.ofLine polynomial start (finish - start)
          current.parameter subdivision.endpoint.parameter).doubledWinding
  | _, _, .stop _ _ => (Int.Arithmetic.sub_eq_zero_of_eq (Eq.refl _)).symm
  | current, _owner, .next _ _ request _cached _ordered _safe remaining => by
      have nonzero := segment.pointAt_eval_ne_zero current.parameter current.inside
      rw [pointAt_eq_line segment] at nonzero
      have edge := Winding.Polygon.Subdivision.segmentRaw_eq_ofLine polynomial start (finish - start)
        current.parameter request.endpoint.parameter nonzero
      rw [← pointAt_eq_line segment, ← pointAt_eq_line
        segment] at edge
      change (Path.Segment.segment polynomial (segment.pointAt current.parameter)
        (segment.pointAt request.endpoint.parameter)).doubledWinding +
          Winding.Polygon.Basic.chainRaw polynomial (segment.pointAt request.endpoint.parameter)
            (remaining.requests.map fun next => segment.pointAt next.endpoint.parameter) = _
      rw [edge, requests_winding remaining]
      exact (Dense.Rational.CauchyIndex.Basic.cauchyIndex2_add _ _ _ _ _).symm

end Subdivision

namespace PreparedClearPathModels

open _root_.Purelib.Polynomial.Geometry (ClearPath)
open _root_.Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace (TracedPath)

namespace CompleteSegment

variable {polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient :
  Geometry.Rational.Box} {start finish : Gaussian.Basic.Canonical}
  {segment : ClearSegment polynomial ambient start finish} {within :
    segment.WithinAmbient}
  {owner : Owner (polynomial.eval start)}

open Purelib.Geometry.Rational in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The original complete segment's moving request vertices terminate at its exact finish point. -/
theorem moving_terminal (prepared : CompleteSegment segment within owner) :
    Polygon.Chain.terminal start
      (PreparedPathTrace.CompleteSegment.movingVertices prepared) = finish := by
  have equality := Subdivision.requests_terminal prepared.subdivision
  rw [prepared.start_eq, prepared.finish_eq] at equality
  exact equality

open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The original complete segment's moving request polygon has exactly the original segment's raw winding. -/
theorem moving_winding (prepared : CompleteSegment segment within owner) :
    Winding.Polygon.Basic.chainRaw polynomial start
      (PreparedPathTrace.CompleteSegment.movingVertices prepared) =
        ClearSegment.rawWinding segment := by
  have equality := Subdivision.requests_winding prepared.subdivision
  rw [prepared.start_eq, prepared.endpoint_eq] at equality
  exact equality

end CompleteSegment

namespace PreparedPath

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The original prepared path's concatenated moving vertices have exactly the raw winding of its cleared path.

The proof retains each segment's endpoint equation and combines the original finite chain windings in order. -/
theorem moving_winding {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Geometry.Rational.Box} :
    ∀ {start finish : Basic.Canonical} {path : ClearPath polynomial ambient start finish}
      {owner : Owner (polynomial.eval start)} (prepared : PreparedPath path owner),
      Winding.Polygon.Basic.chainRaw polynomial start
        (PreparedPathTrace.PreparedPath.movingVertices prepared) =
          ClearPath.rawWinding path
  | _, _, _, _, .nil _ _ => rfl
  | _, _, _, _, .cons _ _ _ _ head tail => by
      change Winding.Polygon.Basic.chainRaw polynomial _
        (PreparedPathTrace.CompleteSegment.movingVertices head ++
          PreparedPathTrace.PreparedPath.movingVertices tail) = _
      rw [Winding.Polygon.Basic.chainRaw_append,
        CompleteSegment.moving_terminal head, CompleteSegment.moving_winding head,
        moving_winding tail]
      rfl

end PreparedPath

namespace TracedPath

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The retained traced path has exactly the raw winding of its original cleared path. -/
theorem winding_original {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Geometry.Rational.Box} {start finish :
  Basic.Canonical}
    {path : ClearPath polynomial ambient start finish} {owner : Owner (polynomial.eval start)}
    (traced : TracedPath path owner) :
    Winding.Polygon.Basic.chainRaw polynomial start traced.trace.get.vertices =
      ClearPath.rawWinding path :=
  traced.winding_eq.trans (PreparedPath.moving_winding traced.prepared)

open Purelib.Approximation.Gaussian in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
/-- Odd original loop winding excludes equivalence of its initial and retained terminal root names. -/
theorem root_not_equivalent_of_original_odd {polynomial :
  Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient :
    Geometry.Rational.Box} {base :
  Basic.Canonical}
    {path : ClearPath polynomial ambient base base} {owner : Owner (polynomial.eval base)}
    (traced : TracedPath path owner) (turns : Int)
    (odd : ClearPath.rawWinding path =
      4 * (2 * turns + 1)) :
    Equivalence.NamedEquivalent
      (OwnerTraceReadings.ownerName traced.finishOwner)
      (OwnerTraceReadings.ownerName owner) → False :=
  TracedPath.root_not_equivalent_of_odd
    traced turns ((PreparedPath.moving_winding traced.prepared).trans odd)

end TracedPath

end PreparedClearPathModels

namespace BranchCutLifts

open Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts (ownerBoundaryPath)

open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Roots in
/-- The original cleared boundary path of a winding-one isolation state has raw winding four. -/
theorem ownerBoundaryPath_rawWinding
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient :
      Box}
    (state : State.WindingOne.Basic.WindingOneState polynomial ambient) :
    ClearPath.rawWinding
      (ownerBoundaryPath state) = 4 := by
  have equality : ClearPath.rawWinding
      (ownerBoundaryPath state) =
        Winding.Box.Basic.quadrupledBoxWinding polynomial state.box := by
    unfold ownerBoundaryPath
    simp only [ClearPath.rawWinding]
    refine (congrArg (· + _) (ClearSegment.rawWinding_eq_coordinateWinding _)).trans ?_
    simp only [ClearSegment.rawWinding_eq_coordinateWinding, ClearSegment.coordinateWinding]
    rw [Winding.Box.Basic.quadrupledBoxWinding_eq]
    ring1
  exact equality.trans state.rawWindingFour

end BranchCutLifts

namespace TracedPath

open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels (GaussianPolynomial Box Owner)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace (TracedPath)

open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Geometry.Rational in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Roots in
/-- Trace the original winding-one state's boundary starting at the supplied anchor root owner.

The retained boundary containment supplies the exact original path preparation and owner trace. -/
@[expose] def ownerBoundary {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Geometry.Rational.Box}
    (state : State.WindingOne.Basic.WindingOneState polynomial ambient)
    (owner : Owner (polynomial.eval state.box.anchor)) :
    TracedPath (BranchCutLifts.ownerBoundaryPath state) owner :=
  TracedPath.build
    (BranchCutLifts.ownerBoundaryPath state)
    (BranchCutLifts.ownerBoundaryPath_withinAmbient state) owner

open Purelib.Approximation.Gaussian in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Geometry.Rational in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Roots in
/-- Following the original winding-one boundary cannot return an equivalent root name. -/
theorem ownerBoundary_not_return {polynomial :
  Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Geometry.Rational.Box}
    (state : State.WindingOne.Basic.WindingOneState polynomial ambient)
    (owner : Owner (polynomial.eval state.box.anchor)) :
    Equivalence.NamedEquivalent
      (OwnerTraceReadings.ownerName (ownerBoundary state owner).finishOwner)
      (OwnerTraceReadings.ownerName owner) → False := by
  apply PreparedClearPathModels.TracedPath.root_not_equivalent_of_original_odd
    (ownerBoundary state owner) 0
  change ClearPath.rawWinding
    (BranchCutLifts.ownerBoundaryPath state) = 4
  exact BranchCutLifts.ownerBoundaryPath_rawWinding state

open Purelib.Approximation.Gaussian in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Geometry.Rational in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Roots in
/-- The original winding-one boundary swaps the two retained canonical root assignments.

An equal assignment would compare the original endpoint root names through their exact reconditioning bridges,
contradicting the boundary's odd winding. -/
theorem ownerBoundary_assignment_swaps {polynomial :
  Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Geometry.Rational.Box}
    (state : State.WindingOne.Basic.WindingOneState polynomial ambient)
    (owner : Owner (polynomial.eval state.box.anchor)) :
    (SquareRootReconditioning.assignment owner.parameterNonzero
      (ownerBoundary state owner).finishOwner).owner.owner =
        BranchCutLifts.otherSheet
          (SquareRootReconditioning.assignment owner.parameterNonzero owner).owner.owner := by
  let finish := (ownerBoundary state owner).finishOwner
  let firstIndex : Fin 2 := (SquareRootReconditioning.assignment owner.parameterNonzero owner).owner.owner
  let lastIndex : Fin 2 := (SquareRootReconditioning.assignment owner.parameterNonzero finish).owner.owner
  have different : lastIndex ≠ firstIndex := by
    intro equal
    have freshEqual : SquareRootReconditioning.freshOwner owner.parameterNonzero finish =
        SquareRootReconditioning.freshOwner owner.parameterNonzero owner := by
      rw [SquareRootReconditioning.freshOwner_eq_canonicalOwner,
        SquareRootReconditioning.freshOwner_eq_canonicalOwner]
      exact congrArg (SquareRootReconditioning.canonicalOwner owner.parameterNonzero) equal
    let firstEquivalent := SquareRootTrackEquivalence.rootEquivalent_of_bridge
      owner.parameterNonzero owner (SquareRootReconditioning.bridge owner.parameterNonzero owner)
    let lastEquivalent := SquareRootTrackEquivalence.rootEquivalent_of_bridge
      owner.parameterNonzero finish (SquareRootReconditioning.bridge owner.parameterNonzero finish)
    rw [freshEqual] at lastEquivalent
    exact ownerBoundary_not_return state owner
      (Equivalence.NamedEquivalent.trans lastEquivalent firstEquivalent.symm)
  have valueDifferent : lastIndex.val ≠ firstIndex.val := by
    intro equal
    exact different (Fin.ext equal)
  apply Fin.ext
  change lastIndex.val = 1 - firstIndex.val
  have firstBound : firstIndex.val < 2 := firstIndex.isLt
  have lastBound : lastIndex.val < 2 := lastIndex.isLt
  omega

end TracedPath

end

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding
