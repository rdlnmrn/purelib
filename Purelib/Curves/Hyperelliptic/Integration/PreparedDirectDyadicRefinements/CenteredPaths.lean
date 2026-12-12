module
public import Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements.Blocks

meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Polynomial.ClearSheetContinuation
public import Purelib.Curves.Hyperelliptic.Integration.PreparedDyadicRefinements
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Path
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Path.Gaussian.Lifted.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
public import Purelib.Integration.Program.Gaussian.Sequential
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Roots.PreparedSheetContinuation
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionAutomaticModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore

import Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
import Purelib.Curves.Hyperelliptic.Differentials.PreparedModels
public import Purelib.Curves.Hyperelliptic.Integration.CheckedDirectGeometry
public import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels.Integration
public import Purelib.Data.Task.Parallel
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Continuation.SquareRootDegree
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Roots.Track.Basic
import Purelib.Polynomial.Dense.Evaluation

open Purelib.Polynomial

open Purelib.Roots

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Integration.Polynomial.Gaussian.Path.CompatibleRefinement

open Purelib.Curves.Hyperelliptic.Integration.Algebraic.Path

open Purelib.Data.Rat.Fraction.Order

open Purelib.Curves.Hyperelliptic

open Purelib.Integration.Polynomial.Gaussian

/-! Certified centered paths and dyadic path preflight bounds. -/

public section

namespace Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Data.List
open Purelib.Curves.Hyperelliptic.Curves.AlgebraicDifferentials
open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
  (Owner Endpoint StepRequest CenteredEdge directRequest recastCenteredEdge recastPreparedEdge
   recastCenteredEdge_segment recastCenteredEdge_request recastCenteredEdge_left recastPreparedEdge_self
   CompatibleConstantPathRefinement recastCenteredEdge_self_weightedAllowance)
open Purelib.Geometry.Rational (Box)

open Purelib.Data.Gaussian in
/-- The canonical Gaussian rational carrier. -/
private abbrev Gaussian := Basic.Canonical

/-! ## Certified centered paths -/

set_option linter.unusedVariables false in
open Purelib.Geometry.Path.Gaussian in
/-- An ordered centered-edge chain indexed by its original lifted starting and finishing points.

Each constructor joins the next edge at the exact requested endpoint and sheet of the preceding edge. -/
inductive CenteredPathChain {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    (parents : List (CenteredEdge curve differential)) ->
      {start finish : Lifted.Basic.LiftedPoint 2} -> Type 2
  /-- The empty centered chain at the original lifted point. -/ | nil (point : Lifted.Basic.LiftedPoint 2) :
    CenteredPathChain [] (start := point)
      (finish := point)
  /-- Join the original centered head to the retained tail at its exact requested lifted endpoint. -/ | cons (parent :
    CenteredEdge curve differential)
      {remaining : List (CenteredEdge curve differential)}
      {finish : Lifted.Basic.LiftedPoint 2}
      (tail : CenteredPathChain remaining
        (start :=
          { coordinate := parent.edge.segment.pointAt
              parent.edge.request.endpoint.parameter
            sheet := parent.edge.sheet })
        (finish := finish)) :
      CenteredPathChain (parent :: remaining)
        (start :=
          { coordinate := parent.edge.segment.pointAt parent.edge.left.parameter
            sheet := parent.edge.sheet })
        (finish := finish)

constructive_injectivity CenteredPathChain

namespace CenteredPathChain

section
open Purelib.Geometry.Path.Gaussian
/-- Append original direct path chains at their identical retained lifted endpoint. -/
@[expose] def append {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {first second : List (CenteredEdge curve differential)}
      {start middle finish : Lifted.Basic.LiftedPoint 2},
      CenteredPathChain first (start := start) (finish := middle) ->
      CenteredPathChain second (start := middle) (finish := finish) ->
        CenteredPathChain (first ++ second) (start := start) (finish := finish)
  | [], _, _, _, _, .nil _, second => second
  | _ :: _, _, _, _, _, .cons parent tail, second =>
      .cons parent (append tail second)

/-- Transport a centered path chain along equality of its lifted starting point. -/
@[expose] def castStart {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {parents : List (CenteredEdge curve differential)}
    {left right finish : Lifted.Basic.LiftedPoint 2} (equal : left = right)
    (chain : CenteredPathChain parents (start := left) (finish := finish)) :
    CenteredPathChain parents (start := right) (finish := finish) := by
  subst right
  exact chain

/-- Transport a centered path chain along equality of its lifted finishing point. -/
@[expose] def castFinish {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {parents : List (CenteredEdge curve differential)}
    {start left right : Lifted.Basic.LiftedPoint 2} (equal : left = right)
    (chain : CenteredPathChain parents (start := start) (finish := left)) :
    CenteredPathChain parents (start := start) (finish := right) := by
  subst right
  exact chain

end

/-- The centered model starts at its original segment's left request parameter. -/
public theorem model_start {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) :
    parent.model.start =
      parent.edge.segment.pointAt parent.edge.left.parameter := by
  change parent.edge.point 0 = _
  change
    (PreparedModels.edge curve parent.edge.segment
      parent.edge.within parent.edge.left parent.edge.request).pointAt 0 = _
  unfold PreparedModels.edge
  simpa only [PreparedSheetContinuation.parameterAt_zero] using
    (PreparedSheetContinuation.pointAt_parameterAt
      parent.edge.segment parent.edge.within parent.edge.left
        parent.edge.request 0).symm

/-- The centered model finishes at its original segment's request endpoint parameter. -/
public theorem model_finish {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    (parent : CenteredEdge curve differential) :
    parent.model.finish =
      parent.edge.segment.pointAt
        parent.edge.request.endpoint.parameter := by
  change parent.edge.point 1 = _
  change
    (PreparedModels.edge curve parent.edge.segment
      parent.edge.within parent.edge.left parent.edge.request).pointAt 1 = _
  unfold PreparedModels.edge
  simpa only [PreparedSheetContinuation.parameterAt_one] using
    (PreparedSheetContinuation.pointAt_parameterAt
      parent.edge.segment parent.edge.within parent.edge.left
        parent.edge.request 1).symm

section
open Purelib.Geometry.Path.Gaussian
/-- Read the lifted path by concatenating the original centered parent segments on their retained sheets. -/
@[expose] def path {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {parents : List (CenteredEdge curve differential)}
      {start finish : Lifted.Basic.LiftedPoint 2},
      CenteredPathChain parents (start := start) (finish := finish) ->
        Lifted.Basic.LiftedPath 2 start finish
  | [], _, _, .nil point => .nil point
  | _ :: _, _, _, .cons parent tail =>
      .cons
        (Branches.BranchCutLifts.ClearSegment.liftOnSheet parent.edge.sheet
          parent.edge.localSegment)
        tail.path

/-- Read uniform certificates for the original centered parent models along their retained chain. -/
@[expose] def certificates {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {parents : List (CenteredEdge curve differential)}
      {start finish : Lifted.Basic.LiftedPoint 2}
      (chain : CenteredPathChain parents (start := start) (finish := finish)),
      Basis.UniformPathCertificates curve differential
        (parents.map PreparedSubdivisionModelCore.CenteredEdge.model)
        chain.path
  | [], _, _, .nil point => .nil point
  | _ :: _, _, _, .cons parent tail =>
      .cons (model_start parent) (model_finish parent)
        (parent.edge.centeredValidCertificate curve differential parent.center)
        tail.certificates

/-- Convert the original centered path chain to a direct chain with the same parents and endpoint indices. -/
@[expose] def toDirectPathChain {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall {parents : List (CenteredEdge curve differential)}
      {start finish : Lifted.Basic.LiftedPoint 2},
      CenteredPathChain parents (start := start) (finish := finish) ->
        DirectPathChain parents (start := start) (finish := finish)
  | [], _, _, .nil point => .nil point
  | _ :: _, _, _, .cons parent tail =>
      .cons parent tail.toDirectPathChain

/-- Package the centered chain with supplied properness of its original parents as a direct refinement state. -/
@[expose] def toDirectRefinementState {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus}
    {parents : List (CenteredEdge curve differential)}
    {start finish : Lifted.Basic.LiftedPoint 2}
    (chain : CenteredPathChain parents (start := start) (finish := finish))
    (proper : PreparedDyadicRefinements.AllParentsProper parents) :
    DirectRefinementState curve differential where
  start := start
  finish := finish
  parents := parents
  proper := proper
  chain := chain.toDirectPathChain

end

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
/-- Read the centered chain from the original prepared subdivision and supplied center states.

Every edge retains its source owner, request, cache, order and clearance proof on the fixed segment and sheet. -/
@[expose] def ofCenteredSubdivision {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {left : Endpoint}
    {owner : Owner (curve.polynomial.eval (segment.pointAt left.parameter))}
    (sheet : Fin 2) :
    (subdivision :
      PreparedSubdivisionModelCore.PreparedSubdivision segment within
        left owner) ->
    (centers : PreparedSubdivisionModelCore.CenterStates curve
      differential sheet subdivision) ->
    CenteredPathChain
      (PreparedSubdivisionModelCore.centeredEdges curve differential
        sheet subdivision centers)
      (start :=
        { coordinate := segment.pointAt left.parameter, sheet := sheet })
      (finish :=
        { coordinate := segment.pointAt subdivision.endpoint.parameter,
          sheet := sheet })
  | .stop endpoint owner, _centers => .nil _
  | .next current owner request cached ordered small remaining, centers =>
      .cons
        { edge :=
            { base :=
                { ambient := ambient
                  start := start
                  finish := finish
                  segment := segment
                  within := within }
              left := current
              owner := owner
              request := request
              cached := cached
              ordered := ordered
              small := small
              sheet := sheet }
          center := centers.1 }
        (ofCenteredSubdivision curve differential sheet remaining centers.2)

open Purelib.Data.Gaussian in
/-- The original centered parent list and chain of a prepared segment on a fixed sheet.

The original prepared segment determines the retained centered parent list
and its lifted chain at the displayed curve, differential and sheet. -/
structure PreparedSegmentCenteredData {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus) (sheet : Fin 2)
    (start finish : Basic.Canonical) where
  /-- The original ordered centered-edge list indexing the retained chain. -/ parents : List (CenteredEdge curve
    differential)
  /-- The chain of this record's exact retained edge list at its original lifted endpoint indices. -/ chain :
    CenteredPathChain parents
    (start := { coordinate := start, sheet := sheet })
    (finish := { coordinate := finish, sheet := sheet })

constructive_injectivity PreparedSegmentCenteredData

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
/-- Construct canonical centered edges and their dependent chain together from the retained subdivision.

Each step reuses its original owner, request and cache and computes its canonical center once before retaining the edge
in both the list and chain. -/
@[expose] public def dataOfCanonicalSubdivisionStored {genus : Nat}
    (curve : Basic.HyperellipticCurve genus) (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient) {left : Endpoint}
    {owner : Owner (curve.polynomial.eval (segment.pointAt left.parameter))}
    (sheet : Fin 2)
    (subdivision : PreparedSubdivisionModelCore.PreparedSubdivision segment within left owner) :
    PreparedSegmentCenteredData curve differential sheet (segment.pointAt left.parameter)
      (segment.pointAt subdivision.endpoint.parameter) :=
  PreparedSheetContinuation.Subdivision.casesOn
    (motive := fun left _ spine => PreparedSegmentCenteredData curve differential sheet
      (segment.pointAt left.parameter) (segment.pointAt spine.endpoint.parameter)) subdivision
    (fun _ _ => { parents := [], chain := .nil _ })
    (fun current owner request cached ordered small remaining =>
      let edge := PreparedSubdivisionModelCore.edgeOfStep curve differential
        segment within current owner request cached ordered small sheet
      let centered : CenteredEdge curve differential :=
        { edge := edge
          center := PreparedConstantModels.PreparedEdge.CenterState.canonical edge }
      let tail := dataOfCanonicalSubdivisionStored curve differential segment within sheet remaining
      { parents := centered :: tail.parents, chain := .cons centered tail.chain })
termination_by structural subdivision

/-- Read the jointly constructed canonical centered list and chain of the original subdivision. -/
@[inline, expose] def dataOfCanonicalSubdivision {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    {left : Endpoint}
    {owner : Owner (curve.polynomial.eval (segment.pointAt left.parameter))}
    (sheet : Fin 2)
    (subdivision :
      PreparedSubdivisionModelCore.PreparedSubdivision segment within
        left owner) :
    PreparedSegmentCenteredData curve differential sheet
      (segment.pointAt left.parameter)
      (segment.pointAt subdivision.endpoint.parameter) :=
  dataOfCanonicalSubdivisionStored curve differential segment within sheet subdivision

end

section CanonicalSubdivisionDataEquations

variable {genus : Nat} (curve : Basic.HyperellipticCurve genus)
  (differential : Basic.Differential genus) {ambient :
    Box} {start finish : Data.Gaussian.Basic.Canonical}
  (segment : Polynomial.Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
  (within : segment.WithinAmbient) (left : Endpoint)
  (owner : Owner (curve.polynomial.eval (segment.pointAt left.parameter))) (sheet : Fin 2)

/-- A stopped subdivision yields an empty centered list and the constant chain. -/
@[simp] theorem dataOfCanonicalSubdivision_stop :
    dataOfCanonicalSubdivision curve differential segment within sheet
        (.stop left owner) =
      { parents := [], chain := .nil _ } := rfl

/-- The next subdivision step retains its original edge with its canonical center before the recursively retained tail.
-/
@[simp] theorem dataOfCanonicalSubdivision_next
    (request : StepRequest)
    (cached : PreparedSheetContinuation.CachedSource segment left owner request)
    (ordered : left.parameter ≤ request.endpoint.parameter)
    (small : ClearSheetContinuation.variationBound segment
      left.parameter request.endpoint.parameter <
        (PreparedSheetContinuation.prepared segment left owner request).track.initial.clearance.bound)
    (remaining : PreparedSheetContinuation.Subdivision segment within request.endpoint
      (PreparedSheetContinuation.advance segment within left owner request small)) :
    dataOfCanonicalSubdivision curve differential segment within sheet
        (.next left owner request cached ordered small remaining) =
      let edge := PreparedSubdivisionModelCore.edgeOfStep curve differential
        segment within left owner request cached ordered small sheet
      let centered : CenteredEdge curve differential :=
        { edge := edge
          center := PreparedConstantModels.PreparedEdge.CenterState.canonical edge }
      let tail := dataOfCanonicalSubdivision curve differential segment within sheet remaining
      { parents := centered :: tail.parents, chain := .cons centered tail.chain } := rfl

end CanonicalSubdivisionDataEquations

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
/-- The jointly constructed parent list equals the original subdivision's centered edges with canonical center states.
-/
theorem dataOfCanonicalSubdivision_parents {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    {left : Endpoint}
    {owner : Owner (curve.polynomial.eval (segment.pointAt left.parameter))}
    (sheet : Fin 2) :
    forall (subdivision :
      PreparedSubdivisionModelCore.PreparedSubdivision segment within
        left owner),
      (dataOfCanonicalSubdivision curve differential segment within sheet
        subdivision).parents =
        PreparedSubdivisionModelCore.centeredEdges curve differential
          sheet subdivision
            (PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
              differential sheet subdivision)
  | .stop _endpoint _owner => rfl
  | .next current owner request cached ordered small remaining => by
      simp only [dataOfCanonicalSubdivision_next,
        PreparedSubdivisionModelCore.centeredEdges,
        PreparedSubdivisionAutomaticModels.canonicalCenterStates]
      rw [dataOfCanonicalSubdivision_parents curve differential segment within
        sheet remaining]

open Purelib.Data.Gaussian in
open Purelib.Geometry.Path.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
/-- Construct the canonical centered list and chain of the complete segment, transporting its endpoints to the original
start and finish. -/
@[expose] def dataOfCompleteSegment {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2)
    (prepared :
      PreparedClearPathModels.CompleteSegment segment within owner) :
    PreparedSegmentCenteredData curve differential sheet start finish := by
  let data := dataOfCanonicalSubdivision curve differential segment within
    sheet prepared.subdivision
  let startEqual := congrArg
    (fun coordinate : Basic.Canonical =>
      ({ coordinate := coordinate, sheet := sheet } : Lifted.Basic.LiftedPoint 2))
    prepared.start_eq
  let finishEqual := congrArg
    (fun coordinate : Basic.Canonical =>
      ({ coordinate := coordinate, sheet := sheet } : Lifted.Basic.LiftedPoint 2))
    prepared.finish_eq
  exact
    { parents := data.parents
      chain := (data.chain.castStart startEqual).castFinish finishEqual }

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- The retained complete-segment parent list is exactly its canonical centered-edge list. -/
@[simp] theorem dataOfCompleteSegment_parents {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2)
    (prepared :
      PreparedClearPathModels.CompleteSegment segment within owner) :
    (dataOfCompleteSegment curve differential sheet prepared).parents =
      prepared.centeredEdges curve differential sheet := by
  exact dataOfCanonicalSubdivision_parents curve differential segment within
    sheet prepared.subdivision

/-- The complete-segment centered parent list has exactly the retained subdivision step count. -/
@[simp] theorem dataOfCompleteSegment_parents_length {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2)
    (prepared :
      PreparedClearPathModels.CompleteSegment segment within owner) :
    (dataOfCompleteSegment curve differential sheet prepared).parents.length =
      prepared.subdivision.stepCount := by
  rw [dataOfCompleteSegment_parents]
  exact PreparedSubdivisionModelCore.centeredEdges_length
    curve differential sheet prepared.subdivision _

end

open Purelib.Data.Gaussian in
open Purelib.Geometry.Path.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
/-- Read the canonical centered chain of the original complete prepared segment on the supplied sheet. -/
@[expose] def ofCompleteSegment {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2)
    (prepared :
      PreparedClearPathModels.CompleteSegment segment within owner) :
    CenteredPathChain
      (prepared.centeredEdges curve differential sheet)
      (start := { coordinate := start, sheet := sheet })
      (finish := { coordinate := finish, sheet := sheet }) := by
  let centers :=
    PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
      differential sheet prepared.subdivision
  let chain := ofCenteredSubdivision curve differential sheet
    prepared.subdivision centers
  let startEqual := congrArg
    (fun coordinate : Basic.Canonical =>
      ({ coordinate := coordinate, sheet := sheet } : Lifted.Basic.LiftedPoint 2))
    prepared.start_eq
  let finishEqual := congrArg
    (fun coordinate : Basic.Canonical =>
      ({ coordinate := coordinate, sheet := sheet } : Lifted.Basic.LiftedPoint 2))
    prepared.finish_eq
  exact (chain.castStart startEqual).castFinish finishEqual

/-- Every retained parameter edge has a strictly increasing endpoint interval. -/
private def AllParameterEdgesProper :
    List ClearSheetContinuation.Subdivision.ParameterEdge -> Prop
  | [] => True
  | edge :: remaining =>
      edge.left.parameter < edge.right.parameter /\
        AllParameterEdgesProper remaining

/-- Strict endpoint ordering is preserved when concatenating parameter-edge lists. -/
private theorem allParameterEdgesProper_append : forall
    (first second :
      List ClearSheetContinuation.Subdivision.ParameterEdge),
    AllParameterEdgesProper first -> AllParameterEdgesProper second ->
      AllParameterEdgesProper (first ++ second)
  | [], _second, _firstProper, secondProper => secondProper
  | _ :: _, _second, firstProper, secondProper =>
      ⟨firstProper.1,
        allParameterEdgesProper_append _ _ firstProper.2 secondProper⟩

open Purelib.Curves.Hyperelliptic.Paths in
/-- The retained strict-parameter-edge predicate supplies strict ordering of every listed interval. -/
private theorem allParameterEdgesProper_of_strictParameterEdges : forall
    (edges :
      List ClearSheetContinuation.Subdivision.ParameterEdge),
    PreparedClearPathModels.PreparedPath.StrictParameterEdges
        edges ->
      AllParameterEdgesProper edges
  | [], _proper => trivial
  | _edge :: remaining, proper =>
      ⟨proper.1,
        allParameterEdgesProper_of_strictParameterEdges remaining proper.2⟩

/-- Every dyadic child interval of a strictly increasing original interval is strictly increasing. -/
private theorem dyadicEdges_allParameterEdgesProper : forall
    (depth : Nat) (left right : Endpoint),
    left.parameter < right.parameter ->
      AllParameterEdgesProper
        (ClearSheetContinuation.Subdivision.dyadicEdges depth
          left right)
  | 0, _left, _right, proper => ⟨proper, trivial⟩
  | depth + 1, left, right, proper => by
      let middle : Endpoint :=
        ⟨ClearSheetContinuation.midpoint left.parameter
            right.parameter,
          ClearSheetContinuation.midpoint_inside
            left.inside right.inside⟩
      apply allParameterEdgesProper_append
      · exact dyadicEdges_allParameterEdgesProper depth left middle
          (left_lt_midpoint proper)
      · exact dyadicEdges_allParameterEdgesProper depth middle right
          (midpoint_lt_right proper)

/-- Strict ordering of the projected parameter edges gives properness of the original centered parent list. -/
private theorem allParentsProper_of_parameterEdgesProper {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    {differential : Basic.Differential genus} :
    forall (parents : List (CenteredEdge curve differential)),
      AllParameterEdgesProper
        (parents.map
          PreparedSubdivisionModelCore.CenteredEdge.parameterEdge) ->
      PreparedDyadicRefinements.AllParentsProper parents
  | [], _proper => trivial
  | _ :: remaining, proper =>
      ⟨proper.1,
        allParentsProper_of_parameterEdgesProper remaining proper.2⟩

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- A complete segment built from dyadic mesh-safety evidence has proper centered parents. -/
theorem ofSafeDyadic_allParentsProper {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    (safe :
      PreparedSheetContinuation.Subdivision.DyadicMeshSafe segment
        PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint
        (PreparedClearPathModels.ownerAtStart segment owner) depth
        rootDiameter rootDiameterPositive) :
    PreparedDyadicRefinements.AllParentsProper
      ((PreparedClearPathModels.CompleteSegment.ofSafeDyadic
        segment within owner depth rootDiameter rootDiameterPositive safe).centeredEdges
          curve differential sheet) := by
  apply allParentsProper_of_parameterEdgesProper
  rw [PreparedClearPathModels.CompleteSegment.ofSafeDyadic_centeredEdges_parameterEdges]
  exact dyadicEdges_allParameterEdgesProper depth
    PreparedClearPathModels.zeroEndpoint
    PreparedClearPathModels.oneEndpoint (by decide)

/-- A successful complete-segment dyadic preparation has proper centered parents. -/
theorem ofTryDyadic_allParentsProper {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    {subdivision :
      PreparedSubdivisionModelCore.PreparedSubdivision segment within
        PreparedClearPathModels.zeroEndpoint
        (PreparedClearPathModels.ownerAtStart segment owner)}
    (success :
      PreparedSheetContinuation.Subdivision.tryDyadic segment
        within PreparedClearPathModels.zeroEndpoint
        PreparedClearPathModels.oneEndpoint
        (PreparedClearPathModels.ownerAtStart segment owner) depth
        rootDiameter rootDiameterPositive = some subdivision) :
    PreparedDyadicRefinements.AllParentsProper
      ((PreparedClearPathModels.CompleteSegment.ofTryDyadic
        segment within owner depth rootDiameter rootDiameterPositive
          success).centeredEdges curve differential sheet) := by
  apply allParentsProper_of_parameterEdgesProper
  rw [PreparedClearPathModels.CompleteSegment.ofTryDyadic_centeredEdges_parameterEdges
    curve differential segment within owner sheet depth rootDiameter
      rootDiameterPositive success]
  exact dyadicEdges_allParameterEdgesProper depth
    PreparedClearPathModels.zeroEndpoint
    PreparedClearPathModels.oneEndpoint (by decide)

end

open Purelib.Data.Gaussian in
/-- The retained centered parent list and chain of a checked dyadic path, with strict interval ordering.

Strict parameter ordering certifies the exact retained parents. The indexed
chain connects their original lifted endpoints on the displayed sheet. -/
structure CheckedDyadicCenteredState {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus) (sheet : Fin 2)
    (start finish : Basic.Canonical) where
  /-- The original ordered centered-edge list indexing the retained chain. -/ parents : List (CenteredEdge curve
    differential)
  /-- Every retained parent or child interval is strictly increasing, as indexed by this record. -/ proper :
    PreparedDyadicRefinements.AllParentsProper parents
  /-- The chain of this record's exact retained edge list at its original lifted endpoint indices. -/ chain :
    CenteredPathChain parents
    (start := { coordinate := start, sheet := sheet })
    (finish := { coordinate := finish, sheet := sheet })

constructive_injectivity CheckedDyadicCenteredState

open Purelib.Data.Gaussian in
/-- The retained centered parent list and chain of a prepared path on the fixed original sheet.

The chain follows the retained parent list in order and preserves the
original path endpoints on the displayed sheet. -/
structure PreparedPathCenteredData {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus) (sheet : Fin 2)
    (start finish : Basic.Canonical) where
  /-- The original ordered centered-edge list indexing the retained chain. -/ parents : List (CenteredEdge curve
    differential)
  /-- The chain of this record's exact retained edge list at its original lifted endpoint indices. -/ chain :
    CenteredPathChain parents
    (start := { coordinate := start, sheet := sheet })
    (finish := { coordinate := finish, sheet := sheet })

constructive_injectivity PreparedPathCenteredData

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- Concatenate canonical centered data from the original complete prepared segments.

The resulting chain preserves the original path endpoints, ordered segment occurrences and sheet, using each segment's
retained subdivision. -/
@[expose] def ofPreparedPath {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) {ambient : Box} :
    forall {start finish : Basic.Canonical}
      {path : Geometry.ClearPath curve.polynomial ambient start finish}
      {owner : Owner (curve.polynomial.eval start)},
      PreparedClearPathModels.PreparedPath path owner ->
        PreparedPathCenteredData curve differential sheet start finish
  | _, _, .nil point, _, .nil _ _owner =>
      { parents := []
        chain := .nil _ }
  | _, _, .cons _head _tail, _,
      .cons _ _ _owner _headWithin preparedHead preparedTail =>
      let headData :=
        dataOfCompleteSegment curve differential sheet preparedHead
      let tailData := ofPreparedPath curve differential sheet preparedTail
      { parents :=
          headData.parents ++ tailData.parents
        chain :=
          headData.chain.append tailData.chain }
termination_by structural _ _ path _ _ => path

/-- The original prepared path's real integral lower reading equals that of its retained centered parent list. -/
theorem ofPreparedPath_integralRealLower {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) {ambient : Box} :
    forall {start finish : Basic.Canonical}
      {path : Geometry.ClearPath curve.polynomial ambient start finish}
      {owner : Owner (curve.polynomial.eval start)}
      (prepared : PreparedClearPathModels.PreparedPath path owner),
      prepared.integralRealLower curve differential sheet =
        PreparedSubdivisionModelCore.centeredEdgesIntegralRealLower
          (ofPreparedPath curve differential sheet prepared).parents
  | _, _, .nil _point, _, .nil _ _owner => rfl
  | _, _, .cons _head _tail, _,
      .cons _ _ _owner _headWithin preparedHead preparedTail => by
      simp only [PreparedClearPathModels.PreparedPath.integralRealLower,
        ofPreparedPath,
        PreparedSubdivisionModelCore.centeredEdgesIntegralRealLower_append,
        dataOfCompleteSegment_parents]
      have headEqual :
          preparedHead.integralRealLower curve differential sheet =
            PreparedSubdivisionModelCore.centeredEdgesIntegralRealLower
              (preparedHead.centeredEdges curve differential sheet) := by
        unfold PreparedClearPathModels.CompleteSegment.integralRealLower
          PreparedClearPathModels.CompleteSegment.centeredEdges
        exact
          PreparedSubdivisionModelCore.preparedSubdivisionIntegralRealLower_eq_centeredEdges
            curve differential sheet preparedHead.subdivision
              (PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
                differential sheet preparedHead.subdivision)
      rw [headEqual,
        ofPreparedPath_integralRealLower curve differential sheet preparedTail]

/-- The original prepared path's directional integral lower reading equals that of its retained centered parent list. -/
theorem ofPreparedPath_directionalIntegralLower {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) (direction : Basic.Canonical)
    {ambient : Box} :
    forall {start finish : Basic.Canonical}
      {path : Geometry.ClearPath curve.polynomial ambient start finish}
      {owner : Owner (curve.polynomial.eval start)}
      (prepared : PreparedClearPathModels.PreparedPath path owner),
      prepared.directionalIntegralLower curve differential sheet direction =
        PreparedSubdivisionModelCore.centeredEdgesDirectionalIntegralLower
          direction (ofPreparedPath curve differential sheet prepared).parents
  | _, _, .nil _point, _, .nil _ _owner => rfl
  | _, _, .cons _head _tail, _,
      .cons _ _ _owner _headWithin preparedHead preparedTail => by
      simp only [
        PreparedClearPathModels.PreparedPath.directionalIntegralLower,
        ofPreparedPath,
        PreparedSubdivisionModelCore.centeredEdgesDirectionalIntegralLower_append,
        dataOfCompleteSegment_parents]
      have headEqual :
          preparedHead.directionalIntegralLower curve differential sheet
              direction =
            PreparedSubdivisionModelCore.centeredEdgesDirectionalIntegralLower
              direction
                (preparedHead.centeredEdges curve differential sheet) := by
        unfold
          PreparedClearPathModels.CompleteSegment.directionalIntegralLower
          PreparedClearPathModels.CompleteSegment.centeredEdges
        exact
          PreparedSubdivisionModelCore.preparedSubdivisionDirectionalIntegralLower_eq_centeredEdges
            curve differential sheet direction preparedHead.subdivision
              (PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
                differential sheet preparedHead.subdivision)
      rw [headEqual,
        ofPreparedPath_directionalIntegralLower curve differential sheet
          direction preparedTail]

/-- The centered parent list of a prepared path has exactly its retained total step count. -/
@[simp] theorem ofPreparedPath_parents_length {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) {ambient : Box} :
    forall {start finish : Basic.Canonical}
      {path : Geometry.ClearPath curve.polynomial ambient start finish}
      {owner : Owner (curve.polynomial.eval start)}
      (prepared : PreparedClearPathModels.PreparedPath path owner),
      (ofPreparedPath curve differential sheet prepared).parents.length =
        prepared.stepCount
  | _, _, .nil point, _, .nil _ _owner => rfl
  | _, _, .cons _head _tail, _,
      .cons _ _ _owner _headWithin preparedHead preparedTail => by
      rewrite [ofPreparedPath, PreparedClearPathModels.PreparedPath.stepCount,
        Append.length_append, dataOfCompleteSegment_parents_length,
        ofPreparedPath_parents_length curve differential sheet preparedTail]
      exact Eq.refl _

/-- Strict parameter-edge ordering in the original prepared path gives properness of its centered parents. -/
theorem ofPreparedPath_allParentsProper_of_allEdgesProper {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) {ambient : Box} :
    forall {start finish : Basic.Canonical}
      {path : Geometry.ClearPath curve.polynomial ambient start finish}
      {owner : Owner (curve.polynomial.eval start)}
      (prepared : PreparedClearPathModels.PreparedPath path owner),
      PreparedClearPathModels.PreparedPath.AllEdgesProper
          prepared ->
        PreparedDyadicRefinements.AllParentsProper
          ((ofPreparedPath curve differential sheet prepared).parents)
  | _, _, .nil _point, _, .nil _ _owner, _proper => trivial
  | _, _, .cons _head _tail, _,
      .cons _ _ _owner _headWithin preparedHead preparedTail, proper => by
      apply allParentsProper_append
      · apply allParentsProper_of_parameterEdgesProper
        rw [dataOfCompleteSegment_parents,
          PreparedClearPathModels.CompleteSegment.centeredEdges_parameterEdges]
        exact allParameterEdgesProper_of_strictParameterEdges _ proper.1
      · exact ofPreparedPath_allParentsProper_of_allEdgesProper curve
          differential sheet preparedTail proper.2

/-- A successful dyadic preparation of the original clear path has proper centered parents. -/
theorem ofPreparedPath_allParentsProper_of_tryDyadic {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter) :
    forall {ambient : Box} {start finish : Basic.Canonical}
      (path : Geometry.ClearPath curve.polynomial ambient start finish)
      (within : path.WithinAmbient)
      (owner : Owner (curve.polynomial.eval start))
      (prepared :
        PreparedClearPathModels.PreparedPath path owner),
      PreparedClearPathModels.PreparedPath.tryDyadic path within
          owner depth rootDiameter rootDiameterPositive = some prepared ->
        PreparedDyadicRefinements.AllParentsProper
          ((ofPreparedPath curve differential sheet prepared).parents) := by
  intro ambient start finish path
  induction path with
  | nil point =>
      intro _within _owner _prepared success
      simp only
        [PreparedClearPathModels.PreparedPath.tryDyadic] at success
      cases success
      simpa only [ofPreparedPath] using
        (show PreparedDyadicRefinements.AllParentsProper [] from
          trivial)
  | cons head tail inductionHypothesis =>
      intro within owner _prepared success
      rw [PreparedClearPathModels.PreparedPath.tryDyadic] at success
      dsimp only at success
      split at success
      next => contradiction
      next subdivision headSuccess =>
        split at success
        next => contradiction
        next preparedTail tailSuccess =>
          cases success
          let preparedHead :=
            PreparedClearPathModels.CompleteSegment.ofTryDyadic
              head within.head owner depth rootDiameter rootDiameterPositive
                headSuccess
          simpa only [ofPreparedPath, dataOfCompleteSegment_parents] using
            allParentsProper_append
              (ofTryDyadic_allParentsProper curve differential head
                within.head owner sheet depth rootDiameter
                  rootDiameterPositive headSuccess)
              (inductionHypothesis within.tail preparedHead.finishOwner
                preparedTail tailSuccess)

/-- A checked dyadic path's retained preparation has proper centered parents. -/
theorem ofCheckedDyadic_prepared_allParentsProper {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) {depth : Nat} {rootDiameter : Fraction.Rational}
    {rootDiameterPositive : 0 < rootDiameter}
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (checked :
      PreparedClearPathModels.PreparedPath.CheckedDyadic depth
        rootDiameter rootDiameterPositive path owner) :
    PreparedDyadicRefinements.AllParentsProper
      ((ofPreparedPath curve differential sheet checked.prepared).parents) := by
  induction checked with
  | nil =>
      simp only [PreparedClearPathModels.PreparedPath.CheckedDyadic.prepared,
        ofPreparedPath]
      trivial
  | cons head tail owner headWithin headSafe remaining inductionHypothesis =>
      simp only [PreparedClearPathModels.PreparedPath.CheckedDyadic.prepared,
        ofPreparedPath]
      simpa only [dataOfCompleteSegment_parents] using
        (allParentsProper_append
          (ofSafeDyadic_allParentsProper curve differential head headWithin
            owner sheet depth rootDiameter rootDiameterPositive headSafe)
          inductionHypothesis)

/-- Package the original checked dyadic path's centered data with its proved properness. -/
@[expose] def ofCheckedDyadic {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) {depth : Nat} {rootDiameter : Fraction.Rational}
    {rootDiameterPositive : 0 < rootDiameter}
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (checked :
      PreparedClearPathModels.PreparedPath.CheckedDyadic depth
        rootDiameter rootDiameterPositive path owner) :
    CheckedDyadicCenteredState curve differential sheet start finish :=
  let data := ofPreparedPath curve differential sheet checked.prepared
  { parents := data.parents
    proper := ofCheckedDyadic_prepared_allParentsProper curve differential
      sheet checked
    chain := data.chain }

/-- The checked centered state's parent count equals its original prepared path's step count. -/
@[simp] theorem ofCheckedDyadic_parents_length {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) {depth : Nat} {rootDiameter : Fraction.Rational}
    {rootDiameterPositive : 0 < rootDiameter}
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (checked :
      PreparedClearPathModels.PreparedPath.CheckedDyadic depth
        rootDiameter rootDiameterPositive path owner) :
    (ofCheckedDyadic curve differential sheet checked).parents.length =
      checked.prepared.stepCount := by
  unfold ofCheckedDyadic
  exact ofPreparedPath_parents_length curve differential sheet checked.prepared

/-- A complete segment built from executed dyadic mesh safety has proper centered parents. -/
theorem ofExecutedDyadic_allParentsProper {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    (safe :
      PreparedSheetContinuation.Subdivision.ExecutedDyadicMeshSafe
        segment within PreparedClearPathModels.zeroEndpoint
          PreparedClearPathModels.oneEndpoint
            (PreparedClearPathModels.ownerAtStart segment owner)
              depth rootDiameter rootDiameterPositive) :
    PreparedDyadicRefinements.AllParentsProper
      ((PreparedClearPathModels.CompleteSegment.ofExecutedDyadic
        segment within owner depth rootDiameter rootDiameterPositive
          safe).centeredEdges curve differential sheet) := by
  apply allParentsProper_of_parameterEdgesProper
  rw [PreparedClearPathModels.CompleteSegment.centeredEdges_parameterEdges,
    PreparedClearPathModels.CompleteSegment.ofExecutedDyadic_parameterEdges]
  exact dyadicEdges_allParameterEdgesProper depth
    PreparedClearPathModels.zeroEndpoint
    PreparedClearPathModels.oneEndpoint (by decide)

/-- Construct a proper centered chain directly from the original executed checked dyadic path.

The head uses its retained executed subdivision and joins the recursively retained tail without replacing the original
root owners. -/
@[expose] def ofExecutedCheckedDyadic {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) {depth : Nat} {rootDiameter : Fraction.Rational}
    {rootDiameterPositive : 0 < rootDiameter}
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (checked :
      PreparedClearPathModels.PreparedPath.ExecutedCheckedDyadic
        depth rootDiameter rootDiameterPositive path owner) :
    CheckedDyadicCenteredState curve differential sheet start finish :=
  match checked with
  | .nil point _owner =>
      { parents := []
        proper := trivial
        chain := .nil _ }
  | .cons head _tail owner headWithin headSafe remaining =>
      let preparedHead :=
        PreparedClearPathModels.CompleteSegment.ofExecutedDyadic
          head headWithin owner depth rootDiameter rootDiameterPositive headSafe
      let tailState := ofExecutedCheckedDyadic curve differential sheet
        remaining
      { parents :=
          preparedHead.centeredEdges curve differential sheet ++
            tailState.parents
        proper :=
          allParentsProper_append
            (ofExecutedDyadic_allParentsProper curve differential head
              headWithin owner sheet depth rootDiameter rootDiameterPositive
                headSafe)
            tailState.proper
        chain :=
          (ofCompleteSegment curve differential sheet preparedHead).append
            tailState.chain }
  termination_by structural checked

/-- The directly constructed executed centered state has exactly the parent list read from its retained prepared path.
-/
theorem ofExecutedCheckedDyadic_parents_eq_ofPreparedPath {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) {depth : Nat} {rootDiameter : Fraction.Rational}
    {rootDiameterPositive : 0 < rootDiameter} :
    forall {ambient : Box} {start finish : Basic.Canonical}
      {path : Geometry.ClearPath curve.polynomial ambient start finish}
      {owner : Owner (curve.polynomial.eval start)}
      (checked :
        PreparedClearPathModels.PreparedPath.ExecutedCheckedDyadic
          depth rootDiameter rootDiameterPositive path owner),
      (ofExecutedCheckedDyadic curve differential sheet checked).parents =
        (ofPreparedPath curve differential sheet checked.prepared).parents := by
  intro ambient start finish path owner checked
  induction checked with
  | nil point owner => rfl
  | cons head tail owner headWithin headSafe remaining ih =>
      simp only [ofExecutedCheckedDyadic,
        PreparedClearPathModels.PreparedPath.ExecutedCheckedDyadic.prepared,
        ofPreparedPath]
      rw [dataOfCompleteSegment_parents,
        ih]

/-- The complete segment has one canonical centered edge per retained subdivision step. -/
theorem completeSegment_centeredEdges_length {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2)
    (prepared :
      PreparedClearPathModels.CompleteSegment segment within owner) :
    (prepared.centeredEdges curve differential sheet).length =
      prepared.subdivision.stepCount := by
  unfold PreparedClearPathModels.CompleteSegment.centeredEdges
  exact centeredEdges_length_eq_stepCount curve differential sheet
    prepared.subdivision _

end

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
/-- Recasting canonical subdivision centers to their own differential preserves the exact centered-edge list. -/
private theorem canonicalCenteredEdges_recast_self {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient} {left : Endpoint}
    {owner : Owner (curve.polynomial.eval
      (segment.pointAt left.parameter))}
    (sheet : Fin 2) :
    forall (subdivision :
      PreparedSheetContinuation.Subdivision segment within left
        owner),
      (PreparedSubdivisionModelCore.centeredEdges curve differential
          sheet subdivision
            (PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
              differential sheet subdivision)).map
          (recastCenteredEdge differential) =
        PreparedSubdivisionModelCore.centeredEdges curve differential
          sheet subdivision
            (PreparedSubdivisionAutomaticModels.canonicalCenterStates curve
              differential sheet subdivision)
  | .stop _ _ => rfl
  | .next _ _ _ _ _ _ remaining => by
      simp only [PreparedSubdivisionModelCore.centeredEdges,
        PreparedSubdivisionAutomaticModels.canonicalCenterStates,
        List.map_cons, recastCenteredEdge]
      rw [recastPreparedEdge_self]
      rw [canonicalCenteredEdges_recast_self curve differential sheet
        remaining]

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- Recasting a complete segment's canonical centers to their own differential preserves its centered-edge list. -/
theorem completeSegment_centeredEdges_recast_self {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    {ambient : Box} {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)}
    (sheet : Fin 2)
    (prepared :
      PreparedClearPathModels.CompleteSegment segment within owner) :
    (prepared.centeredEdges curve differential sheet).map
        (recastCenteredEdge differential) =
      prepared.centeredEdges curve differential sheet := by
  unfold PreparedClearPathModels.CompleteSegment.centeredEdges
  exact canonicalCenteredEdges_recast_self curve differential sheet
    prepared.subdivision

/-- Recasting the canonical centered parents of a prepared path to their own differential preserves the exact list. -/
theorem ofPreparedPath_recast_self {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) :
    forall {ambient : Box} {start finish : Basic.Canonical}
      {path : Geometry.ClearPath curve.polynomial ambient start finish}
      {owner : Owner (curve.polynomial.eval start)}
      (prepared : PreparedClearPathModels.PreparedPath path owner),
      (ofPreparedPath curve differential sheet prepared).parents.map
          (recastCenteredEdge differential) =
        (ofPreparedPath curve differential sheet prepared).parents := by
  intro ambient start finish path owner prepared
  induction prepared with
  | nil point owner =>
      exact Eq.refl _
  | cons head tail owner headWithin preparedHead preparedTail ih =>
      simp only [ofPreparedPath, Map.map_append]
      rw [dataOfCompleteSegment_parents,
        completeSegment_centeredEdges_recast_self curve differential sheet
          preparedHead,
        ih]

/-- The successful dyadic preparation equation supplies properness of its exact centered parent list. -/
theorem ofPreparedPath_allParentsProper_ofTryDyadic {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter) :
    forall {ambient : Box} {start finish : Basic.Canonical}
      (path : Geometry.ClearPath curve.polynomial ambient start finish)
      (within : path.WithinAmbient)
      (owner : Owner (curve.polynomial.eval start))
      {prepared : PreparedClearPathModels.PreparedPath path owner},
      PreparedClearPathModels.PreparedPath.tryDyadic path within
          owner depth rootDiameter rootDiameterPositive = some prepared ->
        PreparedDyadicRefinements.AllParentsProper
          (ofPreparedPath curve differential sheet prepared).parents := by
  intro ambient start finish path within owner prepared success
  exact ofPreparedPath_allParentsProper_of_tryDyadic curve differential sheet
    depth rootDiameter rootDiameterPositive path within owner prepared success

/-- Package a successful dyadic path preparation as its proper centered parent list and chain. -/
@[expose] def ofTryDyadic {genus : Nat}
    (curve : Basic.HyperellipticCurve genus)
    (differential : Basic.Differential genus)
    (sheet : Fin 2) (depth : Nat) (rootDiameter : Fraction.Rational)
    (rootDiameterPositive : 0 < rootDiameter)
    {ambient : Box} {start finish : Basic.Canonical}
    (path : Geometry.ClearPath curve.polynomial ambient start finish)
    (within : path.WithinAmbient)
    (owner : Owner (curve.polynomial.eval start))
    {prepared : PreparedClearPathModels.PreparedPath path owner}
    (success : PreparedClearPathModels.PreparedPath.tryDyadic path
      within owner depth rootDiameter rootDiameterPositive = some prepared) :
    CheckedDyadicCenteredState curve differential sheet start finish :=
  let centered := ofPreparedPath curve differential sheet prepared
  { parents := centered.parents
    proper := ofPreparedPath_allParentsProper_ofTryDyadic curve differential
      sheet depth rootDiameter rootDiameterPositive path within owner success
    chain := centered.chain }

end

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
/-- Sum the requested-diameter complete-segment weighted bounds along the original clear path. -/
@[expose] def dyadicPathTotalWeightedBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    (rootDiameter : Fraction.Rational) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    (path : Geometry.ClearPath curve.polynomial ambient start finish) : Fraction.Rational :=
  match path with
  | .nil _point => 0
  | .cons head tail =>
      completeDyadicTotalWeightedBound differential head rootDiameter depth +
        dyadicPathTotalWeightedBound differential rootDiameter depth tail
  termination_by structural path

/-- Sum the upward dyadic rounded requested-diameter weighted bounds over the original path segments. -/
@[expose] def dyadicPathTotalWeightedDyadicBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    (rootDiameter : Fraction.Rational) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    (path : Geometry.ClearPath curve.polynomial ambient start finish) : Fraction.Rational :=
  match path with
  | .nil _point => 0
  | .cons head tail =>
      completeDyadicTotalWeightedDyadicBound differential head rootDiameter
          depth +
        dyadicPathTotalWeightedDyadicBound differential rootDiameter depth tail
  termination_by structural path

/-- For a nonnegative requested diameter, the summed dyadic rounded estimates dominate the path's weighted bound. -/
theorem dyadicPathTotalWeightedBound_le_dyadicBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    {rootDiameter : Fraction.Rational} (rootDiameterNonnegative : 0 <= rootDiameter)
    (depth : Nat) {ambient : Box} {start finish : Basic.Canonical}
    (path : Geometry.ClearPath curve.polynomial ambient start finish) :
    dyadicPathTotalWeightedBound differential rootDiameter depth path <=
      dyadicPathTotalWeightedDyadicBound differential rootDiameter depth
        path := by
  induction path with
  | nil point => exact le_rfl
  | cons head tail inductionHypothesis =>
      unfold dyadicPathTotalWeightedBound
        dyadicPathTotalWeightedDyadicBound
      exact add_le_add
        (completeDyadicTotalWeightedBound_le_dyadicBound differential head
          rootDiameterNonnegative depth)
        inductionHypothesis

/-- Sum the natural-ceiling requested-diameter squared-integral estimates over the original path segments. -/
@[expose] def dyadicPathIntegralNormSqCeilBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus)
    (rootDiameter : Fraction.Rational) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    (path : Geometry.ClearPath curve.polynomial ambient start finish) : Fraction.Rational :=
  match path with
  | .nil _point => 0
  | .cons head tail =>
      completeDyadicIntegralNormSqCeilBound differential head rootDiameter
          depth +
        dyadicPathIntegralNormSqCeilBound differential rootDiameter depth tail
  termination_by structural path

end

section
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- Sum complete-segment weighted bounds using each segment's actual retained root-diameter maximum. -/
@[expose] def preparedPathTotalWeightedBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (prepared : PreparedClearPathModels.PreparedPath path owner) :
    Fraction.Rational :=
  match prepared with
  | .nil _point _owner => 0
  | .cons head _tail owner headWithin preparedHead preparedTail =>
      completePreparedDyadicTotalWeightedBound differential head headWithin
          owner preparedHead depth +
        preparedPathTotalWeightedBound differential depth preparedTail

/-- Sum upward dyadic rounded weighted bounds from the original segments' actual retained root diameters. -/
@[expose] def preparedPathTotalWeightedDyadicBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (prepared : PreparedClearPathModels.PreparedPath path owner) :
    Fraction.Rational :=
  match prepared with
  | .nil _point _owner => 0
  | .cons head _tail owner headWithin preparedHead preparedTail =>
      completePreparedDyadicTotalWeightedDyadicBound differential head
          headWithin owner preparedHead depth +
        preparedPathTotalWeightedDyadicBound differential depth preparedTail

/-- The sum of upward rounded actual-cache estimates dominates the prepared path's weighted bound. -/
theorem preparedPathTotalWeightedBound_le_dyadicBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (prepared : PreparedClearPathModels.PreparedPath path owner) :
    preparedPathTotalWeightedBound differential depth prepared <=
      preparedPathTotalWeightedDyadicBound differential depth prepared := by
  induction prepared with
  | nil point owner => exact le_rfl
  | cons head tail owner headWithin preparedHead preparedTail
      inductionHypothesis =>
      unfold preparedPathTotalWeightedBound
        preparedPathTotalWeightedDyadicBound
      exact add_le_add
        (completePreparedDyadicTotalWeightedBound_le_dyadicBound differential
          head headWithin owner preparedHead depth)
        inductionHypothesis

/-- Sum squared-integral estimates using each original prepared segment's actual cached root diameters. -/
@[expose] def preparedPathIntegralNormSqSumBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (prepared : PreparedClearPathModels.PreparedPath path owner) :
    Fraction.Rational :=
  match prepared with
  | .nil _point _owner => 0
  | .cons head _tail owner headWithin preparedHead preparedTail =>
      completePreparedDyadicIntegralNormSqSumBound differential head headWithin
          owner preparedHead depth +
        preparedPathIntegralNormSqSumBound differential depth preparedTail

/-- Sum natural-ceiling squared-integral residual estimates from the actual cached segment diameters. -/
@[expose] def preparedPathIntegralNormSqCeilBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (prepared : PreparedClearPathModels.PreparedPath path owner) :
    Fraction.Rational :=
  match prepared with
  | .nil _point _owner => 0
  | .cons head _tail owner headWithin preparedHead preparedTail =>
      completePreparedDyadicIntegralNormSqCeilBound differential head
          headWithin owner preparedHead depth +
        preparedPathIntegralNormSqCeilBound differential depth preparedTail

/-- The summed natural-ceiling estimates dominate the prepared path's squared-integral sum bound. -/
theorem preparedPathIntegralNormSqSumBound_le_ceilBound {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (prepared : PreparedClearPathModels.PreparedPath path owner) :
    preparedPathIntegralNormSqSumBound differential depth prepared <=
      preparedPathIntegralNormSqCeilBound differential depth prepared := by
  induction prepared with
  | nil point owner => exact le_rfl
  | cons head tail owner headWithin preparedHead preparedTail
      inductionHypothesis =>
      unfold preparedPathIntegralNormSqSumBound
        preparedPathIntegralNormSqCeilBound
      exact add_le_add
        (completePreparedDyadicIntegralNormSqSumBound_le_ceilBound differential
          head headWithin owner preparedHead depth)
        inductionHypothesis

end

/-- The two scalar preflight estimates aggregated over an original prepared path.

The record stores weighted-allowance and squared-integral estimates; the shared computation and projection laws identify
their exact segment sums. -/
structure PreparedPathPreflightBounds where
  /-- The upward rounded estimate of the retained total weighted allowance. -/ totalWeighted : Fraction.Rational
  /-- The natural-ceiling estimate for the retained sum of squared integral samples. -/ integralNormSqSum :
    Fraction.Rational

constructive_injectivity PreparedPathPreflightBounds

open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Paths
/-- Compute both path preflight estimates together from the original retained segment preparations.

Each head shares its local-error calculation between both estimates, and the retained tail contributes its corresponding
pair of sums. -/
@[expose] def preparedPathPreflightBounds {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (prepared : PreparedClearPathModels.PreparedPath path owner) :
    PreparedPathPreflightBounds :=
  match prepared with
  | .nil _point _owner =>
      { totalWeighted := 0
        integralNormSqSum := 0 }
  | .cons head _tail owner headWithin preparedHead preparedTail =>
      let headBounds := completePreparedDyadicPreflightBounds differential head
        headWithin owner preparedHead depth
      let tailBounds := preparedPathPreflightBounds differential depth
        preparedTail
      { totalWeighted :=
          headBounds.totalWeighted + tailBounds.totalWeighted
        integralNormSqSum :=
          headBounds.integralNormSqSum + tailBounds.integralNormSqSum }

/-- The shared path preflight computation returns exactly the summed upward dyadic weighted estimate. -/
@[simp] theorem preparedPathPreflightBounds_totalWeighted {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (prepared : PreparedClearPathModels.PreparedPath path owner) :
    (preparedPathPreflightBounds differential depth prepared).totalWeighted =
      preparedPathTotalWeightedDyadicBound differential depth prepared := by
  induction prepared with
  | nil point owner => rfl
  | cons head tail owner headWithin preparedHead preparedTail
      inductionHypothesis =>
      unfold preparedPathPreflightBounds preparedPathTotalWeightedDyadicBound
      change
        (completePreparedDyadicPreflightBounds differential head headWithin
            owner preparedHead depth).totalWeighted +
          (preparedPathPreflightBounds differential depth
            preparedTail).totalWeighted = _
      rw [completePreparedDyadicPreflightBounds_totalWeighted,
        inductionHypothesis]

/-- The shared path preflight computation returns exactly the summed natural-ceiling squared-integral estimate. -/
@[simp] theorem preparedPathPreflightBounds_integralNormSqSum {genus : Nat}
    {curve : Basic.HyperellipticCurve genus}
    (differential : Basic.Differential genus) (depth : Nat)
    {ambient : Box} {start finish : Basic.Canonical}
    {path : Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)}
    (prepared : PreparedClearPathModels.PreparedPath path owner) :
    (preparedPathPreflightBounds differential depth prepared).integralNormSqSum =
      preparedPathIntegralNormSqCeilBound differential depth prepared := by
  induction prepared with
  | nil point owner => rfl
  | cons head tail owner headWithin preparedHead preparedTail
      inductionHypothesis =>
      unfold preparedPathPreflightBounds preparedPathIntegralNormSqCeilBound
      change
        (completePreparedDyadicPreflightBounds differential head headWithin
            owner preparedHead depth).integralNormSqSum +
          (preparedPathPreflightBounds differential depth
            preparedTail).integralNormSqSum = _
      rw [completePreparedDyadicPreflightBounds_integralNormSqSum,
        inductionHypothesis]

end CenteredPathChain

end Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements
