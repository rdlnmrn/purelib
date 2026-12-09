module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Refinement
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.GetD
import Purelib.Data.List.Map

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling.PaidVertices

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}
  (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}
  (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) radius branch initial requested degree budget)
  (intervals : List Subdivision.ParameterEdge) {spatialDepth : Nat}
  (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
  (additional : Nat) (depthRead : depth radius branch vertices = spatialDepth + additional)

include intervalsRead depthRead in
/-- The entire paid word is the ordered interpolation of each spatial child's unit target word.

The same retained intervals determine the original child order and signs.
Every local target is retained, including the interior targets at positive
additional depth.
-/
public theorem targets_refine_intervals :
    targets radius branch vertices = intervals.flatMap (fun interval =>
      (Subdivision.dyadicTargets additional .first .last).map
        (fun point => interval.interpolate point.parameter point.inside)) := by
  have native := (targets_dyadic radius branch vertices).trans
    (congrArg (fun depth => Subdivision.dyadicTargets depth .first .last) depthRead)
  exact native.trans ((Subdivision.dyadicTargets_refine spatialDepth additional .first .last).trans
    ((congrArg (List.flatMap (fun interval : Subdivision.ParameterEdge =>
      Subdivision.dyadicTargets additional interval.left interval.right)) intervalsRead.symm).trans
      (Flatten.flatMap_congr_direct _ _ intervals
        (fun interval _ => (interval.interpolate_unitTargets additional).symm))))

include intervalsRead depthRead in
/-- The retained paid word has one complete normalized block per actual spatial child. -/
private theorem target_length_refinement :
    (targets radius branch vertices).length =
      (Subdivision.dyadicTargets additional .first .last).length * intervals.length := by
  let unitTargets := Subdivision.dyadicTargets additional .first .last
  let block := fun interval : Subdivision.ParameterEdge =>
    unitTargets.map (fun point => interval.interpolate point.parameter point.inside)
  exact (congrArg List.length (targets_refine_intervals radius branch vertices intervals
    intervalsRead additional depthRead)).trans
    ((Flatten.flatMap_length_of_constant intervals block unitTargets.length
      (fun interval _ => Map.length_map _ unitTargets)).trans (Nat.mul_comm _ _))

include intervalsRead depthRead in
/-- Read the original paid occurrence for a bounded spatial child and one bounded local target. -/
public def refinedTargetIndex (child : Fin intervals.length)
    (clock : Fin (Subdivision.dyadicTargets additional .first .last).length) :
    Fin (targets radius branch vertices).length :=
  Fin.cast (target_length_refinement radius branch vertices intervals intervalsRead additional depthRead).symm
    (Fin.Product.Code.encode child clock)

/-- The original target position is the row-major position in the ordered normalized blocks. -/
public theorem refinedTargetIndex_val (child : Fin intervals.length)
    (clock : Fin (Subdivision.dyadicTargets additional .first .last).length) :
    (refinedTargetIndex radius branch vertices intervals intervalsRead additional depthRead child clock).val =
      (Subdivision.dyadicTargets additional .first .last).length * child.val + clock.val := (rfl)

/-- A bounded paid target is the original normalized clock interpolated in its actual spatial child. -/
public theorem refinedTarget_eq (child : Fin intervals.length)
    (clock : Fin (Subdivision.dyadicTargets additional .first .last).length) :
    let point := (Subdivision.dyadicTargets additional .first .last).get clock
    (targets radius branch vertices).get
      (refinedTargetIndex radius branch vertices intervals intervalsRead additional depthRead child clock) =
    (intervals.get child).interpolate point.parameter point.inside := by
  let unitTargets := Subdivision.dyadicTargets additional .first .last
  let block := fun interval : Subdivision.ParameterEdge =>
    unitTargets.map (fun point => interval.interpolate point.parameter point.inside)
  let index := refinedTargetIndex radius branch vertices intervals intervalsRead additional depthRead child clock
  have lengths : ∀ interval ∈ intervals, (block interval).length = unitTargets.length :=
    fun _interval _member => Map.length_map _ unitTargets
  have offset : index.val = child.val * unitTargets.length + clock.val :=
    (refinedTargetIndex_val radius branch vertices intervals intervalsRead additional depthRead child clock).trans
      (congrArg (fun value => value + clock.val) (Nat.mul_comm unitTargets.length child.val))
  have bound := Flatten.flatMap_index_lt intervals block unitTargets.length lengths child clock
  have read := Flatten.getElem_flatMap_uniform intervals block unitTargets.length lengths
    child.val child.isLt clock.val clock.isLt bound
  let interpolate := fun point : Subdivision.Endpoint =>
    (intervals.get child).interpolate point.parameter point.inside
  have localBound : clock.val < (unitTargets.map interpolate).length :=
    clock.isLt.trans_eq (Map.length_map interpolate unitTargets).symm
  exact ((getElem_congr (targets_refine_intervals radius branch vertices intervals intervalsRead
    additional depthRead) offset index.isLt).trans read).trans
    (Map.getElem_map interpolate unitTargets clock.val clock.isLt localBound)

include intervalsRead in
/-- Locate one full aligned host child edge in its original paid native trace edge.

The native trace and spatial host grids are both the retained original
dyadic words. The index uses the given bounded host position and its
bounded child. The returned native ordinal pays both whole child
endpoints in forward order, including a child ending at a trace seam.
-/
public def refinedTraceParent
    (host : Fin intervals.length)
    (child : Fin (Subdivision.dyadicEdges additional (intervals.get host).left (intervals.get host).right).length)
    (traceFits : depth radius branch vertices ≤ spatialDepth + additional) :
    let trace := Subdivision.parameterEdgesFrom .first (targets radius branch vertices)
    let edge := (Subdivision.dyadicEdges additional (intervals.get host).left (intervals.get host).right).get child
    {parent : Fin trace.length //
      (trace.get parent).left.parameter ≤ edge.left.parameter ∧ edge.left.parameter ≤ edge.right.parameter ∧
        edge.right.parameter ≤ (trace.get parent).right.parameter} := by
  let trace := Subdivision.parameterEdgesFrom .first (targets radius branch vertices)
  let traceDepth := depth radius branch vertices
  let extra := spatialDepth + additional - traceDepth
  let hostIndex := Fin.cast (congrArg List.length intervalsRead) host
  have hostRead := Data.List.at_cast intervalsRead host
  let children := fun edge : Subdivision.ParameterEdge => Subdivision.dyadicEdges additional edge.left edge.right
  have childWord := congrArg children hostRead.symm
  let localIndex := Fin.cast (congrArg List.length childWord) child
  let childIndex := Subdivision.refinedEdgeIndex spatialDepth additional .first .last hostIndex localIndex
  have childRead := (Subdivision.refinedEdge_eq spatialDepth additional .first .last hostIndex localIndex).trans
    (Data.List.at_cast childWord child)
  have alignedDepth : traceDepth + extra = spatialDepth + additional := Nat.add_sub_of_le traceFits
  have aligned := congrArg (fun value => Subdivision.dyadicEdges value .first .last) alignedDepth.symm
  let alignedIndex := Fin.cast (congrArg List.length aligned) childIndex
  have traceWord : trace = Subdivision.dyadicEdges traceDepth .first .last :=
    (congrArg (Subdivision.parameterEdgesFrom .first) (targets_dyadic radius branch vertices)).trans
      (Subdivision.parameterEdgesFrom_dyadicTargets traceDepth .first .last)
  let coarse := Subdivision.refinedParentIndex traceDepth extra .first .last alignedIndex
  let parent := Fin.cast (congrArg List.length traceWord.symm) coarse
  have parentRead := Data.List.at_cast traceWord.symm coarse
  have edgeRead := (Data.List.at_cast aligned childIndex).trans childRead
  let bound (original refined : Subdivision.ParameterEdge) : Prop :=
    original.left.parameter ≤ refined.left.parameter ∧ refined.left.parameter ≤ refined.right.parameter ∧
      refined.right.parameter ≤ original.right.parameter
  exact ⟨parent, (congrArg₂ bound parentRead edgeRead.symm).mpr
    (Subdivision.refinedParentIndex_bounds traceDepth extra .first .last alignedIndex
      (by decide : (0 : Rational) ≤ 1))⟩

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
