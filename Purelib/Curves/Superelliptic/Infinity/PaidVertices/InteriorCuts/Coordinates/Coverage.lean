module

import Purelib.Curves.Superelliptic.Infinity.PaidVertices.InteriorCuts.Coordinates.Displacement
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.InteriorCuts.Coordinates
public import Purelib.Integration.Partition.Interval.Coverage
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Refinement
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Vertices
import Purelib.Data.List.GetD

/-! # Whole-clock coverage of the original inverse-coordinate subdivision -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling.PaidVertices

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Partition (Interval)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}

local notation "firstEndpoint" => Subdivision.Endpoint.first
local notation "lastEndpoint" => Subdivision.Endpoint.last

/-- Scan the exact geometric dyadic word using its existing consecutive interval chain. -/
private def locateDyadic (depth : Nat) (left right : Subdivision.Endpoint)
    (edges : List Subdivision.ParameterEdge) (same : edges = Subdivision.dyadicEdges depth left right)
    (time : Rational) (lower : left.parameter ≤ time) (upper : time ≤ right.parameter) :
    Interval.Location edges Subdivision.ParameterEdge.interval time := by
  let interval := Subdivision.ParameterEdge.interval
  have original : Interval.Chain left.parameter right.parameter
      ((Subdivision.dyadicEdges depth left right).map interval) :=
    Subdivision.dyadicEdges_chain depth left right
  have chain : Interval.Chain left.parameter right.parameter (edges.map interval) :=
    Eq.mpr (congrArg (fun values => Interval.Chain left.parameter right.parameter (values.map interval)) same) original
  have count : edges.length = 2 ^ depth :=
    (congrArg List.length same).trans (Subdivision.dyadicEdges_length depth left right)
  have positive : 0 < (2 : Nat) ^ depth := Nat.pow_pos (by decide : 0 < 2)
  have nonempty : 0 < edges.length := Eq.mpr (congrArg (fun size : Nat => 0 < size) count) positive
  exact Interval.Chain.locate interval time edges left.parameter right.parameter chain nonempty lower upper

/-- Read an indexed local bound at the same consecutive edge selected by its interval occurrence. -/
private theorem displacementAtLocation (parameterAt : Rational → Canonical) (limit time : Rational)
    (start : Subdivision.Endpoint) (targets : List Subdivision.Endpoint) (edges : List Subdivision.ParameterEdge)
    (edgeWord : edges = Subdivision.parameterEdgesFrom start targets)
    (located : Interval.Location edges Subdivision.ParameterEdge.interval time)
    (paidAt : ∀ index : Fin targets.length,
      let endpoints := start :: targets
      let left := (endpoints[index.castSucc.val]'index.castSucc.isLt).parameter
      let right := (endpoints[index.succ.val]'index.succ.isLt).parameter
      left ≤ time → time ≤ right → normSq (parameterAt time - parameterAt left) ≤ limit) :
    normSq (parameterAt time - parameterAt located.entry.left.parameter) ≤ limit := by
  let consecutive := Subdivision.parameterEdgesFrom start targets
  let lengthRead : edges.length = targets.length := (congrArg List.length edgeWord).trans
    (Subdivision.parameterEdgesFrom_length start targets)
  let index := Fin.cast lengthRead located.index
  let actual := Subdivision.edgeIndex start targets index
  have indexRead : Fin.cast (congrArg List.length edgeWord) located.index = actual := Fin.ext rfl
  have edgeRead : located.entry = consecutive[actual.val]'actual.isLt :=
    (List.at_cast edgeWord located.index).symm.trans (congrArg (fun index : Fin consecutive.length =>
      consecutive[index.val]'index.isLt) indexRead)
  have first := (Subdivision.parameterEdgesFrom_source start targets index).trans
    (congrArg Subdivision.ParameterEdge.left edgeRead.symm)
  have last := (Subdivision.parameterEdgesFrom_target start targets index).trans
    (congrArg Subdivision.ParameterEdge.right edgeRead.symm)
  let endpoints := start :: targets
  let left := (endpoints[index.castSucc.val]'index.castSucc.isLt).parameter
  let right := (endpoints[index.succ.val]'index.succ.isLt).parameter
  have firstTime : left = located.entry.left.parameter := congrArg Subdivision.Endpoint.parameter first
  have lastTime : right = located.entry.right.parameter := congrArg Subdivision.Endpoint.parameter last
  have lower : left ≤ time := firstTime.trans_le located.lower
  have upper : time ≤ right := located.upper.trans_eq lastTime.symm
  exact (congrArg (fun left => normSq (parameterAt time - parameterAt left) ≤ limit) firstTime).mp
    (paidAt index lower upper)

variable (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) radius branch initial requested degree budget)

/-- Locate every original affine clock in the retained finite finer coordinate word.

The supplied target and edge values are the original selected word and
its consecutive edges. The original interval-chain selector uses those
values in order, including the earliest original occurrence at a join.
-/
def locateCoordinateInterval (selected : CoordinateDepth radius branch vertices)
    (targets : List Subdivision.Endpoint)
    (targetWord : targets = Subdivision.dyadicTargets selected.stage firstEndpoint lastEndpoint)
    (edges : List Subdivision.ParameterEdge)
    (edgeWord : edges = Subdivision.parameterEdgesFrom firstEndpoint targets)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    Interval.Location edges Subdivision.ParameterEdge.interval time := by
  let depth : Nat := selected.stage
  have consecutive : Subdivision.parameterEdgesFrom firstEndpoint targets =
      Subdivision.dyadicEdges depth firstEndpoint lastEndpoint :=
    (congrArg (Subdivision.parameterEdgesFrom firstEndpoint) targetWord).trans
      (Subdivision.parameterEdgesFrom_dyadicTargets depth firstEndpoint lastEndpoint)
  have shape : edges = Subdivision.dyadicEdges depth firstEndpoint lastEndpoint := edgeWord.trans consecutive
  exact locateDyadic depth firstEndpoint lastEndpoint edges shape time inside.1 inside.2

/-- Every located finer clock pays the original same-budget inverse displacement.

The located edge and indexed target word are both the original consecutive
word. The typed bound therefore uses that exact edge's left vertex, at any
rational clock retained by its original finite interval selection.
-/
theorem coordinateLocation_displacement_le (selected : CoordinateDepth radius branch vertices)
    (targets : List Subdivision.Endpoint)
    (targetWord : targets = Subdivision.dyadicTargets selected.stage firstEndpoint lastEndpoint)
    (edges : List Subdivision.ParameterEdge)
    (edgeWord : edges = Subdivision.parameterEdgesFrom firstEndpoint targets)
    (time : Rational) (located : Interval.Location edges Subdivision.ParameterEdge.interval time) :
    normSq (vertices.parameter.val time - vertices.parameter.val located.entry.left.parameter) ≤
      budget.coordinateRadius ^ 2 :=
  displacementAtLocation vertices.parameter.val (budget.coordinateRadius ^ 2) time firstEndpoint targets edges
    edgeWord located (fun index =>
      coordinateDisplacement_le radius branch vertices selected targets targetWord index time)

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
