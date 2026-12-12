module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.LiftedEdges
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RegularFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SheetEntries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Curves.Hyperelliptic.Integration.PreparedQueryNegation
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.JunctionSheets
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.EdgeSides
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedEdgeFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedFaceLookup
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Roots.SquareRoot.Grid.EdgeCoherence

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Curves.Hyperelliptic

open Purelib.Roots

open Purelib

@[expose] public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.LiftedEdges.SheetEntry.LiftedSource

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {frames : SquareRoot.Grid.RootFrames base.bank.grid} {vertices :
      SquareRoot.Grid.LiftedVertices.VertexBank
    base.bank.grid} {edges : SquareRoot.Grid.RootEdgeBank frames}
  {source : Differentials.Basic.Differential genus} {axes :
    PreparedPrimitiveSplits.PrimitiveAxes base.bank.grid} {parent :
    Integration.PreparedSubdivisionModelCore.CenteredEdge curve source}
  {cuts : List Fraction.Rational} {partition : Rectangle.AxisPartition 0 1 cuts} {leftInterval
    rightInterval : Rectangle.Partition.PreparedAxisPartitions.Interval}
  {leftFragment : RegularFaces.RegularPrimitiveFragment axes parent
    partition leftInterval}
  {rightFragment : RegularFaces.RegularPrimitiveFragment axes parent
    partition rightInterval}
  {domains : Face.DomainBanks.FaceDomainBank frames base.faces.regulars}
  {count : Nat} {target : Fraction.Rational} {request : Readings.UniformPreparedRequests.LocalRequest parent count
    target}
  {leftEntry : SheetEntries.RegularPrimitiveFragment.SheetEntry leftFragment
    domains request} {rightEntry :
    SheetEntries.RegularPrimitiveFragment.SheetEntry rightFragment domains
    request}
  {mesh : Meshes.GridLiftedMesh.LiftedMesh vertices edges base.faces}

/-- Reuse the cached face frame to read either query from the other full
edge endpoint. This changes only the proof of the same retained reach. -/
theorem from_finish (right : LiftedSource rightEntry
  mesh) {point : Gaussian.Basic.Canonical}
    {owner : SquareRootContinuationChain.Owner (curve.polynomial.eval point)}
    (reached : Integration.Observation.PreparedFaceTracePrefixes.Reached
      base.faces.regulars[rightFragment.face.located.index.val].cell.box
      (vertices.owner frames right.side.edge.start) owner) :
    Integration.Observation.PreparedFaceTracePrefixes.Reached
      base.faces.regulars[rightFragment.face.located.index.val].cell.box
      (vertices.owner frames right.side.edge.finish) owner := by
  let face := base.faces.regulars[rightFragment.face.located.index.val]
  let cached := domains.get rightFragment.face.located.index
  have cellEq : face.cell = rightFragment.face.geometry.cell :=
    (congrArg Meshes.PuncturedGridFaces.RegularFace.cell rightFragment.face.located.indexed).trans
      rightFragment.face.located.cell_eq
  have lastInside : face.cell.box.Contains (vertices.coordinate right.side.edge.finish) := by
    rw [right.side.finish_eq, cellEq]
    exact rightFragment.face.geometry.last.corner.contains
  have corner := (right.side.reached cached.models).2
  have back := Reached.reverse_in_clear_box
    face.clearance (Branches.BranchIsolation.degreePositive curve)
    (LoopMonodromy.BranchCellBank.referenceAt base.bank.toBranchCellBank
      face.cell.box.anchor (face.cell.anchor_mem face.member)).toLoop
    face.cell.box.contains_anchor lastInside corner
  exact Integration.Observation.PreparedFaceTracePrefixes.Reached.append back
    (Integration.Observation.PreparedFaceTracePrefixes.Reached.append (right.side.reached cached.models).1
      reached)

/-- A certified original query junction fixes the same starting vertex
sheet across different parents and different selected incident faces. -/
theorem sheet_eq_of_reverse_query_junction
    {rightParent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve source}
    {rightCuts : List Fraction.Rational} {rightPartition : Rectangle.AxisPartition 0 1 rightCuts}
    {rightFragment : RegularFaces.RegularPrimitiveFragment axes rightParent
      rightPartition rightInterval}
    {rightRequest : Readings.UniformPreparedRequests.LocalRequest rightParent count target}
    {rightEntry : SheetEntries.RegularPrimitiveFragment.SheetEntry
      rightFragment domains rightRequest}
    (left : LiftedSource leftEntry mesh) (right :
      LiftedSource rightEntry mesh)
    (pointEq : leftFragment.located.last = rightFragment.located.first)
    (roots : Gaussian.Equivalence.NamedEquivalent (parent.edge.rootName leftInterval.upper left.finishInside)
      (rightParent.edge.rootName rightInterval.lower rightEntry.fractionInside))
    (startEq : leftFragment.source.start = rightFragment.source.finish) :
    vertices.sheet left.side.edge.start = vertices.sheet right.side.edge.finish := by
  have coordinateEq := left.side.start_eq.trans (startEq.trans right.side.finish_eq.symm)
  have equivalent : Gaussian.Equivalence.NamedEquivalent
      (OwnerTraceReadings.ownerName (Integration.PreparedQueryNegation.PreparedEdge.ownerAtPoint parent.edge
        leftInterval.upper left.finishInside
        leftFragment.located.last leftFragment.located.last_eq.symm))
      (OwnerTraceReadings.ownerName (Integration.PreparedQueryNegation.PreparedEdge.ownerAtPoint rightParent.edge
        rightInterval.lower rightEntry.fractionInside
        rightFragment.located.first rightFragment.located.first_eq.symm)) := by
    rw [Integration.PreparedQueryNegation.PreparedEdge.ownerAtPoint_name,
      Integration.PreparedQueryNegation.PreparedEdge.ownerAtPoint_name]
    exact roots
  let leftFace := base.faces.regulars[leftFragment.face.located.index.val]
  let rightFace := base.faces.regulars[rightFragment.face.located.index.val]
  have leftCell : leftFace.cell = leftFragment.face.geometry.cell :=
    (congrArg Meshes.PuncturedGridFaces.RegularFace.cell leftFragment.face.located.indexed).trans
      leftFragment.face.located.cell_eq
  have rightCell : rightFace.cell = rightFragment.face.geometry.cell :=
    (congrArg Meshes.PuncturedGridFaces.RegularFace.cell rightFragment.face.located.indexed).trans
      rightFragment.face.located.cell_eq
  have leftFirst : leftFace.cell.box.Contains (vertices.coordinate left.side.edge.start) := by
    rw [left.side.start_eq, leftCell]
    exact leftFragment.face.geometry.first.corner.contains
  have leftLast : leftFace.cell.box.Contains leftFragment.located.last := by
    rw [leftCell]
    exact leftFragment.last_inside
  have rightFirst : rightFace.cell.box.Contains (vertices.coordinate right.side.edge.finish) := by
    rw [right.side.finish_eq, rightCell]
    exact rightFragment.face.geometry.last.corner.contains
  have rightLast : rightFace.cell.box.Contains rightFragment.located.first := by
    rw [rightCell]
    exact rightFragment.first_inside
  let raw := leftFragment.source.edge.segment.restrict leftFragment.source.edge.withinAmbient
    0 leftFragment.source.last.parameter (by decide) leftFragment.source.last.inside
  let segment := (raw.castStart (leftFragment.source.edge.segment.pointAt_zero.trans
    left.side.start_eq.symm)).castFinish
    leftFragment.source.last.point_eq
  obtain ⟨same⟩ := JunctionSheets.Reached.source_equivalent_along
    left.finish_reached (right.from_finish right.first_reached) coordinateEq pointEq equivalent
    leftFace.clearance rightFace.clearance (Branches.BranchIsolation.degreePositive curve) segment
    (LoopMonodromy.BranchCellBank.referenceAt base.bank.toBranchCellBank _
      (vertices.coordinate_onGrid left.side.edge.start)).toLoop
    leftFirst leftLast rightFirst rightLast
  exact JunctionSheets.VertexBank.sheet_eq_of_equivalent
    vertices frames _ _ coordinateEq same

/-- Oppositely presented complete edges agree as reversed lifted indices
only after the original query owners have been identified. -/
theorem edge_eq_of_reverse_query_junction
    {rightParent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve source}
    {rightCuts : List Fraction.Rational} {rightPartition : Rectangle.AxisPartition 0 1 rightCuts}
    {rightFragment : RegularFaces.RegularPrimitiveFragment axes rightParent
      rightPartition rightInterval}
    {rightRequest : Readings.UniformPreparedRequests.LocalRequest rightParent count target}
    {rightEntry : SheetEntries.RegularPrimitiveFragment.SheetEntry
      rightFragment domains rightRequest}
    (left : LiftedSource leftEntry mesh) (right :
      LiftedSource rightEntry mesh)
    (pointEq : leftFragment.located.last = rightFragment.located.first)
    (roots : Gaussian.Equivalence.NamedEquivalent (parent.edge.rootName leftInterval.upper left.finishInside)
      (rightParent.edge.rootName rightInterval.lower rightEntry.fractionInside))
    (startEq : leftFragment.source.start = rightFragment.source.finish)
    (finishEq : leftFragment.source.finish = rightFragment.source.start) :
    left.side.edge = right.side.edge.reverse := by
  have sheet := left.sheet_eq_of_reverse_query_junction right pointEq roots startEq
  have targetSheet : vertices.sheet right.side.edge.finish =
      (edges.edge rightFragment.source.edge).forward.target (vertices.sheet right.side.edge.start) := by
    have indexed := congrArg (fun edge => vertices.sheet edge.finish)
      (right.side.indexed_eq rightFragment.source.edge)
    exact indexed.trans (vertices.sheet_index _ rightFragment.source.edge.vertices.2 _)
  exact (left.side.indexed_eq leftFragment.source.edge).trans
    ((congrArg (edges.indexedEdge vertices leftFragment.source.edge) (sheet.trans targetSheet)).trans
      ((edges.indexedEdge_opposite_of_endpoints vertices rightFragment.source.edge leftFragment.source.edge
        startEq finishEq
        (LoopMonodromy.BranchCellBank.referenceAt base.bank.toBranchCellBank _
          rightFragment.source.edge.vertices.1).toLoop
        (LoopMonodromy.BranchCellBank.referenceAt base.bank.toBranchCellBank _
          rightFragment.source.edge.vertices.2).toLoop _).trans
          (congrArg Topology.Polygon.Stokes.OrientedEdge.reverse (right.side.indexed_eq
            rightFragment.source.edge).symm)))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.LiftedEdges.SheetEntry.LiftedSource
