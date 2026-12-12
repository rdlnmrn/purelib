module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedPreparations
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedSides
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
import Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.NeighborUniqueness
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Corners
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedFaceLocations
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
public import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
public import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Integration.Rectangular

open Purelib

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedPreparations

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.NeighborUniqueness

open Purelib.Curves.Hyperelliptic.Comparison

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Readings

@[expose] public section

/-! The actual normalized destination readings have a uniform origin bound. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedCrossingOrigins

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Roots.SquareRoot.Grid.LiftedVertices (VertexBank)
open Purelib.Roots.SquareRoot.Grid (RootEdgeBank)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh (LiftedMesh)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes (RegularMeshes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (CommonCuts Preflights)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest (TwoSheetRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedSides (HorizontalCrossing VerticalCrossing)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (DomainPrimitives)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh (MatchedHorizontalSide
  MatchedVerticalSide)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {vertices :
    VertexBank bank.grid} {edges :
    RootEdgeBank frames}
  {faces : PuncturedFaces bank} {domains :
    FaceDomainBank frames faces.regulars}
  {cuts : CommonCuts domains}
    {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    Preflights domains sheet}
    {target : Rational}
  {mesh : LiftedMesh vertices edges faces}
  {firstPosition : Fin faces.regulars.length} {firstSheet : Fin 2}

variable {request : TwoSheetRequest (fun sheet
  => RegularMeshes.build domains cuts sheet
  coarseDepth) fixed target}

namespace HorizontalCrossing
variable {first : mesh.LocatedFace firstPosition firstSheet} {nextPosition : Fin faces.regulars.length}
  {firstUpper lastUpper : Bool}

/-- The actual normalized destination reading at a retained horizontal crossing origin has squared norm at most four. -/
theorem normalized_right_origin_bound
    (joined : LiftedSides.HorizontalCrossing request first nextPosition firstUpper lastUpper)
    {depth : Nat} (trace : joined.side.Trace depth) {differential : Differentials.Basic.Differential genus}
    {bounds : PrimitiveEdgeComparison.PrimitiveOverlapBounds faces.regulars[nextPosition.val].clearance
      (PreparedPrimitiveSamples.differentialNumerator differential)}
    (gridRequest : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds
      ((domains.get nextPosition).domain joined.crossing.next.sheet).steps 1)
    (cached : DomainPrimitives ((domains.get nextPosition).domain joined.crossing.next.sheet) differential
      gridRequest.index) :
    Data.Gaussian.Norm.Basic.normSq
      ((trace.rightReadings cached.normalize.anchors cached.normalize.offsets).values 0) ≤ 4 := by
  apply cached.normalized_reading_anchor_le_four gridRequest
  change trace.point (trace.vertices.indexed 0) = faces.regulars[nextPosition.val].cell.box.anchor
  rw [HorizontalCrossing.origin_eq joined trace,
    first.lifted.coordinates.2.2.2]
  exact (HorizontalCrossing.next_anchor joined).symm

/-- A zero retained destination anchor gives squared norm at most four for the actual horizontal crossing origin
reading. -/
theorem right_origin_bound_of_zero
    (joined : LiftedSides.HorizontalCrossing request first nextPosition firstUpper lastUpper)
    {depth : Nat} (trace : joined.side.Trace depth) {differential : Differentials.Basic.Differential genus}
    {bounds : PrimitiveEdgeComparison.PrimitiveOverlapBounds faces.regulars[nextPosition.val].clearance
      (PreparedPrimitiveSamples.differentialNumerator differential)}
    (gridRequest : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds
      ((domains.get nextPosition).domain joined.crossing.next.sheet).steps 1)
    (cached : DomainPrimitives ((domains.get nextPosition).domain joined.crossing.next.sheet) differential
      gridRequest.index) (originZero : cached.corners.values 0 = 0) :
    Data.Gaussian.Norm.Basic.normSq
      ((trace.rightReadings cached.anchors cached.offsets).values 0) ≤ 4 := by
  apply cached.reading_anchor_le_four_of_zero gridRequest originZero
  change trace.point (trace.vertices.indexed 0) = faces.regulars[nextPosition.val].cell.box.anchor
  rw [HorizontalCrossing.origin_eq joined trace,
    first.lifted.coordinates.2.2.2]
  exact (HorizontalCrossing.next_anchor joined).symm

end HorizontalCrossing

namespace VerticalCrossing
variable {first : mesh.LocatedFace firstPosition firstSheet} {nextPosition : Fin faces.regulars.length}
  {firstUpper lastUpper : Bool}

/-- The actual normalized destination reading at a retained vertical crossing origin has squared norm at most four. -/
theorem normalized_right_origin_bound
    (joined : LiftedSides.VerticalCrossing request first nextPosition firstUpper lastUpper)
    {depth : Nat} (trace : joined.side.Trace depth) {differential : Differentials.Basic.Differential genus}
    {bounds : PrimitiveEdgeComparison.PrimitiveOverlapBounds faces.regulars[nextPosition.val].clearance
      (PreparedPrimitiveSamples.differentialNumerator differential)}
    (gridRequest : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds
      ((domains.get nextPosition).domain joined.crossing.next.sheet).steps 1)
    (cached : DomainPrimitives ((domains.get nextPosition).domain joined.crossing.next.sheet) differential
      gridRequest.index) :
    Data.Gaussian.Norm.Basic.normSq
      ((trace.rightReadings cached.normalize.anchors cached.normalize.offsets).values 0) ≤ 4 := by
  apply cached.normalized_reading_anchor_le_four gridRequest
  change trace.point (trace.vertices.indexed 0) = faces.regulars[nextPosition.val].cell.box.anchor
  rw [VerticalCrossing.origin_eq joined trace,
    first.lifted.coordinates.2.1]
  exact (VerticalCrossing.next_anchor joined).symm

/-- A zero retained destination anchor gives squared norm at most four for the actual vertical crossing origin reading.
-/
theorem right_origin_bound_of_zero
    (joined : LiftedSides.VerticalCrossing request first nextPosition firstUpper lastUpper)
    {depth : Nat} (trace : joined.side.Trace depth) {differential : Differentials.Basic.Differential genus}
    {bounds : PrimitiveEdgeComparison.PrimitiveOverlapBounds faces.regulars[nextPosition.val].clearance
      (PreparedPrimitiveSamples.differentialNumerator differential)}
    (gridRequest : RectangularPrimitiveAccuracy.GridPrimitiveAccuracy bounds
      ((domains.get nextPosition).domain joined.crossing.next.sheet).steps 1)
    (cached : DomainPrimitives ((domains.get nextPosition).domain joined.crossing.next.sheet) differential
      gridRequest.index) (originZero : cached.corners.values 0 = 0) :
    Data.Gaussian.Norm.Basic.normSq
      ((trace.rightReadings cached.anchors cached.offsets).values 0) ≤ 4 := by
  apply cached.reading_anchor_le_four_of_zero gridRequest originZero
  change trace.point (trace.vertices.indexed 0) = faces.regulars[nextPosition.val].cell.box.anchor
  rw [VerticalCrossing.origin_eq joined trace,
    first.lifted.coordinates.2.1]
  exact (VerticalCrossing.next_anchor joined).symm

end VerticalCrossing

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedCrossingOrigins
