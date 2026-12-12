module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.FragmentFamilies
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceBlockParameters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rectangle.SourceIntervals
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceGeometry
import Init.GetElem
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SideRemainders
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces

open Purelib.Integration.InverseModel

open Purelib

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes

open Purelib.Data.Vector

open Purelib.Geometry

open Purelib.Geometry.Rectangle

open Purelib.Curves.Hyperelliptic.Meshes

open Purelib.Geometry.Rectangle.Partition
open Purelib.Curves.Hyperelliptic.Paths

@[expose] public section

/-! Prepare the complete common-parent assignment bank on the physical mesh. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBank
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes (RegularMeshes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (CommonCuts Preflights)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest (TwoSheetRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (SurfaceOccurrence AllSurfacePreparation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks (ParentBlock)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceBlockParameters (signedAxis signedInterval
  blockMidpoint)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.FragmentFamilies (signedMeshSpan
  blockMidpoint_mesh_bounds)
open SurfaceOccurrence (sourceVertical sourceForward source_span_endpoints)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Integration.Rectangular.RectangularAxisParameterRange (AxisParameterRange)
open Purelib.Geometry.Rectangle.SourceIntervals (axisCoordinate)
open Purelib.Data.Rat.Fraction.Compatibility
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {differential other :
    Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}
  {occurrence :
    SurfaceOccurrence
    regular domains differential}

/-- Every physical axis interval retains its original-parent index and split. The finite bank is prepared before
acquiring numerical source samples. -/
def ParentBlockBank (occurrence : SurfaceOccurrence regular domains differential)
    {columns rows : Nat} {geometry : RectangularInverseModels.Geometry columns rows}
    {cuts : GridCuts geometry} {meshBox : Rational.Box}
    (mesh : RectangularObservationMesh.ObservationMesh cuts meshBox) (vertical forward : Bool) :=
  DependentVector (fun i : Fin (SourceIntervals.axisIntervals mesh vertical).length =>
    ParentBlocks.ParentBlock occurrence vertical forward ((SourceIntervals.axisIntervals mesh vertical)[i.val]'i.isLt))

/-- One occurrence-span comparison locates every interval on the requested shared mesh. Parent search and source-piece
selection are cached together. -/
def ParentBlock.buildBank
    {prepared : AllSurfacePreparation regular domains differential} {previous : CommonCuts
      domains}
    (selected : SourceCuts prepared previous) (member : occurrence ∈ prepared.occurrences)
    {coarseDepth : Nat} {fixed : (sheet : Fin 2) → Preflights domains sheet} {meshTarget :
      Coordinate}
    (request : TwoSheetRequest
      (fun sheet => RegularMeshes.build domains selected.cuts sheet coarseDepth) fixed meshTarget)
    (sheet : Fin 2) (position : Fin base.faces.regulars.length)
    (vertical forward : Bool)
    (lower : SourceBlockParameters.signedAxis vertical forward occurrence.start ≤
      (FragmentFamilies.signedMeshSpan ((request.entries.get sheet).meshes.entries.get position) vertical
        forward).lower)
    (upper : (FragmentFamilies.signedMeshSpan ((request.entries.get sheet).meshes.entries.get position) vertical
      forward).upper ≤
      SourceBlockParameters.signedAxis vertical forward occurrence.finish) :
    ParentBlockBank occurrence ((request.entries.get
      sheet).meshes.entries.get position) vertical forward :=
  DependentVector.ofFn (fun i =>
    let mesh := (request.entries.get sheet).meshes.entries.get position
    let physical := (SourceIntervals.axisIntervals mesh vertical)[i.val]'i.isLt
    have present : physical ∈ SourceIntervals.axisIntervals mesh vertical := List.getElem_mem i.isLt
    have bounds := FragmentFamilies.blockMidpoint_mesh_bounds mesh vertical forward present
    ParentBlock.build selected member request sheet position vertical forward physical present
      (lower.trans bounds.1.le) (bounds.2.trans_le upper))

/-- The actual occurrence supplies its own face, sheet, orientation and span. No per-interval parent assignment or
endpoint alignment is supplied by a caller. -/
def ParentBlock.forOccurrence
    {prepared : AllSurfacePreparation regular domains differential} {previous : CommonCuts
      domains}
    (selected : SourceCuts prepared previous) (member : occurrence ∈ prepared.occurrences)
    {coarseDepth : Nat} {fixed : (sheet : Fin 2) → Preflights domains sheet} {meshTarget :
      Coordinate}
    (request : TwoSheetRequest
      (fun sheet => RegularMeshes.build domains selected.cuts sheet coarseDepth) fixed meshTarget) :
    ParentBlockBank occurrence
      ((request.entries.get occurrence.sideOccurrence.sheet).meshes.entries.get occurrence.sideOccurrence.position)
      (SurfaceOccurrence.sourceVertical occurrence) (SurfaceOccurrence.sourceForward occurrence) :=
  ParentBlock.buildBank selected member request
    occurrence.sideOccurrence.sheet occurrence.sideOccurrence.position
    (SurfaceOccurrence.sourceVertical occurrence) (SurfaceOccurrence.sourceForward occurrence)
      (SurfaceOccurrence.source_span_endpoints occurrence).1.le
    (SurfaceOccurrence.source_span_endpoints occurrence).2.symm.le

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBank
