module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceBlockParameters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceGeometry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.SourceIntervals
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Readings.RectangularObservationEndpoints
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentJunctions
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SideRemainders
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentEndpoints

open Purelib.Integration.InverseModel

public section

/-! Reversed mesh endpoints determine descending common-parent run boundaries. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseMeshEndpoints

open Purelib
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
open Purelib.Geometry.Rectangle
open Purelib.Geometry.Rectangle.Partition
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
open
  PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
  (sourceVertical sourceForward source_span_endpoints)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Integration.Rectangular.RectangularAxisParameterRange (AxisParameterRange)
open Purelib.Geometry.Rectangle.SourceIntervals (axisCoordinate)
open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBank (ParentBlockBank)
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

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceBlockParameters (signedAxis signedInterval)

/-- The first physical block of a reversed occurrence starts at the final retained source parent and parameter one. -/
private theorem at_axis_start {vertical : Bool} {physical : PreparedAxisPartitions.Interval}
    (block : ParentBlock occurrence vertical false physical) (axis : vertical = occurrence.sourceVertical)
    (forward : occurrence.sourceForward = false)
    (start : physical.lower = SourceIntervals.axisCoordinate vertical occurrence.finish) :
    block.index.val + 1 = occurrence.compared.entered.cache.parents.length ∧ block.firstParameter = 1 := by
  cases axis
  exact block.reverse_at_physical_start forward start

/-- The last physical block of a reversed occurrence ends at retained source parent zero and parameter zero. -/
private theorem at_axis_finish {vertical : Bool} {physical : PreparedAxisPartitions.Interval}
    (block : ParentBlock occurrence vertical false physical) (axis : vertical = occurrence.sourceVertical)
    (forward : occurrence.sourceForward = false)
    (finish : physical.upper = SourceIntervals.axisCoordinate vertical occurrence.start) :
    block.index.val = 0 ∧ block.lastParameter = 0 := by
  cases axis
  exact block.reverse_at_physical_finish forward finish

namespace ParentBlockBank
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
variable {columns rows : Nat} {geometry : RectangularInverseModels.Geometry columns rows}
  {cuts : GridCuts geometry}
  {meshBox : Geometry.Rational.Box} {mesh :
    ObservationMesh cuts meshBox}

/-- The actual face box identifies the first and last physical intervals with the occurrence span and supplies both
terminal parent certificates. -/
theorem horizontal_reverse_endpoints (bank : ParentBank.ParentBlockBank occurrence mesh false false)
    (axis : occurrence.sourceVertical = false) (forward : occurrence.sourceForward = false)
    (boxEq : meshBox =
      (base.faces.regulars[occurrence.sideOccurrence.position.val]'occurrence.sideOccurrence.position.isLt).cell.box) :
    let first := bank.get (Fin.cast mesh.boundaryColumns_eq 0)
    let last := bank.get (Fin.cast mesh.boundaryColumns_eq (Fin.last mesh.boundaryColumns))
    first.index.val + 1 = occurrence.compared.entered.cache.parents.length ∧ first.firstParameter = 1 ∧
      last.index.val = 0 ∧ last.lastParameter = 0 := by
  have start := occurrence.source_span_endpoints.1
  have finish := occurrence.source_span_endpoints.2
  simp only [SurfaceOccurrence.sourceSpan, axis, forward, SourceBlockParameters.signedAxis,
    SourceBlockParameters.signedInterval, ite_eq_right Bool.false_ne_true, -eq_self, -iff_self] at start finish
  have startUnsigned := congrArg (fun value : Coordinate => -value) start
  have finishUnsigned := congrArg (fun value : Coordinate => -value) finish
  simp only [neg_neg, -eq_self, -iff_self] at startUnsigned finishUnsigned
  have initial := ReverseMeshEndpoints.at_axis_start (bank.get
    (Fin.cast mesh.boundaryColumns_eq 0)) axis.symm forward
    (mesh.x_first.trans (by rw [boxEq]; exact finishUnsigned.symm))
  have final := ReverseMeshEndpoints.at_axis_finish (bank.get
    (Fin.cast mesh.boundaryColumns_eq (Fin.last mesh.boundaryColumns))) axis.symm forward
    (mesh.x_last.trans (by rw [boxEq]; exact startUnsigned.symm))
  exact ⟨initial.1, initial.2, final.1, final.2⟩

/-- The actual face box identifies the first and last physical intervals with the occurrence span and supplies both
terminal parent certificates. -/
theorem vertical_reverse_endpoints (bank : ParentBank.ParentBlockBank occurrence mesh true false)
    (axis : occurrence.sourceVertical = true) (forward : occurrence.sourceForward = false)
    (boxEq : meshBox =
      (base.faces.regulars[occurrence.sideOccurrence.position.val]'occurrence.sideOccurrence.position.isLt).cell.box) :
    let first := bank.get (Fin.cast mesh.boundaryRows_eq 0)
    let last := bank.get (Fin.cast mesh.boundaryRows_eq (Fin.last mesh.boundaryRows))
    first.index.val + 1 = occurrence.compared.entered.cache.parents.length ∧ first.firstParameter = 1 ∧
      last.index.val = 0 ∧ last.lastParameter = 0 := by
  have start := occurrence.source_span_endpoints.1
  have finish := occurrence.source_span_endpoints.2
  simp only [SurfaceOccurrence.sourceSpan, axis, forward, SourceBlockParameters.signedAxis,
    SourceBlockParameters.signedInterval, ite_eq_right Bool.false_ne_true, -eq_self, -iff_self] at start finish
  have startUnsigned := congrArg (fun value : Coordinate => -value) start
  have finishUnsigned := congrArg (fun value : Coordinate => -value) finish
  simp only [neg_neg, -eq_self, -iff_self] at startUnsigned finishUnsigned
  have initial := ReverseMeshEndpoints.at_axis_start (bank.get
    (Fin.cast mesh.boundaryRows_eq 0)) axis.symm forward
    (mesh.y_first.trans (by rw [boxEq]; exact finishUnsigned.symm))
  have final := ReverseMeshEndpoints.at_axis_finish (bank.get
    (Fin.cast mesh.boundaryRows_eq (Fin.last mesh.boundaryRows))) axis.symm forward
    (mesh.y_last.trans (by rw [boxEq]; exact startUnsigned.symm))
  exact ⟨initial.1, initial.2, final.1, final.2⟩

end ParentBlockBank
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseMeshEndpoints
