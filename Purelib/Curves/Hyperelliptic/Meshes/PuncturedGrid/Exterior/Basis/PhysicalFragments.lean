module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveReadback
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Integration.Path.ConjugateIncrementComparison
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Integration.RectangularPairedPointBanks
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Geometry.Rectangle.Partition.RectangularPairedSegments
import Purelib.Geometry.Rectangle.Partition.RectangularSegmentRefinement
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Topology.Polygon.Stokes
public import Purelib.Geometry.Rectangle.SourceIntervals
public import Purelib.Curves.Hyperelliptic.Paths.RectangularTraceParameterReadings
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain

open Purelib.Integration.InverseModel
open Purelib.Integration.Periods

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Geometry.Rectangle.Partition

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveReadback.BasisSourceLocations

open Purelib.Curves

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! Consume retained physical traces as common-basis source fragments. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest (OwnedReadings
  ownedValue)

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential other : Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {occurrence :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
    regular domains differential}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {count : Nat} {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent}
  {sourceData : UniformReciprocalModels.Data patch count} {cover :
    UniformReciprocalCover.Cover sourceData}
  {covers : Disk.Basis.SourceLocations.BasisSourceCovers parent} {minimum floor index
    depth : Nat}
  {common : Disk.Basis.CommonCover.BasisCommonCover cover covers minimum}
  {areaAllowance sourceTarget coefficientTarget : InverseRootPolynomial.Coordinate}
  {request : Disk.Basis.PreparedCommonRequest.BasisPreparedCommonRequest regular common
    areaAllowance sourceTarget coefficientTarget floor}
  {box : Rational.Box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}
  {originals : Disk.Basis.CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank
    covers index}
  {cells : Disk.Basis.SourceLocations.BasisSourceLocations.SampleBank covers index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

open Purelib.Data.Rat.Fraction.Compatibility

variable {acquired :
  Disk.Basis.PreparedCommonRequest.BasisPreparedCommonRequest.Acquisition request
  polynomials originals cells coefficients depth}

variable {faceIndex : Nat} {data : FragmentQueries.RowData occurrence
  faceIndex}

namespace OwnedFragment

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
/-- Transport the parameter coordinates only. Every basis-row point owner,
reading and the supplied area sample is retained from the physical trace. -/
def ofTrace (member : parent ∈ occurrence.compared.entered.cache.parents)
    {cuts : RectangularSegmentSplitting.GridCuts occurrence.compared.entered.domain.geometry}
    {split : RectangularSegmentSplitting.SegmentSplit cuts (parent.edge.point 0) (parent.edge.point 1)}
    {interval : Rectangle.Partition.PreparedAxisPartitions.Interval} (located :
      RectangularSegmentRefinement.Subinterval split interval)
    {leftColumns leftRows rightColumns rightRows vertices : Nat}
    {leftGeometry : RectangularInverseModels.Geometry leftColumns leftRows}
    {rightGeometry : RectangularInverseModels.Geometry rightColumns rightRows}
    {physical : RectangularPairedSegments.PairedSegmentPiece leftGeometry rightGeometry}
    {trace : Integration.RectangularPairedPointBanks.Trace physical vertices}
    (forward : Bool)
    (transport : Paths.RectangularTraceParameterReadings.ParentParameters trace parent
      (if forward then interval.lower else interval.upper) (if forward then interval.upper else interval.lower))
    (increasing : ∀ edge : Fin vertices, trace.parameters edge.castSucc ≤ trace.parameters edge.succ)
    {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget vertices
      allowance)
    (owners : OwnerRequest occurrence budget.tolerance)
      (later : owners.index ≤ faceIndex)
    (readings : OwnedReadings data (fun vertex =>
      trace.points vertex))
    (owned : CenteredBilinearPath.Sample (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst
      (⟨ownedValue readings coefficients vertex, ownedValue readings coefficients vertex⟩ :
        Topology.Polygon.Stokes.PrimitivePoint)))
    (source : CenteredBilinearPath.Sample (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst
      (⟨PrimitiveBank.value
        originals coefficients (transport.parameters vertex),
        PrimitiveBank.value
        originals coefficients (transport.parameters vertex)⟩ : Topology.Polygon.Stokes.PrimitivePoint))) :
    OwnedFragment (originals := originals)
      (coefficients := coefficients) data :=
  { geometry :=
      { member := member, piece := located.piece, vertices := vertices, parameters := transport.parameters
        inside := by
          intro vertex
          apply located.contains
          cases forward with
          | true => exact transport.inside interval.ordered.le vertex
          | false => exact transport.inside_reverse interval.ordered.le vertex
        forward := forward
        ordered := by
          cases forward with
          | true => exact transport.ordered interval.ordered.le increasing
          | false => exact transport.ordered_reverse interval.ordered.le increasing }
    budgetData := { allowance := allowance, budget := budget, owners := owners, later := later }
    readings := fun row => transport.readings (readings row)
    owned := owned, source := source }

/-- Locate a mesh interval in the retained source split, with no primitive
reacquisition and no numerical search for an adequate error. -/
def ofMesh (member : parent ∈ occurrence.compared.entered.cache.parents)
    {cuts : RectangularSegmentSplitting.GridCuts occurrence.compared.entered.domain.geometry}
    (split : RectangularSegmentSplitting.SegmentSplit cuts (parent.edge.point 0) (parent.edge.point 1))
    {meshBox : Rational.Box} (mesh : RectangularObservationMesh.ObservationMesh cuts meshBox)
    (retained : ∀ point ∈ split.points, point ∈ mesh.points)
    (vertical : Bool) (physical : Rectangle.Partition.PreparedAxisPartitions.Interval) (present : physical ∈
      Rectangle.SourceIntervals.axisIntervals mesh vertical)
    (interval : Rectangle.Partition.PreparedAxisPartitions.Interval) (within : 0 ≤ interval.lower ∧ interval.upper ≤ 1)
    (correspondence : Rectangle.SourceIntervals.AxisCorrespondence vertical
      (parent.edge.point 0) (parent.edge.point 1) interval physical)
    {vertices : Nat} (parameters : Fin (vertices + 1) → InverseRootPolynomial.Coordinate)
    (inside : ∀ vertex, interval.lower ≤ parameters vertex ∧ parameters vertex ≤ interval.upper)
    (ordered : ∀ edge : Fin vertices, parameters edge.castSucc ≤ parameters edge.succ)
    {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget vertices
      allowance)
    (owners : OwnerRequest occurrence budget.tolerance)
      (later : owners.index ≤ faceIndex)
    (readings : OwnedReadings data (fun vertex =>
      parent.edge.point (parameters vertex)))
    (owned : CenteredBilinearPath.Sample (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst
      (⟨ownedValue readings coefficients vertex, ownedValue readings coefficients vertex⟩ :
        Topology.Polygon.Stokes.PrimitivePoint)))
    (source : CenteredBilinearPath.Sample (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst
      (⟨PrimitiveBank.value
        originals coefficients (parameters vertex),
        PrimitiveBank.value
        originals coefficients (parameters vertex)⟩ : Topology.Polygon.Stokes.PrimitivePoint))) :
    OwnedFragment (originals := originals)
      (coefficients := coefficients) data :=
  let located := Rectangle.SourceIntervals.locateSourceInterval mesh split retained vertical physical present interval
    within correspondence
  { geometry :=
      { member := member, piece := located.piece, vertices := vertices, parameters := parameters
        inside := fun vertex => located.contains (inside vertex)
        forward := true, ordered := ordered }
    budgetData := { allowance := allowance, budget := budget, owners := owners, later := later }
    readings := readings, owned := owned, source := source }

/-- Keep both point owners at a coincident-coordinate junction, including
its actual nonzero numerical increment. -/
def atJunction (member : parent ∈ occurrence.compared.entered.cache.parents)
    {cuts : RectangularSegmentSplitting.GridCuts occurrence.compared.entered.domain.geometry}
    (split : RectangularSegmentSplitting.SegmentSplit cuts (parent.edge.point 0) (parent.edge.point 1))
    (parameter : InverseRootPolynomial.Coordinate) (inside : 0 ≤ parameter ∧ parameter ≤ 1)
    {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget 1
      allowance)
    (owners : OwnerRequest occurrence budget.tolerance)
      (later : owners.index ≤ faceIndex)
    (readings : OwnedReadings data (fun _ : Fin 2 =>
      parent.edge.point parameter))
    (owned : CenteredBilinearPath.Sample (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst
      (⟨ownedValue readings coefficients vertex, ownedValue readings coefficients vertex⟩ :
        Topology.Polygon.Stokes.PrimitivePoint)))
    (source : CenteredBilinearPath.Sample (fun _ : Fin 2 => Path.ConjugateIncrementComparison.conjugateFirst
      (⟨PrimitiveBank.value
        originals coefficients parameter,
        PrimitiveBank.value
        originals coefficients parameter⟩ : Topology.Polygon.Stokes.PrimitivePoint))) :
    OwnedFragment (originals := originals)
      (coefficients := coefficients) data :=
  let located := RectangularSegmentSplitting.SegmentSplit.locate split parameter inside
  { geometry :=
      { member := member, piece := located.piece, vertices := 1, parameters := fun _ => parameter
        inside := fun _ => located.inside, forward := true, ordered := fun _ => le_rfl }
    budgetData := { allowance := allowance, budget := budget, owners := owners, later := later }
    readings := readings, owned := owned, source := source }

end OwnedFragment
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments
