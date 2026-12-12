module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Integration.Path.ConjugatePathReadback
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterSamples
import Purelib.Integration.Readings.RectangularClippedLocalBoundary
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SharedPhysicalPerimeterReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SideRemainders
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularPrimitiveModels
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Tactic.Ring

open Purelib.Integration.Readings
open Purelib.Integration.Rectangular

open Purelib

open Purelib.Algebra

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterReadback

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterSamples

open Purelib.Integration.Path

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Readings

open Purelib.Integration.Readings.RectangularObservationAssembly

open Purelib.Topology.Polygon

@[expose] public section
/-! Relate the retained perimeter to actual local triangle wedges, preserving seam and corner terms. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterTriangles
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (SurfaceOccurrence)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterReadback.SharedPerimeter (gridValues)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterSamples.SharedPerimeter (Samples)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting (recastCenteredEdge)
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

open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (Numerics)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)

open Purelib.Integration.InverseModel.RectangularInverseModels
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
open Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces (PerimeterTraces)
open Purelib.Integration.Readings.RectangularObservationAssembly.ObservationMesh (ClippedAssembly)
open Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation (ModelTriangle)
open Purelib.Integration.Readings.RectangularClippedLocalBoundary (localWedges)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Integration.Periods.CenteredBilinearPath (Sample)
open Purelib.Integration.Path.ConjugatePathReadback (conjugateDiagonal conjugateDiagonal_sub)
variable {stage : Nat}
  {cuts : GridCuts ((domains.get
    occurrence.sideOccurrence.position).domain occurrence.sideOccurrence.sheet).geometry}
  {meshBox : Geometry.Rational.Box} {mesh :
    ObservationMesh cuts meshBox}

namespace SharedPerimeter
variable (cache : Numerics domains
  stage) (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus)

/-- The unshifted local primitive values used by the Newton triangle estimate. -/
def primitiveValues
    (column row : Fin (((domains.get occurrence.sideOccurrence.position).domain occurrence.sideOccurrence.sheet).steps +
      1))
    (point : Gaussian) : PrimitivePoint :=
  ConjugatePathReadback.conjugateDiagonal (FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow *
    (cache.atDomain occurrence.sideOccurrence.position occurrence.sideOccurrence.sheet basisRow).primitives.value
      column row point))

/-- Alignment adds one constant per retained model owner; it cancels in increments taken within that owner, with the
same coefficient vector. -/
theorem grid_difference
    (column row : Fin (((domains.get occurrence.sideOccurrence.position).domain occurrence.sideOccurrence.sheet).steps +
      1))
    (first last : Gaussian) :
    (SharedPerimeter.gridValues
      (occurrence := occurrence) cache coefficients column row last).sub
      (SharedPerimeter.gridValues
        cache coefficients column row first) =
    (primitiveValues
      cache coefficients column row last).sub

        (primitiveValues
        cache coefficients column row first) := by
  unfold SharedPerimeter.gridValues
    primitiveValues
  rw [← ConjugatePathReadback.conjugateDiagonal_sub, ← ConjugatePathReadback.conjugateDiagonal_sub]
  apply congrArg ConjugatePathReadback.conjugateDiagonal
  rw [← FiniteSum.Fin.sumFin_sub, ← FiniteSum.Fin.sumFin_sub]
  apply FiniteSum.Fin.sumFin_congr
  intro basisRow
  unfold RectangularPrimitiveGluing.PrimitiveAnchors.alignedValue
  ring1

/-- Only the constant shift within a single triangle's retained owner is cancelled. This makes no claim that a closed
joining polygon has zero area. -/
theorem triangle_offsets_cancel
    (column row : Fin (((domains.get occurrence.sideOccurrence.position).domain occurrence.sideOccurrence.sheet).steps +
      1))
    (first second third : Gaussian) :
    Stokes.triangleWedgeArea
      (SharedPerimeter.gridValues (occurrence := occurrence) cache coefficients column row first)
      (SharedPerimeter.gridValues cache coefficients column row second) (SharedPerimeter.gridValues cache coefficients
        column row third) =
    Stokes.triangleWedgeArea
      (primitiveValues cache
        coefficients column row first)
      (primitiveValues cache
        coefficients column row second)
        (primitiveValues
        cache coefficients column row third) := by
  change Stokes.edgeArea
    ((SharedPerimeter.gridValues cache coefficients column row second).sub (SharedPerimeter.gridValues cache
      coefficients column row first))
    ((SharedPerimeter.gridValues cache coefficients column row third).sub (SharedPerimeter.gridValues cache coefficients
      column row first)) =
    Stokes.edgeArea
    ((primitiveValues cache
      coefficients column row second).sub
      (primitiveValues cache
      coefficients column row first))
    ((primitiveValues cache
      coefficients column row third).sub
      (primitiveValues cache
      coefficients column row first))
  rw [grid_difference,
    grid_difference]

/-- The complete retained local triangle sum is unchanged by cancelling each triangle owner's constant primitive
alignment offset. -/
theorem localWedges_offsets_cancel
    (triangles : List (ModelTriangle
      ((domains.get occurrence.sideOccurrence.position).domain occurrence.sideOccurrence.sheet).geometry)) :
    RectangularClippedLocalBoundary.localWedges (SharedPerimeter.gridValues (occurrence := occurrence) cache
      coefficients) triangles =
      RectangularClippedLocalBoundary.localWedges
        (primitiveValues
        cache coefficients) triangles := by
  apply RectangularClippedLocalBoundary.localWedges_congr
  intro triangle
  exact triangle_offsets_cancel (occurrence := occurrence)
    cache coefficients triangle.column triangle.row
    triangle.triangle.first triangle.triangle.second triangle.triangle.third

variable (traces : PerimeterTraces mesh)

/-- Exact accounting of the complete local triangle sum. All owner seams, corner polygons and the four centering chords
remain in the identity. -/
theorem Samples.triangle_boundary (samples : Samples traces cache coefficients)
    (assembly : ClippedAssembly mesh (SharedPerimeter.gridValues (occurrence := occurrence) cache
      coefficients))
    (perimeter : assembly.Perimeter) :
    RectangularClippedLocalBoundary.localWedges
      (primitiveValues
      (occurrence := occurrence) cache coefficients) mesh.triangles =
      ((samples.bottom.centeredArea + samples.bottom.endpoint) +
       (samples.right.centeredArea + samples.right.endpoint) -
       (samples.top.centeredArea + samples.top.endpoint) -
       (samples.left.centeredArea + samples.left.endpoint)) + assembly.seams + assembly.cornerTotal := by
  rw [←
    localWedges_offsets_cancel
    cache coefficients,
    mesh.localWedges_eq_boundary, ← assembly.localTotal_eq, assembly.decomposition,
    samples.exterior traces cache coefficients assembly perimeter]

end SharedPerimeter
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterTriangles
