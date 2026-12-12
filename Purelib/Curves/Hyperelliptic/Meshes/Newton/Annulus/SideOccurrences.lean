module
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.Faces
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.LiftedBoundary
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PrimitiveComparison
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedSideOccurrences
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

public section

open Purelib

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PrimitiveComparison

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedSideOccurrences

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources.LiftedMesh

/-! The annular outer boundary's exact side-source representation. Its
boundary certificates refer to the selected Newton band, not the inner hole. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.SideOccurrences
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.Faces (AnnularFaces)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.LiftedBoundary (Lifted doubleBoundary)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PrimitiveComparison.Lifted (OuterPreparation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources.LiftedMesh (SideOccurrence)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchCellBank curve
    branches higher}
  {preparation : NewtonPreparation original} {target
    radius : Rational}
  {grid : NewtonGrid preparation target radius}
    {index : Branches.BranchIsolation.Data.Index branches}
  {annulus : AnnularFaces grid index} {lifted :
    LiftedPuncturedGrid grid.punctured} {region :
    LiftedBoundary.Lifted annulus lifted}

/-- Consume the cached assignments; numerical banks can reuse this finite list without replaying owner continuation or
selecting source triangles. -/
@[expose] def sideOccurrences (prepared : OuterPreparation region) : List (LiftedMesh.SideOccurrence lifted.mesh)
  :=
  AssignedSegments.sideOccurrences prepared.assigned

/-- The retained annular side occurrences have exactly the cached original source-edge list. -/
theorem sideOccurrences_sources (prepared : OuterPreparation region) :
    (SideOccurrences.sideOccurrences prepared).map SideOccurrence.source =
      prepared.sources :=
  (AssignedSegments.sideOccurrences_sources prepared.assigned).trans prepared.sources_eq.symm

/-- The retained annular side occurrences project to the exact original outer boundary word. -/
theorem sideOccurrences_project (prepared : OuterPreparation region) :
    (SideOccurrences.sideOccurrences prepared).map (fun occurrence =>
      occurrence.source.project lifted.mesh.triangulation.faces) = region.outer :=
  (AssignedSegments.sideOccurrences_project prepared.assigned).trans prepared.indexed_eq

/-- There is exactly one retained side occurrence per original annular outer-boundary edge. -/
theorem sideOccurrences_count (prepared : OuterPreparation region) :
    (SideOccurrences.sideOccurrences prepared).length = region.outer.length
      := by
  have count := congrArg List.length (SideOccurrences.sideOccurrences_project
    prepared)
  rw [Data.List.Map.length_map] at count
  exact count

/-- Every retained annular side occurrence lies on a common side of its original Newton band box. -/
theorem sideOccurrences_onBoundary (prepared : OuterPreparation region) :
    ∀ occurrence ∈ SideOccurrences.sideOccurrences prepared,
      SideOccurrence.OnBoundary occurrence (grid.bands.box index) :=
  AssignedSegments.sideOccurrences_onBoundary prepared.assigned (PrimitiveComparison.doubleBoundary_segments annulus)

end Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.SideOccurrences
