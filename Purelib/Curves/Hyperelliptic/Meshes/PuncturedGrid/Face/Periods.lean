module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Geometry.Rational.Box.Sample

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes
import Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Geometry.Rectangle.Partition.RectangularUniformGeometry
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
import Purelib.Curves.Hyperelliptic.Integration.PreparedCoveredParentLists
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Paths.ClearBoxPathWinding
import Purelib.Curves.Hyperelliptic.Paths.OwnerLoopMonodromy
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDifferentialRecasting
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.Nat.Basic
import Init.Prelude
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Path.Gaussian.Lifted.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rectangle.Partition.RectangularCommonMesh
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedSwitchedRefinements
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridBoundary
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Normalization.RegularFaceInverseModels
import Purelib.Roots.OwnerTracePath
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Curves.Hyperelliptic.Readings.RectangularExteriorBoundary
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains
import Purelib.Curves.Hyperelliptic.Topology.PreparedRootSafeCycleStates
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Topology.Mesh.CoordinateTriangulation

open Purelib.Integration.InverseModel

open Purelib.Roots

open Purelib

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Integration.Observation

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy

open Purelib.Data.Gaussian

open Purelib.Geometry

open Purelib.Geometry.Rectangle.Partition.RectangularUniformGeometry

open Purelib.Polynomial.Geometry.ClearPath
open _root_.Purelib.Polynomial.Geometry renaming ClearPath -> ClearPath

open Purelib.Polynomial.Geometry.Grid

open Purelib.Curves.Hyperelliptic.Comparison

open Purelib.Integration.Rectangular.PrimitiveEdgeComparison

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Geometry.Rectangle.Partition
open Purelib.Curves.Hyperelliptic.Integration.PreparedCoveredParentLists

open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements

open Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting

open Purelib.Curves.Hyperelliptic.Meshes

open Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Paths.ClearBoxPathWinding

open Purelib.Curves.Hyperelliptic.Paths.OwnerLoopMonodromy

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.PreparedClearPathModels

open Purelib.Integration.Rectangular.RectangularSegmentSplitting

open Purelib.Curves.Hyperelliptic.Periods

open Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms

open Purelib.Curves.Hyperelliptic.Readings

open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure

open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure.Grid

@[expose] public section

/-!
# Actual contained face periods and their cached comparison meshes

One retained closed preparation supplies every standard differential. The
coarse inverse-root patch and cut axes are shared, while each differential
retains its actual parent splitting and scalar majorants. Generated caches
may satisfy these same contracts without reproducing the canonical search.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Roots.OwnerTraceReadings (ownerName)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure.Grid (RootClosedWalk)
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting (recastCenteredEdge)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting (PreparedSplitMesh)
open Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels (RectangularPatch RectangularLayout)
open Purelib.Integration.Rectangular.PrimitiveEdgeComparison (PrimitiveOverlapBounds)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings (FragmentBounds)
open Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh (CoveredParents)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {face :
    RegularFace bank} {models :
    FaceModels frames face}
  {sheet : Fin 2} {source : Differential genus}

/-- The actual root-closed grid program, together with geometric containment. No vanishing-period or
primitive-compatibility certificate is an input. -/
structure ContainedPeriod (models : FaceModels frames face) (sheet : Fin 2) (source :
  Differential genus) where
  /-- The actual original root-closed grid period on the retained face sheet. -/ period :
    PeriodWalk bank.grid face.cell.box.anchor (models.frame.owners sheet) source
  /-- Every point of the original closed walk lies in the retained clear face box. -/ inside : InBox
    face.cell.box period.closed.walk.path

constructive_injectivity ContainedPeriod

namespace ContainedPeriod

/-- Reuse the original covered face walk and its traced owners to certify a root-closed period on the selected sheet. -/
def ofCovered (models : FaceModels frames face) (sheet : Fin 2) (source :
  Differential genus)
    (walk : Walks.Walk bank.grid face.cell.box.anchor face.cell.box.anchor) (inside : InBox face.cell.box
      walk.path)
    (covered : CoveredTracedPath walk.path (models.frame.owners sheet)) :
      ContainedPeriod models sheet source :=
  let reference := (BranchCellBank.referenceAt bank _ (face.cell.anchor_mem face.member)).toLoop
  have winding := ClearPath.rawWinding_zero_of_inBox face.clearance (Nat.zero_lt_of_lt higher) walk.path inside
  let closed : Grid.RootClosedWalk bank.grid face.cell.box.anchor (models.frame.owners sheet) :=
    ⟨walk, covered.traced, covered.cover, OwnerTraceReadings.ownerName (models.frame.owners sheet),
      OwnerTraceReadings.ownerName covered.traced.finishOwner,
      rfl, rfl, OwnerPath.rootEquivalent_of_even_with_reference reference covered.traced.trace.get 0
        (by rw [TracedPath.winding_original covered.traced, winding]; rfl)⟩
  ⟨PeriodWalk.ofClosed closed source, inside⟩

/-- Prepare the actual contained face period, shared rectangular domain or differential mesh while retaining their
original owners. -/
def build (models : FaceModels frames face) (sheet : Fin 2) (source : Differential
  genus)
    (walk : Walks.Walk bank.grid face.cell.box.anchor face.cell.box.anchor) (inside : InBox face.cell.box
      walk.path) :
    ContainedPeriod models sheet source :=
  ofCovered models sheet source walk inside
    (CoveredTracedPath.build walk.path walk.withinAmbient (models.frame.owners sheet))

/-- Recasting the original period parents gives exactly the retained prepared path's differential parent list. -/
theorem parents_eq (loop : ContainedPeriod models sheet source)
  (target : Differential genus) :
    loop.period.initial.state.parents.map (PreparedEdgeRecasting.recastCenteredEdge target) =
      (CenteredPathChain.ofPreparedPath curve target 0 loop.period.closed.traced.prepared).parents := by
  rw [loop.period.initial_eq, RootClosedWalk.initial_parents, PreparedPathDifferentialRecasting.ofPreparedPath_recast]

/-- Read the original closed centered-parent chain after differential recasting. -/
def chain (loop : ContainedPeriod models sheet source) (target :
  Differential genus) :
    CenteredPathChain (loop.period.initial.state.parents.map
      (PreparedEdgeRecasting.recastCenteredEdge target))
      (start := ⟨face.cell.box.anchor, 0⟩) (finish := ⟨face.cell.box.anchor, 0⟩) := by
  rw [loop.parents_eq target]
  exact (CenteredPathChain.ofPreparedPath curve target 0 loop.period.closed.traced.prepared).chain

end ContainedPeriod

/-- The four original face edges are contained in their own clear box. -/
theorem boundary_inside (face : RegularFace bank) : InBox face.cell.box face.boundary.path
  := by
  change face.cell.box.Contains face.cell.box.anchor ∧
    face.cell.box.Contains (Components.Basic.point face.cell.box.xUpper face.cell.box.yLower) ∧
    face.cell.box.Contains (Components.Basic.point face.cell.box.xUpper face.cell.box.yUpper) ∧
    face.cell.box.Contains (Components.Basic.point face.cell.box.xLower face.cell.box.yUpper) ∧
    face.cell.box.Contains face.cell.box.anchor
  exact ⟨face.cell.box.contains_anchor,
    ⟨face.cell.box.x_valid, le_rfl, le_rfl, face.cell.box.y_valid⟩,
    ⟨face.cell.box.x_valid, le_rfl, face.cell.box.y_valid, le_rfl⟩,
    ⟨le_rfl, face.cell.box.x_valid, face.cell.box.y_valid, le_rfl⟩, face.cell.box.contains_anchor⟩

/-- An automatic actual boundary program on either local sheet. -/
def boundaryPeriod (models : FaceModels frames face) (sheet : Fin 2) (source :
  Differential genus) :
    ContainedPeriod models sheet source :=
  ContainedPeriod.build models sheet source face.boundary
    (boundary_inside face)

/-- The retained boundary period uses exactly the original regular face boundary walk. -/
theorem boundaryPeriod_walk (models : FaceModels frames face) (sheet : Fin 2) (source :
  Differential genus) :
    (boundaryPeriod models sheet source).period.closed.walk =
      face.boundary := rfl

/-- The complete face, not merely an arbitrary family of refining cells. The materialized axes are reused by every
request. Checked generated axes may replace the uniform constructor through the same coverage contract. -/
structure PeriodDomain (models : FaceModels frames face) (sheet : Fin 2) where
  /-- The cached finite subdivision count on both original face axes. -/ steps : Nat
  /-- The retained rectangular grid on the complete original face box. -/ geometry : RectangularInverseModels.Geometry
    steps steps
  /-- The cached grid covers every point of the original face box. -/ covers : ∀ {point :
    Basic.Canonical}, face.cell.box.Contains point → Geometry.Covers geometry point
  /-- The retained grid begins at the original face box anchor. -/ anchor_eq : (geometry.box 0 0).anchor =
    face.cell.box.anchor
  /-- The retained face inverse-model patch on this exact original grid and sheet. -/ patch :
    RectangularPatch models.bounds (models.frame.owners sheet) geometry
  /-- The cached cut axes used to split the original retained parent paths. -/ cuts :
    GridCuts geometry

constructive_injectivity PeriodDomain

namespace PeriodDomain

open Purelib.Topology.Mesh.CoordinateTriangulation (VertexLookup)

/-- Prepare the actual contained face period, shared rectangular domain or differential mesh while retaining their
original owners. -/
def build (models : FaceModels frames face) (sheet : Fin 2) :
  PeriodDomain models sheet :=
  let steps := Rectangle.Partition.RectangularUniformGeometry.dyadicSteps models.mesh.depth
  let geometry := Rectangle.Partition.RectangularUniformGeometry.uniform face.cell.box face.cell.box_proper
      steps
  ⟨steps, geometry, Geometry.uniform_covers face.cell.box face.cell.box_proper steps,
    Rectangle.Partition.RectangularUniformGeometry.uniform_anchor face.cell.box face.cell.box_proper steps,
    RectangularPatch.acquire (RectangularLayout.ofMesh models.mesh face.cell.box_proper) (models.frame.owners sheet),
    GridCuts.build geometry⟩

/-- Transport the complete original face domain along a proved equality of its actual sheet indices. -/
def castSheet {first last : Fin 2} (equal : first = last) (domain : PeriodDomain models first) :
    PeriodDomain models last := by
  cases equal
  exact domain

/-- Transport along the reflexive sheet equation retains the complete original domain. -/
theorem castSheet_refl (domain : PeriodDomain models sheet) : castSheet rfl domain = domain := by
  unfold castSheet
  rfl

/-- Sheet-index transport preserves the whole retained domain, including its geometry, patch and cut caches. -/
theorem castSheet_heq {first last : Fin 2} (equal : first = last) (domain : PeriodDomain models first) :
    HEq (castSheet equal domain) domain := by
  cases equal
  unfold castSheet
  rfl

/-- Sheet-index transport changes no cached finite subdivision count. -/
theorem castSheet_steps {first last : Fin 2} (equal : first = last) (domain : PeriodDomain models first) :
    (castSheet equal domain).steps = domain.steps := by
  cases equal
  unfold castSheet
  rfl

universe u

/-- Reindex one retained numerical surface and lookup along the actual whole-domain sheet transport.

The target domain has its complete original castSheet factory equation.
Equality elimination transports the given triangles, surface and lookup;
it executes no geometry, triangulation, point-location or numerical
factory. The coordinate equation changes only the lookup's point index.
Whole-value heterogeneous identities, the original vertex list and the
exact selected occurrence preserve the supplied numerical owners.
-/
def withSurfaceView {first last : Fin 2}
    (equal : first = last) (original : PeriodDomain models first) (target : PeriodDomain models last)
    (target_eq : target = castSheet equal original)
    {triangles : List (RectangularOwnedTriangulation.ModelTriangle original.geometry)}
    (surface : RectangularOwnedTriangulation.OwnedTriangulation triangles)
    {firstPoint lastPoint : Basic.Canonical}
    (lookup : VertexLookup surface.mesh.vertices firstPoint)
    (point_eq : firstPoint = lastPoint) {Result : Type u}
    (consume : HEq target.geometry original.geometry →
      (viewTriangles : List (RectangularOwnedTriangulation.ModelTriangle target.geometry)) →
      HEq viewTriangles triangles →
      (view : RectangularOwnedTriangulation.OwnedTriangulation viewTriangles) →
      HEq view surface →
      view.mesh.vertices = surface.mesh.vertices →
      (viewLookup : VertexLookup view.mesh.vertices lastPoint) →
      HEq viewLookup lookup →
      viewLookup.index.val = lookup.index.val →
      HEq (view.owners viewLookup.index) (surface.owners lookup.index) → Result) : Result := by
  cases equal
  have same : target = original := target_eq.trans (castSheet_refl original)
  cases same
  cases point_eq
  exact consume (HEq.refl original.geometry) triangles (HEq.refl triangles) surface (HEq.refl surface) rfl
    lookup (HEq.refl lookup) rfl (HEq.refl (surface.owners lookup.index))

end PeriodDomain

/-- A cached differential mesh on an original contained period and shared face domain.

The parent splitting, coverage and analytic bounds retain the actual period parents, with the original face anchor
located in the cached mesh. -/
structure PeriodMesh (domain : PeriodDomain models sheet) (loop :
  ContainedPeriod models sheet source)
    (differential : Differential genus) where
  /-- The cached splitting of the original differential-recast period parents. -/ mesh :
    PreparedSplitMesh domain.cuts (loop.period.initial.state.parents.map
    (PreparedEdgeRecasting.recastCenteredEdge differential)) [face.cell.box.anchor]
  /-- The original recast parents retain their actual primitive coverage. -/ covered :
    UniformPreparedMesh.CoveredParents genus
    (loop.period.initial.state.parents.map (PreparedEdgeRecasting.recastCenteredEdge differential))
  /-- The cached fragment bounds for the original patch and differential. -/ bounds : FragmentBounds
    domain.patch differential
  /-- The retained global primitive overlap bounds from the original clear face and differential numerator. -/
    globalBounds : PrimitiveOverlapBounds face.clearance
    (PreparedPrimitiveSamples.differentialNumerator differential)
  /-- The cached original face anchor's index in the retained mesh vertex bank. -/ anchor : Fin
    mesh.mesh.surface.mesh.vertices.length
  /-- The cached mesh vertex reads back the exact original face anchor. -/ anchor_eq : mesh.mesh.surface.mesh.coordinate
    anchor = face.cell.box.anchor

constructive_injectivity PeriodMesh

namespace PeriodMesh

/-- Prepare the actual contained face period, shared rectangular domain or differential mesh while retaining their
original owners. -/
def build (domain : PeriodDomain models sheet) (loop :
  ContainedPeriod models sheet source)
    (differential : Differential genus) :
      PeriodMesh domain loop differential :=
  let mesh := PreparedSplitMesh.build domain.cuts
    (loop.period.initial.state.parents.map (PreparedEdgeRecasting.recastCenteredEdge differential))
    (fun parent member => by
      have present : parent ∈ (CenteredPathChain.ofPreparedPath curve differential 0
        loop.period.closed.traced.prepared).parents := by
        rw [← loop.parents_eq differential]; exact member
      have reached := PreparedFaceTracePrefixes.traced_parent_reached face.clearance differential 0
        loop.period.closed.traced loop.inside parent present
      exact ⟨domain.covers reached.first_inside, domain.covers reached.last_inside⟩) [face.cell.box.anchor]
  have member : face.cell.box.anchor ∈ mesh.points := by
    rw [mesh.points_eq]
    exact List.mem_append_right _ List.mem_cons_self
  have inside : (domain.geometry.box 0 0).Contains face.cell.box.anchor := by
    rw [← domain.anchor_eq]
    exact Rational.Box.contains_anchor _
  let anchor := mesh.mesh.lookup face.cell.box.anchor member 0 0 (Geometry.allCells_mem _ 0 0) inside
  ⟨mesh, CoveredParents.recast differential loop.period.covered, FragmentBounds.build domain.patch differential,
    PrimitiveOverlapBounds.build face.clearance (PreparedPrimitiveSamples.differentialNumerator differential),
      anchor.index, anchor.coordinate_eq⟩

end PeriodMesh

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
