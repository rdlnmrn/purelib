module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.RequestedFragments
import Purelib.Geometry.Rectangle.Partition.RectangularUniformGeometry
import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentSums
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.RectangularCommonMesh
import Purelib.Integration.Polynomial.Rectangle.Accuracy.Fragment
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
public import Purelib.Curves.Hyperelliptic.Branches.PreparedPolynomialSheetPropagation
import Purelib.Curves.Hyperelliptic.Branches.ContainedPreparedPolynomialSheets
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Readings.RectangularExteriorBoundary
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Topology.Mesh.CoordinateTriangulation

open Purelib

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Integration.Observation

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.FaceModels

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.RequestedFragments

open Purelib.Geometry

open Purelib.Geometry.Rectangle.Partition.RectangularUniformGeometry

open Purelib.Polynomial.Geometry

open Purelib.Polynomial.Geometry.ClearPath
open _root_.Purelib.Polynomial.Geometry renaming ClearPath -> ClearPath

open Purelib.Polynomial.Geometry.Grid.FromStates

open Purelib.Curves.Hyperelliptic.Comparison

open Purelib.Integration.Rectangular.PrimitiveEdgeComparison

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover

open Purelib.Curves.Hyperelliptic.Readings

@[expose] public section

/-!
# Requested primitive comparisons for paths with inherited entry owners

An arbitrary contained path keeps its original preparation and source owner.
The face-sheet assignment, axes, centered parents, primitive cover, split
mesh and endpoint indices are materialized once. Later accuracy requests use
these retained data and construct their own checked numerical witnesses.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open _root_.Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels (ParentCache)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting (PreparedSplitMesh)
open Purelib.Geometry.Rectangle.Partition.RectangularUniformGeometry.Axis (Located locate)
open Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting.Geometry (allCells_mem)
open Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels (RectangularPatch RectangularLayout)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings (FragmentBounds)
open Purelib.Integration.Rectangular.PrimitiveEdgeComparison (PrimitiveOverlapBounds)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes (ParentReached)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods (PeriodDomain)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.FaceModels (Entry)
open Purelib.Approximation.InverseRootPolynomial (Coordinate)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)
open Purelib.Curves.Hyperelliptic.Branches.PreparedPolynomialSheetPropagation.InverseRootPolynomial
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace (TracedPath)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (SegmentPiece)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {face :
    RegularFace bank} {models :
    FaceModels frames face}
  {base finish : Data.Gaussian.Basic.Canonical} {owner :
    Owner (curve.polynomial.eval base)} {ambient :
    Rational.Box}
  {path : ClearPath curve.polynomial ambient base finish}

/-- The final point of an original path contained in a box remains in that box. -/
public theorem finish_inside {polynomial : GaussianPolynomial} {ambient box : Rational.Box} :
    ∀ {start finish : Data.Gaussian.Basic.Canonical} (path : ClearPath polynomial ambient start
      finish),
      path.InBox box → box.Contains finish
  | _, _, .nil _, inside => inside
  | _, _, .cons _ tail, inside => finish_inside tail
    inside.2

namespace PeriodDomain

/-- Locate on the retained axes, including independently generated axes. -/
def locate {sheet : Fin 2} (domain : Periods.PeriodDomain models sheet) (point : Data.Gaussian.Basic.Canonical)
    (inside : face.cell.box.Contains point) : Rectangle.Partition.RectangularUniformGeometry.Located
        domain.geometry point :=
  let covered := domain.covers inside
  let horizontal := Axis.locate domain.geometry.x point.re covered.1 covered.2.1
  let vertical := Axis.locate domain.geometry.y point.im covered.2.2.1 covered.2.2.2
  ⟨horizontal.index, vertical.index, horizontal.inside.1, horizontal.inside.2, vertical.inside.1, vertical.inside.2⟩

end PeriodDomain

/-- The cached split-mesh vertex indices of the original path endpoints. -/
structure EnteredEndpoints (vertexCount : Nat) where
  /-- The cached index of the original starting point in the retained split mesh. -/
  first : Fin vertexCount
  /-- The cached index of the original finishing point in the retained split mesh. -/
  last : Fin vertexCount

/-- Parent reachability and endpoint-coordinate readback laws for an entered path. -/
structure EnteredPathLaws (models : BranchCellBank.FaceModels frames face)
    (prepared : CoveredTracedPath path owner) (differential : Differential genus) (parentSheet : Fin 2)
    (entry : Entry models base owner) (domain : Periods.PeriodDomain models entry.sheet)
    (cache : ParentCache prepared differential parentSheet)
    (mesh : PreparedSplitMesh domain.cuts cache.parents [base, finish])
    (endpoints : EnteredEndpoints mesh.mesh.surface.mesh.vertices.length) : Prop where
  /-- Every original cached parent is reached from the retained face owner on its actual sheet. -/
  reached : ∀ parent ∈ cache.parents, ParentReached face.cell.box (models.frame.owners entry.sheet) parent
  /-- The cached first mesh vertex is exactly the original path start. -/
  first_eq : mesh.mesh.surface.mesh.coordinate endpoints.first = base
  /-- The cached last mesh vertex is exactly the original path finish. -/
  last_eq : mesh.mesh.surface.mesh.coordinate endpoints.last = finish

/-- All expensive finite data are explicit caches. The source owner is the one in the supplied preparation, not an
independently prepared substitute. -/
structure EnteredPath (models : BranchCellBank.FaceModels frames face) (prepared :
  CoveredTracedPath path owner)
    (differential : Differential genus) (parentSheet : Fin 2) where
  /-- The original inherited source owner's retained face-sheet assignment. -/
  entry : Entry models base owner
  /-- The cached complete face domain on this exact original selected sheet. -/
  domain : Periods.PeriodDomain models entry.sheet
  /-- The original preparation's retained differential parent and coverage cache. -/
  cache : ParentCache prepared differential parentSheet
  /-- The cached original parent splitting retaining both actual path endpoint coordinates. -/
  mesh : PreparedSplitMesh domain.cuts cache.parents [base, finish]
  /-- The retained fragment bounds for the original face patch and differential. -/
  bounds : FragmentBounds domain.patch differential
  /-- The retained original clear-face primitive overlap bounds. -/
  globalBounds : PrimitiveOverlapBounds face.clearance
    (PreparedPrimitiveSamples.differentialNumerator differential)
  /-- The cached split-mesh vertex indices of the original path endpoints. -/
  endpoints : EnteredEndpoints mesh.mesh.surface.mesh.vertices.length
  /-- Parent reachability and endpoint-coordinate readback laws. -/
  laws : EnteredPathLaws models prepared differential parentSheet entry domain cache mesh endpoints

constructive_injectivity EnteredPath

namespace EnteredPath

/-- The cached index of the original starting point in the retained split mesh. -/
abbrev first {prepared : CoveredTracedPath path owner} {differential : Differential genus}
    {parentSheet : Fin 2} (entered : EnteredPath models prepared differential parentSheet) :
    Fin entered.mesh.mesh.surface.mesh.vertices.length :=
  entered.endpoints.first

/-- The cached index of the original finishing point in the retained split mesh. -/
abbrev last {prepared : CoveredTracedPath path owner} {differential : Differential genus}
    {parentSheet : Fin 2} (entered : EnteredPath models prepared differential parentSheet) :
    Fin entered.mesh.mesh.surface.mesh.vertices.length :=
  entered.endpoints.last

/-- Every original cached parent is reached from the retained face owner on its actual sheet. -/
theorem reached {prepared : CoveredTracedPath path owner} {differential : Differential genus}
    {parentSheet : Fin 2} (entered : EnteredPath models prepared differential parentSheet) :
    ∀ parent ∈ entered.cache.parents,
      ParentReached face.cell.box (models.frame.owners entered.entry.sheet) parent :=
  entered.laws.reached

/-- The cached first mesh vertex is exactly the original path start. -/
theorem first_eq {prepared : CoveredTracedPath path owner} {differential : Differential genus}
    {parentSheet : Fin 2} (entered : EnteredPath models prepared differential parentSheet) :
    entered.mesh.mesh.surface.mesh.coordinate entered.first = base :=
  entered.laws.first_eq

/-- The cached last mesh vertex is exactly the original path finish. -/
theorem last_eq {prepared : CoveredTracedPath path owner} {differential : Differential genus}
    {parentSheet : Fin 2} (entered : EnteredPath models prepared differential parentSheet) :
    entered.mesh.mesh.surface.mesh.coordinate entered.last = finish :=
  entered.laws.last_eq

/-- Every contained parent piece follows the original entered face's operational root at its first endpoint.

The retained parent occurrence supplies its original reachability from the
selected face owner. Its bounded interval and actual cell containment
transport that same root to the piece endpoint at any refinement stage.
No source preparation or endpoint selection is repeated.
-/
theorem parent_piece_aligned (entered : EnteredPath models prepared differential parentSheet)
    (position : Fin entered.cache.parents.length)
    (piece : SegmentPiece entered.domain.geometry
      ((entered.cache.parents[position.val]'position.isLt).edge.point 0)
      ((entered.cache.parents[position.val]'position.isLt).edge.point 1)) (index : Nat) :
    RootAligned ((Model.overlapRefine
      (entered.domain.patch.transported.cell piece.column piece.row).model) index) piece.firstPoint
      ((entered.cache.parents[position.val]'position.isLt).edge.rootName piece.interval.lower
        ⟨piece.within.1, piece.interval.ordered.le.trans piece.within.2⟩) := by
  let parent := entered.cache.parents[position.val]'position.isLt
  let anchorTrace := TracedPath.build
    (ClearPath.nil (polynomial := curve.polynomial) (ambient := face.cell.box) face.cell.box.anchor)
    (.nil face.cell.box.anchor) (models.frame.owners entered.entry.sheet)
  have reached := entered.reached parent (List.getElem_mem position.isLt)
  have firstEq : piece.firstPoint = parent.edge.point piece.interval.lower :=
    piece.first_eq.trans (PreparedParentSplitting.prepared_point_eq parent _).symm
  have firstInside : 0 ≤ piece.interval.lower ∧ piece.interval.lower ≤ 1 :=
    ⟨piece.within.1, piece.interval.ordered.le.trans piece.within.2⟩
  have aligned : RootAligned
      ((Model.overlapRefine (entered.domain.patch.transported.cell piece.column piece.row).model) index)
      (parent.edge.point piece.interval.lower) (parent.edge.rootName piece.interval.lower firstInside) := by
    intro otherCount otherPatch otherInside otherSample roots otherIndex
    exact TransportedFaceInverseModels.TransportedCell.prepared_query_aligned
      (curve := curve) (entered := anchorTrace)
      (cell := entered.domain.patch.transported.cell piece.column piece.row)
      face.cell.box.contains_anchor differential (Branches.BranchIsolation.degreePositive curve)
      (LoopMonodromy.BranchCellBank.referenceAt bank _ (face.cell.anchor_mem face.member)).toLoop
      parent reached piece.interval.lower firstInside (firstEq ▸ piece.first_inside) index
      otherPatch otherInside otherSample roots otherIndex
  exact @Eq.mpr _ _ (congrArg (fun point => RootAligned
    ((Model.overlapRefine (entered.domain.patch.transported.cell piece.column piece.row).model) index)
    point (parent.edge.rootName piece.interval.lower firstInside)) firstEq) @aligned

variable {prepared : CoveredTracedPath path
  owner} {differential : Differential genus} {parentSheet : Fin 2}

/-- Reuse the assigned occurrence, shared face domain, and original centered parent/cover cache. The endpoint chain is
needed only in erased proofs. -/
def ofEntry (entry : Entry models base owner) (domain : Periods.PeriodDomain models entry.sheet)
    (prepared : CoveredTracedPath path owner) (inside : InBox face.cell.box path)
    (differential : Differential genus) (parentSheet : Fin 2) (cache :
      ParentCache prepared differential parentSheet) :
    EnteredPath models prepared differential parentSheet :=
  have reached : ∀ parent ∈ cache.parents,
      ParentReached face.cell.box (models.frame.owners entry.sheet) parent := by
    intro parent member
    exact entry.parent_reached differential parentSheet prepared.traced inside parent (by
        rw [← cache.parents_eq];
        exact member)
  let mesh := PreparedSplitMesh.build domain.cuts cache.parents (fun parent member =>
    ⟨domain.covers (reached parent member).first_inside, domain.covers (reached parent member).last_inside⟩) [base,
      finish]
  have firstMember : base ∈ mesh.points := by
    rw [mesh.points_eq]
    exact List.mem_append_right _ List.mem_cons_self
  have lastMember : finish ∈ mesh.points := by
    rw [mesh.points_eq]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let firstCell := PeriodDomain.locate domain base
    inside.start
  let lastCell := PeriodDomain.locate domain finish
    (EnteredPaths.finish_inside path inside)
  let first := mesh.mesh.lookup base firstMember firstCell.column firstCell.row
    (Geometry.allCells_mem domain.geometry _ _) firstCell.inside
  let last := mesh.mesh.lookup finish lastMember lastCell.column lastCell.row
    (Geometry.allCells_mem domain.geometry _ _) lastCell.inside
  { entry := entry
    domain := domain
    cache := cache
    mesh := mesh
    bounds := FragmentBounds.build domain.patch differential
    globalBounds := PrimitiveOverlapBounds.build face.clearance
      (PreparedPrimitiveSamples.differentialNumerator differential)
    endpoints := { first := first.index, last := last.index }
    laws := by
      exact
        { reached := reached
          first_eq := first.coordinate_eq
          last_eq := last.coordinate_eq } }

/-- Automatic sheet assignment and comparison geometry for an actual contained preparation starting at any grid vertex.
No analytic premise is required, and the original preparation is never run again. -/
def acquire (models : BranchCellBank.FaceModels frames face) (member :
  ContainsVertex bank.grid base)
    (prepared : CoveredTracedPath path owner) (inside : InBox face.cell.box path)
    (differential : Differential genus) (parentSheet : Fin 2) :
      EnteredPath models prepared differential parentSheet
      :=
  let entry := Entry.acquire models member inside.start owner
  ofEntry entry (PeriodDomain.build models
    entry.sheet) prepared inside differential parentSheet
    (ParentCache.build prepared differential parentSheet)

/-- Reuse the actual contained preparation when its inherited source is not a grid vertex.

The return connector classifies the original source Owner in the retained
face frame. The existing entered-path constructor then reuses the given
preparation, with its actual parents, primitive cover and endpoint slots.
-/
def acquireContained (models : BranchCellBank.FaceModels frames face)
    (prepared : CoveredTracedPath path owner) (inside : InBox face.cell.box path)
    (differential : Differential genus) (parentSheet : Fin 2) :
    EnteredPath models prepared differential parentSheet :=
  let entry := Entry.acquireContained models inside.start owner
  ofEntry entry (PeriodDomain.build models entry.sheet) prepared inside differential parentSheet
    (ParentCache.build prepared differential parentSheet)

/-- Pay a new numerical target on the original cached entered-path geometry, parents and face bounds. -/
def request (entered : EnteredPath models prepared
  differential parentSheet) (target : Coordinate) (positive : 0 < target) :
    RequestedFragments entered.mesh entered.bounds entered.globalBounds genus target :=
  RequestedFragments.acquire entered.mesh entered.bounds entered.globalBounds entered.cache.covered entered.cache.proper
    target positive entered.reached

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths.EnteredPath
/-- Exact telescoping uses the retained original endpoints even when the base is not the anchor, the owner is inherited,
or the chart label differs from the selected face occurrence. -/
theorem value_eq_increment (entered : EnteredPath models
  prepared differential parentSheet)
    {target : Coordinate} (request : RequestedFragments entered.mesh
      entered.bounds entered.globalBounds genus target) :
    request.summary.value = request.readings.values entered.last - request.readings.values entered.first := by
  obtain ⟨chain⟩ := entered.cache.chain
  exact request.value_eq_increment chain entered.first entered.last entered.first_eq entered.last_eq

/-- The actual retained endpoint primitive increment differs from the original controlled request sum by less than one
quarter target. -/
theorem accurate (entered : EnteredPath models prepared
  differential parentSheet)
    {target : Coordinate} (request : RequestedFragments entered.mesh
      entered.bounds entered.globalBounds genus target) :
    Data.Gaussian.Norm.Basic.normSq
      ((request.readings.values entered.last - request.readings.values entered.first) - request.request.primitiveSum) <
        target / 4 := by
  rw [← entered.value_eq_increment request]
  exact request.accurate

end EnteredPath

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
