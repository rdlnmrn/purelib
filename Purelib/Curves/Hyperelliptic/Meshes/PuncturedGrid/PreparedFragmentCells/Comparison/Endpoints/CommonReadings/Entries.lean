module

public import
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison.Endpoints.CommonReadings
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.CellRows.PointCorners
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.CellRows.Entries
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings.SharedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Purelib.Data.List.Membership
import Purelib.Polynomial.Geometry.Grid.FromPartition
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.LiftedVertices

/-! # Actual Point sources on the retained common-reading point bank

The common point occurrences determine a new local cut partition before
its rows are prepared. Original root-edge and coarse-restriction caches
remain inputs. Literal supplied Points are classified through those same
new rows, with their old Entry sheet derived by uniqueness on that Owner.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

open Purelib
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.FaceModels (Entry)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion (CellRows buildCellRows)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle (CutPartition)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Geometry.Grid
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives (SharedPrimitiveValues)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.CommonMeshes (DomainMeshReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (DomainPrimitives)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
open Purelib.Geometry.Rectangle.Partition.RectangularUniformGeometry (Located)
open Purelib.Topology.Mesh.CoordinateTriangulation (VertexLookup)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces RegularLocation)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels (ParentCache)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)
open Purelib.Roots.SquareRoot.Grid (RootFrames RootEdgeBank)
open Purelib.Roots.SquareRoot.Grid.LiftedVertices (VertexBank)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
variable {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
variable {bank : BranchCellBank curve branches higher} {faces : PuncturedFaces bank}
variable {frames : RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parent : CenteredEdge curve differential} {target : Rational}
variable {cuts : List Rational} {partition : Geometry.Rectangle.AxisPartition 0 1 cuts}
variable {interval : PreparedAxisPartitions.Interval} {domains : FaceDomainBank frames faces.regulars}
variable {request : LocalRequest parent count target}
variable {fragment : PrimitiveFragmentCell axes parent partition interval}
variable {location : RegularLocation faces.regulars fragment.cell}
variable {retained : PrimitiveFragmentCell.RegularRequest domains request fragment location}
variable {upper : retained.UpperEndpoint} {parentSheet : Fin 2}
variable {lower : CoveredTracedPath retained.compared.acquired.inward.path
  (retained.compared.acquired.pointFrame.owners retained.compared.acquired.selected.index)}
variable {forward : CoveredTracedPath upper.acquired.outward.path
  (upper.acquired.faceFrame.owners upper.acquired.entry.sheet)}
variable {lowerParents : ParentCache lower differential parentSheet}
variable {upperParents : ParentCache forward differential parentSheet}

namespace PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings.Preparation

variable {fragments : Nat} {scalarTarget : Rational}
variable {scalar : Face.ScalarBudgets.BranchCellBank.DomainScalarBudget
  retained.compared.domain differential fragments scalarTarget}
variable {tolerance : Rational} {positive : 0 < tolerance}
variable (prepared : Preparation (lowerParents := lowerParents) (upperParents := upperParents)
  (scalar := scalar) tolerance positive)

/-- The literal first endpoint occurrence is in the SAME materialized common point bank. -/
theorem first_mem : fragment.first ∈ prepared.points := by
  have extra : fragment.first ∈ [fragment.first, location.face.cell.box.anchor, fragment.last] :=
    Membership.mem_cons.mpr (Or.inl rfl)
  exact Eq.mpr (congrArg (fun points : List Canonical => fragment.first ∈ points) prepared.points_eq)
    (List.mem_append_right _ (List.mem_append_right _ extra))

/-- The distinct literal last endpoint occurrence is retained even when its coordinate repeats the first. -/
theorem last_mem : fragment.last ∈ prepared.points := by
  have extra : fragment.last ∈ [fragment.first, location.face.cell.box.anchor, fragment.last] :=
    Membership.mem_cons.mpr (Or.inr (Membership.mem_cons.mpr
      (Or.inr (Membership.mem_cons.mpr (Or.inl rfl)))))
  exact Eq.mpr (congrArg (fun points : List Canonical => fragment.last ∈ points) prepared.points_eq)
    (List.mem_append_right _ (List.mem_append_right _ extra))

/-- The two literal physical endpoint slots, retaining both roles when coordinates coincide. -/
@[expose] def endpointPoints : Fin 2 → Canonical :=
  Fin.cases fragment.first (fun _ => fragment.last)

/-- Each physical endpoint occurs in the same retained common point bank. -/
theorem endpoint_mem (slot : Fin 2) : endpointPoints (fragment := fragment) slot ∈ prepared.points := by
  refine Fin.cases ?_ (fun _ => ?_) slot
  · exact prepared.first_mem
  · exact prepared.last_mem

/-- Each literal endpoint is contained in the actual selected face. -/
theorem endpoint_inside (slot : Fin 2) :
    location.face.cell.box.Contains (endpointPoints (fragment := fragment) slot) := by
  refine Fin.cases ?_ (fun _ => ?_) slot
  · exact (fragment.regular_endpoints location).1
  · exact (fragment.regular_endpoints location).2

/-- Locate both original endpoint slots on the retained physical domain. -/
def endpointLocations : DependentVector (fun slot : Fin 2 =>
    Located retained.compared.domain.geometry (endpointPoints (fragment := fragment) slot)) :=
  DependentVector.ofFn (fun slot => PeriodDomain.locate retained.compared.domain
    (endpointPoints (fragment := fragment) slot) (endpoint_inside (location := location) slot))

/-- Look up both original endpoint slots in the same prepared common mesh. -/
def endpointLookups : DependentVector (fun slot : Fin 2 =>
    VertexLookup prepared.shared.mesh.surface.mesh.vertices (endpointPoints (fragment := fragment) slot)) :=
  prepared.shared.lookupPoints (endpointPoints (fragment := fragment))
    (endpointLocations (retained := retained) (location := location)) (prepared.endpoint_mem)

/-- Index the supplied shared readings at both literal endpoints without re-evaluation. -/
def endpointReadings (numerics : DomainPrimitives retained.compared.domain differential prepared.budget.grid.index)
    (shared : DomainMeshReadings prepared.shared numerics) :
    PointReadings numerics.anchors numerics.offsets (endpointPoints (fragment := fragment)) :=
  let lookups := prepared.endpointLookups
  PointReadings.ofShared shared.readings (fun slot => (lookups.get slot).index)
    (endpointPoints (fragment := fragment)) (fun slot => (lookups.get slot).coordinate_eq)

/-- Each endpoint view is the original shared primitive reading at that physical point. -/
theorem endpointReadings_value
    (numerics : DomainPrimitives retained.compared.domain differential prepared.budget.grid.index)
    (shared : DomainMeshReadings prepared.shared numerics) (slot : Fin 2) :
    (prepared.endpointReadings numerics shared).values slot =
      SharedPrimitiveValues.atPoint shared.readings (endpointPoints (fragment := fragment) slot) := by
  let lookups := prepared.endpointLookups
  have value := PointReadings.ofShared_value shared.readings (fun slot => (lookups.get slot).index)
    (endpointPoints (fragment := fragment)) (fun slot => (lookups.get slot).coordinate_eq) slot
  exact value.trans ((SharedPrimitiveValues.atPoint_coordinate shared.readings
    (lookups.get slot).index).symm.trans (congrArg (SharedPrimitiveValues.atPoint shared.readings)
      (lookups.get slot).coordinate_eq))

variable (old : RootEdgeBank frames) (coarse : frames.CellRestriction location.face.cell location.face.member)

/-- A new local partition and complete row bank retain the exact common points and old root inputs.

These are new finite cut/frame/row preparations. The previous CommonMesh,
Point caches, primitive anchors/offsets and any older local bank stay
independent inputs; no old bank is replaced by coordinate agreement.
-/
@[expose] def LocalRows :=
  Σ requested : {value : CutPartition location.face.cell.box prepared.points //
    value = CutPartition.build location.face.cell.box location.face.cell.box_proper prepared.points},
  {value : CellRows old location.face coarse requested.val //
    value = buildCellRows old location.face coarse requested.val}

/-- Choose the actual common cuts first, then prepare and retain the same local rows once. -/
def prepareRows : prepared.LocalRows old coarse :=
  let requested := CutPartition.build location.face.cell.box location.face.cell.box_proper prepared.points
  let rows := buildCellRows old location.face coarse requested
  ⟨⟨requested, rfl⟩, ⟨rows, rfl⟩⟩

namespace LocalRows

variable {prepared old coarse} (cached : prepared.LocalRows old coarse)

/-- Read the SAME requested cut partition on the actual common point list. -/
abbrev cutPartition : CutPartition location.face.cell.box prepared.points := cached.1.val

/-- Read the complete new local bank, including its retained old root-edge bank and coarse restriction. -/
abbrev rows : CellRows old location.face coarse cached.cutPartition := cached.2.val

/-- The whole partition is its original factory on the identical retained common point bank. -/
theorem cutPartition_eq : cached.cutPartition =
    CutPartition.build location.face.cell.box location.face.cell.box_proper prepared.points := cached.1.property

/-- The whole row bank is its original once-built same-face preparation. -/
theorem rows_eq : cached.rows = buildCellRows old location.face coarse cached.cutPartition := cached.2.property

/-- Actual requested-point membership supplies both cut-axis occurrences in the SAME retained local grid. -/
theorem vertex {point : Canonical} (present : point ∈ prepared.points)
    (inside : location.face.cell.box.Contains point) : FromStates.ContainsVertex cached.rows.grid point :=
  ClearGrid.ofPartition_contains_of_eq cached.cutPartition location.face.clearance cached.rows.grid_eq
    point present inside

variable {point : Canonical} {sampleCount : Nat}
variable {neighborhood : ContinuedNeighborhood curve.polynomial sampleCount}

/-- Exact stem, classification, corner-lift and sheet-agreement laws for `PointLift`. -/
structure PointLiftLaws (present : point ∈ prepared.points) (inside : location.face.cell.box.Contains point)
    (sample : ContinuedNeighborhood.Point neighborhood point)
    (known : Entry retained.compared.shared.models point sample.owner)
    (vertices : VertexBank cached.rows.grid)
    (stem : Walks.Walk cached.rows.grid location.face.cell.box.anchor point)
    (classified : cached.rows.PointEntry retained.compared.shared.models stem (cached.vertex present inside) sample)
    (cornerLocation : ClearGrid.CornerLocation cached.rows.grid point)
    (lifted : classified.CellLift cornerLocation vertices) : Prop where
  /-- The complete stem is its original coordinate connector on these retained grid/endpoint occurrences. -/
  stem_eq : stem = LoopMonodromy.Grid.connect cached.rows.grid location.face.cell.box.anchor point
    (FromStates.ContainsPathVertices.start cached.rows.grid cached.rows.boundary.path cached.rows.boundary_onGrid)
    (cached.vertex present inside)
  /-- The complete classifier is its original factory on that SAME cached stem and original Point. -/
  classified_eq : classified = cached.rows.classifyPoint retained.compared.shared.models
    stem (cached.vertex present inside) sample
  /-- The corner location is the original `locateCorner` result on this vertex. -/
  cornerLocation_eq : cornerLocation = cached.rows.locateCorner (cached.vertex present inside)
  /-- The cell lift is the original `liftAtCorner` result on that corner location. -/
  lifted_eq : lifted = classified.liftAtCorner cornerLocation vertices
  /-- The complete corner/lift pair is the original one-time `liftAtVertex` factory. -/
  corners_eq :
    (⟨⟨cornerLocation, cornerLocation_eq⟩, ⟨lifted, lifted_eq⟩⟩ :
      Σ selected : {value : ClearGrid.CornerLocation cached.rows.grid point //
          value = cached.rows.locateCorner (cached.vertex present inside)},
        {value : classified.CellLift selected.val vertices //
          value = classified.liftAtCorner selected.val vertices}) =
      classified.liftAtVertex vertices
  /-- Signed agreement with the literal old Point Entry is derived, retaining both actual owners/operations. -/
  sheet_eq : classified.entry.sheet = known.sheet

/-- One actual stem, Point classification and corner lift retain all original factories and derived sheet agreement.

The Point is supplied whole, with its literal coordinate and neighborhood.
The Entry is an actual old acquisition result on that same Owner. The
sheet equation is computed from the retained rows/selection and uniqueness;
it is not a desired relation supplied by the caller.
-/
structure PointLift (present : point ∈ prepared.points) (inside : location.face.cell.box.Contains point)
    (sample : ContinuedNeighborhood.Point neighborhood point)
    (known : Entry retained.compared.shared.models point sample.owner)
    (vertices : VertexBank cached.rows.grid) where
  /-- The once-built oriented stem from the old face anchor to this literal Point. -/
  stem : Walks.Walk cached.rows.grid location.face.cell.box.anchor point
  /-- The complete once-built classification of the unchanged original Point. -/
  classified : cached.rows.PointEntry retained.compared.shared.models stem (cached.vertex present inside) sample
  /-- The actual original corner-incidence result, including its cached cell list and prefix. -/
  cornerLocation : ClearGrid.CornerLocation cached.rows.grid point
  /-- All four actual signed occurrences and both source-face IDs on the SAME cached Point selection. -/
  lifted : classified.CellLift cornerLocation vertices
  /-- Exact stem, classification, corner-lift and sheet-agreement laws for this point lift. -/
  laws : cached.PointLiftLaws present inside sample known vertices stem classified cornerLocation lifted

/-- Retain a new coordinate stem, actual Point selection and signed lift from the same old inputs. -/
private def liftPoint (present : point ∈ prepared.points) (inside : location.face.cell.box.Contains point)
    (sample : ContinuedNeighborhood.Point neighborhood point)
    (known : Entry retained.compared.shared.models point sample.owner) (vertices : VertexBank cached.rows.grid) :
    cached.PointLift present inside sample known vertices :=
  let member := cached.vertex present inside
  let anchor := FromStates.ContainsPathVertices.start cached.rows.grid cached.rows.boundary.path
    cached.rows.boundary_onGrid
  let stem := LoopMonodromy.Grid.connect cached.rows.grid location.face.cell.box.anchor point anchor member
  let classified := cached.rows.classifyPoint retained.compared.shared.models stem member sample
  let lifted := classified.liftAtVertex vertices
  have sameSheet : classified.entry.sheet = known.sheet := classified.sheet_eq known
  ⟨stem, classified, lifted.1.val, lifted.2.val,
    ⟨rfl, rfl, lifted.1.property, lifted.2.property, rfl, sameSheet⟩⟩

/-- Lift a literal first physical Point using only its original geometric endpoint readback.

The coordinate equation supplies list membership and containment. It
identifies no root Owners. The SAME supplied Point and actual old Entry
then determine their signed incidence by the original row operations.
-/
def firstSource (sample : ContinuedNeighborhood.Point neighborhood point) (atFirst : point = fragment.first)
    (known : Entry retained.compared.shared.models point sample.owner) (vertices : VertexBank cached.rows.grid) :
    cached.PointLift
      (Eq.mpr (congrArg (fun value : Canonical => value ∈ prepared.points) atFirst) prepared.first_mem)
      (Eq.mpr (congrArg location.face.cell.box.Contains atFirst) (fragment.regular_endpoints location).1)
      sample known vertices :=
  cached.liftPoint
    (Eq.mpr (congrArg (fun value : Canonical => value ∈ prepared.points) atFirst) prepared.first_mem)
    (Eq.mpr (congrArg location.face.cell.box.Contains atFirst) (fragment.regular_endpoints location).1)
    sample known vertices

/-- Lift the independent literal last physical Point without deduplicating repeated or stationary occurrences. -/
def lastSource (sample : ContinuedNeighborhood.Point neighborhood point) (atLast : point = fragment.last)
    (known : Entry retained.compared.shared.models point sample.owner) (vertices : VertexBank cached.rows.grid) :
    cached.PointLift
      (Eq.mpr (congrArg (fun value : Canonical => value ∈ prepared.points) atLast) prepared.last_mem)
      (Eq.mpr (congrArg location.face.cell.box.Contains atLast) (fragment.regular_endpoints location).2)
      sample known vertices :=
  cached.liftPoint
    (Eq.mpr (congrArg (fun value : Canonical => value ∈ prepared.points) atLast) prepared.last_mem)
    (Eq.mpr (congrArg location.face.cell.box.Contains atLast) (fragment.regular_endpoints location).2)
    sample known vertices

namespace PointLift

variable {cached} {present : point ∈ prepared.points} {inside : location.face.cell.box.Contains point}
variable {sample : ContinuedNeighborhood.Point neighborhood point}
variable {known : Entry retained.compared.shared.models point sample.owner} {vertices : VertexBank cached.rows.grid}

/-- The complete stem is its original coordinate connector on these retained grid/endpoint occurrences. -/
theorem stem_eq (source : cached.PointLift present inside sample known vertices) :
    source.stem = LoopMonodromy.Grid.connect cached.rows.grid location.face.cell.box.anchor point
      (FromStates.ContainsPathVertices.start cached.rows.grid cached.rows.boundary.path cached.rows.boundary_onGrid)
      (cached.vertex present inside) :=
  source.laws.stem_eq

/-- The complete classifier is its original factory on that SAME cached stem and original Point. -/
theorem classified_eq (source : cached.PointLift present inside sample known vertices) :
    source.classified = cached.rows.classifyPoint retained.compared.shared.models
      source.stem (cached.vertex present inside) sample :=
  source.laws.classified_eq

/-- The corner location is the original `locateCorner` result on this vertex. -/
theorem cornerLocation_eq (source : cached.PointLift present inside sample known vertices) :
    source.cornerLocation = cached.rows.locateCorner (cached.vertex present inside) :=
  source.laws.cornerLocation_eq

/-- The cell lift is the original `liftAtCorner` result on that corner location. -/
theorem lifted_eq (source : cached.PointLift present inside sample known vertices) :
    source.lifted = source.classified.liftAtCorner source.cornerLocation vertices :=
  source.laws.lifted_eq

/-- The complete corner/lift pair is the original one-time `liftAtVertex` factory. -/
theorem corners_eq (source : cached.PointLift present inside sample known vertices) :
    (⟨⟨source.cornerLocation, source.cornerLocation_eq⟩, ⟨source.lifted, source.lifted_eq⟩⟩ :
      Σ selected : {value : ClearGrid.CornerLocation cached.rows.grid point //
          value = cached.rows.locateCorner (cached.vertex present inside)},
        {value : source.classified.CellLift selected.val vertices //
          value = source.classified.liftAtCorner selected.val vertices}) =
      source.classified.liftAtVertex vertices :=
  source.laws.corners_eq

/-- Signed agreement with the literal old Point Entry is derived, retaining both actual owners/operations. -/
theorem sheet_eq (source : cached.PointLift present inside sample known vertices) :
    source.classified.entry.sheet = known.sheet :=
  source.laws.sheet_eq

variable (source : cached.PointLift present inside sample known vertices)

/-- The whole original Point cache is unchanged by its new local-bank classification. -/
theorem original_eq : source.classified.original = sample := source.classified.original_eq

end PointLift
end LocalRows

end PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings.Preparation

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

end
