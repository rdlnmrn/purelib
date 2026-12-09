module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import TestPurelib.Curves.Superelliptic.Grid
import TestPurelib.Curves.Superelliptic.Inputs
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Grid.Classification
import Purelib.Curves.Superelliptic.Branches.Grid.Faces
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.Punctures
import Purelib.Curves.Superelliptic.Branches.Punctures.Boundary
import Purelib.Curves.Superelliptic.Branches.Punctures.Location
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.MeshBoundary
import Purelib.Curves.Superelliptic.Branches.Mesh.Corners
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Sides
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Path
public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Nat.Positive
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Content
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rectangle.Partition.Mesh
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
import Purelib.Geometry.Rectangle.Partition.Transport
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Geometry.ClearPath
public import Purelib.Polynomial.Geometry.ClearPath.ClearSegment
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Subdivision
public import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.Extension
public import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Meshes.GridLiftedDualSteps
import Purelib.Riemann.Paths.PreparedPathWinding
import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
import Purelib.RootIsolation.Grid.Branch.Location
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Preparation
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Corners
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Boundary
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Sewing
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Preparation.Segment
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace.Refinement
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Transport
public import Purelib.RootIsolation.Power.Grid.Edge
public import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Grid.EdgeBank.Cell
public import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.LiftedVertices
import Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.Track.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius

open Purelib.Curves.Superelliptic.Branches
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.RootIsolation.Power.Frame
open Purelib.Topology

/-! # Superelliptic meshes constructions and regression laws -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

open Purelib.Riemann.Branches

open Purelib.Curves
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid)

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces (NeighborBank FaceNeighbors)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Purelib.Data
open Purelib.Polynomial
open Purelib.Topology.Chain
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

open Purelib.Geometry
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation.RootOwnerFrames

open Purelib.RootIsolation.Power.Frame.Preparation

open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Mesh)

open Purelib.Geometry.Rectangle

section

open Purelib.RootIsolation

section

open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.RootIsolation.Power.Frame (Move)
open Purelib.Geometry.Rectangle.Partition.Transport

/-- Construct both retained endpoint classifications for an original controlled subedge and a supported cell word.

The segment and cell numerical budgets are supplied as retained values.
Only the original geometric word and interval witnesses accompany the
actual subedge move; no numerical or transport-agreement proof is supplied.
-/
private def ordinary_cell_subedge_comparison
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    (budget : Region.Budget cell clearance degree) (mesh : Mesh budget) (bank : Mesh.EdgeBank mesh)
    (segmentAmbient : Rational.Box) {segmentStart segmentFinish : Gaussian.Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial segmentAmbient segmentStart segmentFinish)
    (segmentBudget : Segment.Budget segment degree) (within : segment.WithinAmbient)
    {left right : ClearSheetContinuation.Subdivision.Endpoint}
    (first : Segment.Budget.Fibre segmentBudget left) (last : Segment.Budget.Fibre segmentBudget right)
    (ordered : left.parameter ≤ right.parameter) (imageSmall : Segment.Budget.ImageSmall segmentBudget left right)
    (move : Move first.frame last.frame) {edges : List Partition.PreparedBoxBoundary.Edge}
    (path : PathBoundary.PathEndpoints Prod.fst Prod.snd edges
      (segment.pointAt left.parameter) (segment.pointAt right.parameter))
    (supported : ∀ edge ∈ edges, ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge)
    (contained : ∀ edge ∈ edges,
      (∃ parameter, left.parameter ≤ parameter ∧ parameter ≤ right.parameter ∧ edge.1 = segment.pointAt parameter) ∧
      (∃ parameter, left.parameter ≤ parameter ∧ parameter ≤ right.parameter ∧ edge.2 = segment.pointAt parameter))
    (firstMember : segment.pointAt left.parameter ∈ mesh.vertices.coordinates)
    (lastMember : segment.pointAt right.parameter ∈ mesh.vertices.coordinates) :
    Sigma.{1, 1} fun source : OccurrenceFrame.Comparison first.frame
      (mesh.vertices.cachedAt _ firstMember).2.frame =>
    Subtype.{2} fun target : OccurrenceFrame.Comparison last.frame
      (mesh.vertices.cachedAt _ lastMember).2.frame =>
      ∀ sheet, (Fin.Bijection.along (fun edge => Mesh.EdgeBank.lookup edge.1 edge.2 bank.entries) edges).forward
        (source.target sheet) = target.target (move.targetIndex sheet) :=
  let source := OccurrenceFrame.Comparison.ofFrames first.frame (mesh.vertices.cachedAt _ firstMember).2.frame
  let target := OccurrenceFrame.Comparison.ofFrames last.frame (mesh.vertices.cachedAt _ lastMember).2.frame
  ⟨source, target, bank.along_imageSmall_comparison within first last ordered imageSmall move path supported
    contained firstMember lastMember source target⟩

/-- The quintic cubic constructs original subedge-to-cell classifications and their actual ordered word agreement. -/
private def quintic_cell_subedge_comparison
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨3, by decide⟩)
    (mesh : Mesh budget) (bank : Mesh.EdgeBank mesh) :=
  ordinary_cell_subedge_comparison budget mesh bank

/-- The original quartic double cover uses the same retained subedge and cell-word comparison construction. -/
private def quartic_double_cell_subedge_comparison
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨2, by decide⟩)
    (mesh : Mesh budget) (bank : Mesh.EdgeBank mesh) :=
  ordinary_cell_subedge_comparison budget mesh bank

/-- Construct original endpoint classifications and complete retained-trace agreement on a supported refined cell word.

The same actual trace and cell bank remain inputs. Both classifications
are materialized from their retained endpoint fibres, and every subedge
comparison follows from the trace's original whole-image certificates.
-/
private def ordinary_cell_trace_comparison
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    (budget : Region.Budget cell clearance degree) (mesh : Mesh budget) (bank : Mesh.EdgeBank mesh)
    (segmentAmbient : Rational.Box) {segmentStart segmentFinish : Gaussian.Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial segmentAmbient segmentStart segmentFinish)
    (segmentBudget : Segment.Budget segment degree) (within : segment.WithinAmbient)
    {left : ClearSheetContinuation.Subdivision.Endpoint} (first : Segment.Budget.Fibre segmentBudget left)
    (trace : Segment.Budget.Trace segmentBudget left first) (extra : Nat)
    (supported : ∀ edge ∈ trace.refinedEdges extra,
      ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge)
    (firstMember : segment.pointAt left.parameter ∈ mesh.vertices.coordinates)
    (lastMember : segment.pointAt trace.endpoint.parameter ∈ mesh.vertices.coordinates) :
    Sigma.{1, 1} fun source : OccurrenceFrame.Comparison first.frame
      (mesh.vertices.cachedAt (segment.pointAt left.parameter) firstMember).2.frame =>
    Subtype.{2} fun target : OccurrenceFrame.Comparison trace.lastFibre.frame
      (mesh.vertices.cachedAt (segment.pointAt trace.endpoint.parameter) lastMember).2.frame =>
      ∀ sheet, (Fin.Bijection.along (fun edge => Mesh.EdgeBank.lookup edge.1 edge.2 bank.entries)
        (trace.refinedEdges extra)).forward (source.target sheet) = target.target (trace.matching.forward sheet) :=
  let source := OccurrenceFrame.Comparison.ofFrames first.frame
    (mesh.vertices.cachedAt (segment.pointAt left.parameter) firstMember).2.frame
  let target := OccurrenceFrame.Comparison.ofFrames trace.lastFibre.frame
    (mesh.vertices.cachedAt (segment.pointAt trace.endpoint.parameter) lastMember).2.frame
  ⟨source, target, bank.along_trace_comparison within extra trace supported firstMember lastMember source target⟩

/-- The quintic cubic retains its whole original trace while constructing cell-word endpoint classifications. -/
private def quintic_cell_trace_comparison
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨3, by decide⟩)
    (mesh : Mesh budget) (bank : Mesh.EdgeBank mesh) :=
  ordinary_cell_trace_comparison budget mesh bank

/-- The original quartic double cover uses the same complete retained-trace comparison with its actual cell bank. -/
private def quartic_double_cell_trace_comparison
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨2, by decide⟩)
    (mesh : Mesh budget) (bank : Mesh.EdgeBank mesh) :=
  ordinary_cell_trace_comparison budget mesh bank

/-- Construct original endpoint classifications for a retained transport and its supported complete cell-bank word.

Both classifications use the supplied original frames. The cached source
preparation and terminal comparison connect their labels to the same
retained trace; the actual stored endpoint matching supplies the result.
-/
private def ordinary_cell_transport_comparison
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    (budget : Region.Budget cell clearance degree) (mesh : Mesh budget) (bank : Mesh.EdgeBank mesh)
    (segmentAmbient : Rational.Box) {segmentStart segmentFinish : Gaussian.Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial segmentAmbient segmentStart segmentFinish)
    (segmentBudget : Segment.Budget segment degree) (within : segment.WithinAmbient)
    {left right : ClearSheetContinuation.Subdivision.Endpoint}
    {first : Power.Frame.Realization (polynomial.eval (segment.pointAt left.parameter)) degree}
    {last : Power.Frame.Realization (polynomial.eval (segment.pointAt right.parameter)) degree}
    (transport : Segment.Budget.Transport segmentBudget left right first last) (extra : Nat)
    (supported : ∀ edge ∈ (Segment.Budget.Trace.refinedEdges
      (segment := segment)
      transport.trace) extra,
      ∃ entry ∈ bank.entries, entry.key = edge ∨ entry.key.swap = edge)
    (firstMember : segment.pointAt left.parameter ∈ mesh.vertices.coordinates)
    (lastMember : segment.pointAt right.parameter ∈ mesh.vertices.coordinates) :
    Sigma.{1, 1} fun source : OccurrenceFrame.Comparison first.2.val
      (mesh.vertices.cachedAt (segment.pointAt left.parameter) firstMember).2.frame =>
    Subtype.{2} fun target : OccurrenceFrame.Comparison last.2.val
      (mesh.vertices.cachedAt (segment.pointAt right.parameter) lastMember).2.frame =>
      ∀ sheet, (Fin.Bijection.along (fun edge => Mesh.EdgeBank.lookup edge.1 edge.2 bank.entries)
        ((Segment.Budget.Trace.refinedEdges
      (segment := segment)
      transport.trace) extra)).forward (source.target sheet) =
          target.target (transport.matching.forward sheet) :=
  let source := OccurrenceFrame.Comparison.ofFrames first.2.val
    (mesh.vertices.cachedAt (segment.pointAt left.parameter) firstMember).2.frame
  let target := OccurrenceFrame.Comparison.ofFrames last.2.val
    (mesh.vertices.cachedAt (segment.pointAt right.parameter) lastMember).2.frame
  ⟨source, target, bank.along_transport_comparison within extra transport supported
    firstMember lastMember source target⟩

/-- The quintic cubic constructs complete cell-word comparisons with its original endpoint sheet labels. -/
private def quintic_cell_transport_comparison
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨3, by decide⟩)
    (mesh : Mesh budget) (bank : Mesh.EdgeBank mesh) :=
  ordinary_cell_transport_comparison budget mesh bank

/-- The original quartic double cover retains its endpoint labels in the same complete cell-word comparison. -/
private def quartic_double_cell_transport_comparison
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨2, by decide⟩)
    (mesh : Mesh budget) (bank : Mesh.EdgeBank mesh) :=
  ordinary_cell_transport_comparison budget mesh bank

/-- The default quintic enclosing bank retains its original coefficient-computed ambient square. -/
private theorem quintic_framed_ambient :
    quintic_framed_grid.bank.ambient = RootRadius.Box.largeSquareBox quinticCurve.polynomial :=
  quintic_framed_grid.ambient_eq.trans (BranchGrid.ofNeighborhoods_ambient quinticBranchNeighborhoods (by decide))

/-- The default double-cover enclosing bank retains its original coefficient-computed ambient square. -/
private theorem quartic_double_framed_ambient :
    quartic_double_framed_grid.bank.ambient =
      RootRadius.Box.largeSquareBox quarticDoubleCurve.polynomial :=
  quartic_double_framed_grid.ambient_eq.trans (BranchGrid.ofNeighborhoods_ambient quarticDoubleBranches (by decide))

/-- The quintic cubic constructs all actual grid-to-cell side comparisons from one original cleared face. -/
private def quintic_grid_cell_comparison
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (ambient : Rational.Box)
    (ambient_eq : ambient = RootRadius.Box.largeSquareBox quinticCurve.polynomial)
    (frames : Power.Grid.FrameBank quintic_framed_grid.bank.grid quinticCurve.toCurve.rootDegree)
    (bank : Power.Grid.EdgeBank frames) (same : bank = Power.Grid.EdgeBank.ofFrames frames (by decide)) :=
  face.compareGrid ambient (ambient_eq.trans quintic_framed_ambient.symm) rfl (by decide) frames bank same

/-- The original quartic double cover constructs the same complete automatic grid-to-cell comparison. -/
private def quartic_double_grid_cell_comparison
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (ambient : Rational.Box)
    (ambient_eq : ambient = RootRadius.Box.largeSquareBox quarticDoubleCurve.polynomial)
    (frames : Power.Grid.FrameBank quartic_double_framed_grid.bank.grid ⟨2, by decide⟩)
    (bank : Power.Grid.EdgeBank frames) (same : bank = Power.Grid.EdgeBank.ofFrames frames (by decide)) :=
  face.compareGrid ambient (ambient_eq.trans quartic_double_framed_ambient.symm) rfl (by decide) frames bank same

/-- A quintic cubic face constructs and retains the actual comparison proving its original indexed boundary closes. -/
private def quintic_grid_cell_boundary
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (ambient : Rational.Box)
    (ambient_eq : ambient = RootRadius.Box.largeSquareBox quinticCurve.polynomial)
    (frames : Power.Grid.FrameBank quintic_framed_grid.bank.grid quinticCurve.toCurve.rootDegree)
    (bank : Power.Grid.EdgeBank frames) (same : bank = Power.Grid.EdgeBank.ofFrames frames (by decide))
    (vertices : Power.Grid.VertexBank quintic_framed_grid.bank.grid) (sheet : Fin 3) :
    Sigma.{0, 1} fun budget : Region.Budget face.cell face.clearance ⟨3, by decide⟩ =>
    Sigma.{1, 1} fun original : budget.Mesh =>
    Subtype.{2} fun comparison : Power.Grid.EdgeBank.CellComparison bank face.member budget original =>
      comparison.moves.boundary.forward ((comparison.corners false false).target sheet) =
        (comparison.corners false false).target ((bank.boundary face.cell face.member).forward sheet) ∧
      PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
        (bank.indexedEdges vertices face.boundary sheet)
        (vertices.liftedIndex ⟨3, by decide⟩ face.cell.box.anchor (face.cell.anchor_mem face.member) sheet)
        (vertices.liftedIndex ⟨3, by decide⟩ face.cell.box.anchor (face.cell.anchor_mem face.member) sheet) :=
  let retained := quintic_grid_cell_comparison face ambient ambient_eq frames bank same
  ⟨retained.1, retained.2.1, retained.2.2, retained.2.2.boundary_comparison sheet,
    face.indexedBoundary_closed rfl frames retained.2.2 vertices sheet⟩

/-- An original quartic double-cover face retains its constructed comparison and actual closed indexed boundary. -/
private def quartic_double_grid_cell_boundary
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (ambient : Rational.Box)
    (ambient_eq : ambient = RootRadius.Box.largeSquareBox quarticDoubleCurve.polynomial)
    (frames : Power.Grid.FrameBank quartic_double_framed_grid.bank.grid ⟨2, by decide⟩)
    (bank : Power.Grid.EdgeBank frames) (same : bank = Power.Grid.EdgeBank.ofFrames frames (by decide))
    (vertices : Power.Grid.VertexBank quartic_double_framed_grid.bank.grid) (sheet : Fin 2) :
    Sigma.{0, 1} fun budget : Region.Budget face.cell face.clearance ⟨2, by decide⟩ =>
    Sigma.{1, 1} fun original : budget.Mesh =>
    Subtype.{2} fun comparison : Power.Grid.EdgeBank.CellComparison bank face.member budget original =>
      comparison.moves.boundary.forward ((comparison.corners false false).target sheet) =
        (comparison.corners false false).target ((bank.boundary face.cell face.member).forward sheet) ∧
      PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
        (bank.indexedEdges vertices face.boundary sheet)
        (vertices.liftedIndex ⟨2, by decide⟩ face.cell.box.anchor (face.cell.anchor_mem face.member) sheet)
        (vertices.liftedIndex ⟨2, by decide⟩ face.cell.box.anchor (face.cell.anchor_mem face.member) sheet) :=
  let retained := quartic_double_grid_cell_comparison face ambient ambient_eq frames bank same
  ⟨retained.1, retained.2.1, retained.2.2, retained.2.2.boundary_comparison sheet,
    face.indexedBoundary_closed rfl frames retained.2.2 vertices sheet⟩

/-- The quintic cubic retains its actual lifted quadrilateral and constructed comparison with the same perimeter. -/
private def quintic_grid_quadrilateral
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (ambient : Rational.Box)
    (ambient_eq : ambient = RootRadius.Box.largeSquareBox quinticCurve.polynomial)
    (frames : Power.Grid.FrameBank quintic_framed_grid.bank.grid quinticCurve.toCurve.rootDegree)
    (bank : Power.Grid.EdgeBank frames) (same : bank = Power.Grid.EdgeBank.ofFrames frames (by decide))
    (vertices : Power.Grid.VertexBank quintic_framed_grid.bank.grid) (sheet : Fin 3) :=
  let prepared := quintic_grid_cell_boundary face ambient ambient_eq frames bank same vertices sheet
  let quad := bank.quadrilateral face.cell face.member vertices sheet
  let realized : {quad : Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral
      (vertices.liftedCount ⟨3, by decide⟩)
      // quad.boundary = bank.indexedEdges vertices face.boundary sheet} :=
    ⟨quad, prepared.2.2.val.quadrilateral_boundary vertices sheet⟩
  (prepared, realized)

/-- The original quartic double cover retains its same constructed comparison and original indexed quadrilateral. -/
private def quartic_double_grid_quadrilateral
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (ambient : Rational.Box)
    (ambient_eq : ambient = RootRadius.Box.largeSquareBox quarticDoubleCurve.polynomial)
    (frames : Power.Grid.FrameBank quartic_double_framed_grid.bank.grid ⟨2, by decide⟩)
    (bank : Power.Grid.EdgeBank frames) (same : bank = Power.Grid.EdgeBank.ofFrames frames (by decide))
    (vertices : Power.Grid.VertexBank quartic_double_framed_grid.bank.grid) (sheet : Fin 2) :=
  let prepared := quartic_double_grid_cell_boundary face ambient ambient_eq frames bank same vertices sheet
  let quad := bank.quadrilateral face.cell face.member vertices sheet
  let realized : {quad : Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral
      (vertices.liftedCount ⟨2, by decide⟩)
      // quad.boundary = bank.indexedEdges vertices face.boundary sheet} :=
    ⟨quad, prepared.2.2.val.quadrilateral_boundary vertices sheet⟩
  (prepared, realized)

/-- The quintic cubic constructs the whole original face partition, shared grid owners and uniform lifted cell bank.

Every ordinary cell preparation and comparison is built internally. The
same retained face, frame and edge owners accompany all uniformly refined
meshes and their actual cached move banks.
-/
private def quintic_lifted_mesh_bank (ambient : Rational.Box)
    (ambient_eq : ambient = RootRadius.Box.largeSquareBox quinticCurve.polynomial) :
    BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩ :=
  BranchGrid.LiftedMeshes.ofBank quintic_framed_grid.bank ambient
    (ambient_eq.trans quintic_framed_ambient.symm) ⟨3, by decide⟩ rfl (by decide)

/-- The original quartic double cover constructs the same complete uniform bank from its retained framed grid. -/
private def quartic_double_lifted_mesh_bank (ambient : Rational.Box)
    (ambient_eq : ambient = RootRadius.Box.largeSquareBox quarticDoubleCurve.polynomial) :
    BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩ :=
  BranchGrid.LiftedMeshes.ofBank quartic_double_framed_grid.bank ambient
    (ambient_eq.trans quartic_double_framed_ambient.symm) ⟨2, by decide⟩ rfl (by decide)

/-- Every original quintic face's actual uniform boundary agrees with its same cached global grid transport. -/
private theorem quintic_uniform_grid_boundary
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (index : Fin prepared.faces.regulars.length) (sheet : Fin 3) :
    (prepared.refined.moves index).boundary.forward
        (((prepared.cells.get index).comparison.corners false false).target sheet) =
      ((prepared.cells.get index).comparison.corners false false).target
        ((prepared.edges.boundary (prepared.faces.regularAt index).cell
          (prepared.faces.regularAt index).member).forward sheet) :=
  prepared.refined.boundary_comparison index sheet

/-- Every original double-cover face retains the same boundary transport through its actual uniform refinement. -/
private theorem quartic_double_uniform_grid_boundary
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (index : Fin prepared.faces.regulars.length) (sheet : Fin 2) :
    (prepared.refined.moves index).boundary.forward
        (((prepared.cells.get index).comparison.corners false false).target sheet) =
      ((prepared.cells.get index).comparison.corners false false).target
        ((prepared.edges.boundary (prepared.faces.regularAt index).cell
          (prepared.faces.regularAt index).member).forward sheet) :=
  prepared.refined.boundary_comparison index sheet

/-- The cubic uniform horizontal sides retain both original grid endpoint labels at their actual common depth. -/
private theorem quintic_uniform_grid_horizontal
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, Nat.succ_pos 2⟩)
    (index : Fin prepared.faces.regulars.length) (top : Bool) (sheet : Fin 3) :
    let box := (prepared.faces.regularAt index).cell.box
    let comparison := (prepared.cells.get index).comparison
    (horizontalSubdivision (prepared.refined.moves index).horizontal prepared.cells.depth box.xLower box.xUpper
      (if top then box.yUpper else box.yLower)).forward ((comparison.corners false top).target sheet) =
      (comparison.corners true top).target ((prepared.edges.horizontal (prepared.faces.regularAt index).cell
        (prepared.faces.regularAt index).member top).matching.forward sheet) :=
  prepared.refined.horizontal_comparison index top sheet

/-- The original double cover retains its actual refined vertical inverse and original corner classifications. -/
private theorem quartic_double_uniform_grid_vertical_inverse
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, Nat.succ_pos 1⟩)
    (index : Fin prepared.faces.regulars.length) (right : Bool) (sheet : Fin 2) :
    let box := (prepared.faces.regularAt index).cell.box
    let comparison := (prepared.cells.get index).comparison
    (verticalSubdivision (prepared.refined.moves index).vertical prepared.cells.depth
      (if right then box.xUpper else box.xLower) box.yLower box.yUpper).backward
        ((comparison.corners right true).target sheet) =
      (comparison.corners right false).target ((prepared.edges.vertical (prepared.faces.regularAt index).cell
        (prepared.faces.regularAt index).member right).matching.backward sheet) :=
  prepared.refined.vertical_inverse_comparison index right sheet

/-- Actual quintic uniform cell banks construct a geometric exterior seam without supplied sheet agreement. -/
private def quintic_uniform_exterior_sewing
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (first last : Fin prepared.faces.regulars.length) (edge : Partition.PreparedBoxBoundary.Edge)
    (firstMember : edge ∈ Partition.PreparedBoxBoundary.boundaryEdges prepared.cells.depth
      (prepared.faces.regularAt first).cell.box)
    (lastMember : edge.swap ∈ Partition.PreparedBoxBoundary.boundaryEdges prepared.cells.depth
      (prepared.faces.regularAt last).cell.box) :
    Mesh.EdgeBank.Seam
      (prepared.refined.moves first) (prepared.refined.moves last) edge :=
  prepared.refined.sew first last edge firstMember lastMember

/-- Original double-cover uniform meshes construct their same retained exterior occurrences and classifications. -/
private def quartic_double_uniform_exterior_sewing
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (first last : Fin prepared.faces.regulars.length) (edge : Partition.PreparedBoxBoundary.Edge)
    (firstMember : edge ∈ Partition.PreparedBoxBoundary.boundaryEdges prepared.cells.depth
      (prepared.faces.regularAt first).cell.box)
    (lastMember : edge.swap ∈ Partition.PreparedBoxBoundary.boundaryEdges prepared.cells.depth
      (prepared.faces.regularAt last).cell.box) :
    Mesh.EdgeBank.Seam
      (prepared.refined.moves first) (prepared.refined.moves last) edge :=
  prepared.refined.sew first last edge firstMember lastMember

/-- Every original quintic seam sheet returns the same cached source endpoint classification. -/
private theorem quintic_uniform_seam_return
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (first last : Fin prepared.faces.regulars.length) (edge : Partition.PreparedBoxBoundary.Edge)
    (seam : Mesh.EdgeBank.Seam
      (prepared.refined.moves first) (prepared.refined.moves last) edge) (sheet : Fin 3) :
    (Mesh.EdgeBank.signedMatching
      seam.last.1 seam.last.2.val).forward (seam.lastSheet sheet) = seam.comparison.1.target sheet :=
  seam.sheet_return sheet

/-- A geometric double-cover seam preserves every distinct vertex within its original second cached bank. -/
private theorem quartic_double_uniform_seam_injective
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (first last : Fin prepared.faces.regulars.length) (edge : Partition.PreparedBoxBoundary.Edge)
    (seam : Mesh.EdgeBank.Seam
      (prepared.refined.moves first) (prepared.refined.moves last) edge) (sheet : Fin 2)
    (distinct : edge.1 ≠ edge.2) :
    Function.Injective (VertexSewing.EndpointGluing.right (seam.first.1.indexedEdge seam.first.2.val sheet)
      (seam.last.1.indexedEdge seam.last.2.val (seam.lastSheet sheet))) :=
  seam.right_injective sheet distinct

/-- The cubic quintic constructs every ordinary-cell exterior and shared seam from its retained uniform bank alone. -/
private def quintic_uniform_seam_bank
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩) :
    Sigma.{2, 2} fun exteriors : Exteriors prepared.refined => exteriors.Sewing :=
  prepared.sewAll

/-- The original double cover automatically retains its complete occurrence cache and constructed seam comparisons. -/
private def quartic_double_uniform_seam_bank
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩) :
    Sigma.{2, 2} fun exteriors : Exteriors prepared.refined => exteriors.Sewing :=
  prepared.sewAll

/-- Every actual opposite cubic exterior pair remains in the automatically constructed complete seam inventory. -/
private theorem quintic_uniform_seam_bank_complete
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (sewn : Sigma.{2, 2} fun exteriors : Exteriors prepared.refined => exteriors.Sewing)
    (candidate : sewn.1.Candidate) : candidate ∈ sewn.2.candidates := sewn.2.complete candidate

/-- Every original double-cover exterior occurrence remains available in the same cache for later attachment. -/
private theorem quartic_double_uniform_occurrence_complete
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (sewn : Sigma.{2, 2} fun exteriors : Exteriors prepared.refined => exteriors.Sewing)
    (occurrence : sewn.1.Occurrence) : occurrence ∈ sewn.2.occurrences := sewn.2.occurrence_complete occurrence

/-- All automatically selected double-cover seams construct their exact indexed gluing with no extra certificate. -/
private theorem quartic_double_uniform_seam_bank_opposite
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (sewn : Sigma.{2, 2} fun exteriors : Exteriors prepared.refined => exteriors.Sewing)
    (index : Fin sewn.2.candidates.length) (sheet : Fin 2) : (sewn.2.get index).IndexedOpposite sheet :=
  sewn.2.indexed_opposite index sheet

/-- The quintic cubic constructs one certified common vertex bank and all original mapped cell triangulations. -/
private def quintic_common_vertex_preparation
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩) : prepared.VertexPreparation :=
  prepared.prepareVertices

/-- The original double cover constructs its complete common vertex map without supplied sewing certificates. -/
private def quartic_double_common_vertex_preparation
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩) : prepared.VertexPreparation :=
  prepared.prepareVertices

/-- Every original cubic cell retains all distinct bounded vertices in its automatically constructed common bank. -/
private theorem quintic_common_cell_injective
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (face : Fin prepared.faces.regulars.length) :
    Function.Injective (fun index => realized.identified.cellMap face index) :=
  realized.identified.cell_injective face

/-- Every retained mapped double-cover triangle preserves the same original strictly positive coordinate area. -/
private theorem quartic_double_common_triangle_positive
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (face : Fin prepared.faces.regulars.length)
    (index : Fin (prepared.refined.mesh face).triangles.length) :
    0 < realized.vertices.triangleArea ((realized.meshes.get face).faces index) :=
  realized.meshes.triangle_positive face index

/-- The quintic cubic assembles its same retained mapped cells and constructs the exterior cancellation internally. -/
private def quintic_common_incidence
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) := realized.incidence

/-- The original double cover uses the same complete ordinary-cell incidence construction. -/
private def quartic_double_common_incidence
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) := realized.incidence

/-- Every original cubic triangle survives at its exact global encoded index after exterior cancellation. -/
private theorem quintic_common_incidence_face
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence realized.meshes)
    (face : Fin prepared.faces.regulars.length) (index : Fin (prepared.refined.mesh face).triangles.length) :
    assembly.triangulation.faces (assembly.encode face index) = (realized.meshes.get face).faces index :=
  assembly.faces_encode face index

/-- Every assembled original double-cover triangle retains its strictly positive coordinate area. -/
private theorem quartic_double_common_incidence_positive
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence realized.meshes) (index : Fin assembly.count) :
    0 < realized.vertices.triangleArea (assembly.triangulation.faces index) := assembly.triangle_positive index

/-- The quintic cubic caches every regular face's four typed side classifications from its retained grid frame. -/
private def quintic_side_neighbor_bank
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩) : prepared.faces.NeighborBank :=
  NeighborBank.ofFaces prepared.faces quintic_framed_grid.frame

/-- The original double cover constructs the same complete side cache without any supplied neighbor certificates. -/
private def quartic_double_side_neighbor_bank
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩) : prepared.faces.NeighborBank :=
  NeighborBank.ofFaces prepared.faces quartic_double_framed_grid.frame

/-- Every original cubic regular face is located at its same retained analytic-cache position. -/
private theorem quintic_locate_regular
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (position : Fin prepared.faces.regulars.length) :
    (prepared.faces.locate (prepared.faces.regularAt position).cell
      (prepared.faces.regularAt position).member).AtRegular position := prepared.faces.locate_regular position

/-- Selecting an original double-cover face side reads its actual stored geometric and analytic classification. -/
private def quartic_double_side_neighbor_read
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (neighbors : prepared.faces.NeighborBank) (position : Fin prepared.faces.regulars.length) (side : GridSide) :
    prepared.faces.SideNeighbor (prepared.faces.regularAt position) side :=
  FaceNeighbors.get (NeighborBank.get neighbors position) side

/-- The quintic cubic classifies every same retained dyadic exterior occurrence from its original grid frame. -/
private def quintic_dyadic_side_preparation
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) : realized.SidePreparation :=
  realized.prepareSides quintic_framed_grid.frame

/-- The original double cover constructs complete dyadic occurrence classifications without supplied pairings. -/
private def quartic_double_dyadic_side_preparation
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) : realized.SidePreparation :=
  realized.prepareSides quartic_double_framed_grid.frame

/-- Every retained cubic subedge keeps its exact scalar direction under the original occurrence cache. -/
private theorem quintic_dyadic_side_direction
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (preparedSides : realized.SidePreparation)
    (index : Fin realized.sewn.2.occurrences.length) :
    (preparedSides.sides.get index).side = GridSide.edgeSide (realized.sewn.2.occurrences[index.val]'index.isLt).key :=
  (preparedSides.sides.get index).side_eq

/-- Every adjacent original double-cover target contains the actual opposite subedge at the retained common depth. -/
private theorem quartic_double_dyadic_adjacent_boundary
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (preparedSides : realized.SidePreparation)
    (index : Fin realized.sewn.2.occurrences.length) :
    (preparedSides.sides.get index).AdjacentBoundary := (preparedSides.sides.get index).adjacent_boundary

/-- Every actual cubic ambient occurrence retains both original frame endpoint equalities. -/
private theorem quintic_dyadic_exterior_boundary
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (preparedSides : realized.SidePreparation)
    (index : Fin realized.sewn.2.occurrences.length) :
    (preparedSides.sides.get index).ExteriorBoundary := (preparedSides.sides.get index).exterior_boundary

/-- Every cubic occurrence's retained regular, branch-hole or exterior classification has its indexed target law. -/
private theorem quintic_dyadic_target_boundary
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (preparedSides : realized.SidePreparation)
    (index : Fin realized.sewn.2.occurrences.length) :
    (preparedSides.sides.get index).TargetBoundary := (preparedSides.sides.get index).target_boundary

/-- The quintic cubic locates every regular opposite occurrence in its same retained seam-comparison bank. -/
private def quintic_dyadic_regular_seams
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (preparedSides : realized.SidePreparation) :
    preparedSides.sides.RegularSeams := preparedSides.sides.regularSeams

/-- The original double cover constructs the same regular-target seam locations from its actual cached side results. -/
private def quartic_double_dyadic_regular_seams
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (preparedSides : realized.SidePreparation) :
    preparedSides.sides.RegularSeams := preparedSides.sides.regularSeams

/-- An original cubic candidate retrieves its already retained comparison with both same original move-bank owners. -/
private def quintic_cached_seam_comparison
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (index : Fin realized.sewn.2.candidates.length) :
    (realized.sewn.2.candidateAt index).Seam :=
  (realized.sewn.2.locate (realized.sewn.2.candidateAt index)).comparison

/-- Every cubic regular-target occurrence loses all sheet lifts through its internally constructed connection. -/
private theorem quintic_regular_dyadic_edges_removed
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (index : Fin realized.sewn.2.occurrences.length) :
    realized.incidence.ExcludesRegular
      ((realized.prepareSides quintic_framed_grid.frame).sides.get index) :=
  let sides := realized.prepareSides quintic_framed_grid.frame
  realized.incidence.regular_excluded (sides.sides.get index) ((sides.sides.regularSeams).get index)

/-- The original double cover constructs the same removal proof without a supplied seam or pairing certificate. -/
private theorem quartic_double_regular_dyadic_edges_removed
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (index : Fin realized.sewn.2.occurrences.length) :
    realized.incidence.ExcludesRegular
      ((realized.prepareSides quartic_double_framed_grid.frame).sides.get index) :=
  let sides := realized.prepareSides quartic_double_framed_grid.frame
  realized.incidence.regular_excluded (sides.sides.get index) ((sides.sides.regularSeams).get index)

/-- Every original cubic sheet occurrence survives exactly for its internally classified hole or frame target. -/
private theorem quintic_boundary_occurrence_iff
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (index : Fin realized.sewn.2.occurrences.length) (sheet : Fin 3) :
    realized.identified.occurrenceEdge (realized.sewn.2.occurrences[index.val]'index.isLt) sheet ∈
        realized.incidence.triangulation.boundary ↔
      ((realized.prepareSides quintic_framed_grid.frame).sides.get index).NotRegular :=
  realized.incidence.occurrence_boundary_iff
    ((realized.prepareSides quintic_framed_grid.frame).sides.get index) sheet

/-- The original double cover constructs the same exact survival criterion for every retained occurrence and sheet. -/
private theorem quartic_double_boundary_occurrence_iff
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (index : Fin realized.sewn.2.occurrences.length) (sheet : Fin 2) :
    realized.identified.occurrenceEdge (realized.sewn.2.occurrences[index.val]'index.isLt) sheet ∈
        realized.incidence.triangulation.boundary ↔
      ((realized.prepareSides quartic_double_framed_grid.frame).sides.get index).NotRegular :=
  realized.incidence.occurrence_boundary_iff
    ((realized.prepareSides quartic_double_framed_grid.frame).sides.get index) sheet

/-- The cubic realization identifies all shared original cell corners at their same retained global sheet label. -/
private theorem quintic_shared_corners
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (first last : prepared.refined.Corner)
    (same : first.point = last.point) (sheet : Fin 3) :
    realized.identified.cellMap first.face (first.index sheet) =
      realized.identified.cellMap last.face (last.index sheet) :=
  realized.identified.corner_eq first last same sheet

/-- The original double cover derives the same shared-corner equality from its retained classifications. -/
private theorem quartic_double_shared_corners
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (first last : prepared.refined.Corner)
    (same : first.point = last.point) (sheet : Fin 2) :
    realized.identified.cellMap first.face (first.index sheet) =
      realized.identified.cellMap last.face (last.index sheet) :=
  realized.identified.corner_eq first last same sheet

/-- Any cubic local corner sheet has its same mapped vertex after the internally constructed relabelling. -/
private theorem quintic_corner_transport
    (prepared : BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩)
    (realized : prepared.VertexPreparation) (first last : prepared.refined.Corner)
    (same : first.point = last.point) (sheet : Fin 3) :
    realized.identified.cellMap first.face
        ((prepared.refined.mesh first.face).vertices.index first.point first.member sheet) =
      realized.identified.cellMap last.face ((prepared.refined.mesh last.face).vertices.index last.point last.member
        ((first.transport last same).forward sheet)) :=
  realized.identified.corner_transport first last same sheet

/-- The original double cover transports arbitrary local corner sheets through the same original classifications. -/
private theorem quartic_double_corner_transport
    (prepared : BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩)
    (realized : prepared.VertexPreparation) (first last : prepared.refined.Corner)
    (same : first.point = last.point) (sheet : Fin 2) :
    realized.identified.cellMap first.face
        ((prepared.refined.mesh first.face).vertices.index first.point first.member sheet) =
      realized.identified.cellMap last.face ((prepared.refined.mesh last.face).vertices.index last.point last.member
        ((first.transport last same).forward sheet)) :=
  realized.identified.corner_transport first last same sheet

/-- The quintic cubic prepares two original vertical neighbors and constructs their actual four-face sewn patch.

The original faces supply their retained clearance and adjacency coordinates.
Both cell comparisons are constructed internally; the join retains every
face, its six exterior occurrences and three checked original seams.
-/
private def quintic_grid_vertical_sewing
    (lower upper : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (ambient : Rational.Box)
    (ambient_eq : ambient = RootRadius.Box.largeSquareBox quinticCurve.polynomial)
    (frames : Power.Grid.FrameBank quintic_framed_grid.bank.grid quinticCurve.toCurve.rootDegree)
    (bank : Power.Grid.EdgeBank frames) (same : bank = Power.Grid.EdgeBank.ofFrames frames (by decide))
    (vertices : Power.Grid.VertexBank quintic_framed_grid.bank.grid) (sheet : Fin 3)
    (left : lower.cell.box.xLower = upper.cell.box.xLower)
    (right : lower.cell.box.xUpper = upper.cell.box.xUpper)
    (height : lower.cell.box.yUpper = upper.cell.box.yLower) :=
  let lowerPrepared := quintic_grid_cell_boundary lower ambient ambient_eq frames bank same vertices sheet
  let upperSheet := (bank.horizontal lower.cell lower.member true).matching.backward
    ((bank.vertical lower.cell lower.member true).matching.forward
      ((bank.horizontal lower.cell lower.member false).matching.forward sheet))
  let upperPrepared := quintic_grid_cell_boundary upper ambient ambient_eq frames bank same vertices upperSheet
  let patch := bank.sewAbove lower.cell upper.cell lower.member upper.member left right height vertices sheet
  let realized : {patch : SewingTree.SewnPatch
      ((bank.quadrilateral lower.cell lower.member vertices sheet).pairedFaces
        (bank.quadrilateral upper.cell upper.member vertices upperSheet)) //
      patch.faceIndices = [0, 1, 2, 3] ∧ patch.boundary.length = 6 ∧ patch.seams.length = 3} :=
    ⟨patch, rfl, rfl, rfl⟩
  (lowerPrepared, upperPrepared, realized)

/-- The original quartic double cover prepares two horizontal neighbors and constructs the same checked sewing.

The right face's constructed comparison supplies its actual closing law.
The original cached side determines the matching label and three-seam join;
no sheet agreement or boundary-closing certificate is supplied separately.
-/
private def quartic_double_grid_horizontal_sewing
    (left right : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (ambient : Rational.Box)
    (ambient_eq : ambient = RootRadius.Box.largeSquareBox quarticDoubleCurve.polynomial)
    (frames : Power.Grid.FrameBank quartic_double_framed_grid.bank.grid ⟨2, by decide⟩)
    (bank : Power.Grid.EdgeBank frames) (same : bank = Power.Grid.EdgeBank.ofFrames frames (by decide))
    (vertices : Power.Grid.VertexBank quartic_double_framed_grid.bank.grid) (sheet : Fin 2)
    (width : left.cell.box.xUpper = right.cell.box.xLower)
    (lower : left.cell.box.yLower = right.cell.box.yLower) (upper : left.cell.box.yUpper = right.cell.box.yUpper) :=
  let leftPrepared := quartic_double_grid_cell_boundary left ambient ambient_eq frames bank same vertices sheet
  let rightSheet := (bank.horizontal left.cell left.member false).matching.forward sheet
  let rightPrepared := quartic_double_grid_cell_boundary right ambient ambient_eq frames bank same vertices rightSheet
  let patch := rightPrepared.2.2.val.sewLeft left.cell left.member width lower upper vertices sheet
  let realized : {patch : SewingTree.SewnPatch
      ((bank.quadrilateral left.cell left.member vertices sheet).pairedFaces
        (bank.quadrilateral right.cell right.member vertices rightSheet)) //
      patch.faceIndices = [0, 1, 2, 3] ∧ patch.boundary.length = 6 ∧ patch.seams.length = 3} :=
    ⟨patch, rfl, rfl, rfl⟩
  (leftPrepared, rightPrepared, realized)

/-- Read and geometrically refine an actual entry selected from the retained automatic grid-edge bank.

The original bank is supplied as a value with its construction identity.
The word consumes its same cached trace and measured depth; neither the
edge transport nor the bank is rebuilt by this readback.
-/
@[expose]
public def cached_grid_edge_refinement
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
    (frames : Power.Grid.FrameBank grid degree) (atLeastTwo : 2 ≤ degree.value)
    (bank : Power.Grid.EdgeBank frames) (same : bank = Power.Grid.EdgeBank.ofFrames frames atLeastTwo)
    {start finish : Gaussian.Basic.Canonical} (edge : Geometry.Grid.Walks.Edge grid start finish) (extra : Nat) :
    Sigma.{1, 0} fun connection : Power.Grid.EdgeBank.Connection frames start finish =>
    Subtype.{1} fun word : List Partition.PreparedBoxBoundary.Edge =>
      connection = bank.edge edge ∧ word = (Segment.Budget.Trace.refinedEdges
      (segment := connection.entry.edge.segment)
      connection.entry.transport.transport.trace) extra ∧
        word = connection.entry.edge.segment.dyadicEdges (connection.entry.transport.binaryDepth + extra)
          Segment.Budget.startParameter Segment.Budget.finishParameter :=
  let connection := bank.edge edge
  let word := (Segment.Budget.Trace.refinedEdges
      (segment := connection.entry.edge.segment)
      connection.entry.transport.transport.trace) extra
  have retained : word = connection.entry.edge.segment.dyadicEdges
      (connection.entry.transport.binaryDepth + extra)
      Segment.Budget.startParameter Segment.Budget.finishParameter := by
    cases same
    exact Power.Grid.EdgeBank.edge_refinedEdges frames atLeastTwo edge extra
  ⟨connection, word, rfl, rfl, retained⟩

/-- Refine an original retained cell mesh to the binary depth read from a same-polynomial cached grid-edge trace.

The actual edge transport is supplied as a retained value. Its depth is
read once from the stored continuation nodes, and the original mesh
refinement reuses every old fibre while constructing only missing vertices.
-/
private def ordinary_grid_trace_mesh_refinement
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    (budget : Region.Budget cell clearance degree) (mesh : Mesh budget) (gridAmbient : Rational.Box)
    {grid : Geometry.Grid.ClearGrid polynomial gridAmbient} {frames : Power.Grid.FrameBank grid degree}
    {start finish : Gaussian.Basic.Canonical} (edge : Geometry.Grid.Walks.Edge grid start finish)
    (transport : Power.Grid.FrameBank.EdgeTransport frames edge) :
    Sigma.{0, 1} fun floor : Nat => Subtype.{2} fun refined : Mesh (budget.withDepthFloor floor) =>
      floor = transport.binaryDepth ∧ refined = mesh.withDepthFloor floor :=
  let floor := transport.binaryDepth
  let refined := mesh.withDepthFloor floor
  ⟨floor, refined, rfl, rfl⟩

/-- The quintic cubic refines its retained cell mesh using the same cached original grid trace's depth. -/
private def quintic_grid_trace_mesh_refinement
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨3, by decide⟩) (mesh : Mesh budget) :=
  ordinary_grid_trace_mesh_refinement budget mesh

/-- The original quartic double cover uses the same retained trace-depth mesh refinement. -/
private def quartic_double_grid_trace_mesh_refinement
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨2, by decide⟩) (mesh : Mesh budget) :=
  ordinary_grid_trace_mesh_refinement budget mesh

/-- Two original quintic cubic faces construct and retain their original budgets, lifted meshes and common refinement.

Both numerical budgets and initial meshes are materialized once and remain
in the result. The common-depth construction consumes those same cached
objects; the caller supplies no depth, refinement or cache-success witness.
-/
private def quintic_common_mesh_refinement
    (firstFace lastFace : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank) :
    Sigma.{0, 1} fun firstBudget : Region.Budget firstFace.cell firstFace.clearance ⟨3, by decide⟩ =>
    Sigma.{1, 1} fun firstMesh : firstBudget.Mesh =>
    Sigma.{0, 1} fun lastBudget : Region.Budget lastFace.cell lastFace.clearance ⟨3, by decide⟩ =>
    Sigma.{1, 1} fun lastMesh : lastBudget.Mesh => Mesh.CommonRefinement firstMesh lastMesh :=
  let firstBudget := Region.Budget.ofCell firstFace.cell firstFace.clearance ⟨3, by decide⟩
  let lastBudget := Region.Budget.ofCell lastFace.cell lastFace.clearance ⟨3, by decide⟩
  let firstMesh := Mesh.ofBudget firstBudget (by decide)
  let lastMesh := Mesh.ofBudget lastBudget (by decide)
  let refined := Mesh.commonRefinement firstMesh lastMesh
  ⟨firstBudget, firstMesh, lastBudget, lastMesh, refined⟩

/-- Original quartic double-cover faces use the same automatic retained-mesh common refinement.

The original two-sheet owners and both independent preparation caches remain
attached to their actual input meshes and stored refinements.
-/
private def quartic_double_common_mesh_refinement
    (firstFace lastFace : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank) :
    Sigma.{0, 1} fun firstBudget : Region.Budget firstFace.cell firstFace.clearance ⟨2, by decide⟩ =>
    Sigma.{1, 1} fun firstMesh : firstBudget.Mesh =>
    Sigma.{0, 1} fun lastBudget : Region.Budget lastFace.cell lastFace.clearance ⟨2, by decide⟩ =>
    Sigma.{1, 1} fun lastMesh : lastBudget.Mesh => Mesh.CommonRefinement firstMesh lastMesh :=
  let firstBudget := Region.Budget.ofCell firstFace.cell firstFace.clearance ⟨2, by decide⟩
  let lastBudget := Region.Budget.ofCell lastFace.cell lastFace.clearance ⟨2, by decide⟩
  let firstMesh := Mesh.ofBudget firstBudget (by decide)
  let lastMesh := Mesh.ofBudget lastBudget (by decide)
  let refined := Mesh.commonRefinement firstMesh lastMesh
  ⟨firstBudget, firstMesh, lastBudget, lastMesh, refined⟩

/-- Retain an actual refined mesh and both complete move banks with constructed agreement on every original leaf side.

The original mesh remains the input owner. One actual refinement and both
stored edge banks are materialized once, and the side comparisons use their
same cached fibres and move entries throughout every finite extra depth.
-/
private def ordinary_mesh_refinement
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Region.Budget cell clearance degree} (mesh : Mesh budget) (extra : Nat) :
    Sigma.{1, 1} fun refined : Mesh (budget.withDepthFloor (budget.depth + extra)) =>
      Subtype.{2} fun banks : Mesh.EdgeBank mesh × Mesh.EdgeBank refined =>
        refined = mesh.withDepthFloor (budget.depth + extra) ∧
        (∀ leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth cell.box,
          ∀ (top : Bool) (sheet : Fin degree.value),
          (horizontalSubdivision banks.2.horizontal extra leaf.xLower leaf.xUpper
            (if top then leaf.yUpper else leaf.yLower)).forward sheet =
              (banks.1.horizontal leaf.xLower leaf.xUpper (if top then leaf.yUpper else leaf.yLower)).forward sheet) ∧
        (∀ leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth cell.box,
          ∀ (right : Bool) (sheet : Fin degree.value),
          (verticalSubdivision banks.2.vertical extra
            (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet =
              (banks.1.vertical (if right then leaf.xUpper else leaf.xLower) leaf.yLower leaf.yUpper).forward sheet) ∧
        (∀ (top : Bool) (sheet : Fin degree.value),
          (horizontalSubdivision banks.2.horizontal (budget.depth + extra) cell.box.xLower cell.box.xUpper
            (if top then cell.box.yUpper else cell.box.yLower)).forward sheet =
              (horizontalSubdivision banks.1.horizontal budget.depth cell.box.xLower cell.box.xUpper
                (if top then cell.box.yUpper else cell.box.yLower)).forward sheet) ∧
        (∀ (right : Bool) (sheet : Fin degree.value),
          (verticalSubdivision banks.2.vertical (budget.depth + extra)
            (if right then cell.box.xUpper else cell.box.xLower) cell.box.yLower cell.box.yUpper).forward sheet =
              (verticalSubdivision banks.1.vertical budget.depth (if right then cell.box.xUpper else cell.box.xLower)
                cell.box.yLower cell.box.yUpper).forward sheet) ∧
        (∀ sheet, banks.2.boundary.forward sheet = banks.1.boundary.forward sheet) :=
  let refined := mesh.withDepthFloor (budget.depth + extra)
  let coarse := Mesh.EdgeBank.ofMesh mesh
  let fine := Mesh.EdgeBank.ofMesh refined
  ⟨refined, ⟨coarse, fine⟩, rfl,
    (fun _ member top sheet => coarse.horizontal_refinement extra fine member top sheet),
    (fun _ member right sheet => coarse.vertical_refinement extra fine member right sheet),
    coarse.horizontal_exterior_refinement extra fine, coarse.vertical_exterior_refinement extra fine,
    coarse.boundary_refinement extra fine⟩

/-- The cubic quintic constructs complete coarse-to-refined transport agreement on every retained original leaf side. -/
private def quintic_mesh_refinement_transports
    (face : Neighborhoods.BranchGrid.RegularFace quintic_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨3, by decide⟩) (mesh : Mesh budget) (extra : Nat) :=
  ordinary_mesh_refinement mesh extra

/-- The original quartic double cover constructs the same whole finite-depth leaf-side transport comparison. -/
private def quartic_double_mesh_refinement_transports
    (face : Neighborhoods.BranchGrid.RegularFace quartic_double_framed_grid.bank)
    (budget : Region.Budget face.cell face.clearance ⟨2, by decide⟩) (mesh : Mesh budget) (extra : Nat) :=
  ordinary_mesh_refinement mesh extra

end

/-- Materialize actual primitive edge readings on the original retained lifted mesh once. -/
private def ordinary_mesh_readings
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Region.Budget cell clearance degree} (mesh : budget.Mesh)
    (primitive : Fin mesh.vertices.count → Polygon.Stokes.PrimitivePoint) :=
  let bank := Mesh.EdgeBank.ofMesh mesh
  Mesh.EdgeBank.Readings.ofBank bank primitive

/-- Complete ordinary-cell meshes retain every computed leaf and two triangles per original sheet. -/
private theorem ordinary_mesh_counts
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Region.Budget cell clearance degree} (mesh : budget.Mesh) :
    mesh.leaves.length = 4 ^ budget.depth ∧ mesh.triangles.length = 4 ^ budget.depth * (2 * degree.value) :=
  ⟨mesh.leafCount, mesh.triangleCount⟩

/-- The actual retained lifted triangles have positive coordinate area at every original bounded face index. -/
private theorem ordinary_mesh_positive
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Region.Budget cell clearance degree} (mesh : budget.Mesh)
    (index : Fin mesh.triangles.length) : 0 < mesh.vertices.triangleArea (mesh.triangulation.faces index) :=
  mesh.triangle_positive index

/-- Stored lifted leaf perimeters preserve arbitrary sheet-dependent primitive values across their actual side sums. -/
private theorem ordinary_leaf_side_sums
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Region.Budget cell clearance degree} {vertices : budget.Vertices}
    {leaf : Rational.Box}
    {member : leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Region.Budget.Faces vertices leaf member)
    (primitive : Fin vertices.count → Polygon.Stokes.PrimitivePoint) :
    faces.boundarySum primitive = faces.bottomSum primitive + faces.rightSum primitive +
      faces.topSum primitive + faces.leftSum primitive := faces.boundarySum_eq_sides primitive

/-- The actual retained mesh boundary sums its same stored leaf perimeters on the original lifted vertex bank. -/
private theorem ordinary_mesh_boundary_sums
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Region.Budget cell clearance degree} (mesh : budget.Mesh)
    (primitive : Fin mesh.vertices.count → Polygon.Stokes.PrimitivePoint) :
    Polygon.Stokes.edgeListArea primitive mesh.triangulation.boundary =
      Geometry.Grid.CellBoundary.sumValues (fun leaf => leaf.2.boundarySum primitive) mesh.leaves :=
  mesh.boundary_eq_leaf_sums primitive

/-- Actual cached move readings identify the complete lifted mesh boundary with the original cell's exterior. -/
private theorem ordinary_mesh_exterior
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Region.Budget cell clearance degree} {mesh : budget.Mesh}
    {bank : Region.Budget.Mesh.EdgeBank mesh}
    {primitive : Fin mesh.vertices.count → Polygon.Stokes.PrimitivePoint}
    (readings : Mesh.EdgeBank.Readings bank primitive) :
    Polygon.Stokes.edgeListArea primitive mesh.triangulation.boundary =
      (readings.edgeValues.refine budget.depth).rectangle cell.box := readings.boundary_eq_exterior

/-- Signed cache queries preserve the original actual move reading in both traversal orientations. -/
private theorem ordinary_edge_reading_orientations
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Region.Budget cell clearance degree} {mesh : budget.Mesh}
    {bank : Region.Budget.Mesh.EdgeBank mesh}
    {primitive : Fin mesh.vertices.count → Polygon.Stokes.PrimitivePoint}
    (readings : Mesh.EdgeBank.Readings bank primitive)
    (entry : Mesh.EdgeBank.Entry mesh.vertices)
    (included : entry ∈ bank.entries) :
    readings.value entry.first entry.last = entry.area primitive ∧
      readings.value entry.last entry.first = -entry.area primitive :=
  ⟨readings.value_eq entry included, readings.value_reverse entry included⟩

/-- Stored indexed leaf faces have exactly the boundary of their original actual closed root transports. -/
private theorem indexed_leaf_boundary
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Region.Budget cell clearance degree}
    {vertices : budget.Vertices} {leaf : Rational.Box}
    {member : leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Region.Budget.Faces vertices leaf member) (sheet : Fin degree.value)
    (bound : sheet.val < faces.quadrilaterals.length) :
    (faces.quadrilaterals[sheet.val]'bound).boundary = vertices.leafBoundary faces.atLeastTwo member sheet :=
  faces.boundary sheet bound

/-- The computed actual corner transports return each same original starting sheet label. -/
private theorem cell_corner_transport_closed
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Region.Budget cell clearance degree} {leaf : Rational.Box}
    {member : leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth cell.box}
    (corners : Region.Budget.Corners budget leaf member) (sheet : Fin degree.value) :
    corners.left.targetIndex (corners.top.targetIndex (corners.right.targetIndex (corners.bottom.targetIndex sheet))) =
      sheet := corners.closed sheet

/-- Contained points construct actual original root tracks and preparations from the same cell cache. -/
private def region_prepared_roots
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    (budget : Region.Budget cell clearance degree) (atLeastTwo : 2 ≤ degree.value)
    (point : Gaussian.Basic.Canonical) (inside : cell.box.Contains point) :
    (original : Power.Frame.Realization (polynomial.eval point) degree) ×
      Region.Budget.Realization budget point inside original.2.val :=
  let original := Power.Frame.Realization.ofParameter (clearance.eval_ne_zero inside) degree atLeastTwo
  ⟨original, budget.realize point inside original.2.val original.supported atLeastTwo⟩

/-- Distinct actual cell points retain the same cached radius and complete-root boundary margin. -/
private theorem region_preparation_uniform
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    {budget : Region.Budget cell clearance degree}
    {first last : Gaussian.Basic.Canonical} {firstInside : cell.box.Contains first}
    {lastInside : cell.box.Contains last}
    {firstNonzero : polynomial.eval first ≠ 0} {lastNonzero : polynomial.eval last ≠ 0}
    {firstFrame : Power.Frame firstNonzero degree} {lastFrame : Power.Frame lastNonzero degree}
    (left : Region.Budget.Realization budget first firstInside firstFrame)
    (right : Region.Budget.Realization budget last lastInside lastFrame) :
    left.prepared.radius = right.prepared.radius ∧ left.roots.bound = right.roots.bound :=
  ⟨left.radius_eq.trans right.radius_eq.symm, left.bound_eq.trans right.bound_eq.symm⟩

/-- Every pair of actual points in a computed ordinary-cell leaf pays the retained common root movement bound. -/
private theorem region_leaf_movement
    {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Rational.Box}
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box} {degree : Nat.Positive.RootDegree}
    (budget : Region.Budget cell clearance degree) {leaf : Rational.Box}
    (member : leaf ∈ Partition.PreparedBoxPartitions.cells budget.depth cell.box)
    {first last : Gaussian.Basic.Canonical} (firstInside : leaf.Contains first) (lastInside : leaf.Contains last) :
    Gaussian.Norm.Basic.normSq (polynomial.eval first - polynomial.eval last) < budget.data.bound :=
  budget.leaf_movement_small member firstInside lastInside

/-- Construct and retain the enclosing frame, original puncture caches and actual coordinate mesh together. -/
private def affine_mesh {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} (bank : Neighborhoods.BranchGrid neighborhoods higher)
    (depth : Nat) :
    (framed : Neighborhoods.BranchGrid.Framed bank) ×
      (faces : Neighborhoods.BranchGrid.PuncturedFaces framed.bank) ×
        Neighborhoods.BranchGrid.PuncturedMesh faces depth :=
  let framed := Neighborhoods.BranchGrid.Framed.ofBank bank
  let faces := framed.punctures
  ⟨framed, faces, Neighborhoods.BranchGrid.PuncturedMesh.ofFaces faces depth⟩

/-- Degree two constructs its actual enclosing ordinary-cell mesh at every retained finite depth. -/
private def quadratic_affine_mesh := affine_mesh quadratic_branch_grid

/-- Degree four retains the same original face owners through the shared geometric mesh constructor. -/
private def quartic_affine_mesh := affine_mesh quartic_branch_grid

/-- Degree five's other coprime residue uses the same actual enclosing coordinate mesh. -/
private def quintic_affine_mesh := affine_mesh quintic_branch_grid

/-- The genus-indexed quartic double cover consumes the same original-parent coordinate mesh. -/
private def quartic_double_affine_mesh := affine_mesh quartic_double_branch_grid

/-- The actual ordinary mesh retains the complete dyadic leaf count and exact positive parent-box area cache. -/
private theorem affine_mesh_geometry {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    {faces : Neighborhoods.BranchGrid.PuncturedFaces bank} {depth : Nat}
    (surface : Neighborhoods.BranchGrid.PuncturedMesh faces depth) :
    surface.leaves.length = 4 ^ depth * faces.regulars.length ∧
      surface.area = Partition.PreparedBoxPartitions.sumCells Rational.Box.Content.boxContent
        (faces.regulars.map fun face => face.cell.box) := ⟨surface.leafCount, surface.area_eq_parents⟩

/-- Every actual ordinary mesh face has positive coordinate area on its original retained vertex bank. -/
private theorem affine_mesh_face_positive {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    {faces : Neighborhoods.BranchGrid.PuncturedFaces bank} {depth : Nat}
    (surface : Neighborhoods.BranchGrid.PuncturedMesh faces depth)
    (index : Fin (Rectangle.Partition.PreparedBoxTriangulation.boxTriangles
      (surface.leaves.map Rectangle.Partition.Mesh.Leaf.box)).length) :
    0 < coordinateTriangleArea
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first)
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).second)
      (surface.mesh.coordinate (surface.mesh.triangulation.faces index).third) := surface.faceArea_positive index

/-- Each actual refining ordinary leaf retains its same original parent's exact polynomial margin. -/
private theorem affine_leaf_clearance {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    (leaf : Neighborhoods.BranchGrid.RegularLeaf bank) {point : Gaussian.Basic.Canonical}
    (inside : leaf.box.Contains point) :
    (Neighborhoods.BranchGrid.RegularLeaf.clearance leaf).bound = leaf.parent.clearance.bound ∧
      curve.polynomial.eval point ≠ 0 :=
  ⟨Neighborhoods.BranchGrid.RegularLeaf.clearance_bound leaf,
    (Neighborhoods.BranchGrid.RegularLeaf.clearance leaf).eval_ne_zero inside⟩

/-- The actual coordinate mesh boundary preserves its original enclosing frame and every inward original hole loop. -/
private theorem affine_mesh_boundary {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : Neighborhoods.BranchGrid neighborhoods higher}
    (framed : Neighborhoods.BranchGrid.Framed original)
    {faces : Neighborhoods.BranchGrid.PuncturedFaces framed.bank} {depth : Nat}
    (surface : Neighborhoods.BranchGrid.PuncturedMesh faces depth)
    (primitive : Gaussian.Basic.Canonical → Polygon.Stokes.PrimitivePoint) :
    Polygon.Stokes.edgeListArea
      (fun vertex => primitive (surface.mesh.coordinate vertex)) surface.mesh.triangulation.boundary =
      (Rectangle.Partition.Mesh.primitiveEdges primitive depth).walk framed.exterior +
        Geometry.Grid.CellBoundary.sumValues
          (fun hole => (Rectangle.Partition.Mesh.primitiveEdges primitive depth).walk hole.inwardBoundary)
          faces.holes :=
  Neighborhoods.BranchGrid.Framed.mesh_boundary_eq_exterior_and_holes surface primitive

/-- The enclosing refinement preserves original coordinates and places every selected branch cell strictly inside. -/
private theorem framed_grid_ownership {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : Neighborhoods.BranchGrid neighborhoods higher}
    (framed : Neighborhoods.BranchGrid.Framed original) (index : Fin curve.polynomial.natDegree) :
    Geometry.Grid.Extension.CoordinateInclusion original.grid framed.bank.grid ∧
      (framed.bank.cell index).box.Refines (original.state index).box ∧
      (framed.bank.cell index).box.StrictInterior framed.bank.ambient :=
  ⟨framed.included, framed.cell_refines_state index, framed.hole_interior index⟩

/-- Every retained removed face of the enclosing partition is a genuine interior hole around its original branch. -/
private theorem framed_puncture_interior {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : Neighborhoods.BranchGrid neighborhoods higher}
    (framed : Neighborhoods.BranchGrid.Framed original)
    (hole : Neighborhoods.BranchGrid.BranchHole framed.bank) :
    hole.cell.box.StrictInterior framed.bank.ambient :=
  framed.puncture_interior hole

/-- The actual enclosing boundary retains the full original polynomial-degree winding. -/
private theorem framed_grid_winding {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : Neighborhoods.BranchGrid neighborhoods higher}
    (framed : Neighborhoods.BranchGrid.Framed original) :
    Purelib.Riemann.Paths.PreparedPathWinding.ClearPath.rawWinding framed.exterior.path =
      (4 : Int) * curve.polynomial.natDegree := framed.exterior_winding

/-- Every point of the complete retained ambient square is located in an enclosing-grid cell. -/
private def framed_grid_locate {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : Neighborhoods.BranchGrid neighborhoods higher}
    (framed : Neighborhoods.BranchGrid.Framed original) (point : Gaussian.Basic.Canonical)
    (inside : framed.bank.ambient.Contains point) :=
  framed.locate point inside

/-- The retained partition counts every original cell and retains each original branch exactly once. -/
private theorem punctured_face_coverage {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    (faces : Neighborhoods.BranchGrid.PuncturedFaces bank) (index : Fin curve.polynomial.natDegree) :
    faces.regulars.length + faces.holes.length = bank.grid.cells.length ∧
      (∃ hole ∈ faces.holes, hole.index = index) ∧
      faces.holes.Pairwise (fun first second => first.index ≠ second.index) :=
  ⟨faces.length_eq, faces.hole_complete index, faces.holes_pairwise⟩

/-- Each retained hole uses its original promoted state and remains inside its same branch inverse source. -/
private theorem punctured_hole_ownership {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    (hole : Neighborhoods.BranchGrid.BranchHole bank) :
    hole.state = bank.ramifiedState hole.index ∧ hole.state.box = hole.cell.box ∧
      hole.cell.box.Refines (neighborhoods.source higher hole.index).box :=
  ⟨hole.state_eq, hole.box_eq, hole.refines_source⟩

/-- The original ordinary-face cache keeps its constructed positive polynomial margin throughout the closed cell. -/
private theorem punctured_ordinary_nonzero {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : Neighborhoods.BranchGrid neighborhoods higher}
    (face : Neighborhoods.BranchGrid.RegularFace bank) {point : Gaussian.Basic.Canonical}
    (inside : face.cell.box.Contains point) : curve.polynomial.eval point ≠ 0 := face.clearance.eval_ne_zero inside

/-- Complete analytic preparation preserves each original grid-cell occurrence and its order. -/
private theorem branch_faces_cells {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} (bank : Neighborhoods.BranchGrid neighborhoods higher) :
    bank.faces.map Neighborhoods.BranchGrid.Face.cell = bank.grid.cells := bank.faces_cells

/-- Preparing any selected branch cell recovers its original occurrence rather than choosing another root owner. -/
private theorem branch_face_selected {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} (bank : Neighborhoods.BranchGrid neighborhoods higher)
    (index : Fin curve.polynomial.natDegree) :
    (bank.face (bank.cell index) (bank.cell_mem index)).model.branchIndex? = some index := bank.face_selected index

/-- An ordinary analytic face's retained margin excludes polynomial zeros throughout its original closed cell. -/
private theorem ordinary_face_nonzero {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} (bank : Neighborhoods.BranchGrid neighborhoods higher)
    (face : Neighborhoods.BranchGrid.Face bank)
    (ordinary : face.model.branchIndex? = none)
    {point : Gaussian.Basic.Canonical} (inside : face.cell.box.Contains point) : curve.polynomial.eval point ≠ 0 :=
  face.model.eval_ne_zero_of_ordinary ordinary inside

/-- Every stored branch cell keeps its original grid, inverse source and complete-bank track occurrence. -/
private theorem branch_grid_ownership {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} (bank : Neighborhoods.BranchGrid neighborhoods higher)
    (index : Fin curve.polynomial.natDegree) :
    bank.cell index ∈ bank.grid.cells ∧
      (bank.cell index).box.Refines (neighborhoods.source higher index).box ∧
      (bank.cell index).box.Refines (neighborhoods.track higher index).initial.box ∧
      (bank.location index).state.box.StrictInterior (bank.cell index).box :=
  ⟨bank.cell_mem index, bank.cell_refines_source index, bank.cell_refines_initial index, bank.state_strict_cell index⟩

/-- Distinct original branch owners select separated cells in the same retained materialized grid. -/
private theorem branch_grid_separation {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} (bank : Neighborhoods.BranchGrid neighborhoods higher)
    (first second : Fin curve.polynomial.natDegree) (different : first ≠ second) :
    (bank.cell first).box.Separated (bank.cell second).box := bank.cells_separated first second different

/-- Each actual selected grid cell has winding four and retains its original enclosed inverse-source occurrence. -/
private theorem branch_grid_ramification {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} (bank : Neighborhoods.BranchGrid neighborhoods higher)
    (index : Fin curve.polynomial.natDegree) :
    Winding.Box.Basic.quadrupledBoxWinding curve.polynomial (bank.cell index).box = 4 ∧
      (bank.state index).box.StrictInterior (bank.ramifiedState index).box ∧
      (bank.ramifiedState index).box.Refines (neighborhoods.source higher index).box :=
  ⟨bank.selected_winding_four index, bank.ramifiedState_owns index, bank.ramifiedState_refines_source index⟩

/-- Every other retained grid cell has winding zero without an assumed branch classification. -/
private theorem branch_grid_unassigned {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} (bank : Neighborhoods.BranchGrid neighborhoods higher)
    (cell : Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell curve.polynomial bank.ambient)
    (member : cell ∈ bank.grid.cells) (unassigned : ∀ index, cell ≠ bank.cell index) :
    Winding.Box.Basic.quadrupledBoxWinding curve.polynomial cell.box = 0 :=
  bank.unassigned_winding_zero cell member unassigned

/-- The original unassigned cell's constructed margin excludes polynomial zeros at every retained point. -/
private theorem branch_grid_ordinary_nonzero {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} (bank : Neighborhoods.BranchGrid neighborhoods higher)
    (cell : Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell curve.polynomial bank.ambient)
    (member : cell ∈ bank.grid.cells) (unassigned : ∀ index, cell ≠ bank.cell index)
    {point : Gaussian.Basic.Canonical} (inside : cell.box.Contains point) : curve.polynomial.eval point ≠ 0 :=
  (bank.ordinaryClearance cell member unassigned).eval_ne_zero inside

end

section

open Purelib.Data.Rat
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius (denseLargeSquareRadius)

/-- The fixed enlarged radius is one beyond the actual quadratic coefficient radius. -/
private def enlargedRadius : Fraction.Rational := denseLargeSquareRadius quadraticCurve.polynomial + 1

/-- The supplied radius is genuinely larger before any prepared grid is constructed. -/
private theorem enlarged_radius_strict : denseLargeSquareRadius quadraticCurve.polynomial < enlargedRadius := by
  calc
    denseLargeSquareRadius quadraticCurve.polynomial =
        0 + denseLargeSquareRadius quadraticCurve.polynomial := (Fraction.zero_add _).symm
    _ < 1 + denseLargeSquareRadius quadraticCurve.polynomial :=
      Fraction.Order.Arithmetic.add_lt_add_right_direct (by decide : (0 : Fraction.Rational) < 1) _
    _ = enlargedRadius := Fraction.add_comm _ _

/-- Construct the actual larger grid from the same original quadratic branch neighborhoods. -/
private def enlargedBank := BranchGrid.ofRadius quadraticCurve.toCurve quadraticBranchNeighborhoods
  (by decide) enlargedRadius enlarged_radius_strict.le

/-- Frame that same larger bank with its actual ambient and original retained source states. -/
private def enlargedFramed : BranchGrid.Framed enlargedBank := BranchGrid.Framed.ofBank enlargedBank

/-- The framed bank retains the supplied larger numerical radius. -/
private theorem enlarged_radius : enlargedFramed.bank.radius = enlargedRadius :=
  enlargedFramed.radius_eq.trans (BranchGrid.ofRadius_radius quadraticCurve.toCurve
    quadraticBranchNeighborhoods (by decide) enlargedRadius enlarged_radius_strict.le)

/-- The actual retained frame's upper coordinate is the same supplied larger radius. -/
private theorem enlarged_ambient_upper : enlargedFramed.bank.ambient.xUpper = enlargedRadius :=
  (congrArg Rational.Box.xUpper enlargedFramed.bank.ambient_eq).trans enlarged_radius

/-- Retain the actual first original branch occurrence with its original polynomial degree bound. -/
private def enlargedBranch : Fin quadraticCurve.polynomial.natDegree := ⟨0, by decide⟩

/-- The selected larger-grid cell still refines that exact original branch's inverse-source state. -/
private theorem enlarged_original_source :
    (enlargedFramed.bank.cell enlargedBranch).box.Refines
      (quadraticBranchNeighborhoods.source (by decide) enlargedBranch).box :=
  enlargedFramed.bank.cell_refines_source enlargedBranch

/-- The same selected cell remains under its exact original complete-bank root track.

Only the grid ambient was enlarged. The source family, bounded occurrence
and root track still use the original coefficient-isolation square; no
root is reindexed or identified from the number of branches.
-/
private theorem enlarged_original_track :
    (enlargedFramed.bank.cell enlargedBranch).box.Refines
      (quadraticBranchNeighborhoods.track (by decide) enlargedBranch).initial.box :=
  enlargedFramed.bank.cell_refines_initial enlargedBranch

/-- Retain the original depth-one bottom dyadic word of the actual larger ambient rectangle. -/
private def enlargedKeys := GridSide.bottom.edges 1 enlargedFramed.bank.ambient

/-- The first actual dyadic occurrence has its original bounded position. -/
private theorem enlarged_key_bound : 0 < enlargedKeys.length := by
  have size : enlargedKeys.length = 2 := (GridSide.edges_length .bottom 1 enlargedFramed.bank.ambient).trans rfl
  exact Eq.mpr (congrArg (fun count : Nat => 0 < count) size) (by decide)

/-- Read that original first ambient-side occurrence without replacing either endpoint. -/
private def enlargedKey := List.get enlargedKeys ⟨0, enlarged_key_bound⟩

/-- The selected key is an actual member of the same retained ambient-side word. -/
private theorem enlarged_key_mem : enlargedKey ∈ enlargedKeys := List.getElem_mem enlarged_key_bound

/-- Its midpoint stays on that same actual ambient boundary.

Original side membership supplies both endpoint containments and the
bottom supporting coordinate. The affine boundary law applies to this
ordered key itself; it does not infer containment from endpoint norms.
-/
private theorem enlarged_key_midpoint_boundary :
    Rational.Box.Boundary.OnBoxBoundary enlargedFramed.bank.ambient
      (Rational.Affine.line enlargedKey.1 (enlargedKey.2 - enlargedKey.1) (1 / 2)) := by
  have endpoints := PreparedBoxBoundary.boundaryEdges_contains 1 enlargedFramed.bank.ambient
    (GridSide.edges_mem_boundary .bottom 1 enlargedFramed.bank.ambient enlarged_key_mem)
  have onFrame := GridSide.edges_on_frame .bottom 1 (ambient := enlargedFramed.bank.ambient)
    enlargedFramed.bank.ambient_proper
    enlarged_key_mem (by rfl)
  exact GridSide.FrameEdge.line_onBoundary onFrame endpoints.1 endpoints.2 (by constructor <;> decide)

/-- The actual moving midpoint pays the same enlarged radius square. -/
private theorem enlarged_key_midpoint_norm :
    enlargedFramed.bank.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq
      (Rational.Affine.line enlargedKey.1 (enlargedKey.2 - enlargedKey.1) (1 / 2)) :=
  enlargedFramed.bank.boundary_norm_lower enlarged_key_midpoint_boundary

end

end TestPurelib.Curves.Superelliptic.Inputs
