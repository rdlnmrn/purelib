module

import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
import Purelib.Curves.Superelliptic.Branches.Punctures
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Holes.Continuation
import Purelib.Curves.Superelliptic.Branches.Holes.Lift
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Vertices
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.ParameterPath
public import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.GetD
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
public import Purelib.Geometry.Rational.Triangulation
public import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Mesh.IndexedQuadrilaterals
public import Purelib.Topology.Mesh.IndexedQuadrilaterals.Sewing
import Purelib.Topology.Mesh.IndexedQuadrilaterals.Vertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Cut.PairedBoundary
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingForest
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Retained polygon collar basic -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Data.List (at_cast)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles.PolygonStokes (BoundaryCycleDecomposition)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare} {path : ParameterPath overlaps requested}

/-- Both stored corner directions project positively onto their same actual cyclic source edge.

The paired closed path identifies the outgoing source with the incoming
target. Scalar transports through those endpoint and predecessor laws keep
the original direction bank fixed, including at the closing occurrence.
-/
theorem corner_projections (polygon : Polygon path) (directions : polygon.CornerDirections)
    (index : Fin polygon.joinedReadings.length) :
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
    let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
    0 < Rational.Polygon.Collar.projection source target (directions.get index).val ∧
      0 < Rational.Polygon.Collar.projection source target (directions.get next).val := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  have joined := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos index)
  constructor
  · have positive : 0 < Rational.Polygon.Collar.projection
        (polygon.joinedReadings[index.val]'index.isLt).2.1.1
        (polygon.joinedReadings[index.val]'index.isLt).2.2.1 (directions.get index).val :=
      (directions.get index).property.2
    exact positive.trans_eq (congrArg (fun target => Rational.Polygon.Collar.projection
      (polygon.joinedReadings[index.val]'index.isLt).2.1.1 target (directions.get index).val) joined)
  · let previous := Predecessor.cyclicPredecessor polygon.joinedReadings_pos next
    have positive : 0 < Rational.Polygon.Collar.projection
        (polygon.joinedReadings[previous.val]'previous.isLt).2.1.1
        (polygon.joinedReadings[next.val]'next.isLt).2.1.1 (directions.get next).val :=
      (directions.get next).property.1
    have previousEq : previous = index := Successor.predecessor_successor polygon.joinedReadings_pos index
    have sourceEq := congrArg (fun position : Fin polygon.joinedReadings.length =>
      (polygon.joinedReadings[position.val]'position.isLt).2.1.1) previousEq
    exact positive.trans_eq (congrArg (fun source => Rational.Polygon.Collar.projection source
      (polygon.joinedReadings[next.val]'next.isLt).2.1.1 (directions.get next).val) sourceEq)

namespace Collar

/-- Every original cyclic edge's offset request is paid by the same displayed width. -/
@[expose] def Paid (polygon : Polygon path) (directions : polygon.CornerDirections)
    (width : Fraction.Rational) : Prop :=
  ∀ index : Fin polygon.joinedReadings.length,
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    width ≤ Rational.Polygon.Collar.edgeRequest
      (polygon.joinedReadings[index.val]'index.isLt).2.1.1
      (polygon.joinedReadings[next.val]'next.isLt).2.1.1
      (directions.get index).val (directions.get next).val

/-- The stored inner vertex bank has the exact original bounded corner-offset coordinates. -/
@[expose] def Coordinates (polygon : Polygon path) (directions : polygon.CornerDirections)
    (width : Fraction.Rational) (inner : Data.Vector Canonical polygon.joinedReadings.length) : Prop :=
  ∀ index, inner index = Rational.Polygon.Collar.point
    (polygon.joinedReadings[index.val]'index.isLt).2.1.1 (directions.get index).val width

/-- The retained triangulation uses the original cyclic two-layer face table at every bounded face position. -/
@[expose] def Faces (polygon : Polygon path)
    (mesh : Stokes.Triangulation (2 * polygon.joinedReadings.length) (2 * polygon.joinedReadings.length)) : Prop :=
  ∀ index, mesh.faces index = IndexedQuadrilaterals.cyclicFace polygon.joinedReadings_pos index

end Collar

set_option genInjectivity false in
/-- Count, width-payment, offset-coordinate, face-table and boundary-reduction laws for a polygon collar. -/
structure CollarLaws (polygon : Polygon path) (directions : polygon.CornerDirections)
    (count : Nat) (width : Fraction.Rational)
    (inner : Data.Vector Canonical polygon.joinedReadings.length)
    (mesh : Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (2 * polygon.joinedReadings.length)) : Prop where
  /-- The count belongs to the same original paired word. -/
  count_eq : count = polygon.joinedReadings.length
  /-- The common width is strictly positive. -/
  positive : 0 < width
  /-- The same width pays every original edge request. -/
  paid : Collar.Paid polygon directions width
  /-- Each stored coordinate is the original corner's paid offset. -/
  inner_eq : Collar.Coordinates polygon directions width inner
  /-- The mesh retains every original ordered quadrilateral subdivision. -/
  faces_eq : Collar.Faces polygon mesh
  /-- The same actual cancellation leaves no reversed pair in its retained boundary. -/
  boundary_reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse)

set_option genInjectivity false in
/-- A paid positive-width offset, its stored inner vertices and its actual indexed mesh.

The original polygon and direction bank remain the parents. The cached count
is tied to their exact occurrence count, and every inner coordinate and face
retains its original bounded position. This certificate asserts local face
positivity through its paid width; global embedding is a separate property.
-/
structure Collar (polygon : Polygon path) (directions : polygon.CornerDirections) where
  /-- Cached original paired occurrence count. -/
  count : Nat
  /-- One retained width shared by all offset vertices. -/
  width : Fraction.Rational
  /-- Materialized offset coordinates with the original bounded indexing. -/
  inner : Data.Vector Canonical polygon.joinedReadings.length
  /-- The actual finite two-layer triangulation and its cancellation certificate. -/
  mesh : Stokes.Triangulation (2 * polygon.joinedReadings.length) (2 * polygon.joinedReadings.length)
  /-- The original cycle owner caches both actual boundary words and their complete cycle certificates. -/
  cycles : IndexedQuadrilaterals.CyclicBoundary mesh
  /-- Count, width-payment, coordinate, face-table and boundary-reduction laws for the collar. -/
  laws : CollarLaws polygon directions count width inner mesh

constructive_injectivity Collar

namespace Collar

/-- The count belongs to the same original paired word. -/
theorem count_eq {polygon : Polygon path} {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : collar.count = polygon.joinedReadings.length :=
  collar.laws.count_eq

/-- The common width is strictly positive. -/
theorem positive {polygon : Polygon path} {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : 0 < collar.width :=
  collar.laws.positive

/-- The same width pays every original edge request. -/
theorem paid {polygon : Polygon path} {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Collar.Paid polygon directions collar.width :=
  collar.laws.paid

/-- Each stored coordinate is the original corner's paid offset. -/
theorem inner_eq {polygon : Polygon path} {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Collar.Coordinates polygon directions collar.width collar.inner :=
  collar.laws.inner_eq

/-- The mesh retains every original ordered quadrilateral subdivision. -/
theorem faces_eq {polygon : Polygon path} {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Collar.Faces polygon collar.mesh :=
  collar.laws.faces_eq

/-- The same actual cancellation leaves no reversed pair in its retained boundary. -/
theorem boundary_reduced {polygon : Polygon path} {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) :
    collar.mesh.boundary.Pairwise (fun first last => first ≠ last.reverse) :=
  collar.laws.boundary_reduced

/-- Read the original outer boundary word from the same stored cycle certificate. -/
def outerBoundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : List (Stokes.OrientedEdge (2 * polygon.joinedReadings.length)) :=
  collar.cycles.val.cycles[0]'(by
    have length := congrArg List.length collar.cycles.property
    change collar.cycles.val.cycles.length = 2 at length
    exact length.symm ▸ (by decide : 0 < (2 : Nat)))

/-- Read the original inner boundary word from the same stored cycle certificate. -/
def innerBoundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : List (Stokes.OrientedEdge (2 * polygon.joinedReadings.length)) :=
  collar.cycles.val.cycles[1]'(by
    have length := congrArg List.length collar.cycles.property
    change collar.cycles.val.cycles.length = 2 at length
    exact length.symm ▸ (by decide : 1 < (2 : Nat)))

/-- The cached outer word retains the same original reversed outer-side occurrence family. -/
theorem outerBoundary_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : outerBoundary polygon collar =
    (List.ofFn fun index : Fin polygon.joinedReadings.length =>
      (collar.mesh.faces (Code.encode index (0 : Fin 2))).edge 0).reverse := by
  unfold outerBoundary
  have length := congrArg List.length collar.cycles.property
  change collar.cycles.val.cycles.length = 2 at length
  have bound : 0 < collar.cycles.val.cycles.length := length.symm ▸ (by decide : 0 < (2 : Nat))
  exact (at_cast collar.cycles.property ⟨0, bound⟩).symm

/-- The cached inner word retains the same original forward inner-side occurrence family. -/
theorem innerBoundary_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : innerBoundary polygon collar =
    List.ofFn fun index : Fin polygon.joinedReadings.length =>
      (collar.mesh.faces (Code.encode index (1 : Fin 2))).edge 1 := by
  unfold innerBoundary
  have length := congrArg List.length collar.cycles.property
  change collar.cycles.val.cycles.length = 2 at length
  have bound : 1 < collar.cycles.val.cycles.length := length.symm ▸ (by decide : 1 < (2 : Nat))
  exact (at_cast collar.cycles.property ⟨1, bound⟩).symm

/-- The original cycle cache consists exactly of its same outer and inner word readings. -/
theorem cycles_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) :
    collar.cycles.val.cycles = [outerBoundary polygon collar, innerBoundary polygon collar] := by
  rewrite [outerBoundary_eq, innerBoundary_eq]
  exact collar.cycles.property

/-- The cached outer word closes at its same original zero-index outer vertex. -/
theorem outerBoundary_closed (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) :
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (outerBoundary polygon collar)
      (IndexedQuadrilaterals.outerIndex ⟨0, polygon.joinedReadings_pos⟩)
      (IndexedQuadrilaterals.outerIndex ⟨0, polygon.joinedReadings_pos⟩) := by
  rewrite [outerBoundary_eq]
  exact IndexedQuadrilaterals.cyclic_outer_closed polygon.joinedReadings_pos collar.mesh collar.faces_eq

/-- The cached inner word closes at its same original zero-index inner vertex. -/
theorem innerBoundary_closed (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) :
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (innerBoundary polygon collar)
      (IndexedQuadrilaterals.innerIndex ⟨0, polygon.joinedReadings_pos⟩)
      (IndexedQuadrilaterals.innerIndex ⟨0, polygon.joinedReadings_pos⟩) := by
  rewrite [innerBoundary_eq]
  exact IndexedQuadrilaterals.cyclic_inner_closed polygon.joinedReadings_pos collar.mesh collar.faces_eq

/-- All source vertices of both cached boundary words are distinct in their original doubled bank. -/
theorem boundary_sources_unique (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) :
    ((outerBoundary polygon collar ++ innerBoundary polygon collar).map Stokes.OrientedEdge.start).Nodup := by
  have unique := collar.cycles.val.sources_unique
  rewrite [cycles_eq polygon collar] at unique
  change (((outerBoundary polygon collar) ++ (innerBoundary polygon collar ++ [])).map
    Stokes.OrientedEdge.start).Nodup at unique
  rewrite [List.Append.append_nil] at unique
  exact unique

/-- Both actual cached boundary words are disjoint simple closed paths with their original displayed anchors.

The words are projections of the original retained cycle certificate.
Their zero-index layer vertices supply the two anchors, and the same
certificate's source uniqueness excludes repetitions within either word
and shared sources between them.
-/
@[expose] def SimpleBoundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Prop :=
  PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (outerBoundary polygon collar)
    (IndexedQuadrilaterals.outerIndex ⟨0, polygon.joinedReadings_pos⟩)
    (IndexedQuadrilaterals.outerIndex ⟨0, polygon.joinedReadings_pos⟩) ∧
  PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (innerBoundary polygon collar)
    (IndexedQuadrilaterals.innerIndex ⟨0, polygon.joinedReadings_pos⟩)
    (IndexedQuadrilaterals.innerIndex ⟨0, polygon.joinedReadings_pos⟩) ∧
  ((outerBoundary polygon collar ++ innerBoundary polygon collar).map Stokes.OrientedEdge.start).Nodup

/-- The same original cycle cache certifies both simple closed boundary words internally. -/
theorem simple_boundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : SimpleBoundary polygon collar :=
  ⟨outerBoundary_closed polygon collar, innerBoundary_closed polygon collar, boundary_sources_unique polygon collar⟩

/-- Connect any two actual incident faces while preserving their same original doubled-bank vertex.

The retained count specializes the cyclic vertex construction before its
count equality transports the interface. Queries use that cached count and
the original mesh; they neither reconstruct the polygon nor triangulate
again. Every crossed seam retains the same requested vertex.
-/
def vertexConnection (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : CornerWalks.VertexConnection collar.mesh.faces := by
  let construct := IndexedQuadrilaterals.cyclicVertexConnection (count := collar.count)
  exact (collar.count_eq ▸ construct) polygon.joinedReadings_pos collar.mesh collar.faces_eq

/-- Construct the exhaustive oriented boundary link at the same original collar vertex.

The stored count specializes the original cyclic constructor. Its retained
dual walk, bounded endpoint sides and complete incident-face word use the
same mesh, without another triangulation or a supplied vertex-link proof.
-/
def boundaryLink (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (vertex : Fin (2 * polygon.joinedReadings.length)) :
    CornerWalks.BoundaryLink collar.mesh vertex := by
  let construct := IndexedQuadrilaterals.cyclicBoundaryLink (count := collar.count)
  exact (collar.count_eq ▸ construct) polygon.joinedReadings_pos
    (Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four)
    collar.mesh collar.faces_eq collar.boundary_reduced vertex

/-- Sew the actual retained collar faces once, keeping their original forest and sole cut polygon.

The stored count specializes the cyclic sewing before its equality
transports the interface to this same mesh. The joined polygon supplies
the incidence bound internally. The returned patch retains its complete
assembly and coverage in that same stored forest, without a supplied
connectivity certificate or another offset construction.
-/
def sew (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) :
    (forest : SewingForest collar.mesh.faces) × SinglePolygon forest := by
  let construct := IndexedQuadrilaterals.cyclicSewing (count := collar.count)
  exact (collar.count_eq ▸ construct) polygon.joinedReadings_pos
    (Nat.le_trans (by decide : 2 ≤ 4) polygon.joinedReadings_length_ge_four) collar.mesh collar.faces_eq

/-- Retain the actual sole cut pair and physical boundary of this collar's stored sewing.

The original sewing is passed as a value. The pairing consumes its same
cut vertices and occurrences once; the polygon's intrinsic size bound
proves that exactly one pair remains beside the original mesh boundary.
-/
def pairCut (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (sewn : (forest : SewingForest collar.mesh.faces) × SinglePolygon forest) :
    IndexedQuadrilaterals.SingleCut collar.mesh sewn.2 := by
  let prepare := IndexedQuadrilaterals.cyclicCut (count := collar.count)
  exact (collar.count_eq ▸ prepare) polygon.joinedReadings_pos
    (Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four)
    collar.mesh collar.faces_eq collar.boundary_reduced sewn.2

/-- Retain the two actual nonempty boundary paths cut out by this collar's same stored pair.

The same sewing and cut are value arguments. Their original boundary and
pair supply two original boundary splits and a shared remainder cache;
the resulting open cut paths have closed surface projections and retain
exact incidence with the same physical boundary occurrences.
-/
def splitCut (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (sewn : (forest : SewingForest collar.mesh.faces) × SinglePolygon forest)
    (cut : IndexedQuadrilaterals.SingleCut collar.mesh sewn.2) : PairedBoundary.Split cut.1 cut.2.val :=
  IndexedQuadrilaterals.SingleCut.split sewn.2 cut

/-- The actual retained boundary reorders to the original outer reversed word and inner forward word.

Each bounded position belongs to the original joined polygon. Its outer
side is the first triangle's reversed original edge, and its inner side
is the second triangle's forward offset edge. Both words keep their
complete occurrence multiplicities. The certificate concerns the stored
mesh and preserves its original cancellation order.
-/
@[expose] def Boundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Prop :=
  Stokes.EdgeReordering collar.mesh.boundary
    ((List.ofFn fun index : Fin polygon.joinedReadings.length =>
      (collar.mesh.faces (Code.encode index (0 : Fin 2))).edge 0).reverse ++
      List.ofFn fun index : Fin polygon.joinedReadings.length =>
        (collar.mesh.faces (Code.encode index (1 : Fin 2))).edge 1)

/-- The same original face table and cancellation internally certify its complete two-layer boundary. -/
theorem boundary_complete (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Boundary polygon collar := by
  have scaled := Nat.mul_le_mul_left cycle.edges.length
    (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ path.sampling.depth)
  rewrite [Nat.mul_one] at scaled
  have enough : 3 ≤ polygon.joinedReadings.length :=
    (Nat.le_trans (by decide : 3 ≤ 4) cycle.length_ge_four).trans
      (scaled.trans_eq polygon.joinedReadings_length.symm)
  exact IndexedQuadrilaterals.cyclic_boundary_reordering polygon.joinedReadings_pos enough
    collar.mesh collar.faces_eq collar.boundary_reduced

/-- Retain both certified physical cycles from the same sewn surface boundary cache.

The two original cut paths select their projected words by position in
the retained sewing. The original triangle occurrence bank and cached
outer/inner decomposition certify their complete physical incidence.
-/
def boundaryCycles (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (sewn : (forest : SewingForest collar.mesh.faces) × SinglePolygon forest)
    (cut : IndexedQuadrilaterals.SingleCut collar.mesh sewn.2)
    (paths : PairedBoundary.Split cut.1 cut.2.val) :
    PairedBoundary.Cycles paths (Stokes.triangleEdgeOccurrences collar.mesh.faces) := by
  have cached : Stokes.EdgeReordering collar.mesh.boundary collar.cycles.val.cycles.flatten := by
    rewrite [collar.cycles.property]
    change Stokes.EdgeReordering collar.mesh.boundary (_ ++ (_ ++ []))
    rewrite [Data.List.Append.append_nil]
    exact boundary_complete polygon collar
  exact paths.project sewn.2.patch.boundary sewn.2.patch.cut.boundary_eq.symm
    collar.cycles.val (cut.boundary_reordering.trans cached)

/-- Two boundary words traverse the original outer and inner cycles in cyclic order.

Four original segments specify the directed rotations. The final disjunction
records whether the two displayed words retain or exchange the original
outer/inner component order; neither traversal is reversed.
-/
def CycleOrder (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (first last : List (Stokes.OrientedEdge (2 * polygon.joinedReadings.length))) : Prop :=
  ∃ outerBefore outerAfter innerBefore innerAfter,
    collar.outerBoundary polygon = outerBefore ++ outerAfter ∧
    collar.innerBoundary polygon = innerBefore ++ innerAfter ∧
    ((first = outerAfter ++ outerBefore ∧ last = innerAfter ++ innerBefore) ∨
      (first = innerAfter ++ innerBefore ∧ last = outerAfter ++ outerBefore))

/-- Any retained two-cycle decomposition of this same physical boundary preserves its original cyclic order.

The original cached outer and inner words and the supplied decomposition
share the actual triangle occurrence bank. Source uniqueness supplies both
rotation witnesses and excludes assigning both words to one component.
-/
theorem cycle_order (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (cycles : BoundaryCycleDecomposition (Stokes.triangleEdgeOccurrences collar.mesh.faces))
    {first last : List (Stokes.OrientedEdge (2 * polygon.joinedReadings.length))}
    (complete : cycles.cycles = [first, last]) : collar.CycleOrder polygon first last :=
  collar.cycles.val.two_cycles_rotation cycles (collar.outerBoundary polygon) (collar.innerBoundary polygon)
    first last (collar.cycles_eq polygon) complete

/-- Every actual boundary member is an original outer or inner side, and every such side is retained. -/
theorem boundary_mem_iff (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (edge : Stokes.OrientedEdge (2 * polygon.joinedReadings.length)) :
    edge ∈ collar.mesh.boundary ↔ ∃ index : Fin polygon.joinedReadings.length,
      edge = (collar.mesh.faces (Code.encode index (0 : Fin 2))).edge 0 ∨
        edge = (collar.mesh.faces (Code.encode index (1 : Fin 2))).edge 1 := by
  have ordered := (boundary_complete polygon collar).mem_iff edge
  constructor
  · intro member
    rcases List.Membership.mem_append.mp (ordered.mp member) with outer | inner
    · rcases List.OfFn.Basic.mem_ofFn.mp ((List.Reverse.mem_reverse _).mp outer) with ⟨index, same⟩
      exact ⟨index, .inl same.symm⟩
    · rcases List.OfFn.Basic.mem_ofFn.mp inner with ⟨index, same⟩
      exact ⟨index, .inr same.symm⟩
  · rintro ⟨index, outer | inner⟩
    · exact ordered.mpr (List.Membership.mem_append.mpr (.inl ((List.Reverse.mem_reverse _).mpr
        (List.OfFn.Basic.mem_ofFn.mpr ⟨index, outer.symm⟩))))
    · exact ordered.mpr (List.Membership.mem_append.mpr (.inr (List.OfFn.Basic.mem_ofFn.mpr ⟨index, inner.symm⟩)))

/-- The actual retained boundary has two occurrences per original joined polygon position. -/
theorem boundary_length (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : collar.mesh.boundary.length = 2 * polygon.joinedReadings.length := by
  have ordered := (boundary_complete polygon collar).length_eq
  rewrite [List.Append.length_append, List.Reverse.length_reverse,
    List.OfFn.Basic.length_ofFn, List.OfFn.Basic.length_ofFn] at ordered
  omega0

/-- Exact incidence retains two actual internal-pair representatives per original joined polygon position. -/
theorem internalEdges_length (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : collar.mesh.internalEdges.length = 2 * polygon.joinedReadings.length := by
  have incidence := collar.mesh.incidence.length_eq
  rewrite [Stokes.triangleEdgeOccurrences_length, List.Append.length_append,
    Stokes.pairedEdgeOccurrences_length] at incidence
  have boundary := boundary_length polygon collar
  omega0

/-- Radial-seam projection identities and strict neighboring inner-vertex side bounds.

Each original corner and its offset lie on the same normal-projection line.
Both neighboring displaced vertices retain the same strict side signs as
their original outer vertices; all positions use the original paired word.
-/
@[expose] def SeamSides (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Prop :=
  ∀ index : Fin polygon.joinedReadings.length,
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
    let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
    Rational.Polygon.Collar.projection source (collar.inner index) (directions.get index).val = 0 ∧
      0 < Rational.Polygon.Collar.projection source (collar.inner next) (directions.get index).val ∧
      0 < Rational.Polygon.Collar.projection (collar.inner index) target (directions.get next).val

/-- Build a paid offset mesh below a displayed positive width ceiling.

The paired cache and its count are retained outside both entry-producing
functions. Each positive request is computed once before the minimum fold;
the same retained width and direction bank produce all inner coordinates.
-/
def build (polygon : Polygon path) (directions : polygon.CornerDirections) (ceiling : Fraction.Rational)
    (ceilingPositive : 0 < ceiling) : {collar : Collar polygon directions // collar.width ≤ ceiling} := by
  let entries := polygon.joinedReadings
  let count := entries.length
  have positive : 0 < count := polygon.joinedReadings_pos
  let edgeRequest := fun index : Fin count =>
    let next := Successor.cyclicSuccessor positive index
    Rational.Polygon.Collar.edgeRequest (entries[index.val]'index.isLt).2.1.1
      (entries[next.val]'next.isLt).2.1.1 (directions.get index).val (directions.get next).val
  let requests := List.ofFn edgeRequest
  let minimum := Rat.List.Minimum.positiveMinimum requests
  let width := min ceiling minimum
  have requestPositive (index : Fin count) : 0 < edgeRequest index :=
    Rational.Polygon.Collar.edgeRequest_positive _ _ _ _
      (polygon.corner_projections directions index).1 (polygon.corner_projections directions index).2
  have minimumPositive : 0 < minimum := Rat.List.Minimum.positiveMinimum_pos requests (by
    intro value member
    obtain ⟨index, same⟩ := List.OfFn.Basic.mem_ofFn.mp member
    exact (requestPositive index).trans_eq same)
  have widthPositive : 0 < width := Basic.lt_min ceilingPositive minimumPositive
  have paid : Paid polygon directions width := by
    intro index
    exact (Basic.min_le_right ceiling minimum).trans
      (Rat.List.Minimum.positiveMinimum_le_of_mem (List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩))
  let inner := Data.Vector.Basic.vectorOfFn (n := count) fun index : Fin count =>
    Rational.Polygon.Collar.point (entries[index.val]'index.isLt).2.1.1 (directions.get index).val width
  let mesh := EdgeCancellation.triangulateFaces (IndexedQuadrilaterals.cyclicFace positive)
  have enough : 3 ≤ count := Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four
  let cycles := IndexedQuadrilaterals.cyclicBoundary (count := count) positive enough mesh (fun _ => rfl)
    (EdgeCancellation.triangulateFaces_noReversePair _)
  have coordinates : Coordinates polygon directions width inner := by
    intro index
    exact Data.Vector.Basic.vectorOfFn_apply _ index
  let collar : Collar polygon directions :=
    ⟨count, width, inner, mesh, cycles,
      ⟨rfl, widthPositive, paid, coordinates, fun _ => rfl,
        EdgeCancellation.triangulateFaces_noReversePair _⟩⟩
  exact ⟨collar, Basic.min_le_left ceiling minimum⟩

/-- The original builder's width is its displayed ceiling capped by the actual finite edge requests.

The request word follows the same cached joined occurrences and corner
directions as the builder. The scalar readback leaves its materialized
coordinates, mesh and cycle certificates opaque.
-/
theorem build_width_eq (polygon : Polygon path) (directions : polygon.CornerDirections)
    (ceiling : Fraction.Rational) (positive : 0 < ceiling) :
    (build polygon directions ceiling positive).val.width = min ceiling
      (Rat.List.Minimum.positiveMinimum (List.ofFn fun index : Fin polygon.joinedReadings.length =>
        let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
        Rational.Polygon.Collar.edgeRequest (polygon.joinedReadings[index.val]'index.isLt).2.1.1
          (polygon.joinedReadings[next.val]'next.isLt).2.1.1
          (directions.get index).val (directions.get next).val)) := by
  unfold build
  rfl

/-- A paid width at most one is retained exactly by the original collar builder.

Every edge request already admits the supplied width. The unit bound
also pays the finite minimum's initial value, so its minimum operation
does not further shrink this width.
-/
theorem build_width_of_paid (polygon : Polygon path) (directions : polygon.CornerDirections)
    (width : Fraction.Rational) (positive : 0 < width) (unit : width ≤ 1)
    (paid : Paid polygon directions width) :
    (build polygon directions width positive).val.width = width := by
  rewrite [build_width_eq]
  apply Basic.min_eq_left
  apply Rat.List.Minimum.le_positiveMinimum _ unit
  intro value member
  obtain ⟨index, same⟩ := List.OfFn.Basic.mem_ofFn.mp member
  exact (paid index).trans_eq same

/-- Read one original or stored inner coordinate using the retained count and original bounded index.

The first layer reads the original paired source word. The second reads
the stored offset bank; the count certificate supplies both index bounds.
-/
def vertex (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length)) : Canonical :=
  if outer : index.val < collar.count then
    (polygon.joinedReadings[index.val]'(outer.trans_eq collar.count_eq)).2.1.1
  else
    collar.inner ⟨index.val - collar.count, by
      have bounded := index.isLt
      have countEq := collar.count_eq
      omega0⟩

/-- The first-layer embedding reads the original paired source coordinate at that same position. -/
theorem vertex_outer (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) :
    vertex polygon collar (IndexedQuadrilaterals.outerIndex index) =
      (polygon.joinedReadings[index.val]'index.isLt).2.1.1 := by
  have inside : index.val < collar.count := index.isLt.trans_eq collar.count_eq.symm
  dsimp only [vertex, IndexedQuadrilaterals.outerIndex]
  rewrite [dite_eq_left inside]
  rfl

/-- The second-layer embedding reads the same stored inner coordinate, without rebuilding its offset. -/
theorem vertex_inner (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) :
    vertex polygon collar (IndexedQuadrilaterals.innerIndex index) = collar.inner index := by
  have outside : ¬ polygon.joinedReadings.length + index.val < collar.count := by
    have countEq := collar.count_eq
    omega0
  dsimp only [vertex, IndexedQuadrilaterals.innerIndex]
  rewrite [dite_eq_right outside]
  apply congrArg (fun position => collar.inner position)
  apply Fin.ext
  change polygon.joinedReadings.length + index.val - collar.count = index.val
  rewrite [collar.count_eq]
  exact Nat.add_sub_cancel_left _ _

/-- The actual signed coordinate determinant of a retained mesh face. -/
@[expose] def faceArea (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length)) : Fraction.Rational :=
  let triangle := collar.mesh.faces index
  let first := vertex polygon collar triangle.first
  let second := vertex polygon collar triangle.second
  let third := vertex polygon collar triangle.third
  (second.re - first.re) * (third.im - first.im) - (second.im - first.im) * (third.re - first.re)

/-- Every face of the same retained offset mesh has strictly positive signed coordinate area.

The exact indexed face table selects the first or second triangle of its
original quadrilateral. Stored coordinate readbacks and the paid common
width transfer the corresponding positive determinant to that actual face.
-/
theorem faceArea_positive (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length)) :
    0 < faceArea polygon collar index := by
  let edge := IndexedQuadrilaterals.edgeIndex index
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos edge
  have projections := polygon.corner_projections directions edge
  have areas := Rational.Polygon.Collar.determinants_positive
    (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1
    (polygon.joinedReadings[next.val]'next.isLt).2.1.1
    (directions.get edge).val (directions.get next).val collar.positive projections.1 (collar.paid edge)
  unfold faceArea
  rewrite [collar.faces_eq index]
  unfold IndexedQuadrilaterals.cyclicFace IndexedQuadrilaterals.IndexedQuadrilateral.face
  split
  · dsimp only [IndexedQuadrilaterals.cyclicQuadrilateral,
      IndexedQuadrilaterals.IndexedQuadrilateral.firstTriangle]
    rewrite [vertex_outer, vertex_outer, vertex_inner, collar.inner_eq]
    exact areas.1
  · dsimp only [IndexedQuadrilaterals.cyclicQuadrilateral,
      IndexedQuadrilaterals.IndexedQuadrilateral.secondTriangle]
    rewrite [vertex_outer, vertex_inner, vertex_inner, collar.inner_eq, collar.inner_eq]
    exact areas.2

/-- The same paid mesh satisfies every original radial-seam side condition.

Scalar transport through the stored inner-coordinate laws preserves the
normal projection identities. The same common width pays both neighboring
strict side bounds, including the final-to-first seam.
-/
theorem seam_sides (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : SeamSides polygon collar := by
  intro index
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
  let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  have onSeam := Rational.Polygon.Collar.radial_projection source (directions.get index).val collar.width
  have bounds := Rational.Polygon.Collar.offset_projections_positive source target
    (directions.get index).val (directions.get next).val collar.positive (collar.paid index)
  have current := collar.inner_eq index
  have following := collar.inner_eq next
  exact ⟨(congrArg (fun point => Rational.Polygon.Collar.projection source point
      (directions.get index).val) current).trans onSeam,
    bounds.1.trans_eq (congrArg (fun point => Rational.Polygon.Collar.projection source point
      (directions.get index).val) following).symm,
    bounds.2.trans_eq (congrArg (fun point => Rational.Polygon.Collar.projection point target
      (directions.get next).val) current).symm⟩

open Purelib.Geometry.Rational

/-- Read a rational point in an actual retained mesh face by its two affine parameters.

The original face table supplies all three bounded vertices. Coordinate
lookup uses the same original and inner caches as the face-area reading.
-/
@[expose] def facePoint (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length))
    (outer inner : Fraction.Rational) : Canonical :=
  let triangle := collar.mesh.faces index
  Affine.Triangle.point (vertex polygon collar triangle.first) (vertex polygon collar triangle.second)
    (vertex polygon collar triangle.third) outer inner

/-- Inner parameter zero follows the retained face's original first-to-second side. -/
theorem facePoint_first (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length))
    (outer : Fraction.Rational) :
    let triangle := collar.mesh.faces index
    facePoint polygon collar index outer 0 = Affine.line (vertex polygon collar triangle.first)
      (vertex polygon collar triangle.second - vertex polygon collar triangle.first) outer := by
  dsimp only [facePoint, Affine.Triangle.point]
  rewrite [Affine.line_zero]
  rfl

/-- Outer parameter one follows the retained face's original second-to-third side. -/
theorem facePoint_middle (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length))
    (inner : Fraction.Rational) :
    let triangle := collar.mesh.faces index
    facePoint polygon collar index 1 inner = Affine.line (vertex polygon collar triangle.second)
      (vertex polygon collar triangle.third - vertex polygon collar triangle.second) inner :=
  Affine.Triangle.point_one _ _ _ inner

/-- Inner parameter one follows the retained face's original first-to-third side. -/
theorem facePoint_last (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length))
    (outer : Fraction.Rational) :
    let triangle := collar.mesh.faces index
    facePoint polygon collar index outer 1 = Affine.line (vertex polygon collar triangle.first)
      (vertex polygon collar triangle.third - vertex polygon collar triangle.first) outer :=
  Affine.Triangle.point_last _ _ _ outer

/-- Membership in one actual filled mesh face retains both original unit affine parameters. -/
@[expose] def FaceContains (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length))
    (point : Canonical) : Prop :=
  Triangulation.FaceContains (vertex polygon collar) collar.mesh index point

/-- Each original corner of a retained indexed face belongs to that same filled face. -/
theorem face_contains_vertex (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length))
    (corner : Fin (2 * polygon.joinedReadings.length))
    (member : CornerWalks.OrientedTriangle.ContainsVertex (collar.mesh.faces index) corner) :
    FaceContains polygon collar index (vertex polygon collar corner) :=
  Triangulation.face_contains_vertex (vertex polygon collar) collar.mesh index corner member

/-- Every unit reading of an original directed boundary edge lies in its same retained filled face.

The three stored boundary occurrences select their original two corners.
The closing side uses the complementary parameter and the same endpoint
coordinates; no replacement edge or coordinate bank is constructed.
-/
theorem face_contains_edge (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length))
    (edge : Stokes.OrientedEdge (2 * polygon.joinedReadings.length))
    (member : edge ∈ (collar.mesh.faces index).boundary) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    FaceContains polygon collar index (Affine.line (vertex polygon collar edge.start)
      (vertex polygon collar edge.finish - vertex polygon collar edge.start) time) :=
  Triangulation.face_contains_edge (vertex polygon collar) collar.mesh index edge member unit

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
