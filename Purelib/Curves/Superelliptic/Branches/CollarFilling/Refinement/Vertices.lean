module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement.Sewing
public import Purelib.Topology.Surface.Cut.VertexGluing
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement.Edges
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Vertices
import Purelib.Topology.Mesh.CornerWalks.Blocks
import Purelib.Geometry.Rational.Polygon.Ear.Filling.Vertices
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse

/-! Full active cut-vertex fibres of the same retained outer-refined
annulus capped by the same successful inner ear filling. Ordinary saved
row stars and the original ear preparation discharge the original gluing
consumer for the actual first attached forest and actual full pairing. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)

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
  {square : Rational.Box} {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

namespace Collar

open Purelib.Data.List
open Purelib.Geometry.Rational.Affine

namespace InnerFilling

open IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Surface
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Topology.Surface.Cut.BoundaryPairs.SewingForest

variable (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
  (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
    ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
  (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)

include closed_eq

/-- The actual complete capped face family has connected stars at every active original vertex.

The annular routes use the same saved row faces. The right routes use
the same original successful ear trace through its original preparation,
mapped only along the actual inward face readback. Every raw filling
vertex joins its same retained inner side; these side witnesses are
extracted only inside Prop and no seam finder or topology producer runs.
-/
theorem refined_vertexConnection_exists
    (embedded : Rational.Polygon.Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (values index))) :
    Nonempty (CornerWalks.VertexConnection closed.faces) := by
  let labels : Fin polygon.joinedReadings.length → Fin (refinedVertexCount collar.count interior) :=
    fun vertex => retainVertex interior (innerIndex (Fin.cast collar.count_eq.symm vertex))
  have sourceRead (index : Fin (collar.count - 3 + 1)) :
      inward.faces index = VertexSewing.OrientedTriangle.map labels (filled.val.1.val.faces index) :=
    (congrArg (fun mesh => mesh.faces index) inward_eq).trans
      (inRefinement_faces polygon collar filled interior index)
  have labelsInjective : Function.Injective labels := by
    intro first last equal
    have original := retainVertex_injective interior equal
    have values := congrArg Fin.val original
    change collar.count + first.val = collar.count + last.val at values
    exact Fin.ext (Nat.add_left_cancel values)
  let tracePrepared := Rational.Polygon.Ear.Filling.Trace.prepareVertices filled.val.2 embedded
  let rightConnection : CornerWalks.VertexConnection inward.faces :=
    CornerWalks.VertexConnection.map tracePrepared.2 inward.faces labels
      (Data.Fin.Bijection.identity (collar.count - 3 + 1)) sourceRead labelsInjective
  have rightPaths (vertex : Fin (refinedVertexCount collar.count interior))
      (first last : Fin (collar.count - 3 + 1))
      (firstAt : CornerWalks.OrientedTriangle.ContainsVertex (inward.faces first) vertex)
      (lastAt : CornerWalks.OrientedTriangle.ContainsVertex (inward.faces last) vertex) :
      Nonempty {path : DualWalk inward.faces first last // CornerWalks.DualWalk.AtVertex vertex path} :=
    ⟨rightConnection vertex first last firstAt lastAt⟩
  have shared (vertex : Fin polygon.joinedReadings.length) :
      ∃ (first : Fin (Fin.Family.total collar.count (fun _ => interior + 2)))
        (last : Fin (collar.count - 3 + 1)) (edge : Stokes.OrientedEdge (refinedVertexCount collar.count interior)),
        edge.start = labels vertex ∧ edge ∈ (rows.mesh.faces first).boundary ∧
          edge.reverse ∈ (inward.faces last).boundary := by
    let row : Fin collar.count := Fin.cast collar.count_eq.symm vertex
    let host := Fin.Family.encode collar.count (fun _ => interior + 2) ⟨row, Fin.last (interior + 1)⟩
    let edge : Stokes.OrientedEdge (refinedVertexCount collar.count interior) :=
      ⟨retainVertex interior (innerIndex row), retainVertex interior
        (innerIndex (Successor.cyclicSuccessor (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) row))⟩
    have faceRead : rows.mesh.faces host =
        ⟨retainVertex interior
            (outerIndex (Successor.cyclicSuccessor (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) row)),
          retainVertex interior (innerIndex row),
          retainVertex interior (innerIndex (Successor.cyclicSuccessor
            (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) row))⟩ := by
      apply (rows.mesh_encoded_face row (Fin.last (interior + 1))).trans
        ((CyclicOuterRefinement.row_face_read (rows.row row) (Fin.last (interior + 1))).trans ?_)
      have terminal : ¬(Fin.last (interior + 1)).val < interior + 1 := fun below =>
        Nat.lt_irrefl (interior + 1) ((Fin.val_last (interior + 1)).symm.trans_lt below)
      rewrite [dite_eq_right terminal]
      rfl
    have firstMember : edge ∈ (rows.mesh.faces host).boundary := by
      rewrite [faceRead]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have innerMember : edge ∈ retainedInnerBoundary
        (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior :=
      OfFn.Basic.mem_ofFn.mpr ⟨row, rfl⟩
    have rightBoundary : inward.boundary =
        (retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior).reverse.map
          Stokes.OrientedEdge.reverse :=
      (congrArg Stokes.Triangulation.boundary inward_eq).trans
        (inRefinement_boundary_eq polygon collar values word_eq filled interior)
    have rightMember : edge.reverse ∈ inward.boundary :=
      Eq.mpr (congrArg (fun entries => edge.reverse ∈ entries) rightBoundary)
        (Map.mem_map_of_mem ((Reverse.mem_reverse _).mpr innerMember))
    have occurrence : edge.reverse ∈ Stokes.triangleEdgeOccurrences inward.faces :=
      (Stokes.EdgeReordering.mem_iff inward.incidence edge.reverse).mpr
        (Membership.mem_append.mpr (Or.inl rightMember))
    obtain ⟨last, side, lastRead⟩ := (Stokes.triangleEdgeOccurrences_mem_iff inward.faces edge.reverse).mp occurrence
    exact ⟨host, last, edge, rfl, firstMember,
      (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, lastRead⟩⟩
  apply CornerWalks.connection_exists closed.faces
  exact CornerWalks.paths_of_blocks rows.mesh.faces inward.faces filled.val.1.val.faces labels sourceRead
    closed.faces
    (refined_left polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq)
    (refined_right polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq)
    (CyclicOuterRefinement.vertex_paths rows) rightPaths shared

/-- The same actual full cut pairing identifies exactly equal active saved point labels after capping.

The original SinglePolygon gluing theorem consumes the retained full
extension and pairing directly. Ordinary complete directed incidence,
nonloops and same-owner row/ear vertex stars discharge its topology
premises internally, including capped inner vertices absent the outer
residual. Unused allocated cut labels are deliberately not classified.
-/
theorem refined_vertexJoin_iff
    (embedded : Rational.Polygon.Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (values index)))
    (prepared : SewingForest.Attachment closed.faces cut
      (refined_left polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
        inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq))
    (pairing : ProjectedEdgePairing prepared.2.2.patch.cut.vertexLabels prepared.2.2.patch.cut.boundary)
    {first last : Fin prepared.2.2.patch.cut.count}
    (firstActive : Cut.VertexGluing.CutPatch.ActiveVertex prepared.2.2.patch.cut first)
    (lastActive : Cut.VertexGluing.CutPatch.ActiveVertex prepared.2.2.patch.cut last) :
    Cut.VertexGluing.PairVertexJoin pairing.pairs first last ↔
      prepared.2.2.patch.cut.vertexLabels first = prepared.2.2.patch.cut.vertexLabels last := by
  obtain ⟨connected⟩ := refined_vertexConnection_exists polygon collar values word_eq filled interior rows cut same
    pair pair_eq cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
      embedded
  exact Cut.VertexGluing.SewingForest.SinglePolygon.vertexJoin_iff prepared.2.2
    (refined_edgeOccurrences_nodup polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
      cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq)
    (refined_edgeOccurrences_nonloop polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
      cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq)
    connected pairing firstActive lastActive

omit closed_eq

/-- The same retained inner query word supplies the successful filling's original geometric embedding. -/
private theorem embedded_of_queries
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (clearance : InnerClearance polygon collar) (queries : InnerQueries polygon collar clearance)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) :
    Rational.Polygon.Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (values index)) :=
  Eq.mpr (congrArg (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
    Rational.Polygon.Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (word index)))
        (word_eq.trans (InnerQueries.word_eq polygon collar clearance queries).symm))
    (InnerQueries.embedded polygon collar clearance queries)

include closed_eq

/-- The same saved full attachment and actual pairing with their ordinary active-vertex fibre law.

The first component remains the original Attachment. The second component
is the complete original pairRefinedCut return value, kept beside its
ordinary full fibre proof; no new nominal cut or topology owner is used.
-/
@[expose] def RefinedCut : Type :=
  (prepared : SewingForest.Attachment closed.faces cut
    (refined_left polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq)) ×
    {paired : {pairing : ProjectedEdgePairing prepared.2.2.patch.cut.vertexLabels
        prepared.2.2.patch.cut.boundary //
      Stokes.EdgeReordering (pairing.boundary.map
        (VertexSewing.OrientedEdge.map prepared.2.2.patch.cut.vertexLabels)) outerEdges ∧
          pairing.pairs.length = collar.count} //
      ∀ {first last : Fin prepared.2.2.patch.cut.count},
        Cut.VertexGluing.CutPatch.ActiveVertex prepared.2.2.patch.cut first →
        Cut.VertexGluing.CutPatch.ActiveVertex prepared.2.2.patch.cut last →
        (Cut.VertexGluing.PairVertexJoin paired.val.pairs first last ↔
          prepared.2.2.patch.cut.vertexLabels first = prepared.2.2.patch.cut.vertexLabels last)}

/-- Attach and pair the same retained refined cut using its existing inner query geometry internally.

One original sewRefined call consumes the supplied saved annular cut and
same filling face block. One original pairRefinedCut call consumes that
same resulting attachment. The original query preparation supplies its
already stored embedded word, so no geometric or topology certificate
is requested from the caller and no old row, cut, filling or bank is rebuilt.
-/
def prepareRefinedCut (clearance : InnerClearance polygon collar) (queries : InnerQueries polygon collar clearance) :
    RefinedCut polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq := by
  let prepared := sewRefined polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
    cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
  let paired := pairRefinedCut polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
    cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq prepared
  have embedded := embedded_of_queries polygon collar clearance queries values word_eq
  exact ⟨prepared, ⟨paired, fun firstActive lastActive =>
    refined_vertexJoin_iff polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
      cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
        embedded prepared paired.val firstActive lastActive⟩⟩

/-- The automatic refined cut retains exactly its one original full attachment. -/
theorem prepareRefinedCut_attachment (clearance : InnerClearance polygon collar)
    (queries : InnerQueries polygon collar clearance) :
    (prepareRefinedCut polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq clearance queries).1 =
      sewRefined polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
        inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq := by
  rfl

/-- The automatic refined cut retains exactly the original pairing of its same saved attachment. -/
theorem prepareRefinedCut_pairing (clearance : InnerClearance polygon collar)
    (queries : InnerQueries polygon collar clearance) :
    (prepareRefinedCut polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq clearance queries).2.1 =
      pairRefinedCut polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
        inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
          (prepareRefinedCut polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
            cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
              clearance queries).1 := by
  rfl

end InnerFilling

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

