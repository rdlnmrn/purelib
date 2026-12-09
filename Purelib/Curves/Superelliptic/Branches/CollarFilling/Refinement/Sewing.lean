module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
public import Purelib.Topology.Surface.Sewing.SewingForest.Attachment
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement.Edges
import Purelib.Geometry.Rational.Polygon.Ear.Filling.Connectivity
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Surface.Cut.BoundaryPairs
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Init.Data.List.Pairwise
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Data.List.Reverse
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega

/-! The same complete annular cut enters its first inner-filling extension
as one retained patch. Ordinary incidence and original assembly/ear-trace
routes certify its actual sole full cut polygon, without replaying rows. -/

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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {path : ParameterPath overlaps requested}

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

/-- The supplied actual filled mesh reads the same retained annular face at its original first-block index. -/
theorem refined_left (index : Fin (Fin.Family.total collar.count (fun _ => interior + 2))) :
    closed.faces (Fin.castAdd (collar.count - 3 + 1) index) = rows.mesh.faces index :=
  (congrArg (fun mesh => mesh.faces (Fin.castAdd (collar.count - 3 + 1) index)) closed_eq).trans
    ((closeRefinedBoundary_faces polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq _).trans
      (Stokes.Triangulation.append_left _ _ rows.mesh inward index))

/-- The supplied actual filled mesh reads the same once-mapped original filling at its second-block index. -/
theorem refined_right (index : Fin (collar.count - 3 + 1)) :
    closed.faces (Fin.natAdd (Fin.Family.total collar.count (fun _ => interior + 2)) index) = inward.faces index :=
  (congrArg (fun mesh => mesh.faces (Fin.natAdd (Fin.Family.total collar.count (fun _ => interior + 2)) index))
    closed_eq).trans
    ((closeRefinedBoundary_faces polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq _).trans
      (Stokes.Triangulation.append_right _ _ rows.mesh inward index))

omit closed_eq

/-- Original successful trace routes survive exactly the same pointwise original-face readback. -/
private theorem filling_paths {source target budget : Nat}
    {coordinates : Fin source → Canonical} {word : Data.Vector (Fin source) (budget + 3)}
    {filled : Rational.Polygon.Ear.Filling.Certificate coordinates word}
    (trace : Rational.Polygon.Ear.Filling.Trace coordinates word (some filled))
    (faces : Fin (budget + 1) → Stokes.OrientedTriangle target) (vertex : Fin source → Fin target)
    (reading : ∀ index, faces index = VertexSewing.OrientedTriangle.map vertex (filled.val.faces index)) :
    ∀ first last, Nonempty (DualWalk faces first last) := by
  intro first last
  exact ⟨((Rational.Polygon.Ear.Filling.Trace.dualConnection trace).connect first last).map
    faces vertex (fun index => index) reading⟩

include pair_eq in
/-- The same retained closing split supplies one original annular inner-side occurrence without another selector. -/
private theorem retained_inner_member :
    (⟨retainVertex interior (innerIndex ⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩),
      retainVertex interior (innerIndex (Successor.cyclicSuccessor
        (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
          ⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩))⟩ :
      Stokes.OrientedEdge (refinedVertexCount collar.count interior)) ∈ cut.boundary := by
  let edge : Stokes.OrientedEdge (refinedVertexCount collar.count interior) :=
    ⟨retainVertex interior (innerIndex ⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩),
      retainVertex interior (innerIndex (Successor.cyclicSuccessor
        (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
          ⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩))⟩
  have member : edge ∈ retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
      interior := OfFn.Basic.mem_ofFn.mpr ⟨⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩, rfl⟩
  have before : pair.2.val.before = retainedInnerBoundary
      (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior :=
    (congrArg (fun selected => selected.2.val.before) pair_eq).trans (rows.closingPair_words cut same).2
  have beforeMember : edge ∈ pair.2.val.before := Eq.mpr (congrArg (fun edges => edge ∈ edges) before) member
  have restMember : edge ∈ pair.1.val.rest :=
    Eq.mpr (congrArg (fun edges => edge ∈ edges) pair.2.val.equation)
      (Membership.mem_append.mpr (.inl beforeMember))
  exact (SewingProjection.EdgeReordering.mem_iff pair.1.val.ordering edge).mpr
    (Membership.mem_cons.mpr (.inr restMember))

include same in
/-- The saved annular cut visits every original row face in order. -/
private theorem retained_face_coverage : List.Perm cut.faceIndices
    (List.ofFn fun index : Fin (Fin.Family.total collar.count (fun _ => interior + 2)) => index) :=
  .of_eq ((congrArg SewnPatch.faceIndices same).trans rows.sewRows.property.1)

include closed_eq in
/-- Connect the retained annular root to every face of the same filled collar.

The original annular cut supplies its face paths, and the same successful
ear trace supplies the inner paths. The retained closing split and inward
boundary identify their shared edge in the original two face blocks.
-/
theorem refined_paths : ∀ last, Nonempty (DualWalk closed.faces
    (Fin.castAdd (collar.count - 3 + 1) (SewingConnected.SewingTree.firstFace cut.tree)) last) := by
  have coverage := retained_face_coverage polygon collar interior rows cut same
  let vertex : Fin polygon.joinedReadings.length → Fin (refinedVertexCount collar.count interior) :=
    fun index => retainVertex interior (innerIndex (Fin.cast collar.count_eq.symm index))
  have inwardRead (index : Fin (collar.count - 3 + 1)) :
      inward.faces index = VertexSewing.OrientedTriangle.map vertex (filled.val.1.val.faces index) :=
    (congrArg (fun mesh => mesh.faces index) inward_eq).trans
      (inRefinement_faces polygon collar filled interior index)
  have lastPaths : ∀ first last, Nonempty (DualWalk inward.faces first last) :=
    filling_paths filled.val.2 inward.faces vertex inwardRead
  let edge : Stokes.OrientedEdge (refinedVertexCount collar.count interior) :=
    ⟨retainVertex interior (innerIndex ⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩),
      retainVertex interior (innerIndex (Successor.cyclicSuccessor
        (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
          ⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩))⟩
  have firstMember : edge ∈ cut.boundary :=
    retained_inner_member polygon collar interior rows cut same pair pair_eq
  have innerMember : edge ∈ retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
      interior := OfFn.Basic.mem_ofFn.mpr ⟨⟨0, polygon.joinedReadings_pos.trans_eq collar.count_eq.symm⟩, rfl⟩
  have inwardBoundary : inward.boundary =
      (retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior).reverse.map
        Stokes.OrientedEdge.reverse :=
    (congrArg Stokes.Triangulation.boundary inward_eq).trans
      (inRefinement_boundary_eq polygon collar values word_eq filled interior)
  have boundaryMember : edge.reverse ∈ inward.boundary :=
    Eq.mpr (congrArg (fun edges => edge.reverse ∈ edges) inwardBoundary)
      (Map.mem_map_of_mem ((Reverse.mem_reverse _).mpr innerMember))
  have lastMember : edge.reverse ∈ Stokes.triangleEdgeOccurrences inward.faces :=
    (SewingProjection.EdgeReordering.mem_iff inward.incidence edge.reverse).mpr
      (Membership.mem_append.mpr (.inl boundaryMember))
  exact SewingForest.paths_of_blocks inward.faces closed.faces cut coverage
    (refined_left polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
        inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq)
    (refined_right polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
        inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq)
    lastPaths edge firstMember lastMember

/-- First-time sewing of the actual refined annular cut and same retained original inner filling.

The same saved cyclic cut is reindexed once as the complete first patch.
Only the original filling face tail is added by extendBlocks. Its ordinary
full-incidence and connectivity proofs identify one actual output polygon,
retaining its original full checked assembly and complete face coverage.
No annular sole-pair fibre theorem is used for the filled face family.
-/
def sewRefined : SewingForest.Attachment closed.faces cut
    (refined_left polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
        inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq) := by
  have coverage := retained_face_coverage polygon collar interior rows cut same
  have paths := refined_paths polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
    cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
  exact SewingForest.attach closed.faces cut coverage
    (refined_left polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
        inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq)
    (refined_edgeOccurrences_nodup polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq)
    (Fin.castAdd (collar.count - 3 + 1) (SewingConnected.SewingTree.firstFace cut.tree)) paths

/-- Original complete cut and residual counts determine the same number of remaining pairs after outer refinement. -/
private theorem refined_pairs_count (count outer rows pairs cut residual : Nat) (large : 3 ≤ count)
    (rowsCount : rows = outer + count) (cutCount : cut = rows + (count - 3 + 1) + 2)
    (residualCount : residual = outer) (incidence : cut = residual + 2 * pairs) : pairs = count := by
  omega0

/-- Pair the actual first filled cut and retain only the same refined outer physical boundary.

The same saved extension forest supplies its actual sole complete cut.
Original unique directed incidence classifies the new residual without
replaying the annular rows, their closing pair or the filling worker.
The physical mesh boundary keeps its original exact ordered outer word;
the new pairing retains an occurrence reordering of that word and exactly
the original collar count of pairs, with every full face and assembly kept.
-/
def pairRefinedCut
    (prepared : SewingForest.Attachment closed.faces cut
      (refined_left polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
          inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq)) :
    {pairing : ProjectedEdgePairing prepared.2.2.patch.cut.vertexLabels
        prepared.2.2.patch.cut.boundary //
      Stokes.EdgeReordering (pairing.boundary.map
        (VertexSewing.OrientedEdge.map prepared.2.2.patch.cut.vertexLabels)) outerEdges ∧
          pairing.pairs.length = collar.count} := by
  let cutPolygon := prepared.2.2
  have unique := refined_edgeOccurrences_nodup polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
  have nonloop := refined_edgeOccurrences_nonloop polygon collar values word_eq filled interior rows cut same pair
      pair_eq cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
  let pairing := SinglePolygon.edgePairing cutPolygon nonloop
  have boundaryRead : closed.boundary = outerEdges :=
    (congrArg Stokes.Triangulation.boundary closed_eq).trans
      (closeRefinedBoundary_boundary polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
          cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
  have large : 3 ≤ collar.count :=
    (Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm
  have canonicalReduced := List.Pairwise.sublist (List.sublist_append_left _ _)
    (CyclicOuterRefinement.physical_reduced (positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
      (interior := interior) large)
  have outerReduced : outerEdges.Pairwise (fun first last => first ≠ last.reverse) :=
    Eq.mpr (congrArg (fun edges => edges.Pairwise (fun first last => first ≠ last.reverse)) outer_eq) canonicalReduced
  have reduced : closed.boundary.Pairwise (fun first last => first ≠ last.reverse) :=
    Eq.mpr (congrArg (fun edges => edges.Pairwise (fun first last => first ≠ last.reverse)) boundaryRead) outerReduced
  have cutUnique : (cutPolygon.patch.cut.boundary.map
      (VertexSewing.OrientedEdge.map cutPolygon.patch.cut.vertexLabels)).Nodup :=
    Eq.mpr (congrArg (fun edges => edges.Nodup) cutPolygon.patch.cut.boundary_eq)
      (Cut.BoundaryPairs.SewnPatch.boundary_unique cutPolygon.patch
        (SinglePolygon.originalEdges_unique cutPolygon unique))
  have residualUnique := pairing.boundary_nodup cutUnique
  have physicalUnique := (Permutation.nodup_append_parts (closed.incidence.nodup unique)).1
  have originalOrder : Stokes.EdgeReordering (pairing.boundary.map
      (VertexSewing.OrientedEdge.map cutPolygon.patch.cut.vertexLabels)) closed.boundary :=
    Stokes.EdgeReordering.ofPerm (Permutation.of_nodup_mem_iff residualUnique physicalUnique
      (fun edge => (SinglePolygon.boundary_iff cutPolygon unique pairing edge).trans
        (closed.boundary_mem_iff unique nonloop reduced edge).symm))
  have ordering : Stokes.EdgeReordering (pairing.boundary.map
      (VertexSewing.OrientedEdge.map cutPolygon.patch.cut.vertexLabels)) outerEdges :=
    Eq.mp (congrArg (Stokes.EdgeReordering _) boundaryRead) originalOrder
  have residualCount : pairing.boundary.length = collar.count * (interior + 1) :=
    ((Map.length_map _ _).symm.trans ordering.length_eq).trans
      ((congrArg List.length outer_eq).trans
        (refinedOuterBoundary_length (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior))
  have rowsCount : Fin.Family.total collar.count (fun _ => interior + 2) =
      collar.count * (interior + 1) + collar.count :=
    (CyclicOuterRefinement.faceCount_eq collar.count interior).trans
      ((Nat.mul_add collar.count (interior + 1) 1).trans
        (congrArg (fun last => collar.count * (interior + 1) + last) (Nat.mul_one collar.count)))
  have counted : pairing.pairs.length = collar.count :=
    refined_pairs_count collar.count (collar.count * (interior + 1))
      (Fin.Family.total collar.count (fun _ => interior + 2)) pairing.pairs.length
      cutPolygon.patch.cut.boundary.length pairing.boundary.length large rowsCount
      cutPolygon.boundaryCount residualCount pairing.length_eq
  exact ⟨pairing, ordering, counted⟩

end InnerFilling

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
