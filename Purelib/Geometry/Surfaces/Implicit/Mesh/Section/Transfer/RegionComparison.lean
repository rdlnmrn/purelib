module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionPreparation
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionVertices
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionVerticesCount
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Check
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Permutation
import Purelib.Integration.Partition.Interval.Tiling
import Purelib.Topology.Surface.Triangulation.FaceRegion.Partition.Interface
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Tactic.QuotientFreeOmega

/-! # Euler comparison of closed implicit meshes through their actual projected face partition -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

section ClosedStage

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}
  {nextProposal : MeshProposal next.flat.source} {rightMesh : SectionMesh nextProposal}
  {seams : PairBank bank ready rightMesh} {resolved : ∀ pair, (seams.get pair).Resolved}
  {regions : FacePartition.Bank stage.incidence bank.assignment}

open FacePartition (crossingPairs)
open FacePartition.Bank (crossingAt mem_crossingAt pairIncident pairIncident_side)

namespace PairBank.Piece

/-- The two normalized source names are exactly the endpoints of this original crossing pair. -/
private theorem exists_endpointVertex (piece : Piece seams) (vertex : Fin stage.vertexCount) :
    (∃ last : Bool, piece.endpointVertex last = vertex) ↔ pairIncident stage.owner vertex piece.pair := by
  let slot : Slot stage.owner := .interior piece.pair piece.store.reversed
  have edge := stage.incidence.corner_edge slot
  have start := congrArg (fun edge => edge.start) edge
  have finish := congrArg (fun edge => edge.finish) edge
  change (stage.incidence.corner slot).vertex = slot.edge.start at start
  change (stage.incidence.corner slot).next.vertex = slot.edge.finish at finish
  apply Iff.trans _ (pairIncident_side vertex piece.pair piece.store.reversed).symm
  constructor
  · rintro ⟨last, read⟩
    cases last
    · rw [endpointVertex_eq] at read
      exact .inl (start.symm.trans read)
    · rw [endpointVertex_eq] at read
      exact .inr (finish.symm.trans read)
  · rintro (first | last)
    · exact ⟨false, (endpointVertex_eq piece false).trans (start.trans first)⟩
    · exact ⟨true, (endpointVertex_eq piece true).trans (finish.trans last)⟩

end PairBank.Piece

namespace PairBank.Projected

/-- A name in the projected source census occurs on an actual crossing pair at that original vertex. -/
private theorem mem_sourceVertexNames_iff_crossing (projected : Projected seams resolved)
    (vertex : Fin stage.vertexCount) :
    vertex ∈ projected.sourceVertexNames ↔ ∃ pair, pair ∈ crossingAt stage.incidence bank.assignment vertex := by
  constructor
  · intro found
    obtain ⟨piece, retained, last, name⟩ := (projected.mem_sourceVertexNames vertex).mp found
    have occurrence : piece.pair ∈ projected.val.map Piece.pair := Map.mem_map.mpr ⟨piece, retained, rfl⟩
    rw [projected.pairIndices] at occurrence
    exact ⟨piece.pair, (mem_crossingAt vertex piece.pair).mpr
      ⟨occurrence, (piece.exists_endpointVertex vertex).mp ⟨last, name⟩⟩⟩
  · rintro ⟨pair, member⟩
    obtain ⟨occurrence, incident⟩ := (mem_crossingAt vertex pair).mp member
    rw [← projected.pairIndices] at occurrence
    obtain ⟨piece, retained, rfl⟩ := Map.mem_map.mp occurrence
    obtain ⟨last, name⟩ := (piece.exists_endpointVertex vertex).mpr incident
    exact (projected.mem_sourceVertexNames vertex).mpr ⟨piece, retained, last, name⟩

/-- The projected source ledger counts exactly the original interface vertices in the compact patch fold. -/
private theorem sourceVertexNames_length (projected : Projected seams resolved)
    {orders : VectorData (LinkOrder stage.owner) stage.vertexCount}
    (source : Manifold stage.gluing orders) (closed : stage.owner.boundary.length = 0)
    (patch : ∀ label : Fin next.flat.faceCount, ProjectedPatch regions ready rightMesh label) :
    projected.sourceVertexNames.length = regions.interfaceVertices.length := by
  apply Permutation.length_eq
  apply Permutation.of_nodup_mem_iff projected.sourceVertexNames_nodup regions.interfaceVertices_unique
  intro vertex
  let crossing := crossingAt stage.incidence bank.assignment vertex
  have count : crossing.length =
      if regions.IsInterface vertex then (regions.incidentLabels vertex).length else 0 :=
    regions.crossingAt_count source closed (fun label => (patch label).topology.1)
      (fun label => (patch label).topology.2.2) vertex
  have incidence : (∃ pair, pair ∈ crossing) ↔ regions.IsInterface vertex := by
    constructor
    · rintro ⟨pair, member⟩
      if multiple : regions.IsInterface vertex then
        exact multiple
      else
        have empty := count.trans (ite_eq_right multiple)
        obtain ⟨index, valid, _⟩ := Membership.getElem_of_mem member
        exact False.elim (Nat.not_lt_zero index (empty ▸ valid))
    · intro multiple
      have measured := count.trans (ite_eq_left multiple)
      have positive : 0 < crossing.length := measured.symm ▸ Nat.lt_trans Nat.zero_lt_one multiple
      cases actual : crossing with
      | nil =>
        have impossible : 0 < ([] : List (Fin stage.owner.internalEdges.length)).length :=
          Eq.mp (congrArg (fun pairs => 0 < pairs.length) actual) positive
        exact False.elim (Nat.not_lt_zero 0 impossible)
      | cons pair rest =>
        exact ⟨pair, List.Mem.head rest⟩
  exact (projected.mem_sourceVertexNames_iff_crossing vertex).trans
    (incidence.trans (regions.mem_interfaceVertices vertex).symm)

end PairBank.Projected

/-- A constant one on an actual original face inventory sums to its face count. -/
private theorem faceSumOnes (faces : Nat) : sumFin (fun _ : Fin faces => (1 : Int)) = (faces : Int) := by
  induction faces with
  | zero => rfl
  | succ count previous =>
    rw [sumFin_succ, previous]
    omega0

/-- The same subdivision vertices and edges cancel from the two closed Euler counts. -/
private theorem cancelInteriorClocks (faces vertices edges interface pairs interior : Nat)
    (vertexCount : interface = vertices + interior) (edgeCount : interior + edges = pairs) :
    (faces : Int) + (interface : Int) - (pairs : Int) =
      (vertices : Int) - (edges : Int) + (faces : Int) := by
  omega0

/-- The checked projected patches and seams identify the two closed Euler counts. -/
private theorem projectedEuler (projected : PairBank.Projected seams resolved)
    (attempts : ∀ edge, PairBank.Projected.EdgeAttempt projected edge)
    (tiled : ∀ edge, (attempts edge).Certified)
    (coherent : ∀ first last, projected.EndpointNamesAgree first last)
    {orders : VectorData (LinkOrder stage.owner) stage.vertexCount}
    (source : Manifold stage.gluing orders) (closed : stage.owner.boundary.length = 0)
    (patch : ∀ label : Fin next.flat.faceCount, ProjectedPatch regions ready rightMesh label) :
    stage.owner.eulerCharacteristic = rightMesh.euler := by
  have partition := regions.euler_fold_interface source closed
    (fun label => (patch label).topology.1) (fun label => (patch label).topology.2.2)
  have faces := (sumFin_congr (fun label => (patch label).euler_eq_one)).trans (faceSumOnes next.flat.faceCount)
  rw [faces] at partition
  have sourceNames := projected.sourceVertexNames_length source closed patch
  have sameNames := projected.vertexNames_length_eq coherent
  have targetNames := projected.targetVertexNames_length attempts tiled
  have pieces := projected.sum_interiorClockCounts_add_edges attempts tiled
  have vertices := sourceNames.symm.trans (sameNames.trans targetNames)
  calc
    stage.owner.eulerCharacteristic = rightMesh.owner.eulerCharacteristic := by
      rw [partition]
      change (next.flat.faceCount : Int) + (regions.interfaceVertices.length : Int) -
        ((crossingPairs stage.incidence bank.assignment).length : Int) =
        (nextProposal.vertexCount : Int) -
          ((rightMesh.owner.boundary.length + rightMesh.owner.internalEdges.length : Nat) : Int) +
          (next.flat.faceCount : Int)
      rewrite [rightMesh.closed, Nat.zero_add]
      exact cancelInteriorClocks _ _ _ _ _ _ vertices pieces
    _ = rightMesh.euler := rightMesh.euler_eq_owner.symm

open PairBank (Projected)

set_option genInjectivity false in
/-- A projected Euler comparison using exact seam intervals and compact region topology.

Each compact region retains its checked winding and outline in its original
triangle chart. The interval and endpoint banks retain the actual projected
crossing edges used by the Euler fold.
-/
public structure TopologyComparison (bank : TargetBank images)
    (ready : ∀ child, bank.Located child) (rightMesh : SectionMesh nextProposal) where
  /-- The retained projections agree along every original paired source edge. -/
  joined : ∀ pair, images.SeamMatches pair
  /-- The actual paired source edges and their target seam intervals. -/
  seams : PairBank bank ready rightMesh
  /-- Each original source pair has a checked within-face or across-face outcome. -/
  resolved : ∀ pair, (seams.get pair).Resolved
  /-- The actual projected original crossing pairs. -/
  projected : Projected seams resolved
  /-- The original interval tiling attempts grouped by target edge. -/
  edges : DependentVector fun edge => Projected.EdgeAttempt projected edge
  /-- The actual accepted edge tiling and original outcome at every target edge. -/
  tiled : ∀ edge, (edges.get edge).Certified
  /-- The actual endpoint occurrences identify exactly the same original vertices on both sides. -/
  coherent : ∀ first last, projected.EndpointNamesAgree first last
  /-- The actual compact regions determined by the original target labels. -/
  regions : FacePartition.Bank stage.incidence bank.assignment
  /-- The retained original-slot topology, winding, and boundary checks at each target triangle. -/
  patches : PatchBank regions ready rightMesh
  /-- Every compact patch has a certified winding and triangle outline. -/
  admitted : ∀ label, patches.Admitted label
  /-- The original cut stage's checked vertex-link orders. -/
  sourceOrders : VectorData (LinkOrder stage.owner) stage.vertexCount
  /-- The actual closed source cut stage is a manifold for these orders. -/
  source : Manifold stage.gluing sourceOrders
  /-- The actual source stage has no unpaired boundary slots. -/
  closed : stage.owner.boundary.length = 0

/-- The checked source stage and original target have equal Euler characteristics. -/
public theorem TopologyComparison.euler_eq_owner (saved : TopologyComparison bank ready rightMesh) :
    stage.owner.eulerCharacteristic = rightMesh.euler :=
  projectedEuler saved.projected (fun edge => saved.edges.get edge) saved.tiled saved.coherent
    saved.source saved.closed (fun label => saved.patches.read label (saved.admitted label))

/-- Two targets checked against the very same source stage have equal Euler characteristics. -/
public theorem TopologyComparison.euler_eq_of_sameStage
    {otherInput : SectionInput box} {other : Prepared otherInput equation}
    {otherProposal : MeshProposal other.flat.source} {otherMesh : SectionMesh otherProposal}
    {otherImages : TargetImages stage other} {otherBank : TargetBank otherImages}
    {otherReady : ∀ child, otherBank.Located child}
    (first : TopologyComparison otherBank otherReady otherMesh) (last : TopologyComparison bank ready rightMesh) :
    otherMesh.euler = rightMesh.euler :=
  first.euler_eq_owner.symm.trans last.euler_eq_owner

set_option genInjectivity false in
/-- The result of checking a projected Euler comparison, retaining the actual failed stage. -/
public inductive TopologyOutcome (bank : TargetBank images)
    (ready : ∀ child, bank.Located child) (rightMesh : SectionMesh nextProposal) where
  /-- An original paired source edge could not be located on the matching target seam. -/
  | seam (seams : PairBank bank ready rightMesh) (pair : Fin stage.owner.internalEdges.length)
      (failed : ¬ (seams.get pair).Resolved)
  /-- An actual right-edge interval inventory failed to tile its original clock. -/
  | edgeTiling (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved)
      (projected : Projected seams resolved)
      (edges : DependentVector fun edge => Projected.EdgeAttempt projected edge)
      (edge : Fin rightMesh.owner.internalEdges.length) (failed : ¬ (edges.get edge).outcome.Accepted)
  /-- Two actual endpoint occurrences disagree about their original vertex names. -/
  | endpoint (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved)
      (projected : Projected seams resolved) (first last : Fin projected.endpoints.length)
      (failed : ¬ projected.EndpointNamesAgree first last)
  /-- The original compact patch for an indicated target face failed a required check. -/
  | patch (regions : FacePartition.Bank stage.incidence bank.assignment)
      (patches : PatchBank regions ready rightMesh) (face : Fin next.flat.faceCount)
      (failed : ¬ patches.Admitted face)
  /-- The original cut source stage failed checked manifold admission. -/
  | source (orders : VectorData (LinkOrder stage.owner) stage.vertexCount)
      (attempt : Manifold.Preparation stage.gluing orders) (failed : ¬ attempt.Accepted)
  /-- The complete comparison retained all the original geometry used in its Euler proof. -/
  | compared (saved : TopologyComparison bank ready rightMesh)

/-- Compare the closed source and the original target using the projected compact regions and exact seams.

The verified interval tilings and vertex names give the global sewing count.
The original compact links, winding and outline give the local Euler counts.
-/
public def compareTopology (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (rightMesh : SectionMesh nextProposal) (joined : ∀ pair, images.SeamMatches pair)
    (closed : stage.owner.boundary.length = 0) : TopologyOutcome bank ready rightMesh :=
  let seams := bank.inspectPairs ready rightMesh
  match seams.verify with
  | .invalid pair failed => .seam seams pair failed
  | .valid resolved =>
    let projected := seams.project resolved
    let edges := projected.checkEdges
    match Check.check (fun edge => (edges.get edge).outcome.Accepted) with
    | .invalid edge failed => .edgeTiling seams resolved projected edges edge failed
    | .valid tiled =>
      match projected.inspectEndpoints with
      | .conflicting first last failed => .endpoint seams resolved projected first last failed
      | .coherent coherent =>
        let regions := bank.induceRegions
        let patches := inspectClosedPatches regions closed seams resolved
        match patches.verify with
        | .invalid face failed => .patch regions patches face failed
        | .valid admitted =>
          let source := Manifold.prepareFromIncidenceUsingCorners stage.incidence
          match source.val.2 with
          | .incidence attempt failed => .source source.val.1 (.incidence attempt failed) id
          | .link incidence vertex attempt failed => .source source.val.1 (.link incidence vertex attempt failed) id
          | .surface admittedSource =>
            .compared
              { joined, seams, resolved, projected, edges,
                tiled := fun edge => (edges.get edge).outcome.readCertified (tiled edge)
                coherent, regions, patches, admitted, sourceOrders := source.val.1, source := admittedSource, closed }

set_option genInjectivity false in
/-- The finite projected comparison of a closed source stage and a checked implicit mesh.

Every source face belongs to its actual target patch. The certificates
retain the orientation and coverage, the original source seams and filled
target edges, the agreement of vertex names and the compact patch topology.
-/
public structure Comparison (bank : TargetBank images)
    (ready : ∀ child, bank.Located child) (rightMesh : SectionMesh nextProposal) where
  /-- The retained projections agree along every original paired source edge. -/
  joined : ∀ pair, images.SeamMatches pair
  /-- The check of every target face's exact ordered source selection. -/
  covers : bank.CoverBank ready
  /-- Every original target triangle is covered by oriented separated source images. -/
  covered : ∀ face, covers.Covered face
  /-- The actual paired source edges and their target seam intervals. -/
  seams : PairBank bank ready rightMesh
  /-- Each original source pair has a checked within-face or across-face outcome. -/
  resolved : ∀ pair, (seams.get pair).Resolved
  /-- The actual projected original crossing pairs. -/
  projected : Projected seams resolved
  /-- The original interval tiling attempts grouped by target edge. -/
  edges : DependentVector fun edge => Projected.EdgeAttempt projected edge
  /-- The actual accepted edge tiling and original outcome at every target edge. -/
  tiled : ∀ edge, (edges.get edge).Certified
  /-- The actual endpoint occurrences identify exactly the same original vertices on both sides. -/
  coherent : ∀ first last, projected.EndpointNamesAgree first last
  /-- The actual compact regions determined by the original target labels. -/
  regions : FacePartition.Bank stage.incidence bank.assignment
  /-- The retained original-slot topology, winding, and boundary checks at each target triangle. -/
  patches : PatchBank regions ready rightMesh
  /-- Every compact patch has a certified winding and triangle outline. -/
  admitted : ∀ label, patches.Admitted label
  /-- The original cut stage's checked vertex-link orders. -/
  sourceOrders : VectorData (LinkOrder stage.owner) stage.vertexCount
  /-- The actual closed source cut stage is a manifold for these orders. -/
  source : Manifold stage.gluing sourceOrders
  /-- The actual source stage has no unpaired boundary slots. -/
  closed : stage.owner.boundary.length = 0

/-- The checked closed source stage and the original target section have the same Euler count. -/
public theorem Comparison.euler_eq_owner (saved : Comparison bank ready rightMesh) :
    stage.owner.eulerCharacteristic = rightMesh.euler :=
  projectedEuler saved.projected (fun edge => saved.edges.get edge) saved.tiled saved.coherent
    saved.source saved.closed (fun label => saved.patches.read label (saved.admitted label))

/-- Separate projected comparisons from the same source stage give equal Euler counts for both original targets. -/
public theorem Comparison.euler_eq_of_sameStage
    {otherInput : SectionInput box} {other : Prepared otherInput equation}
    {otherProposal : MeshProposal other.flat.source} {otherMesh : SectionMesh otherProposal}
    {otherImages : TargetImages stage other} {otherBank : TargetBank otherImages}
    {otherReady : ∀ child, otherBank.Located child}
    (first : Comparison otherBank otherReady otherMesh) (last : Comparison bank ready rightMesh) :
    otherMesh.euler = rightMesh.euler :=
  first.euler_eq_owner.symm.trans last.euler_eq_owner

set_option genInjectivity false in
/-- The result of checking a projected comparison, with the original data at the failed stage. -/
public inductive ComparisonOutcome (bank : TargetBank images)
    (ready : ∀ child, bank.Located child) (rightMesh : SectionMesh nextProposal) where
  /-- A checked original target face has a failed orientation, separation or coverage condition. -/
  | coverage (covers : bank.CoverBank ready) (face : Fin next.flat.faceCount)
      (failed : ¬ covers.Covered face)
  /-- An original paired source edge could not be located on the matching target seam. -/
  | seam (seams : PairBank bank ready rightMesh) (pair : Fin stage.owner.internalEdges.length)
      (failed : ¬ (seams.get pair).Resolved)
  /-- An actual right-edge interval inventory failed to tile its original clock. -/
  | edgeTiling (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved)
      (projected : Projected seams resolved)
      (edges : DependentVector fun edge => Projected.EdgeAttempt projected edge)
      (edge : Fin rightMesh.owner.internalEdges.length) (failed : ¬ (edges.get edge).outcome.Accepted)
  /-- Two actual endpoint occurrences disagree about their original vertex names. -/
  | endpoint (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved)
      (projected : Projected seams resolved) (first last : Fin projected.endpoints.length)
      (failed : ¬ projected.EndpointNamesAgree first last)
  /-- The original compact patch for an indicated target face failed a required check. -/
  | patch (regions : FacePartition.Bank stage.incidence bank.assignment)
      (patches : PatchBank regions ready rightMesh) (face : Fin next.flat.faceCount)
      (failed : ¬ patches.Admitted face)
  /-- The original cut source stage failed checked manifold admission. -/
  | source (orders : VectorData (LinkOrder stage.owner) stage.vertexCount)
      (attempt : Manifold.Preparation stage.gluing orders) (failed : ¬ attempt.Accepted)
  /-- The complete comparison retained all the original geometry used in its Euler proof. -/
  | compared (saved : Comparison bank ready rightMesh)

/-- Attach the full pointwise cover to the exact retained topology comparison. -/
private def Comparison.withCoverage (saved : TopologyComparison bank ready rightMesh)
    (covers : bank.CoverBank ready) (covered : ∀ face, covers.Covered face) : Comparison bank ready rightMesh :=
  { joined := saved.joined, covers, covered, seams := saved.seams, resolved := saved.resolved
    projected := saved.projected, edges := saved.edges, tiled := saved.tiled, coherent := saved.coherent
    regions := saved.regions, patches := saved.patches, admitted := saved.admitted
    sourceOrders := saved.sourceOrders, source := saved.source, closed := saved.closed }

/-- Compare the closed source and the original target mesh from checked child projections.

The builder checks geometric face coverage, projects each original
crossing pair once, verifies the resulting target-edge tilings and certifies
the compact patches and source vertex links. A stopped stage retains its
original bank and failed condition.
-/
public def compareClosedStage (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (rightMesh : SectionMesh nextProposal) (joined : ∀ pair, images.SeamMatches pair)
    (closed : stage.owner.boundary.length = 0) :
    ComparisonOutcome bank ready rightMesh :=
  let covers := bank.inspectCovers ready
  match covers.verify with
  | .invalid face failed => .coverage covers face failed
  | .valid covered =>
    match bank.compareTopology ready rightMesh joined closed with
    | .seam seams pair failed => .seam seams pair failed
    | .edgeTiling seams resolved projected edges edge failed => .edgeTiling seams resolved projected edges edge failed
    | .endpoint seams resolved projected first last failed => .endpoint seams resolved projected first last failed
    | .patch regions patches face failed => .patch regions patches face failed
    | .source orders attempt failed => .source orders attempt failed
    | .compared saved => .compared (Comparison.withCoverage saved covers covered)

end ClosedStage

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal}
  {stage : AffineCut.Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)}
  {next : Prepared nextInput equation} {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}
  {nextProposal : MeshProposal next.flat.source} {rightMesh : SectionMesh nextProposal}

/-- The same comparison also identifies a checked source mesh's Euler count before its actual plane cuts. -/
public theorem Comparison.euler_eq (saved : Comparison bank ready rightMesh) : mesh.euler = rightMesh.euler :=
  (mesh.euler_eq_owner.trans stage.euler_eq.symm).trans saved.euler_eq_owner

/-- Compare the two original closed meshes from their already checked child projections. -/
public def compare (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (rightMesh : SectionMesh nextProposal) (joined : ∀ pair, images.SeamMatches pair) :
    ComparisonOutcome bank ready rightMesh :=
  bank.compareClosedStage ready rightMesh joined (stage.boundary_eq.trans mesh.closed)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank
