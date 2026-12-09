module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionComparisonImages
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Radial
public import Purelib.Topology.Mesh.CornerIndex
import Purelib.Data.Fin.Check
import Purelib.Data.Task.Parallel
import Purelib.Topology.Mesh.EdgeCancellation

/-! # Sew actual paired overlap triangles before verifying their two covers -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.SewnOverlap

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Stage)
open Purelib.Topology.Mesh (CornerIndex EdgeCancellation)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation (Gluing Incidence)
open SectionVolume (ZeroTriangle)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {faces : Nat}

/-- The two actual sampled zero triangles of an original overlap occurrence. -/
public abbrev Pair (first : Prepared firstInput equation) (last : Prepared lastInput equation) :=
  ZeroTriangle first.sections first.proper × ZeroTriangle last.sections last.proper

/-- The actual source corner shared by the two retained cover proposals. -/
@[expose] public def sourceCorner (rows : Fin faces → Pair first last) (face : Fin faces) (slot : Fin 3) :
    Vector3 Rational := (rows face).1.corner slot

set_option genInjectivity false in
/-- The common indexed triangulation obtained from actual original overlap corners.

The first realization fixes the corner keys. The same indexed cyclic
occurrences carry the two independently retained projected triangles.
-/
public structure Candidate (rows : Fin faces → Pair first last) where
  /-- The exact distinct source coordinates, indexed in first-occurrence order. -/
  index : CornerIndex (sourceCorner rows)
  /-- The actual incidence from indexed triangle edge cancellation. -/
  owner : Triangulation index.keys.length faces
  /-- The owner retains every original oriented overlap face in its input order. -/
  faces_eq : ∀ face, owner.faces face = index.triangles.get face

namespace Candidate

variable {rows : Fin faces → Pair first last}

/-- Cache the original source corner keys and compute their indexed incidence once. -/
public def build (rows : Fin faces → Pair first last) : Candidate rows :=
  let index := CornerIndex.build (sourceCorner rows)
  ⟨index, EdgeCancellation.triangulateFaces index.triangles.get,
    EdgeCancellation.triangulateFaces_faces index.triangles.get⟩

set_option genInjectivity false in
/-- The actual candidate's closedness and the possible first failed incidence condition. -/
public inductive Inspection (saved : Candidate rows) where
  /-- The actual boundary has an unpaired edge. -/
  | boundary (failed : ¬ saved.owner.boundary.length = 0)
  /-- This original triangle uses a repeated vertex index. -/
  | repeated (face : Fin faces) (failed : ¬ Gluing.DistinctFace saved.owner face)
  /-- The candidate has checked closed edge incidence. -/
  | closed (complete : saved.owner.boundary.length = 0)
      (gluing : Gluing saved.owner) (incidence : Incidence gluing)

/-- Check actual closedness and build the oriented incidence from the same indexed faces. -/
public def inspect (saved : Candidate rows) : Inspection saved :=
  if closed : saved.owner.boundary.length = 0 then
    match Check.check (Gluing.DistinctFace saved.owner) with
    | .invalid face failed => .repeated face failed
    | .valid distinct =>
      let certified := Gluing.ofTriangulation saved.owner distinct
      .closed closed certified.val certified.property
  else .boundary closed

/-- The first cover proposal uses the original source overlap triangle of each actual indexed face. -/
public def firstImages (saved : Candidate rows) {gluing : Gluing saved.owner} (incidence : Incidence gluing) :=
  TargetImages.ofIncidence incidence saved.index.keys.get first (fun face => (rows face).1)

/-- The second cover proposal uses the original target overlap triangle of that same indexed face. -/
public def lastImages (saved : Candidate rows) {gluing : Gluing saved.owner} (incidence : Incidence gluing) :=
  TargetImages.ofIncidence incidence saved.index.keys.get last (fun face => (rows face).2)

/-- The first image lookup reads the same indexed first member of the actual paired rows. -/
public theorem firstImages_get (saved : Candidate rows) {gluing : Gluing saved.owner}
    (incidence : Incidence gluing)
    (face : Fin (Stage.start incidence saved.index.keys.get).faceCount) :
    (saved.firstImages incidence).get face =
      (rows (Fin.cast (Stage.start_faceCount incidence saved.index.keys.get) face)).1 :=
  TargetImages.ofIncidence_get incidence saved.index.keys.get first (fun face => (rows face).1) face

/-- The second image lookup reads the same indexed second member of the actual paired rows. -/
public theorem lastImages_get (saved : Candidate rows) {gluing : Gluing saved.owner}
    (incidence : Incidence gluing)
    (face : Fin (Stage.start incidence saved.index.keys.get).faceCount) :
    (saved.lastImages incidence).get face =
      (rows (Fin.cast (Stage.start_faceCount incidence saved.index.keys.get) face)).2 :=
  TargetImages.ofIncidence_get incidence saved.index.keys.get last (fun face => (rows face).2) face

variable {firstProposal : MeshProposal first.flat.source} {lastProposal : MeshProposal last.flat.source}

/-- Choose the compact topological comparison or the additional pointwise geometric cover checks. -/
public inductive ComparisonKind where
  /-- Check winding, seam tiling, and Euler agreement of the actual closed meshes. -/
  | topology
  /-- Also establish pointwise oriented and separated coverage of every original face. -/
  | coverage

/-- Select the retained target comparison type for an original projected image bank. -/
@[expose] public def ComparisonKind.Report {vertexCount faceCount : Nat}
    {original : Triangulation vertexCount faceCount} {positions : Fin vertexCount → Vector3 Rational}
    {stage : Triangulation.AffineCut.Stage original positions}
    {input : SectionInput box} {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
    (kind : ComparisonKind) (images : TargetImages stage prepared) (mesh : SectionMesh proposal) : Type 3 :=
  match kind with
  | .topology => ULift.{3} (TargetImages.TopologyComparison images mesh)
  | .coverage => TargetImages.Comparison images mesh

/-- Apply the chosen check to the already retained original target images. -/
private def ComparisonKind.inspect {vertexCount faceCount : Nat}
    {original : Triangulation vertexCount faceCount} {positions : Fin vertexCount → Vector3 Rational}
    {stage : Triangulation.AffineCut.Stage original positions}
    {input : SectionInput box} {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
    (kind : ComparisonKind) (images : TargetImages stage prepared) (mesh : SectionMesh proposal)
    (closed : stage.owner.boundary.length = 0) : kind.Report images mesh :=
  match kind with
  | .topology => ⟨images.compareTopology mesh closed⟩
  | .coverage => images.compare mesh closed

/-- A closed candidate has two original projected comparison reports of the specified kind. -/
@[expose] public def Inspection.Reports {saved : Candidate rows} (status : Inspection saved)
    (firstMesh : SectionMesh firstProposal) (lastMesh : SectionMesh lastProposal) (kind : ComparisonKind) : Type _ :=
  match status with
  | .closed _ _ incidence =>
    kind.Report (saved.firstImages incidence) firstMesh × kind.Report (saved.lastImages incidence) lastMesh
  | .boundary _ | .repeated .. => PUnit

/-- The closedness attempt and its two retained reports when closed. -/
public abbrev Comparison (saved : Candidate rows) (firstMesh : SectionMesh firstProposal)
    (lastMesh : SectionMesh lastProposal) (kind : ComparisonKind) :=
  (status : Inspection saved) × status.Reports firstMesh lastMesh kind

/-- Check both original prepared meshes against the same exact sewn candidate. -/
public def compare (saved : Candidate rows) (firstMesh : SectionMesh firstProposal)
    (lastMesh : SectionMesh lastProposal) (kind : ComparisonKind := .coverage) :
    Comparison saved firstMesh lastMesh kind :=
  let status := saved.inspect
  ⟨status, match status with
    | .closed complete _ incidence =>
      let stage := Triangulation.AffineCut.Stage.start incidence saved.index.keys.get
      let closed := stage.boundary_eq.trans complete
      let (firstReport, lastReport) := Purelib.Data.Task.Parallel.two
        (fun _ => kind.inspect (saved.firstImages incidence) firstMesh closed)
        (fun _ => kind.inspect (saved.lastImages incidence) lastMesh closed)
      ⟨firstReport, lastReport⟩
    | .boundary _ | .repeated .. => PUnit.unit⟩

/-- Extract the shared Euler count when both original reports complete on the same candidate. -/
public def Comparison.count {saved : Candidate rows} {firstMesh : SectionMesh firstProposal}
    {lastMesh : SectionMesh lastProposal} {kind : ComparisonKind}
    (result : Comparison saved firstMesh lastMesh kind) :
    Option {value : Int // value = firstMesh.euler ∧ value = lastMesh.euler} :=
  match kind, result with
  | _, ⟨.boundary _, _⟩ => none
  | _, ⟨.repeated _ _, _⟩ => none
  | .coverage, ⟨.closed _ _ _, ⟨left, right⟩⟩ =>
    match left, right with
    | .checked _ _ (.compared first), .checked _ _ (.compared last) =>
      some ⟨firstMesh.euler, rfl, first.euler_eq_of_sameStage last⟩
    | _, _ => none
  | .topology, ⟨.closed _ _ _, ⟨left, right⟩⟩ =>
    match left.down, right.down with
    | .checked _ _ (.compared first), .checked _ _ (.compared last) =>
      some ⟨firstMesh.euler, rfl, first.euler_eq_of_sameStage last⟩
    | _, _ => none

end Candidate
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.SewnOverlap
