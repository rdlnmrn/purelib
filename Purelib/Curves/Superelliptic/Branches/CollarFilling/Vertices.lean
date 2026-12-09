module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling
import Purelib.Topology.Mesh.CornerWalks.Map
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Connectivity
import Purelib.Geometry.Rational.Polygon.Ear.Filling.Vertices
import Purelib.Data.Fin.Sum
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Topology.Surface.Sewing.VertexSewing

/-!
# Connected vertex stars of the original closed collar filling

The retained collar and successful filling supply their own original
vertex-preserving walks. For each mixed query, one actual inner side
joins the two original vertex stars in the same retained closed mesh.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin (addCasesDependent)
open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.DualWalks (DualWalk)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary (TriangleEdgeOwner)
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

namespace ParameterPath.Polygon.Collar.InnerFilling

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

/-- The exact data preparation interface of an original successful trace. -/
private def TraceVertexPreparations (count : Nat) : Type 2 :=
  {coordinates : Fin count → Canonical} → {budget : Nat} →
  {vertices : Data.Vector (Fin count) (budget + 3)} →
  {filled : Ear.Filling.Certificate coordinates vertices} →
    Ear.Filling.Trace coordinates vertices (some filled) →
    Boundary.Embedded (Nat.zero_lt_succ (budget + 2)) (fun index => coordinates (vertices index)) →
      Fin (budget + 1) × CornerWalks.VertexConnection filled.val.faces

/-- The full original vertex-connection relabeling interface at retained numeric bounds. -/
private def VertexConnectionMaps (vertexCount faceCount targetVertexCount targetFaceCount : Nat) : Type :=
  {faces : Fin faceCount → Stokes.OrientedTriangle vertexCount} →
    CornerWalks.VertexConnection faces →
    (targetFaces : Fin targetFaceCount → Stokes.OrientedTriangle targetVertexCount) →
    (vertex : Fin vertexCount → Fin targetVertexCount) →
    (matching : Data.Fin.Bijection faceCount targetFaceCount) →
    (∀ old, targetFaces (matching.forward old) = VertexSewing.OrientedTriangle.map vertex (faces old)) →
    Function.Injective vertex → CornerWalks.VertexConnection targetFaces

/-- The exact interface joining original vertex-star connections in two retained face blocks. -/
private def VertexBlockConnections (vertexCount sourceCount firstCount lastCount : Nat) : Type :=
  (faces : Fin (firstCount + lastCount) → Stokes.OrientedTriangle vertexCount) →
  (original : Fin lastCount → Stokes.OrientedTriangle sourceCount) →
  (labels : Fin sourceCount → Fin vertexCount) →
  (∀ index, faces (Fin.natAdd firstCount index) =
    VertexSewing.OrientedTriangle.map labels (original index)) →
  CornerWalks.VertexConnection (fun index : Fin firstCount => faces (Fin.castAdd lastCount index)) →
  CornerWalks.VertexConnection (fun index : Fin lastCount => faces (Fin.natAdd firstCount index)) →
  (table : List (Stokes.OrientedTriangle vertexCount)) →
  table = List.ofFn (fun index : Fin lastCount => faces (Fin.natAdd firstCount index)) →
  ((edge : Stokes.OrientedEdge vertexCount) → (triangles : List (Stokes.OrientedTriangle vertexCount)) →
    edge ∈ triangles.flatMap Stokes.OrientedTriangle.boundary → TriangleEdgeOwner triangles edge) →
  ((vertex : Fin sourceCount) → (first : Fin firstCount) ×
    {edge : Stokes.OrientedEdge vertexCount // edge.start = labels vertex ∧
      edge ∈ (faces (Fin.castAdd lastCount first)).boundary ∧
      edge.reverse ∈ table.flatMap Stokes.OrientedTriangle.boundary}) →
  CornerWalks.VertexConnection faces

/-- Join two vertex-star connections through original opposite edge occurrences.

The right face bank retains its original labels and saved list table. An
actual corner supplies the same left seam and opposite right occurrence;
the corresponding indexed crossing joins the two supplied connections.
-/
private def connectVertexBlocks {vertexCount sourceCount firstCount lastCount : Nat} :
    VertexBlockConnections vertexCount sourceCount firstCount lastCount := by
  intro faces original labels lastRead firstConnection lastConnection table table_eq locate seam
  let firstFaces := fun index : Fin firstCount => faces (Fin.castAdd lastCount index)
  let lastFaces := fun index : Fin lastCount => faces (Fin.natAdd firstCount index)
  let liftFirst (vertex : Fin vertexCount) {first last : Fin firstCount}
      (route : {path : DualWalk firstFaces first last // CornerWalks.DualWalk.AtVertex vertex path}) :
      {path : DualWalk faces (Fin.castAdd lastCount first) (Fin.castAdd lastCount last) //
        CornerWalks.DualWalk.AtVertex vertex path} :=
    ⟨route.val.map faces (fun vertex => vertex) (Fin.castAdd lastCount) (fun _ => rfl),
      route.property.map faces (fun vertex => vertex) (Fin.castAdd lastCount) (fun _ => rfl)⟩
  let liftLast (vertex : Fin vertexCount) {first last : Fin lastCount}
      (route : {path : DualWalk lastFaces first last // CornerWalks.DualWalk.AtVertex vertex path}) :
      {path : DualWalk faces (Fin.natAdd firstCount first) (Fin.natAdd firstCount last) //
        CornerWalks.DualWalk.AtVertex vertex path} :=
    ⟨route.val.map faces (fun vertex => vertex) (Fin.natAdd firstCount) (fun _ => rfl),
      route.property.map faces (fun vertex => vertex) (Fin.natAdd firstCount) (fun _ => rfl)⟩
  let mixed (vertex : Fin vertexCount) (first : Fin firstCount) (last : Fin lastCount)
      (firstAt : CornerWalks.OrientedTriangle.ContainsVertex (firstFaces first) vertex)
      (lastAt : CornerWalks.OrientedTriangle.ContainsVertex (lastFaces last) vertex) :
      {path : DualWalk faces (Fin.castAdd lastCount first) (Fin.natAdd firstCount last) //
        CornerWalks.DualWalk.AtVertex vertex path} := by
    have mappedAt : CornerWalks.OrientedTriangle.ContainsVertex
        (VertexSewing.OrientedTriangle.map labels (original last)) vertex :=
      Eq.mp (congrArg (fun triangle : Stokes.OrientedTriangle vertexCount =>
        CornerWalks.OrientedTriangle.ContainsVertex triangle vertex) (lastRead last)) lastAt
    let selected := CornerWalks.OrientedTriangle.ContainsVertex.preimage labels (original last) vertex mappedAt
    let shared := seam selected.1
    let seamFace := shared.1
    let edge := shared.2.val
    have starts : edge.start = vertex := shared.2.property.1.trans selected.2.val
    have firstMember : edge ∈ (firstFaces seamFace).boundary := shared.2.property.2.1
    let owner : TriangleEdgeOwner (List.ofFn lastFaces) edge.reverse :=
      Eq.ndrec (motive := fun entries => TriangleEdgeOwner entries edge.reverse)
        (locate edge.reverse table shared.2.property.2.2) table_eq
    let host : Fin lastCount := ⟨owner.position.val, owner.position.isLt.trans_eq OfFn.Basic.length_ofFn⟩
    have hostRead := OfFn.Basic.getElem_ofFn lastFaces host owner.position.isLt
    have hostMember : edge.reverse ∈ (lastFaces host).boundary :=
      Eq.mp (congrArg (fun triangle : Stokes.OrientedTriangle vertexCount =>
        edge.reverse ∈ triangle.boundary) hostRead) owner.boundary_mem
    have seamAt := CornerWalks.OrientedTriangle.edge_contains firstMember (Or.inl starts.symm)
    have hostAt := CornerWalks.OrientedTriangle.edge_contains hostMember (Or.inr starts.symm)
    let crossing : DualWalk faces (Fin.castAdd lastCount seamFace) (Fin.natAdd firstCount host) :=
      .cons edge firstMember hostMember (.nil _)
    have crossingAt : CornerWalks.DualWalk.AtVertex vertex crossing := ⟨Or.inl starts.symm, trivial⟩
    let before := liftFirst vertex (firstConnection vertex first seamFace firstAt seamAt)
    let after := liftLast vertex (lastConnection vertex host last hostAt lastAt)
    exact ⟨before.val.append (crossing.append after.val),
      before.property.append (crossingAt.append after.property)⟩
  intro vertex first last
  refine addCasesDependent ?_ ?_ first
  · intro first
    refine addCasesDependent ?_ ?_ last
    · intro last firstAt lastAt
      exact liftFirst vertex (firstConnection vertex first last firstAt lastAt)
    · intro last firstAt lastAt
      exact mixed vertex first last firstAt lastAt
  · intro first
    refine addCasesDependent ?_ ?_ last
    · intro last firstAt lastAt
      let route := mixed vertex last first lastAt firstAt
      exact ⟨route.val.reverse, route.property.reverse⟩
    · intro last firstAt lastAt
      exact liftLast vertex (lastConnection vertex first last firstAt lastAt)

/-- The retained original face table, successful-trace preparation, and closed vertex-star connection.

The table is the same right block of the supplied closed mesh. The original
successful trace's supporting face and connection are saved beside the
combined connection, so consumers retain the actual preparation data.
-/
@[expose] def PreparedVertices (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (filled : InnerFilling polygon collar values)
    (closed : Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (2 * collar.count + (collar.count - 3 + 1))) : Type :=
  {table : List (Stokes.OrientedTriangle (2 * polygon.joinedReadings.length)) //
    table = List.ofFn (fun index : Fin (collar.count - 3 + 1) =>
      closed.faces (Fin.natAdd (2 * collar.count) index))} ×
    (Fin (collar.count - 3 + 1) × CornerWalks.VertexConnection filled.val.1.val.faces) ×
      CornerWalks.VertexConnection closed.faces

/-- Prepare the retained data connecting all incident faces in the same closed collar filling.

The supplied collar connection is consumed directly, and the original
successful trace is prepared once at the stored collar count. Its actual
supporting face and connection, together with the original right face
table, are returned beside the combined vertex-star connection. Mixed
queries recover their original label and locate its opposite side in
that same saved table without rebuilding either mesh or trace.
-/
@[noinline] def prepareVertices (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (values index)))
    (closed : Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (2 * collar.count + (collar.count - 3 + 1)))
    (closed_eq : closed = closeBoundary polygon collar values word_eq filled)
    (collarConnected : CornerWalks.VertexConnection collar.mesh.faces) :
    PreparedVertices polygon collar values filled closed := by
  let firstCount := 2 * collar.count
  let lastCount := collar.count - 3 + 1
  let doubled := 2 * collar.count
  let firstFaces := fun index : Fin firstCount => closed.faces (Fin.castAdd lastCount index)
  let lastFaces := fun index : Fin lastCount => closed.faces (Fin.natAdd firstCount index)
  let lastTable := List.ofFn lastFaces
  let matching := Eq.ndrec (motive := fun size => Data.Fin.Bijection (2 * size) firstCount)
    (Data.Fin.Bijection.identity firstCount) collar.count_eq
  have firstRead (index : Fin (2 * polygon.joinedReadings.length)) :
      firstFaces (matching.forward index) = collar.mesh.faces index := by
    change closed.faces (Fin.castAdd lastCount (matching.forward index)) = _
    rewrite [closed_eq, closeBoundary_left]
    apply congrArg collar.mesh.faces
    exact identity_cast_forward collar.count_eq index
  let innerVertex := Eq.ndrec (motive := fun count => Fin count → Fin (2 * count))
    (IndexedQuadrilaterals.innerIndex (count := collar.count)) collar.count_eq
  have innerVertexRead (index : Fin polygon.joinedReadings.length) :
      innerVertex index = IndexedQuadrilaterals.innerIndex index := innerIndex_cast collar.count_eq index
  have innerInjective : Function.Injective innerVertex := by
    intro first last same
    have original := (innerVertexRead first).symm.trans (same.trans (innerVertexRead last))
    have scalar := congrArg Fin.val original
    change polygon.joinedReadings.length + first.val = polygon.joinedReadings.length + last.val at scalar
    exact Fin.ext (Nat.add_left_cancel scalar)
  have lastRead (index : Fin lastCount) :
      lastFaces index = VertexSewing.OrientedTriangle.map IndexedQuadrilaterals.innerIndex
        (filled.val.1.val.faces index) := by
    change closed.faces (Fin.natAdd firstCount index) = _
    rewrite [closed_eq]
    exact closeBoundary_right polygon collar values word_eq filled index
  have lastMappedRead (index : Fin lastCount) :
      lastFaces index = VertexSewing.OrientedTriangle.map innerVertex (filled.val.1.val.faces index) := by
    apply (lastRead index).trans
    change (⟨IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces index).first,
      IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces index).second,
      IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces index).third⟩ :
        Stokes.OrientedTriangle (2 * polygon.joinedReadings.length)) =
      ⟨innerVertex (filled.val.1.val.faces index).first, innerVertex (filled.val.1.val.faces index).second,
        innerVertex (filled.val.1.val.faces index).third⟩
    rewrite [innerVertexRead _, innerVertexRead _, innerVertexRead _]
    rfl
  let firstConstruct : VertexConnectionMaps doubled doubled doubled firstCount :=
    @CornerWalks.VertexConnection.map doubled doubled doubled firstCount
  let firstMap : VertexConnectionMaps (2 * polygon.joinedReadings.length)
      (2 * polygon.joinedReadings.length) (2 * polygon.joinedReadings.length) firstCount :=
    Eq.ndrec (motive := fun count => VertexConnectionMaps (2 * count) (2 * count) (2 * count) firstCount)
      firstConstruct collar.count_eq
  let firstConnection : CornerWalks.VertexConnection firstFaces :=
    firstMap (faces := collar.mesh.faces) collarConnected firstFaces
      (fun vertex => vertex) matching firstRead (fun _ _ same => same)
  let traceConstruct : TraceVertexPreparations collar.count := @Ear.Filling.Trace.prepareVertices collar.count
  let retainedTrace : TraceVertexPreparations polygon.joinedReadings.length :=
    Eq.ndrec (motive := TraceVertexPreparations) traceConstruct collar.count_eq
  let tracePrepared : Fin lastCount × CornerWalks.VertexConnection filled.val.1.val.faces :=
    retainedTrace filled.val.2 embedded
  let lastConstruct : VertexConnectionMaps collar.count lastCount doubled lastCount :=
    @CornerWalks.VertexConnection.map collar.count lastCount doubled lastCount
  let lastMap : VertexConnectionMaps polygon.joinedReadings.length lastCount
      (2 * polygon.joinedReadings.length) lastCount :=
    Eq.ndrec (motive := fun count => VertexConnectionMaps count lastCount (2 * count) lastCount)
      lastConstruct collar.count_eq
  let lastConnection : CornerWalks.VertexConnection lastFaces :=
    lastMap (faces := filled.val.1.val.faces) tracePrepared.2 lastFaces innerVertex
      (Data.Fin.Bijection.identity lastCount) lastMappedRead innerInjective
  let findOwner := TriangleEdgeOwner.find (count := doubled)
  let locate := Eq.ndrec (motive := fun count =>
    (edge : Stokes.OrientedEdge count) → (triangles : List (Stokes.OrientedTriangle count)) →
      edge ∈ triangles.flatMap Stokes.OrientedTriangle.boundary → TriangleEdgeOwner triangles edge)
        findOwner (congrArg (fun count => 2 * count) collar.count_eq)
  let seam (vertex : Fin polygon.joinedReadings.length) : (first : Fin firstCount) ×
      {edge : Stokes.OrientedEdge (2 * polygon.joinedReadings.length) // edge.start = innerVertex vertex ∧
        edge ∈ (firstFaces first).boundary ∧
        edge.reverse ∈ lastTable.flatMap Stokes.OrientedTriangle.boundary} := by
    let originalFace := Code.encode vertex (1 : Fin 2)
    let seamFace := matching.forward originalFace
    let edge := (collar.mesh.faces originalFace).edge 1
    have starts : edge.start = innerVertex vertex :=
      (congrArg Stokes.OrientedEdge.start (IndexedQuadrilaterals.cyclic_inner_edge
        polygon.joinedReadings_pos collar.mesh collar.faces_eq vertex)).trans (innerVertexRead vertex).symm
    have firstMember : edge ∈ (firstFaces seamFace).boundary := by
      rewrite [firstRead originalFace]
      exact (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨1, rfl⟩
    have innerMember : edge ∈ innerBoundary polygon collar := by
      rewrite [innerBoundary_eq]
      exact OfFn.Basic.mem_ofFn.mpr ⟨vertex, rfl⟩
    have inwardMember : edge.reverse ∈ (inCollar polygon collar filled).boundary := by
      rewrite [inCollar_boundary_eq polygon collar values word_eq filled]
      exact Map.mem_map_of_mem ((Reverse.mem_reverse (innerBoundary polygon collar)).mpr innerMember)
    have occurrence : edge.reverse ∈ lastTable.flatMap Stokes.OrientedTriangle.boundary := by
      have originalOccurrence :
          edge.reverse ∈ Stokes.triangleEdgeOccurrences (inCollar polygon collar filled).faces :=
        (Stokes.EdgeReordering.mem_iff (inCollar polygon collar filled).incidence edge.reverse).mpr
          (Membership.mem_append.mpr (.inl inwardMember))
      have same := Stokes.triangleEdgeOccurrences_congr fun index =>
        (inCollar_faces polygon collar filled index).trans (lastRead index).symm
      exact Eq.mp (congrArg (fun entries => edge.reverse ∈ entries) same) originalOccurrence
    exact ⟨seamFace, ⟨edge, starts, firstMember, occurrence⟩⟩
  let blocksConstruct : VertexBlockConnections doubled collar.count firstCount lastCount :=
    @connectVertexBlocks doubled collar.count firstCount lastCount
  let connect : VertexBlockConnections (2 * polygon.joinedReadings.length)
      polygon.joinedReadings.length firstCount lastCount :=
    Eq.ndrec (motive := fun count => VertexBlockConnections (2 * count) count firstCount lastCount)
      blocksConstruct collar.count_eq
  exact ⟨⟨lastTable, rfl⟩, tracePrepared,
    connect closed.faces filled.val.1.val.faces innerVertex lastMappedRead
      firstConnection lastConnection lastTable rfl locate seam⟩

end ParameterPath.Polygon.Collar.InnerFilling

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
