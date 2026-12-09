module

public import Purelib.RootIsolation.Power.Mesh.Exterior.Words
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
public import Purelib.Data.Vector.Dependent
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Membership

/-! Actual saved exterior edges locate their triangle hosts in the same
retained mesh. The materialized dependent bank stores the original edge
and original TriangleEdgeOwner together, using an explicit cached count. -/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveBoundary (TriangleEdgeOwner)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {bank : EdgeBank mesh}

namespace Exterior

/-- Every actual saved exterior edge occurs in the same retained triangle list.

The original exterior incidence is read through the mesh's original face
readback. The resulting membership retains the actual triangle spine,
without materializing another face table or selecting a new host.
-/
theorem edge_mem_triangles (exterior : Exterior bank) (edge : OrientedEdge mesh.vertices.count)
    (member : edge ∈ exterior.edges) : edge ∈ mesh.triangles.flatMap OrientedTriangle.boundary := by
  have incident : edge ∈ triangleEdgeOccurrences mesh.triangulation.faces :=
    (EdgeReordering.mem_iff exterior.incidence edge).mpr (Membership.mem_append.mpr (.inl member))
  have table : List.ofFn mesh.triangulation.faces = mesh.triangles :=
    (OfFn.Basic.ofFn_congr mesh.faces_eq).trans (OfFn.Basic.ofFn_getElem mesh.triangles)
  have same : triangleEdgeOccurrences mesh.triangulation.faces =
      mesh.triangles.flatMap OrientedTriangle.boundary :=
    congrArg (fun triangles : List (OrientedTriangle mesh.vertices.count) =>
      triangles.flatMap OrientedTriangle.boundary) table
  exact Eq.mp (congrArg (fun edges => edge ∈ edges) same) incident

namespace LiftedWord

/-- The retained indexed word has exactly the length of its same coordinate word. -/
theorem length {exterior : Exterior bank} {keys : List PreparedBoxBoundary.Edge}
    {sheet : Fin degree.value} (word : LiftedWord exterior keys sheet) : word.edges.length = keys.length :=
  (Map.length_map (fun edge => (mesh.vertices.coordinate edge.start, mesh.vertices.coordinate edge.finish))
    word.edges).symm.trans (congrArg List.length word.coordinates)

/-- A cached edge and its original actual triangle owner with a directed-side readback.

The cached edge remains a value beside its original owner, so reading the
selected edge does not repeat its old word lookup. The owner retains both
bounded corner indices, the original triangle position and all its
incidence certificates; the additional equation reads its directed side.
-/
@[expose] def HostEntry (original : Mesh budget) (edge : OrientedEdge original.vertices.count) : Type :=
  (cached : {actual : OrientedEdge original.vertices.count // actual = edge}) ×
    {owner : TriangleEdgeOwner original.triangles cached.val //
      (original.triangles[owner.position.val]'owner.position.isLt).edge owner.first = cached.val}

namespace HostEntry

/-- Read the same cached indexed edge. -/
@[expose] def edge {original : Mesh budget} {expected : OrientedEdge original.vertices.count}
    (entry : HostEntry original expected) : OrientedEdge original.vertices.count := entry.1.val

/-- The cached edge is the identical original edge at its retained word position. -/
theorem edge_eq {original : Mesh budget} {expected : OrientedEdge original.vertices.count}
    (entry : HostEntry original expected) : entry.edge = expected := entry.1.property

/-- Read the same saved original triangle owner without repeating its finder. -/
@[expose] def owner {original : Mesh budget} {expected : OrientedEdge original.vertices.count}
    (entry : HostEntry original expected) : TriangleEdgeOwner original.triangles entry.edge := entry.2.val

/-- The saved directed triangle side is the same actual cached edge. -/
theorem side {original : Mesh budget} {expected : OrientedEdge original.vertices.count}
    (entry : HostEntry original expected) :
    (original.triangles[entry.owner.position.val]'entry.owner.position.isLt).edge entry.owner.first = entry.edge :=
  entry.2.property

/-- The original mesh face at the saved host position reads the same cached directed edge. -/
theorem face_side {original : Mesh budget} {expected : OrientedEdge original.vertices.count}
    (entry : HostEntry original expected) :
    (original.triangulation.faces entry.owner.position).edge entry.owner.first = entry.edge :=
  (congrArg (fun triangle => triangle.edge entry.owner.first) (original.faces_eq entry.owner.position)).trans entry.side

end HostEntry

/-- Original triangle hosts indexed by the same cached edge-word extent.

Every stored row retains its actual edge value and same original finder
result. The explicit count seeds the complete dependent vector family;
its equality supplies only the original bounded word readbacks.
-/
@[expose] def HostRows (original : Mesh budget) {originalBank : EdgeBank original}
    {exterior : Exterior originalBank} {keys : List PreparedBoxBoundary.Edge}
    {sheet : Fin degree.value} (word : LiftedWord exterior keys sheet)
    (count : Nat) (count_eq : count = word.edges.length) : Type 1 :=
  DependentVector fun index : Fin count =>
    HostEntry original (word.edges[index.val]'(count_eq ▸ index.isLt))

/-- A materialized host bank retaining its same numerical count and original edge word.

The count is an actual saved value. Bounded queries read it directly,
then retrieve the stored original edge and triangle owner without taking
the word length or replaying any subdivision, location or sheet lift.
-/
@[expose] def HostPreparation (original : Mesh budget) {originalBank : EdgeBank original}
    {exterior : Exterior originalBank} {keys : List PreparedBoxBoundary.Edge}
    {sheet : Fin degree.value} (word : LiftedWord exterior keys sheet) : Type 1 :=
  (count : {value : Nat // value = word.edges.length}) × HostRows original word count.val count.property

/-- The complete original finder callable at one actual bounded vertex carrier. -/
private def Finder (vertexCount : Nat) : Type :=
  (edge : OrientedEdge vertexCount) → (triangles : List (OrientedTriangle vertexCount)) →
    edge ∈ triangles.flatMap OrientedTriangle.boundary → TriangleEdgeOwner triangles edge

/-- Transporting the complete original finder preserves its selected value at every same input. -/
private theorem finder_eq (vertexCount actualCount : Nat) (same : vertexCount = actualCount)
    (edge : OrientedEdge actualCount) (triangles : List (OrientedTriangle actualCount))
    (member : edge ∈ triangles.flatMap OrientedTriangle.boundary) :
    (Eq.ndrec (motive := Finder) (@TriangleEdgeOwner.find vertexCount) same) edge triangles member =
      TriangleEdgeOwner.find edge triangles member := by
  cases same
  rfl

/-- Locate and retain one original triangle host for each already saved indexed edge.

The actual mesh, lifted word and cached counts are supplied as values.
The complete original finder is specialized once at the retained vertex
count. Its callback reads the saved edge and triangle lists and invokes
that original finder once per entry. Original exterior incidence derives
all membership certificates internally. Neither locateWord nor
liftEntries is rerun, and no coarse host is recast.
-/
def prepareHosts (original : Mesh budget) {originalBank : EdgeBank original}
    {exterior : Exterior originalBank} {keys : List PreparedBoxBoundary.Edge}
    {sheet : Fin degree.value} (word : LiftedWord exterior keys sheet)
    (vertexCount : Nat) (vertexCount_eq : vertexCount = original.vertices.count)
    (count : Nat) (count_eq : count = word.edges.length) : HostPreparation original word :=
  let edges := word.edges
  let triangles := original.triangles
  let find : Finder original.vertices.count :=
    Eq.ndrec (motive := Finder) (@TriangleEdgeOwner.find vertexCount) vertexCount_eq
  let build := fun index : Fin count =>
    let selected := edges[index.val]'(count_eq ▸ index.isLt)
    have member : selected ∈ exterior.edges := word.edge_mem selected (List.getElem_mem (count_eq ▸ index.isLt))
    have incident : selected ∈ triangles.flatMap OrientedTriangle.boundary :=
      exterior.edge_mem_triangles selected member
    let owner := find selected triangles incident
    have exactFind : owner = TriangleEdgeOwner.find selected triangles incident :=
      finder_eq vertexCount original.vertices.count vertexCount_eq selected triangles incident
    have side : (triangles[owner.position.val]'owner.position.isLt).edge owner.first = selected :=
      Eq.mpr (congrArg (fun saved : TriangleEdgeOwner triangles selected =>
        (triangles[saved.position.val]'saved.position.isLt).edge saved.first = selected) exactFind)
        (TriangleEdgeOwner.find_edge selected triangles incident)
    (⟨⟨selected, rfl⟩, owner, side⟩ : HostEntry original selected)
  let rows := DependentVector.ofFn (size := count) build
  ⟨⟨count, count_eq⟩, rows⟩

namespace HostPreparation

/-- Read the retained numerical extent without computing the edge-word length. -/
@[expose] def count {original : Mesh budget} {originalBank : EdgeBank original}
    {exterior : Exterior originalBank} {keys : List PreparedBoxBoundary.Edge}
    {sheet : Fin degree.value} {word : LiftedWord exterior keys sheet}
    (prepared : HostPreparation original word) : Nat := prepared.1.val

/-- The stored extent is exactly the same original lifted word's length. -/
theorem count_eq {original : Mesh budget} {originalBank : EdgeBank original}
    {exterior : Exterior originalBank} {keys : List PreparedBoxBoundary.Edge}
    {sheet : Fin degree.value} {word : LiftedWord exterior keys sheet}
    (prepared : HostPreparation original word) : prepared.count = word.edges.length := prepared.1.property

/-- Read one saved actual edge and original triangle owner at its same bounded word position. -/
@[expose] def get {original : Mesh budget} {originalBank : EdgeBank original}
    {exterior : Exterior originalBank} {keys : List PreparedBoxBoundary.Edge}
    {sheet : Fin degree.value} {word : LiftedWord exterior keys sheet}
    (prepared : HostPreparation original word) (index : Fin prepared.count) :
    HostEntry original (word.edges[index.val]'(prepared.count_eq ▸ index.isLt)) := prepared.2.get index

/-- The retrieved actual edge is precisely the edge at its original saved lifted-word position. -/
theorem get_edge {original : Mesh budget} {originalBank : EdgeBank original}
    {exterior : Exterior originalBank} {keys : List PreparedBoxBoundary.Edge}
    {sheet : Fin degree.value} {word : LiftedWord exterior keys sheet}
    (prepared : HostPreparation original word) (index : Fin prepared.count) :
    (prepared.get index).edge = word.edges[index.val]'(prepared.count_eq ▸ index.isLt) :=
  (prepared.get index).edge_eq

/-- The saved original mesh face and directed side read exactly the same original fine edge occurrence. -/
theorem get_side {original : Mesh budget} {originalBank : EdgeBank original}
    {exterior : Exterior originalBank} {keys : List PreparedBoxBoundary.Edge}
    {sheet : Fin degree.value} {word : LiftedWord exterior keys sheet}
    (prepared : HostPreparation original word) (index : Fin prepared.count) :
    (original.triangulation.faces (prepared.get index).owner.position).edge (prepared.get index).owner.first =
      word.edges[index.val]'(prepared.count_eq ▸ index.isLt) :=
  (prepared.get index).face_side.trans (prepared.get_edge index)

/-- The original finder retains both bounded corner readbacks of the same saved fine edge. -/
theorem get_endpoints {original : Mesh budget} {originalBank : EdgeBank original}
    {exterior : Exterior originalBank} {keys : List PreparedBoxBoundary.Edge}
    {sheet : Fin degree.value} {word : LiftedWord exterior keys sheet}
    (prepared : HostPreparation original word) (index : Fin prepared.count) :
    SewnPrimitiveFaces.corner
      (original.triangles[(prepared.get index).owner.position.val]'(prepared.get index).owner.position.isLt)
        (prepared.get index).owner.first = (prepared.get index).edge.start ∧
    SewnPrimitiveFaces.corner
      (original.triangles[(prepared.get index).owner.position.val]'(prepared.get index).owner.position.isLt)
        (prepared.get index).owner.last = (prepared.get index).edge.finish :=
  ⟨(prepared.get index).owner.start_eq, (prepared.get index).owner.finish_eq⟩

end HostPreparation

end LiftedWord

end Exterior

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
