module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling
import Purelib.Topology.Mesh.DualWalks.Join
import Purelib.Geometry.Rational.Polygon.Ear.Filling.Connectivity
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.Vector.Basic
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Mesh.IndexedQuadrilaterals.Sewing
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Topology.Surface.Sewing.VertexSewing

/-!
# Dual connectivity of the original closed collar filling

The stored collar and successful inner trace connect their original face
blocks. One actual inner-side occurrence joins those blocks in the supplied
closed mesh, whose own face table remains the numerical owner throughout.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.DualWalks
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

/-- Transporting the source of a retained identity matching preserves its scalar indices. -/
theorem identity_cast_forward {count originalCount : Nat} (same : count = originalCount)
    (index : Fin (2 * originalCount)) :
    Fin.cast (congrArg (fun count => 2 * count) same)
      ((Eq.ndrec (motive := fun size => Data.Fin.Bijection (2 * size) (2 * count))
        (Data.Fin.Bijection.identity (2 * count)) same).forward index) = index := by
  cases same
  rfl

/-- Transporting the original inner-layer map preserves each original bounded label. -/
theorem innerIndex_cast {count originalCount : Nat} (same : count = originalCount)
    (index : Fin originalCount) :
    (Eq.ndrec (motive := fun size => Fin size → Fin (2 * size))
      (IndexedQuadrilaterals.innerIndex (count := count)) same) index =
        IndexedQuadrilaterals.innerIndex index := by
  cases same
  rfl

/-- The exact connection-construction interface of an original successful trace. -/
private def TraceConnections (count : Nat) : Type 2 :=
  {coordinates : Fin count → Canonical} → {budget : Nat} →
  {vertices : Data.Vector (Fin count) (budget + 3)} →
  {filled : Ear.Filling.Certificate coordinates vertices} →
    Ear.Filling.Trace coordinates vertices (some filled) → DualConnection filled.val.faces

/-- Connect the original face blocks of the same retained closed collar filling.

The original cyclic collar connection and successful filling trace are
transported to the supplied mesh's two indexed face blocks. The zero-index
inner collar side selects one original supporting filling face once; its
opposite occurrence joins the retained connections without rebuilding the
closed mesh or materializing another mapped filling. Every executable
vertex bound is specialized at the same retained collar count before its
original count identity transports the interface.
-/
def dualConnection (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (closed : Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (2 * collar.count + (collar.count - 3 + 1)))
    (closed_eq : closed = closeBoundary polygon collar values word_eq filled) :
    DualConnection closed.faces := by
  let firstFaces := fun index : Fin (2 * collar.count) =>
    closed.faces (Fin.castAdd (collar.count - 3 + 1) index)
  let lastFaces := fun index : Fin (collar.count - 3 + 1) =>
    closed.faces (Fin.natAdd (2 * collar.count) index)
  let matching := Eq.ndrec (motive := fun size => Data.Fin.Bijection (2 * size) (2 * collar.count))
    (Data.Fin.Bijection.identity (2 * collar.count)) collar.count_eq
  have firstRead (index : Fin (2 * polygon.joinedReadings.length)) :
      firstFaces (matching.forward index) = collar.mesh.faces index := by
    change closed.faces (Fin.castAdd (collar.count - 3 + 1) (matching.forward index)) = _
    rewrite [closed_eq, closeBoundary_left]
    apply congrArg collar.mesh.faces
    exact identity_cast_forward collar.count_eq index
  have lastRead (index : Fin (collar.count - 3 + 1)) :
      lastFaces index = VertexSewing.OrientedTriangle.map IndexedQuadrilaterals.innerIndex
        (filled.val.1.val.faces index) := by
    change closed.faces (Fin.natAdd (2 * collar.count) index) = _
    rewrite [closed_eq]
    exact closeBoundary_right polygon collar values word_eq filled index
  let construct := IndexedQuadrilaterals.cyclicDualConnection (count := collar.count)
  let original : DualConnection collar.mesh.faces :=
    (collar.count_eq ▸ construct) polygon.joinedReadings_pos collar.mesh collar.faces_eq
  let first := original.map firstFaces (fun vertex => vertex) matching firstRead
  let innerVertex := Eq.ndrec (motive := fun count => Fin count → Fin (2 * count))
    (IndexedQuadrilaterals.innerIndex (count := collar.count)) collar.count_eq
  have innerVertexRead (index : Fin polygon.joinedReadings.length) :
      innerVertex index = IndexedQuadrilaterals.innerIndex index :=
    innerIndex_cast collar.count_eq index
  have lastMappedRead (index : Fin (collar.count - 3 + 1)) :
      lastFaces index = VertexSewing.OrientedTriangle.map innerVertex (filled.val.1.val.faces index) := by
    apply (lastRead index).trans
    change (⟨IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces index).first,
      IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces index).second,
      IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces index).third⟩ :
        Stokes.OrientedTriangle (2 * polygon.joinedReadings.length)) =
      ⟨innerVertex (filled.val.1.val.faces index).first,
        innerVertex (filled.val.1.val.faces index).second, innerVertex (filled.val.1.val.faces index).third⟩
    rewrite [innerVertexRead _, innerVertexRead _, innerVertexRead _]
    rfl
  let traceConstruct : TraceConnections collar.count := @Ear.Filling.Trace.dualConnection collar.count
  let traceConnection := (Eq.ndrec (motive := TraceConnections) traceConstruct collar.count_eq) filled.val.2
  let last := traceConnection.map lastFaces innerVertex
    (Data.Fin.Bijection.identity (collar.count - 3 + 1)) lastMappedRead
  let zero : Fin polygon.joinedReadings.length := ⟨0, polygon.joinedReadings_pos⟩
  let originalFace := Code.encode zero (1 : Fin 2)
  let firstIndex := matching.forward originalFace
  let edge := (collar.mesh.faces originalFace).edge 1
  have firstMember : edge ∈ (firstFaces firstIndex).boundary := by
    rewrite [firstRead originalFace]
    exact (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨1, rfl⟩
  have innerMember : edge ∈ innerBoundary polygon collar := by
    rewrite [innerBoundary_eq]
    exact OfFn.Basic.mem_ofFn.mpr ⟨zero, rfl⟩
  have inwardMember : edge.reverse ∈ (inCollar polygon collar filled).boundary := by
    rewrite [inCollar_boundary_eq polygon collar values word_eq filled]
    exact Map.mem_map_of_mem ((Reverse.mem_reverse (innerBoundary polygon collar)).mpr innerMember)
  have occurrence : edge.reverse ∈ (List.ofFn lastFaces).flatMap Stokes.OrientedTriangle.boundary := by
    have originalOccurrence : edge.reverse ∈ Stokes.triangleEdgeOccurrences (inCollar polygon collar filled).faces :=
      (Stokes.EdgeReordering.mem_iff (inCollar polygon collar filled).incidence edge.reverse).mpr
        (Membership.mem_append.mpr (.inl inwardMember))
    have same := Stokes.triangleEdgeOccurrences_congr fun index =>
      (inCollar_faces polygon collar filled index).trans (lastRead index).symm
    exact Eq.mp (congrArg (fun entries => edge.reverse ∈ entries) same) originalOccurrence
  let findOwner := TriangleEdgeOwner.find (count := 2 * collar.count)
  let owner := (Eq.ndrec (motive := fun count =>
    (edge : Stokes.OrientedEdge count) → (triangles : List (Stokes.OrientedTriangle count)) →
      edge ∈ triangles.flatMap Stokes.OrientedTriangle.boundary → TriangleEdgeOwner triangles edge)
        findOwner (congrArg (fun count => 2 * count) collar.count_eq))
      edge.reverse (List.ofFn lastFaces) occurrence
  let lastIndex : Fin (collar.count - 3 + 1) :=
    ⟨owner.position.val, owner.position.isLt.trans_eq OfFn.Basic.length_ofFn⟩
  have hostRead := OfFn.Basic.getElem_ofFn lastFaces lastIndex owner.position.isLt
  have lastMember : edge.reverse ∈ (lastFaces lastIndex).boundary :=
    Eq.mp (congrArg (fun triangle : Stokes.OrientedTriangle (2 * polygon.joinedReadings.length) =>
      edge.reverse ∈ triangle.boundary) hostRead) owner.boundary_mem
  exact DualConnection.join closed.faces first last firstIndex lastIndex edge firstMember lastMember

end ParameterPath.Polygon.Collar.InnerFilling

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
