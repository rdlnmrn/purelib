module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries
import Purelib.Curves.Superelliptic.Branches.CollarFilling
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Product.Code
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes

/-! # The original reversed inner boundary word -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Data.List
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

namespace ParameterPath.Polygon.Collar.InnerQueries

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Polynomial.Dense.Gaussian

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Box} {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

/-- The retained inner word has an original bounded occurrence opposite each forward inner collar side.

The exact anchored boundary identity retains the original finite word.
Membership in that same word selects its original bounded source index;
injectivity of the existing inner-layer label map recovers both endpoints.
-/
theorem reversed_edge_occurs (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : InnerClearance polygon collar)
    (prepared : InnerQueries polygon collar clearance) (index : Fin polygon.joinedReadings.length) :
    ∃ selected : Fin (collar.count - 3 + 3),
      prepared.word polygon collar clearance selected = Successor.cyclicSuccessor polygon.joinedReadings_pos index ∧
        prepared.word polygon collar clearance
          (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) selected) = index := by
  let values := prepared.word polygon collar clearance
  let innerEdge := (collar.mesh.faces (Code.encode index (1 : Fin 2))).edge 1
  have innerMember : innerEdge ∈ innerBoundary polygon collar := by
    rewrite [innerBoundary_eq]
    exact OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
  have reverseMember : innerEdge.reverse ∈ (innerBoundary polygon collar).reverse.map Stokes.OrientedEdge.reverse :=
    Map.mem_map.mpr ⟨innerEdge, (Reverse.mem_reverse (innerBoundary polygon collar)).mpr innerMember, rfl⟩
  have mappedMember : innerEdge.reverse ∈ (Stokes.VertexWord.boundary values).map
      (VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex) :=
    Eq.mpr (congrArg (fun edges => innerEdge.reverse ∈ edges)
      (innerWord_boundary_eq polygon collar values (prepared.word_eq polygon collar clearance))) reverseMember
  obtain ⟨edge, edgeMember, mapped⟩ := Map.mem_map.mp mappedMember
  have originalMember : edge ∈ List.ofFn fun selected : Fin (collar.count - 3 + 3) =>
      (⟨values selected,
        values (Successor.cyclicSuccessor (Nat.zero_lt_succ (collar.count - 3 + 2)) selected)⟩ :
          Stokes.OrientedEdge polygon.joinedReadings.length) :=
    Eq.mp (congrArg (fun edges => edge ∈ edges)
      (Stokes.VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ (collar.count - 3 + 2)) values)) edgeMember
  obtain ⟨selected, selectedRead⟩ := OfFn.Basic.mem_ofFn.mp originalMember
  have embeddingInjective : Function.Injective
      (IndexedQuadrilaterals.innerIndex (count := polygon.joinedReadings.length)) := by
    intro first last same
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val same)
  have innerRead := IndexedQuadrilaterals.cyclic_inner_edge polygon.joinedReadings_pos
    collar.mesh collar.faces_eq index
  have mappedRead : VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex edge =
      VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex
        (⟨Successor.cyclicSuccessor polygon.joinedReadings_pos index, index⟩ :
          Stokes.OrientedEdge polygon.joinedReadings.length) :=
    mapped.trans (congrArg Stokes.OrientedEdge.reverse innerRead)
  have edgeRead := VertexSewing.OrientedEdge.map_injective IndexedQuadrilaterals.innerIndex
    embeddingInjective mappedRead
  have endpoints := selectedRead.trans edgeRead
  exact ⟨selected, congrArg Stokes.OrientedEdge.start endpoints, congrArg Stokes.OrientedEdge.finish endpoints⟩

end ParameterPath.Polygon.Collar.InnerQueries
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
