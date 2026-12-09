module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Realization
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation
public import Purelib.Curves.Superelliptic.Branches.Attachment.Coordinates.Query
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Fin.Family

/-! Prepare and read retained queries of attached collar faces. -/

section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Mesh
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

public section

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}

/-- Every actual saved annular fan uses its three original global labels and exact stored parameter triangle.

Retained ordinary vertices and polygon embeddedness are read internally
from the same fine package and saved G. The supplied query is the actual
original AnnularQuery value; no geometric matching certificate is added.
-/
theorem annular_fan_vertex_parameters
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length)
    : AnnularQuery.FanVertexParameters (saved.2.2.get hole).geometry (caps.get hole) := by
  let G := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let polygon := G.polygon
  have embedded : polygon.Embedded := by
    let property (separated : ParameterPath.Separation (saved.2.2.get hole).overlaps requested) : Prop :=
      ∀ candidate : ParameterPath.Polygon separated.path, candidate.Embedded
    have original : property G.separation := fun candidate => G.separation.embedded candidate
    exact (Eq.mp (congrArg property G.separation_eq) original) polygon
  exact AnnularQuery.fan_vertex_parameters G cap fine.2.property.1 embedded

/-- The unchanged actual saved annular row face keeps its three global labels and original second parameter triangle. -/
theorem annular_second_vertex_parameters
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length)
    : AnnularQuery.SecondVertexParameters (saved.2.2.get hole).geometry (caps.get hole) := by
  let G := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let polygon := G.polygon
  have embedded : polygon.Embedded := by
    let property (separated : ParameterPath.Separation (saved.2.2.get hole).overlaps requested) : Prop :=
      ∀ candidate : ParameterPath.Polygon separated.path, candidate.Embedded
    have original : property G.separation := fun candidate => G.separation.embedded candidate
    exact (Eq.mp (congrArg property G.separation_eq) original) polygon
  exact AnnularQuery.second_vertex_parameters G cap fine.2.property.1 embedded

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end

section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Mesh
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

public section

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}

/-- Prepare every actual final face by its same saved ordinary or cap occurrence.

The ordinary per-leaf banks and complete cap caches are actual supplied
values. Exactly one original family decode precedes the branch. The
ordinary branch retains its constant point coordinate and output; the
cap branch retains its original strip coordinate or inner Cap.Point.
-/
def prepareFace
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (family : BoundaryCaps.Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (index : Fin family.attachment.triangles.length) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    FaceQuery fineRealized caps coordinates assembly family index outer inner outerUnit innerUnit :=
  let sourceCount := assembly.count
  let capCount := caps.counts.count
  let position := BoundaryCaps.Attachment.FamilyPreparation.decode sourceCount capCount family index
  let query : QueryAt fineRealized caps coordinates assembly family position outer inner outerUnit innerUnit :=
    Sum.rec (α := Fin assembly.count) (β := Fin.Family.Coordinate caps.counts.count family.sizes)
      (motive := fun actual =>
      QueryAt fineRealized caps coordinates assembly family actual outer inner outerUnit innerUnit)
      (fun (original : Fin assembly.count) =>
        ⟨PuncturedFaces.CellMeshes.Refinement.Coordinates.prepareFace fine.2.val coordinates assembly original
          outer inner outerUnit innerUnit⟩)
      (fun (capPosition : Fin.Family.Coordinate caps.counts.count family.sizes) =>
        let hole := Fin.cast caps.counts.count_eq capPosition.1
        let row := saved.2.2.get hole
        Collar.SeparatedBalancedPreparation.prepareFace row.geometry (caps.get hole)
          (Fin.cast (family.size_eq capPosition.1) capPosition.2) outer inner outerUnit innerUnit) position
  ⟨⟨position, rfl⟩, query⟩

/-- The retained query position reads exactly that same original final Indexed face.

Occurrence indices are retained even when two triangles have equal
vertex readings. This identity changes no stored final face vector and
is independent of the programs produced by either query branch.
-/
theorem face_query_eq
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (family : BoundaryCaps.Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (index : Fin family.attachment.triangles.length) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
    (query : FaceQuery fineRealized caps coordinates assembly family index outer inner outerUnit innerUnit) :
    family.attachment.indexed.faces index =
      Sum.elim (α := Fin assembly.count)
        (β := Fin.Family.Coordinate caps.counts.count family.sizes)
        (γ := Stokes.OrientedTriangle (fineRealized.vertices.count + caps.counts.total))
        (fun (original : Fin assembly.count) => VertexSewing.OrientedTriangle.map (Fin.castAdd caps.counts.total)
          (assembly.triangulation.faces original))
        (fun (capPosition : Fin.Family.Coordinate caps.counts.count family.sizes) =>
          (rowIndexed fineRealized caps capPosition.1).faces
          (Fin.cast (family.size_eq capPosition.1) capPosition.2)) query.1.val := by
  let read : Sum (Fin assembly.count) (Fin.Family.Coordinate caps.counts.count family.sizes) →
      Stokes.OrientedTriangle (fineRealized.vertices.count + caps.counts.total) :=
    Sum.elim (α := Fin assembly.count)
      (β := Fin.Family.Coordinate caps.counts.count family.sizes)
      (γ := Stokes.OrientedTriangle (fineRealized.vertices.count + caps.counts.total))
      (fun (original : Fin assembly.count) => VertexSewing.OrientedTriangle.map (Fin.castAdd caps.counts.total)
        (assembly.triangulation.faces original))
      (fun (capPosition : Fin.Family.Coordinate caps.counts.count family.sizes) =>
        (rowIndexed fineRealized caps capPosition.1).faces
        (Fin.cast (family.size_eq capPosition.1) capPosition.2))
  exact (BoundaryCaps.Attachment.FamilyPreparation.face_decode assembly.count caps.counts.count family
    (rowIndexed fineRealized caps) index).trans (congrArg read query.1.property.symm)

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
