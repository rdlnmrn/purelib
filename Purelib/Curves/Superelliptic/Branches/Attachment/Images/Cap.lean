module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Images.Readback
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Images

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open
  Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing
open Purelib.Topology.Surface.Boundary.BoundaryCaps

/-! Final attachment images read the same saved ordinary or cap query at
its original decoded family occurrence. Both branches retain their own
base and curve programs; no ordinary or cap producer is replayed. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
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

namespace FaceQuery

/-- Retain the same saved cap query at an equal original cap-face index and its image readback. -/
private def cap_at
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (row : Fin caps.counts.count) (native : Fin (family.sizes row.val))
    (originalIndex : Fin (caps.get (Fin.cast caps.counts.count_eq row)).triangles.length)
    (same : Fin.cast (family.size_eq row) native = originalIndex)
    (outer inner : Fraction.Rational) (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
    (query : FaceQuery fineRealized caps coordinates assembly family
      (Attachment.FamilyPreparation.capIndex assembly.count caps.counts.count family row native)
      outer inner outerUnit innerUnit) :
    { actual : Collar.SeparatedBalancedPreparation.FaceQuery
        (saved.2.2.get (Fin.cast caps.counts.count_eq row)).geometry
        (caps.get (Fin.cast caps.counts.count_eq row)) originalIndex outer inner outerUnit innerUnit //
      image fineRealized caps coordinates assembly family query =
        Collar.SeparatedBalancedPreparation.FaceQuery.image
          (saved.2.2.get (Fin.cast caps.counts.count_eq row)).geometry
          (caps.get (Fin.cast caps.counts.count_eq row)) actual } := by
  let hole := Fin.cast caps.counts.count_eq row
  let G := (saved.2.2.get hole).geometry
  let retained := caps.get hole
  let selected := cap fineRealized caps coordinates assembly family row native
    outer inner outerUnit innerUnit query
  let actual := Eq.mp (congrArg
    (fun index => Collar.SeparatedBalancedPreparation.FaceQuery G retained index
      outer inner outerUnit innerUnit) same) selected
  refine ⟨actual, ?_⟩
  exact ((cap_image fineRealized caps coordinates assembly family row native
    outer inner outerUnit innerUnit query).trans
      (QueryAt.image_inr fineRealized caps coordinates assembly family selected)).trans
        (Collar.SeparatedBalancedPreparation.FaceQuery.image_cast G retained same selected).symm

/-- Retain the same saved cap query at its supplied original index without a caller cast proof. -/
def cap_at_index
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (row : Fin caps.counts.count)
    (originalIndex : Fin (caps.get (Fin.cast caps.counts.count_eq row)).triangles.length)
    (outer inner : Fraction.Rational) (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
    (query : FaceQuery fineRealized caps coordinates assembly family
      (Attachment.FamilyPreparation.capIndex assembly.count caps.counts.count family row
        (Fin.cast (family.size_eq row).symm originalIndex)) outer inner outerUnit innerUnit) :
    { actual : Collar.SeparatedBalancedPreparation.FaceQuery
        (saved.2.2.get (Fin.cast caps.counts.count_eq row)).geometry
        (caps.get (Fin.cast caps.counts.count_eq row)) originalIndex outer inner outerUnit innerUnit //
      image fineRealized caps coordinates assembly family query =
        Collar.SeparatedBalancedPreparation.FaceQuery.image
          (saved.2.2.get (Fin.cast caps.counts.count_eq row)).geometry
          (caps.get (Fin.cast caps.counts.count_eq row)) actual } :=
  cap_at fineRealized caps coordinates assembly family row
    (Fin.cast (family.size_eq row).symm originalIndex) originalIndex
    (Fin.cast_cast (family.size_eq row).symm (family.size_eq row) (i := originalIndex))
    outer inner outerUnit innerUnit query

end FaceQuery

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
