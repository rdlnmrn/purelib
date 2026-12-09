module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Location
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Read the original outer fan of a retained mixed cut contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The two original native sides of a retained mixed contact meet with reversed orientation. -/
public theorem outerContact_native_opposite (attached : AttachmentPreparation fineRealized caps)
    (ordinary : SourceEdge attached.assembly.count) (capFamily : Fin caps.counts.count)
    (capEdge : SourceEdge (rowTriangles fineRealized caps capFamily).length) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    ∀ (contact : SourceContact family.attachment.indexed.faces)
      (_left : family.attachSource ordinary = contact.left)
      (_right : FamilyPreparation.embedSource family (.inr ⟨capFamily, capEdge⟩) = contact.right)
      (_ordinaryOrder : ordinary.last = cyclicSuccessor (by decide) ordinary.first)
      (_capOrder : capEdge.last = cyclicSuccessor (by decide) capEdge.first),
      let lift := (Fin.castAdd caps.counts.total :
        Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total))
      VertexSewing.OrientedEdge.map lift
        ((attached.assembly.triangulation.faces ordinary.source).edge ordinary.first).reverse =
        ((rowIndexed fineRealized caps capFamily).triangulation.faces capEdge.source).edge capEdge.first := by
  intro family contact left right ordinaryOrder capOrder lift
  let rows := rowIndexed fineRealized caps
  let capSource : FamilyPreparation.NativeSource family := .inr ⟨capFamily, capEdge⟩
  have projected := FamilyPreparation.projectNative_contact family rows contact (.inl ordinary) capSource left right
  have nativeLeft := SourceEdge.project_eq_edge ordinary (faces := attached.assembly.triangulation.faces) ordinaryOrder
  have nativeRight := SourceEdge.project_eq_edge capEdge
    (faces := (rows capFamily).triangulation.faces) capOrder
  let lower := (attached.assembly.triangulation.faces ordinary.source).edge ordinary.first
  have leftRead := congrArg (fun edge => (VertexSewing.OrientedEdge.map lift edge).reverse) nativeLeft
  exact (VertexSewing.OrientedEdge.map_reverse lift lower).trans
    (leftRead.symm.trans (projected.symm.trans nativeRight))

/-- Locate the outer fan at an original cut contact from its decoded ordinary and cap occurrences.

The occurrence equalities retain both native corners. The location gives
the original annular face and the native zero-to-one side.
-/
public def locateOuterContact (attached : AttachmentPreparation fineRealized caps)
    (ordinary : SourceEdge attached.assembly.count) (capFamily : Fin caps.counts.count)
    (capEdge : SourceEdge (rowTriangles fineRealized caps capFamily).length) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    ∀ (contact : SourceContact family.attachment.indexed.faces)
      (_left : family.attachSource ordinary = contact.left)
      (_right : FamilyPreparation.embedSource family (.inr ⟨capFamily, capEdge⟩) = contact.right)
      (_ordinaryOrder : ordinary.last = cyclicSuccessor (by decide) ordinary.first)
      (_capOrder : capEdge.last = cyclicSuccessor (by decide) capEdge.first),
      caps.OuterSideLocation capFamily capEdge.source capEdge.first := by
  intro family contact left right ordinaryOrder capOrder
  have opposite := outerContact_native_opposite attached ordinary capFamily capEdge contact left right
    ordinaryOrder capOrder
  exact locateOuterSide attached ordinary.source ordinary.first capFamily capEdge.source capEdge.first opposite

/-- Re-embed the located cap edge on the same annular face and its directed outside side.

The native cyclic corner relation supplies the last corner. Re-embedding
therefore preserves the complete attached source, including both corners.
-/
public theorem locatedOuterSide_capSource (attached : AttachmentPreparation fineRealized caps)
    (capFamily : Fin caps.counts.count) (capEdge : SourceEdge (rowTriangles fineRealized caps capFamily).length)
    (located : caps.OuterSideLocation capFamily capEdge.source capEdge.first)
    (capOrder : capEdge.last = cyclicSuccessor (by decide) capEdge.first) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    let cap := caps.get (Fin.cast caps.counts.count_eq capFamily)
    let nativeFace := cap.annularIndex located.val.1 located.val.2.castSucc
    FamilyPreparation.embedSource family (.inr ⟨capFamily, capEdge⟩) =
      family.capOuterSource capFamily nativeFace := by
  intro family cap nativeFace
  exact family.embedSource_capOuterSource capFamily capEdge nativeFace
    located.property.1 located.property.2 capOrder

/-- The same attached cap side determines the positive ordinary source of a mixed contact.

The two ordinary occurrences lie in the original prefix. Their opposite
projection against the same cap occurrence and the native incidence
determine their original face and both corner positions.
-/
public theorem outerContact_ordinary_eq (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    let faces := family.attachment.indexed.faces
    ∀ (actual selected : SourceContact faces),
      actual.left.source.val < attached.assembly.count → selected.left.source.val < attached.assembly.count →
      actual.left.last = cyclicSuccessor (by decide) actual.left.first →
      selected.left.last = cyclicSuccessor (by decide) selected.left.first →
      actual.right = selected.right → actual.left = selected.left := by
  intro family faces actual selected actualOrd selectedOrd actualCyclic selectedCyclic capRead
  let project (edge : SourceEdge family.attachment.triangles.length) := edge.project faces
  have reverseRead := actual.opposite.symm.trans ((congrArg project capRead).trans selected.opposite)
  have ordinaryRead := (Stokes.OrientedEdge.reverse_reverse (project actual.left)).symm.trans
    ((congrArg Stokes.OrientedEdge.reverse reverseRead).trans
      (Stokes.OrientedEdge.reverse_reverse (project selected.left)))
  exact SourceEdge.eq_of_native_project actual.left selected.left actualCyclic selectedCyclic
    (ordinary_face_edge_injective attached coordinates actual.left.source selected.left.source
      actual.left.first selected.left.first actualOrd selectedOrd) ordinaryRead

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
