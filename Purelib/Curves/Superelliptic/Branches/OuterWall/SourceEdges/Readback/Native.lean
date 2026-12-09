module

import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Readback
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.AtRow

public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
public import Purelib.Data.Fin.Cyclic.Successor

/-! # The actual native ordinary source selected by a mixed cap contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Geometry.Rational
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

/-- The original prefix embedding preserves and reflects both signed source corner positions. -/
private theorem attached_source_injective {original target sourceCount count : Nat}
    {source : Stokes.Triangulation original sourceCount} {vertex : Fin original → Fin target}
    {selected remaining : List (List (Stokes.OrientedEdge original))}
    {triangles : Fin count → List (Stokes.OrientedTriangle target)}
    (family : FamilyPreparation source vertex selected remaining count triangles)
    {first last : SourceEdge sourceCount} (same : family.attachSource first = family.attachSource last) :
    first = last := by
  let readFace (edge : SourceEdge family.attachment.triangles.length) := edge.source.val
  let readFirst (edge : SourceEdge family.attachment.triangles.length) := edge.first
  let readLast (edge : SourceEdge family.attachment.triangles.length) := edge.last
  have faceRead : first.source = last.source := Fin.ext (congrArg readFace same)
  have firstRead : first.first = last.first := congrArg readFirst same
  have lastRead : first.last = last.last := congrArg readLast same
  cases first
  cases last
  cases faceRead
  cases firstRead
  cases lastRead
  rfl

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

set_option cleanup.letToHave false in
/-- Recover the very same native host of an already retained mixed outer fan contact.

The ordinary prefix readback and the cap side of the same original
contact identify the source returned by the retained fan's host
decoder, including both signed corner indices.
-/
public theorem outerSourcesAt_nativeHost_eq
    (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates)
    (capFamily : Fin caps.counts.count)
    (index : let hole := Fin.cast caps.counts.count_eq capFamily
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)) :
    let family := attached.family
    let hole := Fin.cast caps.counts.count_eq capFamily
    let row := saved.2.2.get hole
    let cap := caps.get hole
    let host := row.outerFanHostSource cap index fan attached.assembly
    ∀ (sources : OuterSourcesAt fineRealized caps attached.assembly family capFamily index fan)
      (contact : SourceContact family.attachment.indexed.faces)
      (native : SourceEdge attached.assembly.count)
      (_included : family.attachSource native = contact.left)
      (_ordinary : contact.left.source.val < attached.assembly.count)
      (_order : contact.left.last = cyclicSuccessor (by decide) contact.left.first)
      (_right : contact.right = sources.1.val),
    native = host := by
  intro family hole row cap host sources contact native included ordinary order right
  have left := outerSourcesAt_ordinary_eq (saved := saved) (fine := fine) (caps := caps)
    attached coordinates capFamily index fan sources contact ordinary order right
  exact attached_source_injective family (included.trans (left.trans sources.2.property.1))

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
