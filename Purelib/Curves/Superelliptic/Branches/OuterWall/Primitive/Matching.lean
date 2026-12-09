module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Contact.Equation
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.AtRow
import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Readback
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges
import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Preparation
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.MixedLocation

/-! # Compare an actual located mixed contact with its original fan and host -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Gaussian.Norm.Basic (normSq)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

/-- The retained signed outer pair reads the mismatch in its original two primitive tables. -/
private theorem mismatch_of_outer_sources {original target ordinaryCount rowCount : Nat}
    {source : Stokes.Triangulation original ordinaryCount} {vertex : Fin original → Fin target}
    {selected remaining : List (List (Stokes.OrientedEdge original))}
    {triangles : Fin rowCount → List (Stokes.OrientedTriangle target)}
    (family : FamilyPreparation source vertex selected remaining rowCount triangles)
    (ordinary : Fin ordinaryCount → PrimitiveValues 3)
    (caps : (row : Fin rowCount) → Fin (triangles row).length → PrimitiveValues 3)
    (row : Fin rowCount) (face : Fin (triangles row).length) (host : SourceEdge ordinaryCount)
    (sources : family.OuterSources row face host) (contact : SourceContact family.attachment.indexed.faces)
    (left : contact.left = sources.2.val) (right : contact.right = sources.1.val) :
    contact.mismatch (family.cornerValues ordinary caps) =
      normSq (host.increment ordinary + (SourceEdge.mk face 0 1).increment (caps row)) :=
  family.mixed_mismatch ordinary caps contact host row ⟨face, 0, 1⟩
    (left.trans sources.2.property.1).symm (right.trans sources.1.property.1).symm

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
/-- Read the mixed mismatch on the actual ordinary host and annular outer side.

The attached corner bank selects its original ordinary and cap tables.
The saved source pair identifies the actual positive ordinary occurrence
once its retained cap occurrence meets the selected outer fan.
-/
public theorem outerSourcesAt_mismatch (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates)
    (capFamily : Fin caps.counts.count)
    (index : let hole := Fin.cast caps.counts.count_eq capFamily
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1))
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (capValues : (row : Fin caps.counts.count) → Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3) :
    let family := attached.family
    ∀ (sources : OuterSourcesAt fineRealized caps attached.assembly family capFamily index fan)
      (contact : SourceContact family.attachment.indexed.faces)
      (_ordinary : contact.left.source.val < attached.assembly.count)
      (_order : contact.left.last = cyclicSuccessor (by decide) contact.left.first)
      (_right : contact.right = sources.1.val),
      OuterFanMismatchAt attached capFamily index fan ordinaryValues capValues contact := by
  intro family sources contact ordinary order right
  let hole := Fin.cast caps.counts.count_eq capFamily
  let row := saved.2.2.get hole
  let cap := caps.get hole
  let host := row.outerFanHostSource cap index fan attached.assembly
  let face : Fin (rowTriangles fineRealized caps capFamily).length := cap.annularIndex index fan.castSucc
  let selected : family.OuterSources capFamily face host := sources
  have left : contact.left = selected.2.val :=
    outerSourcesAt_ordinary_eq (saved := saved) (fine := fine) (caps := caps)
      attached coordinates capFamily index fan sources contact ordinary order right
  exact mismatch_of_outer_sources family ordinaryValues capValues capFamily face host selected contact left right

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Gaussian.Norm.Basic (normSq)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon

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
/-- At fixed native fan indices, the original cap-side identity determines the mixed mismatch. -/
public theorem outerSourcesAt_mismatch_of_right (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates)
    (capFamily : Fin caps.counts.count)
    (index : let hole := Fin.cast caps.counts.count_eq capFamily
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1))
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (capValues : (row : Fin caps.counts.count) → Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3) :
    let family := attached.family
    let cap := caps.get (Fin.cast caps.counts.count_eq capFamily)
    ∀ (contact : SourceContact family.attachment.indexed.faces)
      (_ordinary : contact.left.source.val < attached.assembly.count)
      (_order : contact.left.last = cyclicSuccessor (by decide) contact.left.first)
      (_right : contact.right = family.capOuterSource capFamily (cap.annularIndex index fan.castSucc)),
      OuterFanMismatchAt attached capFamily index fan ordinaryValues capValues contact := by
  intro family cap contact ordinary order right
  let sources := prepareOuterSourcesAt fineRealized caps attached.assembly family capFamily index fan
  exact outerSourcesAt_mismatch attached coordinates capFamily index fan ordinaryValues capValues
    sources contact ordinary order (right.trans sources.1.property.1.symm)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end

section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

set_option cleanup.letToHave false in
/-- A located mixed contact reads exactly the original ordinary and fan increments.

The locator is tied to the actual attached contact. Its saved row and fan
choose the original ordinary host, with the same face index and ordered
corners in the two supplied primitive tables.
-/
public theorem MixedOuterLocation.mismatch_eq
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps saved fine fineRealized}
    {attached : AttachmentPreparation fineRealized caps}
    (coordinates : fine.2.val.Coordinates)
    {contact : SourceContact attached.family.attachment.indexed.faces}
    (located : MixedOuterLocation attached contact)
    (ordinary : contact.left.source.val < attached.assembly.count)
    (order : contact.left.last = cyclicSuccessor (by decide) contact.left.first)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (capValues : (row : Fin caps.counts.count) → Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3) :
    let position := located.2.2.val.val
    OuterFanMismatchAt attached located.1 position.1 position.2 ordinaryValues capValues contact := by
  intro position
  exact outerSourcesAt_mismatch_of_right attached coordinates located.1 position.1 position.2
    ordinaryValues capValues contact ordinary order (MixedOuterLocation.right_eq_capSource located)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
