module

import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Contact
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Location
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Location.Host

/-! # Locate the original cap fan and retain the matching native ordinary source -/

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

set_option cleanup.letToHave false in
/-- The ordinary occurrence of this original mixed contact is the decoded fan's exact host.

The retained native row, cap edge and outer-side location keep both ordered
source occurrences. The actual cut contact supplies the two embeddings
and their opposite native orientation.
-/
public theorem locatedOuterContact_host_eq
    (attached : AttachmentPreparation fineRealized caps) (coordinates : fine.2.val.Coordinates)
    (ordinary : SourceEdge attached.assembly.count) (capFamily : Fin caps.counts.count)
    (capEdge : SourceEdge (rowTriangles fineRealized caps capFamily).length)
    (located : caps.OuterSideLocation capFamily capEdge.source capEdge.first) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    let hole := Fin.cast caps.counts.count_eq capFamily
    let row := saved.2.2.get hole
    let cap := caps.get hole
    ∀ (contact : SourceContact family.attachment.indexed.faces)
      (_left : family.attachSource ordinary = contact.left)
      (_right : FamilyPreparation.embedSource family (.inr ⟨capFamily, capEdge⟩) = contact.right)
      (_ordinaryOrder : ordinary.last = cyclicSuccessor (by decide) ordinary.first)
      (_capOrder : capEdge.last = cyclicSuccessor (by decide) capEdge.first),
      ordinary = row.outerFanHostSource cap located.val.1 located.val.2 attached.assembly := by
  intro family hole row cap contact left right ordinaryOrder capOrder
  let opposite := outerContact_native_opposite attached ordinary capFamily capEdge contact left right
    ordinaryOrder capOrder
  exact locatedOuterSide_host_eq attached coordinates ordinary capFamily capEdge.source capEdge.first
    ordinaryOrder opposite located

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
