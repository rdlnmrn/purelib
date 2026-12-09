module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.MixedLocation
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan

/-! # The retained branch-cap point at its original opposite mixed junction -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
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

namespace MixedOuterLocation

variable {attached : AttachmentPreparation fineRealized caps}
  {contact : SourceContact attached.family.attachment.indexed.faces}

set_option cleanup.letToHave false in
/-- Prepare this original mixed contact's cap query on its own positive outer side.

The supplied clock is on the native cap side. For an ordinary-side
clock on this same contact, reversal uses one minus that clock.
-/
public def prepareLocatedCapPoint
    (located : @MixedOuterLocation sheets DegreeShape curve neighborhoods higher original domains prepared realized
      start requested squareAt saved fine fineRealized caps attached contact)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) (zero : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1) :
    let hole := Fin.cast caps.counts.count_eq located.1
    let row := saved.2.2.get hole
    let cap := caps.get hole
    let location := located.2.2.val.val
    @AnnularQuery.OuterFanPoint sheets DegreeShape curve neighborhoods higher original domains
      prepared.faces prepared.frames prepared.edges prepared.cells prepared.refined
      realized.sewn.1 saved.1 hole realized.sewn.2 realized.vertices realized.identified (saved.2.1.get hole)
      row.continuations row.lift row.packet.1 fine.1 fine.2.val
      fineRealized.sewn.1 fineRealized.sewn.2 fineRealized.vertices row.packet.2 start requested
      (squareAt hole) row.overlaps fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total
      caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) row.geometry
      (caps.counts.size_eq hole).symm cap location.1 location.2 time unit zero :=
  let hole := Fin.cast caps.counts.count_eq located.1
  let row := saved.2.2.get hole
  let cap := caps.get hole
  let location := located.2.2.val.val
  @AnnularQuery.prepareOuterFan sheets DegreeShape curve neighborhoods higher original domains
    prepared.faces prepared.frames prepared.edges prepared.cells prepared.refined
    realized.sewn.1 saved.1 hole realized.sewn.2 realized.vertices realized.identified (saved.2.1.get hole)
    row.continuations row.lift row.packet.1 fine.1 fine.2.val
    fineRealized.sewn.1 fineRealized.sewn.2 fineRealized.vertices row.packet.2 start requested
    (squareAt hole) row.overlaps fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total
    caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) row.geometry
    (caps.counts.size_eq hole).symm cap location.1 location.2 time unit zero

end MixedOuterLocation
end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
