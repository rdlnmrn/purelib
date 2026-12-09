module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.MixedLocation.Host
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Equality

/-! # Check the exact ordinary source at an original mixed cap junction -/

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
/-- Check the original ordinary clock source against this same located cap fan.

The result retains the actual fan host and checks its full original
directed face and corner occurrence. A mismatched source supplies
the exact inequality of those two occurrences.
-/
public def checkNativeHost
    (located : @MixedOuterLocation sheets DegreeShape curve neighborhoods higher original domains prepared realized
      start requested squareAt saved fine fineRealized caps attached contact)
    (ordinary : SourceEdge attached.assembly.count) :
    (host : {source : SourceEdge attached.assembly.count // source = located.nativeOrdinarySource}) ×
      Decidable (ordinary = host.val) :=
  let host := located.nativeOrdinarySource
  ⟨⟨host, rfl⟩, SourceEdge.decideSame ordinary host⟩

end MixedOuterLocation
end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
