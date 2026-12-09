module

import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Contact
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.BudgetContact.Bound
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides.Swap
import Purelib.Data.Fin.Cyclic.Successor

/-! # Transfer the outer fan budget to every actual mixed attached contact -/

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

set_option cleanup.letToHave false in
/-- The exact outer fan allowances pay both original mixed contact orientations. -/
public theorem mixed_contact_mismatch_le : MixedContactBound := by
  intro sheets DegreeShape curve neighborhoods higher original domains prepared realized start requested
    squareAt saved fine fineRealized caps attached coordinates ordinaryValues capValues target paid
    family contact ordered mixed
  let values := family.cornerValues ordinaryValues capValues
  refine contact.mismatch_le_of_prefix_first attached.1.count values target ordered mixed ?_
  intro actual first last order
  let located := locateMixedOuterContact attached actual first last order
  let row := located.1
  let position := located.2.2.val.val
  exact MixedOuterLocation.mismatch_le_of_fanBudget coordinates located first order.1
    ordinaryValues capValues target
    (paid row position.1 position.2)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
