module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.BudgetContact.Bound
import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.BudgetContact.Equality
import Purelib.Data.Fin.Cyclic.Successor

/-! # The budget at the located original mixed contact -/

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
/-- Read the allowance at the original host and fan located by this contact. -/
public theorem MixedOuterLocation.mismatch_le_of_fanBudget : LocatedMixedContactBound := by
  intro sheets DegreeShape curve neighborhoods higher original domains prepared realized start requested
    squareAt saved fine fineRealized caps attached coordinates contact located ordinary order
    ordinaryValues capValues target paid
  exact (located.outerFanMismatch_eq coordinates ordinary order ordinaryValues capValues).trans_le paid

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
