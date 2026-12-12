module

import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.FanBudget
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBounds.ErrorTerm
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Transfer the actual prepared pullback allowance to the original mixed fan budget -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Polynomial
open Purelib.Data
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace LiftedMeshes.VertexPreparation.Collars.Caps

set_option cleanup.letToHave false in
/-- The local pullback allowance proves the mixed fan budget in the actual prepared tables.

The saved branch primitive and its corner bank use the given observation
stage. The ordinary increment uses the original leaf primitives and host.
-/
public theorem prepared_outerFan_budget
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {saved : realized.Collars start requested} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps saved fine fineRealized}
    (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates)
    (capFamily : Fin caps.counts.count)
    (index : let hole := Fin.cast caps.counts.count_eq capFamily
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1))
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {branchStage : Nat} (branch : caps.BranchPrimitives rows branchStage) (corners : caps.CornerBanks)
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinarySeed : Nat} {models : Coordinates.LeafModels coordinates inverse current ordinarySeed}
    {tolerance : Rational} {paid : Coordinates.LeafRefinements
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance}
    (primitives : Coordinates.LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      rows models paid.stage)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1)
    (zeroUnit : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1)
    (sampleStage pointStage : Nat) (later : branchStage ≤ pointStage) :
    let hole := Fin.cast caps.counts.count_eq capFamily
    let row := saved.2.2.get hole
    let geometry := row.geometry
    let cap := caps.get hole
    let entry := branch.get hole
    let queries := (corners.get hole).queries geometry cap
    let error := AnnularQuery.outerLeafCornerPullbackError geometry cap index fan entry.model entry.primitive
      primitives queries zeroUnit oneUnit sampleStage pointStage
    let values := preparePrimitiveCornerTablesAt caps branch corners sampleStage
    ∀ (target : Rational), error ≤ target →
      OuterFanBudget attached (primitives.cornerValues attached.assembly)
        (fun row face => values.get row face) capFamily index fan target := by
  intro hole row geometry cap entry queries error values target errorPaid
  exact Purelib.Data.Rat.Fraction.Order.Basic.le_trans _ error target
    (prepared_fan_mismatch_le attached coordinates capFamily index fan branch corners
      (paid := paid) primitives ordered zeroUnit oneUnit sampleStage pointStage later) errorPaid

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
