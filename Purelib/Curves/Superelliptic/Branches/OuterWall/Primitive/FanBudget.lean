module

import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBounds.Observation
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.CornerBounds.ErrorTerm
import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Increment
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Prepared ordinary and cap corner tables at the original exterior fan -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Polynomial
open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace LiftedMeshes.VertexPreparation.Collars.Caps

set_option cleanup.letToHave false in
/-- The common-stage fan and native host increments satisfy the exact local pullback bound.

The branch and ordinary tables are constructed from the original retained
primitives. The directed fan and host read the same two increment
magnitudes used by the attached mixed contact.
-/
public theorem prepared_fan_mismatch_le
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
    let values := preparePrimitiveCornerTablesAt caps branch corners sampleStage
    let entry := branch.get hole
    let queries := (corners.get hole).queries geometry cap
    let outer := cap.subdivisionTail
    let fanEntry := BoundaryCurve.OuterSubdivision.fanEntry geometry.polygon
      geometry.collar cap.stages.interior outer.indexed index fan
    let host := fanEntry.hostSource outer.spatial outer.words attached.assembly
    let native : SourceEdge (rowTriangles fineRealized caps capFamily).length :=
      ⟨cap.annularIndex index fan.castSucc, 0, 1⟩
    normSq (host.increment (primitives.cornerValues attached.assembly) + native.increment (values.get capFamily)) ≤
      AnnularQuery.outerLeafCornerPullbackError geometry cap index fan entry.model entry.primitive
        primitives queries zeroUnit oneUnit sampleStage pointStage := by
  intro hole row geometry cap values entry queries outer fanEntry host native
  let hostValue := host.increment (primitives.cornerValues attached.assembly)
  let observed := FaceQuery.cornerValuesAt geometry cap entry.primitive queries sampleStage
  let capValue := native.increment observed
  have capRead : native.increment (values.get capFamily) = capValue :=
    PrimitiveCornerTables.prepare_increment_at caps branch corners sampleStage capFamily native
  have reading : normSq (hostValue + native.increment (values.get capFamily)) = normSq (capValue + hostValue) :=
    (congrArg (fun value => normSq (hostValue + value)) capRead).trans
      (congrArg normSq (Canonical.add_comm hostValue capValue))
  have bound := AnnularQuery.outer_leaf_corner_error_at geometry cap index fan entry.model entry.primitive
    (coordinates := coordinates) (sources := inverse) (models := models) (paid := paid) primitives
    attached.assembly queries ordered zeroUnit oneUnit sampleStage pointStage later
  exact reading.trans_le bound

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
