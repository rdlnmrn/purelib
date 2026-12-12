module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.ContactsCap.Staged
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutBound.Restaging
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Pay an attached cap contact at its materialized staged corner table -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_pos quarterRadius_scale_mono)
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

namespace LiftedMeshes.VertexPreparation.Collars

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}

namespace Caps

open Collar.SeparatedBalancedPreparation (FaceQuery)

variable {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {modelStage stage : Nat}

namespace PrimitiveCornerTables

variable {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- Pay a finite attached contact from the exact staged ordinary and cap corner tables. -/
@[expose] public def StagedContactBound
    : Prop :=
  ∀ (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates)
    {retained : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Fraction.Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat}
    {models : Coordinates.LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      coordinates inverse current ordinaryStart}
    {internal : coordinates.InternalContacts}
    {exterior : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates retained}
    (unit : Coordinates.OrdinarySeamRequest (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine.2.val) (sewing := fineRealized.sewn.2) (coordinates := coordinates) (retained := retained)
      (sources := inverse) rows models internal exterior 1)
    {paid : Coordinates.LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      models (quarterRadius 1 stage)}
    (ordinary : Coordinates.LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      rows models paid.stage)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1)
    {primitives : caps.BranchPrimitives rows modelStage} {corners : caps.CornerBanks}
    (payments : PrimitiveRowPayments (caps := caps) (stage := modelStage) primitives corners (quarterRadius 1 stage))
    (floor : Nat) (tables : caps.PrimitiveCornerTables)
    (read : tables = payments.prepareCornerTables floor)
    {scale : Fraction.Rational} (ordinaryLe : unit.scale ≤ scale) (capLe : 1 ≤ scale),
    let family := attached.family
    let ordinaryValues := Coordinates.LeafPrimitives.cornerValues (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (models := models) ordinary attached.assembly
    let values := family.cornerValues ordinaryValues (fun row face => tables.get row face)
    ∀ (contact : SourceContact family.attachment.indexed.triangulation.faces),
      contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
        contact.right.last = cyclicSuccessor (by decide) contact.right.first →
      ((contact.left.source.val < attached.assembly.count ∧ attached.assembly.count ≤ contact.right.source.val) ∨
        (contact.right.source.val < attached.assembly.count ∧ attached.assembly.count ≤ contact.left.source.val) →
        contact.mismatch values ≤ quarterRadius scale stage) →
      contact.mismatch values ≤ quarterRadius scale stage

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
