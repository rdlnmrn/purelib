module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Increment
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContacts
import Purelib.Data.Gaussian.Norm.Basic

/-! # Signed cap contacts in the prepared and attached primitive corner banks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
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
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

namespace PrimitiveCornerTables

set_option cleanup.letToHave false in
/-- A prepared cap table preserves the mismatch of both native signed sides at the supplied stage. -/
public theorem prepare_contact_mismatch_at (caps : Caps saved fine fineRealized)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (sampleStage : Nat) (row : Fin caps.counts.count)
    (contact : SourceContact (rowIndexed fineRealized caps row).faces) :
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let entry := primitives.get hole
    let queries := (cornerBanks.get hole).queries geometry cap
    let savedValues := (preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage).get row
    contact.mismatch savedValues =
      contact.mismatch (FaceQuery.cornerValuesAt geometry cap (model := entry.model)
        entry.primitive queries sampleStage) := by
  have left := prepare_increment_at caps primitives cornerBanks sampleStage row contact.left
  have right := prepare_increment_at caps primitives cornerBanks sampleStage row contact.right
  exact congrArg normSq (congrArg₂ (fun left right : Canonical => left + right) left right)

variable {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- An attached cap contact reads the same native signed mismatch from the original stationary queries.

Both included sources stay in their original cap, while the attached
corner bank may also read the supplied values at its ordinary faces.
-/
public theorem attached_contact_mismatch_at (attached : AttachmentPreparation fineRealized caps)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (sampleStage : Nat) (row : Fin caps.counts.count)
    (contact : SourceContact (rowIndexed fineRealized caps row).faces) :
    let family : FamilyPreparation attached.assembly.triangulation (Fin.castAdd caps.counts.total)
      _ _ caps.counts.count (rowTriangles fineRealized caps) := attached.family
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let entry := primitives.get hole
    let queries := (cornerBanks.get hole).queries geometry cap
    let included := family.embedCapContact (rowIndexed fineRealized caps) row contact
    let values := preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage
    included.mismatch (family.cornerValues ordinaryValues fun row face => values.get row face) =
      contact.mismatch (FaceQuery.cornerValuesAt geometry cap (model := entry.model)
        entry.primitive queries sampleStage) := by
  intro family hole geometry cap entry queries included values
  let capValues := fun row face => values.get row face
  have includedRead := family.embedCapContact_mismatch (rowIndexed fineRealized caps) row
    ordinaryValues capValues contact
  exact includedRead.trans (prepare_contact_mismatch_at caps primitives cornerBanks sampleStage row contact)

end PrimitiveCornerTables
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
