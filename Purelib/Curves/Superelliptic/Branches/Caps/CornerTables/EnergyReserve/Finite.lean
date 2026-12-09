module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyReservePaid.Rows

/-! # Signed reserve of the actual finite cap attachment -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- The attached finite energy retains the ordinary floor less the actual reserved branch-cap charges.

The cap loss is read once per original native row. The attached family
uses the same table, so the formula preserves its actual ordered
primitive values throughout the ordinary and cap parts.
-/
public theorem attached_energy_lower_of_paid_rows
    (attached : AttachmentPreparation fineRealized caps)
    (ordinary : Fin attached.assembly.count → PrimitiveValues 3)
    (tables : caps.PrimitiveCornerTables) (loss : Fin caps.counts.count → Rational)
    (capPaid : tables.RowsPaid loss)
    (ordinaryFloor : Rational) (ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinary face))) :
    let family := attached.family
    let capValues := fun row face => tables.get row face
    show Prop from ordinaryFloor - sumFin loss ≤
      sumFin (fun face => cornerEnergy (family.cornerValues ordinary capValues face)) := by
  intro family capValues
  exact family.cornerEnergy_lower_of_row_losses ordinary capValues ordinaryFloor loss ordinaryPaid capPaid

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
