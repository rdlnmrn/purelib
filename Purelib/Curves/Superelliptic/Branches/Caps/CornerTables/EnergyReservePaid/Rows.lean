module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants
public import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants.Stage

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyReserve.Paid
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyReservePaid.Installation
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy

/-! # Retained row reserves of the actual native cap tables -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables

open Collar.SeparatedBalancedPreparation (FaceQuery)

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
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage floor : Nat}

/-- The same original native corner table pays the supplied loss in every signed cap row. -/
@[expose] public def RowsPaid (tables : caps.PrimitiveCornerTables)
    (loss : Fin caps.counts.count → Rational) : Prop :=
  ∀ row, -loss row ≤ sumFin (fun face => cornerEnergy (tables.get row face))

set_option cleanup.letToHave false in
/-- The corner tables of the original reserved cap bank pay the native loss on every retained row. -/
public theorem prepare_rows_paid
    (envelope : Fin prepared.faces.holes.length → Box) (reserve : Fin prepared.faces.holes.length → Rational)
    (installed : {primitives : caps.BranchPrimitives rows stage // PaysReserves primitives envelope reserve})
    (cornerBanks : caps.CornerBanks) (annular : caps.AnnularSecantBanks floor)
    (sampleStage : Nat) (later : annular.stage ≤ sampleStage)
    (support : ∀ hole,
      let cap := (saved.2.2.get hole).overlaps.cap
      cap.box.StrictInterior (envelope hole) ∧ cap.radius ≤ Box.Interior.strictBoxGap cap.box (envelope hole)) :
    let loss (row : Fin caps.counts.count) := reserve (Fin.cast caps.counts.count_eq row)
    (preparePrimitiveCornerTablesAt caps installed.val cornerBanks sampleStage).RowsPaid loss := by
  intro loss row
  exact (prepare_cap_row_energy_reserved envelope reserve installed cornerBanks annular sampleStage later row
    support).le

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
