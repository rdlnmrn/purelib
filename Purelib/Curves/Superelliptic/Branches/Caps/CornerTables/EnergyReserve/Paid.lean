module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyReserve.Strict
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants
public import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants.Stage
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyReservePaid.Installation
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Rational.Box.Refinement

/-! # Signed reserve of an original native cap at its retained depth -/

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

set_option cleanup.letToHave false in
/-- The installed original branch cap row exceeds the negative reserve already paid at its retained depth. -/
public theorem prepare_cap_row_energy_reserved
    (envelope : Fin prepared.faces.holes.length → Box) (reserve : Fin prepared.faces.holes.length → Rational)
    (installed : {primitives : caps.BranchPrimitives rows stage // PaysReserves primitives envelope reserve})
    (cornerBanks : caps.CornerBanks) (annular : caps.AnnularSecantBanks floor)
    (sampleStage : Nat) (later : annular.stage ≤ sampleStage) (row : Fin caps.counts.count)
    (support : ∀ hole,
      let cap := (saved.2.2.get hole).overlaps.cap
      cap.box.StrictInterior (envelope hole) ∧ cap.radius ≤ Box.Interior.strictBoxGap cap.box (envelope hole)) :
    let hole := Fin.cast caps.counts.count_eq row
    let values := preparePrimitiveCornerTablesAt caps installed.val cornerBanks sampleStage
    show Prop from -reserve hole <
      sumFin (fun face : Fin (rowTriangles fineRealized caps row).length => cornerEnergy (values.get row face)) := by
  intro hole values
  let shell := envelope hole
  have boundary := support hole
  exact prepare_cap_reserve_strict installed.val cornerBanks annular sampleStage later row
    (support := shell) (envelope := shell) (Box.refines_refl shell) (reserve hole)
    boundary.1 boundary.2 (installed.property hole)

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
