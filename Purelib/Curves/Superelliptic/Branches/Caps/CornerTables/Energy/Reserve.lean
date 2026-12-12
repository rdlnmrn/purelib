module
public import Purelib.Integration.Energy.AffineTriangle

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants.Observation
public import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants.Stage
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Reserve
import Purelib.Algebra.FiniteSum.Fin

/-! # Signed reserve of an original native cap at its retained depth -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Energy
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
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
/-- The original native corner table pays the whole-cap loss at its retained depth.

The actual cap and its corner bank are selected by the same bounded
hole. The requests certify the common sample stage for every fan
interval. Both cap regions use the original native face and corner order.
The local path depth pays the charge fixed by the retained direction fold.
-/
public theorem prepare_cap_reserve_lower_on_support (primitives : caps.BranchPrimitives rows stage)
    (cornerBanks : caps.CornerBanks) (annular : caps.AnnularSecantBanks floor)
    (sampleStage : Nat) (later : annular.stage ≤ sampleStage) (row : Fin caps.counts.count)
    {support envelope : Box} (refines : support.Refines envelope) :
    let hole := Fin.cast caps.counts.count_eq row
    let capAt := saved.2.2.get hole
    let physical := capAt.overlaps.cap
    let geometry := capAt.geometry
    let entry := primitives.get hole
    let values := preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage
    physical.box.StrictInterior support →
    physical.radius ≤ Box.Interior.strictBoxGap physical.box support →
    -FaceQuery.CornerBank.capDepthReserve geometry entry.primitive.value envelope ≤
      sumFin (fun face : Fin (rowTriangles fineRealized caps row).length =>
        let corners := values.get row face
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
          (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2))) := by
  intro hole capAt physical geometry entry values strict gap
  let cap := caps.get hole
  let bank := cornerBanks.get hole
  let localAnnular := annular.1.get hole
  let observed := FaceQuery.CornerBank.queries geometry cap bank
  let energy (corners : PrimitiveValues 3) :=
    AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
      (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2))
  have paidStage := (annular.cap_stage_le hole).trans later
  have paid := FaceQuery.CornerBank.cap_primitive_energy_lower_of_mixed_depth
    geometry cap bank (model := entry.model) entry.primitive strict gap refines
    (fun row fan => (localAnnular.1.get row).1.get fan) sampleStage
    (fun row fan => (localAnnular.2.property.2 row fan).trans paidStage)
  have original (face : Fin (rowTriangles fineRealized caps row).length) :
      energy (values.get row face) =
        energy (FaceQuery.cornerValuesAt geometry cap (model := entry.model) entry.primitive
          observed sampleStage face) :=
    congrArg energy (prepare_get_at caps primitives cornerBanks sampleStage row face)
  exact paid.trans_eq (sumFin_congr original).symm

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
