module
public import Purelib.Integration.Energy.AffineTriangle

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Energy.Reserve
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants.Stage
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Reserve
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Signed reserve of an original native cap at its retained depth -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (neg_lt_neg_direct)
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
/-- A strict reserve for the original native cap charge pays the same ordered corner table. -/
public theorem prepare_cap_reserve_strict (primitives : caps.BranchPrimitives rows stage)
    (cornerBanks : caps.CornerBanks) (annular : caps.AnnularSecantBanks floor)
    (sampleStage : Nat) (later : annular.stage ≤ sampleStage) (row : Fin caps.counts.count)
    {support envelope : Box} (refines : support.Refines envelope) (reserve : Rational) :
    let hole := Fin.cast caps.counts.count_eq row
    let capAt := saved.2.2.get hole
    let physical := capAt.overlaps.cap
    let geometry := capAt.geometry
    let entry := primitives.get hole
    let values := preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage
    physical.box.StrictInterior support →
    physical.radius ≤ Box.Interior.strictBoxGap physical.box support →
    FaceQuery.CornerBank.capDepthReserve geometry entry.primitive.value envelope < reserve →
    -reserve <
      sumFin (fun face : Fin (rowTriangles fineRealized caps row).length =>
        let corners := values.get row face
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
          (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2))) := by
  intro hole capAt physical geometry entry values strict gap paid
  refine (neg_lt_neg_direct paid).trans_le ?_
  exact prepare_cap_reserve_lower_on_support primitives cornerBanks annular sampleStage later row refines strict gap

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
