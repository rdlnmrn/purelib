module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Energy.Reserve
public import Purelib.Curves.Superelliptic.Branches.Collars.Paid.Primitives.Installation
public import Purelib.Curves.Superelliptic.Branches.Collars.Paid
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

/-! # Strict reserves for the native cells of the original selected caps -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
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
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}
  {paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index}

set_option cleanup.letToHave false in
/-- The original native cap primitive pays the charge at the depth chosen for that same primitive. -/
public theorem installed_charge_lt_reserve
    (bank : PaidBranchPrimitives paid rows stage)
    (source : (index : Fin curve.polynomial.natDegree) → Cap neighborhoods index)
    (reserve : Fin curve.polynomial.natDegree → Rational)
    (retained : EnergyCollars realized paid start requested
      (fun branch => bank.slope (source branch).box branch) reserve)
    {fine : retained.val.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps retained.val fine fineRealized) (hole : Fin prepared.faces.holes.length) :
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    let capAt := retained.val.2.2.get hole
    let primitives := bank.install caps (fun hole => (retained.property hole).1)
    let value := (primitives.get hole).primitive.value
    FaceQuery.CornerBank.capDepthReserve capAt.geometry value (source branch).box < reserve branch := by
  intro branch capAt primitives value
  let envelope := (source branch).box
  have slopeRead := bank.install_slope caps (fun hole => (retained.property hole).1) hole envelope
  have chargeRead : FaceQuery.CornerBank.capDepthReserve capAt.geometry value envelope =
      capAt.energyCharge (bank.slope envelope branch) :=
    congrArg capAt.energyCharge slopeRead
  exact chargeRead.trans_lt (retained.property hole).2

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
