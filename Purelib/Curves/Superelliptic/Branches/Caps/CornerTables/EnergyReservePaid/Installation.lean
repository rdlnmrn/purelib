module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.EnergyReservePaid.Charge
public import Purelib.Curves.Superelliptic.Branches.Caps.Primitives
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Reserve
public import Purelib.Curves.Superelliptic.Branches.Collars.Paid.Primitives.Source
public import Purelib.Curves.Superelliptic.Branches.Collars.Paid

/-! # Install native branch primitives with their paid collar reserves -/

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

/-- The original installed native primitives pay the named reserve at each retained collar depth. -/
@[expose] public def PaysReserves
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps saved fine fineRealized}
    (primitives : caps.BranchPrimitives rows stage)
    (envelope : Fin prepared.faces.holes.length → Box)
    (reserve : Fin prepared.faces.holes.length → Rational) : Prop :=
  ∀ hole, FaceQuery.CornerBank.capDepthReserve (saved.2.2.get hole).geometry
    (primitives.get hole).primitive.value (envelope hole) < reserve hole

set_option cleanup.letToHave false in
/-- Install the original stored primitives with the already paid reserve on each actual cap.

The row index reads the same original branch and accepted physical cap.
The executable bank stores the transported original primitives once.
-/
public def installReserved
    (bank : PaidBranchPrimitives paid rows stage)
    (source : (index : Fin curve.polynomial.natDegree) → Cap neighborhoods index)
    (reserve : Fin curve.polynomial.natDegree → Rational)
    (retained : EnergyCollars realized paid start requested
      (fun branch => bank.slope (source branch).box branch) reserve)
    {fine : retained.val.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps retained.val fine fineRealized) :
    let branch (hole : Fin prepared.faces.holes.length) := (prepared.faces.holes[hole.val]'hole.isLt).index
    {primitives : caps.BranchPrimitives rows stage //
      PaysReserves primitives (fun hole => (source (branch hole)).box) (fun hole => reserve (branch hole))} :=
  let primitives := bank.install caps (fun hole => (retained.property hole).1)
  ⟨primitives, fun hole => installed_charge_lt_reserve bank source reserve retained caps hole⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
