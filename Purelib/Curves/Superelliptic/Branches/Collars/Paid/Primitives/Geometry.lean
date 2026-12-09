module

public import Purelib.Curves.Superelliptic.Branches.Collars.Paid.Primitives.Source
import Purelib.Curves.Superelliptic.Branches.Collars.Paid.Refinement
public import Purelib.Curves.Superelliptic.Branches.Collars.Paid
public import Purelib.Curves.Superelliptic.Branches.Collars.Refinement

/-! # Original selected Model geometry with its paid branch primitive reserve -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

set_option cleanup.letToHave false in
/-- Prepare the original selected collar geometry with reserves paid from the actual branch primitives.

The given models are already retained on the selected centers. Each
primitive is prepared once before the local depth request, and its
original source envelope supplies its slope. The returned geometry uses
that same selected collar bank through the existing common Model depth.
-/
public def prepareModelCollarsAtPrimitiveReserves (domains : ChartDomains original)
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation) (atLeastTwo : 2 ≤ sheets)
    (paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index)
    (models : DependentVector fun index => rows.BranchPolynomial (paid index).cap.center.coordinate stage)
    (source : (index : Fin curve.polynomial.natDegree) → Cap neighborhoods index)
    (start : Nat) (requested : Rational) (positive : 0 < requested) (current modelStart : Nat)
    (reserve : Fin curve.polynomial.natDegree → Rational) (reservePositive : ∀ branch, 0 < reserve branch) :
    (bank : PaidBranchPrimitives paid rows stage) ×
    (saved : EnergyCollars realized paid start requested
      (fun branch => bank.slope (source branch).box branch) reserve) ×
    (scalars : ModelScalars prepared) × ModelGeometry saved.val scalars current modelStart :=
  let bank := PaidBranchPrimitives.prepare (paid := paid) models
  let geometry := prepareModelCollarsAtCapsForEnergy domains prepared realized atLeastTwo paid
    start requested positive current modelStart (fun branch => bank.slope (source branch).box branch)
    reserve (fun branch => bank.slope_nonneg (source branch).box branch) reservePositive
  ⟨bank, geometry⟩

set_option cleanup.letToHave false in
/-- Prepare the original selected branch caps and leaf Models at a common paid extra refinement.

The original branch primitives pay their own collar depths. The
additional depth is paid by the same fine owner before caps, leaf
coordinates and Models are constructed.
-/
public def prepareModelCollarsAtPrimitiveReservesAtLeast (domains : ChartDomains original)
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation) (atLeastTwo : 2 ≤ sheets)
    (paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index)
    (models : DependentVector fun index => rows.BranchPolynomial (paid index).cap.center.coordinate stage)
    (source : (index : Fin curve.polynomial.natDegree) → Cap neighborhoods index)
    (start : Nat) (requested : Rational) (positive : 0 < requested) (current modelStart : Nat)
    (minimum : Nat) (reserve : Fin curve.polynomial.natDegree → Rational)
    (reservePositive : ∀ branch, 0 < reserve branch) :
    (bank : PaidBranchPrimitives paid rows stage) ×
    (saved : EnergyCollars realized paid start requested
      (fun branch => bank.slope (source branch).box branch) reserve) ×
    (scalars : ModelScalars prepared) ×
      {geometry : ModelGeometry saved.val scalars current modelStart // minimum ≤ geometry.1.val.1} :=
  let bank := PaidBranchPrimitives.prepare (paid := paid) models
  let saved := prepareCollarsAtCapsForEnergy domains prepared realized paid start requested positive
    (fun branch => bank.slope (source branch).box branch) reserve
    (fun branch => bank.slope_nonneg (source branch).box branch) reservePositive
  let scalars := prepareModelScalars prepared curve.polynomial rfl
  let geometry := prepareModelGeometryAtLeast prepared realized saved.val scalars atLeastTwo current modelStart minimum
  ⟨bank, saved, scalars, geometry⟩

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars
