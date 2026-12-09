module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.CapPayments
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts
public import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

/-! # The original branch primitive preparation before selecting collar depths -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Primitive.Certificate (DensePrimitive)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation
open Framed (ChartDomains)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

/-- The original center model and primitive retained on one selected physical cap. -/
@[expose] public def BranchPrimitiveOn {branch : Fin curve.polynomial.natDegree}
    (cap : Cap neighborhoods branch) (rows : curve.RowPolynomials coefficients) (stage : Nat) : Type :=
  (model : rows.BranchPolynomial cap.center.coordinate stage) × DensePrimitive model.polynomial cap.box

/-- One original center model and primitive per selected branch cap before choosing any collar depth. -/
@[expose] public def PaidBranchPrimitives
    (paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index)
    (rows : curve.RowPolynomials coefficients) (stage : Nat) : Type 1 :=
  DependentVector fun index => BranchPrimitiveOn (paid index).cap rows stage

namespace PaidBranchPrimitives

variable {paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index}

/-- Materialize one primitive per selected cap from its actual prepared model once.

The same value can pay the collar-depth reserve on the original source
envelope and can enter any attached cap face on its retained physical box.
-/
public def prepare
    (models : DependentVector fun index => rows.BranchPolynomial (paid index).cap.center.coordinate stage) :
    PaidBranchPrimitives paid rows stage :=
  DependentVector.ofFn fun index =>
    let model := models.get index
    ⟨model, model.primitive (paid index).cap.box⟩

/-- Read the exact Lipschitz ceiling of a stored primitive on the chosen envelope. -/
@[expose] public def slope (bank : PaidBranchPrimitives paid rows stage) (envelope : Box)
    (branch : Fin curve.polynomial.natDegree) : Rational :=
  Bounds.Box.denseLipschitzBound (bank.get branch).2.value envelope

/-- The original primitive's Lipschitz ceiling is nonnegative on every parameter envelope. -/
public theorem slope_nonneg (bank : PaidBranchPrimitives paid rows stage) (envelope : Box)
    (branch : Fin curve.polynomial.natDegree) : 0 ≤ bank.slope envelope branch :=
  (Bounds.Box.denseLipschitzBound_pos (bank.get branch).2.value envelope).le

/-- Retag the stored complete center model and primitive along equality of the selected cap. -/
public def onEqualCap {branch : Fin curve.polynomial.natDegree} {physical selected : Cap neighborhoods branch}
    (equal : physical = selected) (entry : BranchPrimitiveOn selected rows stage) :
    BranchPrimitiveOn physical rows stage :=
  Eq.mpr (congrArg (fun cap => BranchPrimitiveOn cap rows stage) equal) entry

/-- The exact retag retains the primitive polynomial used by the original slope. -/
public theorem onEqualCap_value {branch : Fin curve.polynomial.natDegree}
    {physical selected : Cap neighborhoods branch} (equal : physical = selected)
    (entry : BranchPrimitiveOn selected rows stage) : (onEqualCap equal entry).2.value = entry.2.value := by
  cases equal
  rfl

end PaidBranchPrimitives

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars
