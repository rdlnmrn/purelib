module

public import Purelib.Curves.Superelliptic.Branches.Collars.Paid.Refinement
public import Purelib.Curves.Superelliptic.Branches.Caps.Primitives
public import Purelib.Data.Vector.Dependent

/-! # The retained paid models on the original selected cap geometry -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage start current modelStart : Nat}
  {requested : Rational}

set_option cleanup.letToHave false in
/-- Form the original cap primitive bank from the already prepared models on the selected caps.

The exact cap identity retained by collar preparation transports the
stored model to the cap of each original hole. Its primitive uses the
same physical box and the selected geometry's existing cap bank.
-/
public def prepareBranchPrimitivesAtCaps
    (paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index)
    (saved : {saved : realized.Collars start requested
      (fun hole => (paid (prepared.faces.holes[hole.val]'hole.isLt).index).cap.box) //
      ∀ hole, (saved.2.2.get hole).overlaps.cap = (paid (prepared.faces.holes[hole.val]'hole.isLt).index).cap})
    (scalars : ModelScalars prepared) (geometry : ModelGeometry saved.val scalars current modelStart)
    (models : DependentVector fun index => rows.BranchPolynomial (paid index).cap.center.coordinate stage) :
    geometry.2.2.1.BranchPrimitives rows stage :=
  DependentVector.ofFn fun hole =>
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    let physical := (saved.val.2.2.get hole).overlaps.cap
    let modelAt (cap : Cap neighborhoods branch) := rows.BranchPolynomial cap.center.coordinate stage
    let model : modelAt physical := Eq.mpr (congrArg modelAt (saved.property hole)) (models.get branch)
    ⟨model, model.primitive physical.box⟩

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars
