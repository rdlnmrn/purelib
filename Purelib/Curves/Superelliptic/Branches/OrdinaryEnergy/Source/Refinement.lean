module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source
public import Purelib.Curves.Superelliptic.Branches.Mesh

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Cache-preserving mesh refinement to the retained energy payment depth -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {coefficients : GaussianVector curve.differentialDimension}

namespace InverseSources.EnergyPayments

variable {rows : curve.RowPolynomials coefficients}
  {sources : InverseSources cells savedPolynomial constants ceiling}
  {requested : Rational} {floor : Nat} {initialDepth : Nat}

/-- A common spatial depth pays the original mesh, inverse source and energy requirements. -/
@[expose] public def refinementDepth (paid : EnergyPayments rows sources requested floor)
    (initialDepth : Nat) : Nat :=
  max initialDepth (max sources.depth paid.depth)

/-- The retained inverse source depth is covered on the same refined cells. -/
public theorem inverse_depth_le (paid : EnergyPayments rows sources requested floor) (initialDepth : Nat) :
    sources.depth ≤ paid.refinementDepth initialDepth :=
  (Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _)

/-- The chosen mesh depth covers the actual finite requests. -/
public theorem depth_le (paid : EnergyPayments rows sources requested floor) (initialDepth : Nat) :
    paid.depth ≤ paid.refinementDepth initialDepth :=
  (Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _)

set_option cleanup.letToHave false in
/-- Refine the original saved mesh to the exact depth required by the original source payments.

The original fibres and ordered leaf-side transports remain in the
refined mesh. The existing refinement work reads the actual original
mesh and enclosing box supplied by the caller.
-/
public def refine (paid : EnergyPayments rows sources requested floor) (source : Refinement cells initialDepth)
    (ambient : Box) (ambient_eq : ambient = bank.ambient) :
    {fine : Refinement cells (paid.refinementDepth initialDepth) //
      Refinement.Retains source fine ∧ Refinement.RefinesSides source fine} :=
  source.withDepthFloor ambient ambient_eq (paid.refinementDepth initialDepth) (Nat.Order.le_max_left _ _)

end InverseSources.EnergyPayments
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
