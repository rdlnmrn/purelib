module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters

/-! # Keep the two original endpoint program properties through chart transport -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}

/-- Both stored endpoint programs satisfy the same given condition. -/
@[expose] public def ChildRimParameters.ProgramsSatisfy
    {component : Fin products.components.components.length}
    (programs : ChildRimParameters retained component) (condition : GeometricApproximation → Prop) : Prop :=
  condition programs.2.1.val ∧ condition programs.2.2.val

/-- Installing the programs in the identical chart preserves their given condition. -/
public theorem ChildRimParameters.programsSatisfy_after_cast
    {before after : Fin products.components.components.length}
    (same : before = after) (programs : ChildRimParameters retained before)
    (condition : GeometricApproximation → Prop) (satisfied : programs.ProgramsSatisfy condition) :
    (Eq.ndrec (motive := ChildRimParameters retained) programs same).ProgramsSatisfy condition := by
  cases same
  exact satisfied

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
