module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.Data.Nat.Subtraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Spatial depth of the retained incoming source word -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open ComponentSampling (PaidVertices)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- The paid word at the actual incoming sheet resolves every spatial depth bounded by its source floor.

The original signed position and propagated sheet read the exact stored
payment. The retained search and sampling stages prove the additive
depth decomposition for the same target word's interval refinement.
-/
public theorem atIncoming_spatialDepth
    (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (source : Fin saved.sources.positions.length) {spatialDepth : Nat} (bounded : spatialDepth ≤ initial) :
    let depth := PaidVertices.depth saved.radius payments.branch
      (atIncoming payments payments.incoming sheet source).values
    depth = spatialDepth + (depth - spatialDepth) := by
  let vertices := (atIncoming payments payments.incoming sheet source).values
  exact (Nat.Subtraction.add_sub_of_le
    (bounded.trans (PaidVertices.initial_le_depth saved.radius payments.branch vertices))).symm

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
