module

public import Purelib.Curves.Superelliptic.Infinity.Boundary
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.LinearAlgebra.Gaussian.Energy

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Branches.Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {movementStart : Nat}

namespace BoundaryGrid

/-- Prepare the actual infinity frame fibres on the supplied branch chart framing.

The original source radius must agree with the paid infinity radius. The
returned grid keeps the exact framed branch bank, its ordinary mesh and
signed source word. Its fibres and physical endpoint tables use that
same realization, whose cached mesh is available for the branch caps.
-/
public def prepareChartFrameFibres (radius : ParameterRadius retained movementStart)
    (source : Source neighborhoods higher) (domains : Framed.ChartDomains source)
    (sourceRadius : source.radius = radius.payment.radius.val) (requested : Nat) :
    (saved : {grid : BoundaryGrid retained neighborhoods higher movementStart //
      (⟨grid.source, grid.framed⟩ : (base : Source neighborhoods higher) × Framing base) =
        ⟨source, domains.val⟩}) ×
      (fibres : saved.val.Fibres requested) × saved.val.Endpoints fibres := by
  let framed := domains.val
  have sameRadius : framed.bank.radius = radius.payment.radius.val :=
    framed.radius_eq.trans sourceRadius
  let saved := ofFraming radius source framed sameRadius
  let fibres := prepareFibres curve prepared charts rows retained saved requested
  let endpoints := prepareEndpoints prepared saved fibres
  exact ⟨⟨saved, ofFraming_owners radius source framed sameRadius⟩, fibres, endpoints⟩

/-- The supplied branch-chart frame keeps the original selected radius. -/
public theorem prepareChartFrameFibres_radius (radius : ParameterRadius retained movementStart)
    (source : Source neighborhoods higher) (domains : Framed.ChartDomains source)
    (sourceRadius : source.radius = radius.payment.radius.val) (requested : Nat) :
    (prepareChartFrameFibres radius source domains sourceRadius requested).1.val.radius = radius :=
  ofFraming_radius radius source domains.val (domains.val.radius_eq.trans sourceRadius)

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
