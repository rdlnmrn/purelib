module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPoints
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.RowHeader
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Endpoint headers of the original parameter bank

The source header reads the native row and the target reads its cyclic
successor. Both use the stored matching and realization of that row.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section BankCacheHeaders

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

namespace Fibres.ParameterBank

variable (curve prepared charts rows retained)

/-- Read the original source row's complete cache header at its signed zero endpoint.

The actual native-position row and its retained ParameterRow supply every
field. The scalar source readback only displays the same point at time
zero; this view constructs no signed sample, Point or matching.
-/
@[expose] public def sourceHeader
    (bank : ParameterBank saved requested) (source : Fin saved.sources.positions.length) :
    ComponentPoint.CacheHeader saved saved.payment source requested ⟨0, by constructor <;> decide⟩ :=
  let index := Fin.cast saved.sources.positions_length source
  Fibres.headerOfRow curve prepared charts rows retained saved index (bank.original.get index)
    bank.degree bank.budget (Fibres.parameter_lower bank.original index) (bank.get index)
    source ⟨0, by constructor <;> decide⟩
    (source_point_eq curve prepared charts rows retained bank source)

/-- Read the original cyclic successor row's complete cache header at the signed one endpoint.

The final source reads the original first row through the same cyclic
successor. Both complete matching and realization caches remain those of
that retained row; no Point or parameter producer is called.
-/
@[expose] public def targetHeader
    (bank : ParameterBank saved requested) (source : Fin saved.sources.positions.length) :
    ComponentPoint.CacheHeader saved saved.payment source requested ⟨1, by constructor <;> decide⟩ :=
  let index := Fin.cast saved.sources.positions_length source
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
  Fibres.headerOfRow curve prepared charts rows retained saved next (bank.original.get next)
    bank.degree bank.budget (Fibres.parameter_lower bank.original next) (bank.get next)
    source ⟨1, by constructor <;> decide⟩
    (target_point_eq curve prepared charts rows retained bank source)

end Fibres.ParameterBank

end BankCacheHeaders

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
