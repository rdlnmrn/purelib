module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointHeaders
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.LinearAlgebra.Gaussian.Energy

/-! The paid source word with both original endpoint headers. -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open SourceComponentSampling (BranchPayments)

section SourceEndpointOwnership

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- The actual paid source word with its original source and cyclic-target cache owners.

The PaidVertices value retains the same Point spine, q fibres, native
transport and requests. The erased invariant identifies each complete
endpoint header with its actual global native-position row, including
the roots, lifted reciprocal input, matching and full realization. Its
heterogeneous form records only the original radius-payment transport.
-/
@[expose] public def SourceVertexPayments
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (branch : BranchPayments retained saved.radius)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (initial requested : Nat) (bank : Fibres.ParameterBank saved requested) : Type _ :=
  {vertices : ComponentSampling.PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) saved.radius branch initial requested bank.degree.val bank.budget //
    HEq (ComponentPoint.cacheHeader vertices.endpoints.val.1)
      (Fibres.ParameterBank.sourceHeader curve prepared charts rows retained bank source) ∧
    HEq (ComponentPoint.cacheHeader vertices.endpoints.val.2)
      (Fibres.ParameterBank.targetHeader curve prepared charts rows retained bank source)}

namespace SourceVertexPayments

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {branch : BranchPayments retained saved.radius} {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {bank : Fibres.ParameterBank saved requested}

/-- Read the identical retained paid word and all of its original numerical caches. -/
@[expose] public def values
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank) :
    ComponentSampling.PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) saved.radius branch initial requested bank.degree.val bank.budget :=
  payments.val

/-- The retained source Point has the same complete original native-row header. -/
private theorem source_header
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank) :
    HEq (ComponentPoint.cacheHeader payments.values.endpoints.val.1)
      (Fibres.ParameterBank.sourceHeader curve prepared charts rows retained bank source) :=
  payments.property.1

/-- The retained target Point has the same complete original cyclic-successor header. -/
private theorem target_header
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank) :
    HEq (ComponentPoint.cacheHeader payments.values.endpoints.val.2)
      (Fibres.ParameterBank.targetHeader curve prepared charts rows retained bank source) :=
  payments.property.2

end SourceVertexPayments

end SourceEndpointOwnership

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
