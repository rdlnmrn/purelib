module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibreConstruction
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.Rows
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Transport
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-! Original cache headers of supplied global parameter rows. -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointContinuation

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace Fibres

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

section SignedPointProducer

variable (curve prepared charts rows retained)

/-- Read the same raw parameter row as the exact cache header of its signed Point view.

Only the supplied raw fibre and ParameterRow are eliminated. Both branches
reuse their actual inputs, ordinary matching and original realization
values; the reciprocal branch also retains its same complete budget,
q fibre and FrameEntries. No signed samples or preparation are constructed.
-/
@[expose] def headerOfRow
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (index : Fin saved.sources.keys.length) (raw : BoundaryGrid.Fibre saved index requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹)
    (data : ParameterRow index raw degree budget lower)
    (source : Fin saved.sources.positions.length) (endpoint : Subdivision.Endpoint)
    (point_eq : raw.1.val = (saved.occurrences.get source).point endpoint.parameter) :
    ComponentPoint.CacheHeader saved saved.payment source requested endpoint :=
  let point : Canonical := raw.1.val
  let fibre := data.1
  ParameterRow.eliminate raw degree budget lower fibre data.2
    (fun one inputs matched entries =>
      ComponentPoint.CacheHeader.ofData (requested := requested)
        ⟨point, point_eq, raw.1.property.2⟩ (PSum.inl ⟨one, degree⟩) (ULift.up inputs) matched
        (ComponentPoint.Realization.ofReciprocal (requested := requested)
          ⟨point, point_eq, raw.1.property.2⟩ one inputs degree budget lower fibre entries))
    (fun _two roots inputs matched actual =>
      ComponentPoint.CacheHeader.ofData (requested := requested)
        ⟨point, point_eq, raw.1.property.2⟩ (PSum.inr roots) inputs matched actual.val)

end SignedPointProducer

end Fibres

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
