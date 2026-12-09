module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.SignedRows.Preparation
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-!
# Original numerical fibre readback of a signed parameter point

A signed point entry keeps its whole original q fibre under the original
scalar transport and reads the same raw cache header.
-/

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

/-- The signed view returns the same complete global q fibre under its exact scalar point transport.

This is an equality of the whole retained FibreAt value, including its
actual original frame and prepared rows. The Point's additional signed
observations do not rebuild or replace that numerical fibre cache.
-/
theorem prepareSignedPointAt_fibre
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (index : Fin saved.sources.keys.length) (raw : BoundaryGrid.Fibre saved index requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹)
    (data : ParameterRow index raw degree budget lower)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (endpoint : Subdivision.Endpoint)
    (point_eq : raw.1.val = (saved.occurrences.get source).point endpoint.parameter) :
    (prepareSignedPointAt curve prepared charts rows retained saved index raw degree budget lower data source
      coordinates sheet endpoint point_eq).2.val =
      ParameterBudget.FibreAt.atValue data.1 ((saved.occurrences.get source).point endpoint.parameter)⁻¹
        (congrArg (fun point : Canonical => point⁻¹) point_eq)
        (ComponentPoint.parameter_lower (fun time => ((saved.occurrences.get source).point time)⁻¹)
          (fun _ => rfl) endpoint.parameter endpoint.inside) := by
  rcases raw with ⟨point, parameters, matched⟩
  cases parameters with
  | inl reciprocal =>
    rcases reciprocal with ⟨one, inputs⟩
    exact prepareLinearSignedPointAt_fibre curve prepared charts rows retained saved source coordinates sheet
      requested endpoint point.val point.property.2 point_eq one inputs matched degree budget lower data.1 data.2
  | inr higherParameters =>
    rcases higherParameters with ⟨two, roots, inputs⟩
    exact prepareHigherSignedPointAt_fibre curve prepared charts rows retained saved source coordinates sheet
      requested endpoint point.val point.property.2 point_eq two roots inputs matched degree budget lower data.1 data.2

end SignedPointProducer

end Fibres

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
