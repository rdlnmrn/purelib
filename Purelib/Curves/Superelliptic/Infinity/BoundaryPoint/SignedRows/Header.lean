module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.SignedRows
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.RowHeader
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Nat.Positive
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-! The original whole cache-header readback of a signed point row. -/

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

/-- The signed Point constructor retains the exact complete header of its supplied global row.

The numerical source is the same raw Fibre and ParameterRow. Constructor
header laws project the same original Point, roots, inputs, matching and
realization; the independently stored retagged q fibre has its separate
existing whole-data law. No endpoint or root program is rebuilt.
-/
theorem prepareSignedPointAt_cacheHeader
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
    ComponentPoint.cacheHeader
      (prepareSignedPointAt curve prepared charts rows retained saved index raw degree budget lower data
        source coordinates sheet endpoint point_eq).1 =
      headerOfRow curve prepared charts rows retained saved index raw degree budget lower data
        source endpoint point_eq := by
  rcases raw with ⟨point, parameters, matched⟩
  cases parameters with
  | inl reciprocal =>
    rcases reciprocal with ⟨one, inputs⟩
    rcases data with ⟨fibre, entries⟩
    exact prepareLinearSignedPointAt_cacheHeader curve prepared charts rows retained saved source coordinates sheet
      requested endpoint point.val point.property.2 point_eq one inputs matched degree budget lower fibre entries
  | inr higherParameters =>
    rcases higherParameters with ⟨two, roots, inputs⟩
    rcases data with ⟨fibre, actual⟩
    exact prepareHigherSignedPointAt_cacheHeader curve prepared charts rows retained saved source coordinates sheet
      requested endpoint point.val point.property.2 point_eq two roots inputs matched degree budget lower fibre actual

end SignedPointProducer

end Fibres

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
