module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.BankRows
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.Rows
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-!
# Prepare signed point entries from retained parameter rows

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

/-- Add a signed Point view to one actual global parameter row, preserving that row's whole q fibre.

The supplied scalar point equation comes from the saved native-key
incidence. Both original parameter branches read their existing input,
matching and realization or name-entry values from the same row. Only
signed samples, their comparison and normalization are constructed.
The original scalar fibre transport keeps the same budget and all rows.
-/
@[expose] def prepareSignedPointAt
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
    ComponentPoint.QEntry (saved := saved) (payment := saved.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree.val budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl) endpoint :=
  let fibre := data.1
  ParameterRow.eliminate raw degree budget lower fibre data.2
    (fun one inputs matched entries =>
      prepareLinearSignedPointAt curve prepared charts rows retained saved source coordinates sheet requested
        endpoint raw.1.val raw.1.property.2 point_eq one inputs matched degree budget lower fibre entries)
    (fun two roots inputs matched actual =>
      @prepareHigherSignedPointAt sheets curve prepared charts coefficients rows start retained neighborhoods
        higher movementStart saved source coordinates sheet requested endpoint
        raw.1.val raw.1.property.2 point_eq two roots inputs matched degree budget lower fibre actual)

end SignedPointProducer

end Fibres

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
