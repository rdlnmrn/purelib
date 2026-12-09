module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.SignedRows.Preparation
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.SignedRows.FibreReadback
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation

/-!
# Whole-fibre readbacks of signed parameter points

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

/-- The signed view keeps the whole original prepared-fibre data pair under scalar q transport.

Its actual lower-bound proof and complete FibreAt travel together. This
uses the original transport's data law after the numerical fibre readback;
it is stronger than equality of only the point or original frame.
-/
private theorem prepareSignedPointAt_data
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
    (⟨ComponentPoint.parameter_lower (fun time => ((saved.occurrences.get source).point time)⁻¹)
        (fun _ => rfl) endpoint.parameter endpoint.inside,
      (prepareSignedPointAt curve prepared charts rows retained saved index raw degree budget lower data source
        coordinates sheet endpoint point_eq).2.val⟩ :
      PSigma fun paid : saved.framed.bank.ambient.normSqBound⁻¹ ≤
          normSq ((saved.occurrences.get source).point endpoint.parameter)⁻¹ =>
        ParameterBudget.FibreAt budget ((saved.occurrences.get source).point endpoint.parameter)⁻¹ paid) =
      Eq.mp (congrArg (fun parameter : Canonical =>
        PSigma fun paid : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq parameter =>
          ParameterBudget.FibreAt budget parameter paid)
        (congrArg (fun point : Canonical => point⁻¹) point_eq)) ⟨lower, data.1⟩ := by
  let parameter := ((saved.occurrences.get source).point endpoint.parameter)⁻¹
  have paid := ComponentPoint.parameter_lower (fun time => ((saved.occurrences.get source).point time)⁻¹)
    (fun _ => rfl) endpoint.parameter endpoint.inside
  have numeric := prepareSignedPointAt_fibre curve prepared charts rows retained saved index raw degree budget lower
    data source coordinates sheet endpoint point_eq
  have reading := congrArg (fun value : ParameterBudget.FibreAt budget parameter paid =>
    (⟨paid, value⟩ : PSigma fun proof : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq parameter =>
      ParameterBudget.FibreAt budget parameter proof)) numeric
  exact reading.trans (ParameterBudget.FibreAt.atValue_data data.1 parameter
    (congrArg (fun point : Canonical => point⁻¹) point_eq) paid)

end SignedPointProducer

end Fibres

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
