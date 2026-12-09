module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Reciprocal
import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization.Reciprocal
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-!
# Original frame of a reciprocal boundary point

The reciprocal point builder's retained header identifies its original
complete q fibre. Its frame readback transports only the point index.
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

section ReciprocalFrameReadback

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

variable (curve prepared charts rows retained)

open ComponentPoint (CacheHeader Inputs Matching Realization Roots)

/-- The same reciprocal Point retains its supplied q fibre under the actual point transport.

The builder's original cache-header equality identifies its complete
frame. The displayed frame changes only the scalar point index and
retains the same prepared row and occurrence-name values.
-/
theorem prepareReciprocalComponentPoint_frameAt
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint)
    (point : ComponentPoint.Point saved payment source endpoint)
    (one : curve.infinityBasePower = 1)
    (inputs : payment.ReciprocalInputs point.val point.property.2 one)
    (matched : ReciprocalInputs.FibreMatchingAt inputs)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    {lowerBound ceiling : Rational} (budget : ParameterBudget lowerBound ceiling degree.val)
    {paid : lowerBound ≤ normSq point.val⁻¹} (fibre : ParameterBudget.FibreAt budget point.val⁻¹ paid)
    (entries : OuterRadius.ReciprocalInputs.FrameEntries inputs fibre)
    (parameter : Canonical)
    (parameterRead : parameter = ((saved.occurrences.get source).point endpoint.parameter)⁻¹) :
    let entry := prepareReciprocalComponentPoint curve prepared charts rows retained saved payment source coordinates
      sheet requested endpoint point one inputs matched degree budget fibre entries
    ∃ same : entry.roots.degree.val = degree.val,
      entry.frameAt degree.val same parameter parameterRead =
        Eq.mpr (congrArg (fun value : Canonical => Frame.Realization value degree.val) parameterRead)
          (Eq.mp (congrArg (fun value : Canonical => Frame.Realization value degree.val)
            (congrArg (fun value : Canonical => value⁻¹) point.property.1)) fibre.original) := by
  let entry := prepareReciprocalComponentPoint curve prepared charts rows retained saved payment source coordinates
    sheet requested endpoint point one inputs matched degree budget fibre entries
  let roots : Roots (requested := requested) point := PSum.inl ⟨one, degree⟩
  let lifted : Inputs (point := point) roots := ULift.up inputs
  let realization : Realization (point := point) roots lifted := ⟨lowerBound, ceiling, budget, paid, fibre, entries⟩
  let header := CacheHeader.ofData point roots lifted matched realization
  have headerRead : entry.cacheHeader = header :=
    prepareReciprocalComponentPoint_cacheHeader curve prepared charts rows retained saved payment source coordinates
      sheet requested endpoint point one inputs matched degree budget fibre entries
  have entryDegree : entry.roots.degree.val = degree.val :=
    congrArg (fun value : CacheHeader saved payment source requested endpoint => value.degree.val) headerRead
  have headerDegree : header.degree.val = degree.val := rfl
  have frameRead := entry.frameAt_of_header header headerRead degree.val entryDegree headerDegree
    parameter parameterRead
  have originalRead := CacheHeader.frameAt_ofData point roots lifted matched realization degree.val
    headerDegree parameter parameterRead
  exact ⟨entryDegree, frameRead.trans originalRead⟩

end ReciprocalFrameReadback

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
