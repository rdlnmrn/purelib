module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.BaseObservation
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.InversePower

/-! # Uniform inverse-power chord defect on the original signed rim child -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
  (inversePowerRemainderBound normSq_inversePower_chord_le)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open ComponentSampling (PaidVertices)
open ComponentPoint (ChartParameter)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

set_option cleanup.letToHave false in
/-- Bound the actual opposite affine chord on one original signed child.

The original incoming action gives both signed endpoint Points in one
installed infinity chart. The two native readings keep their distinct
stages. The common ambient floor and the original chart box control the
quadratic inverse-power remainder, with geometric tails at the exact
ordinary clock readings.
-/
public theorem childRimParameters_chord_le
    (payments : SourcePayments saved initial requested)
    (seed : Fin sheets) (source : Fin saved.sources.positions.length) {spatialDepth : Nat}
    (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (child : Fin intervals.length) (firstStage lastStage : Nat) :
    let actual := atIncoming payments payments.incoming seed source
    let original := actual.values
    let additional := PaidVertices.depth saved.radius payments.branch original - spatialDepth
    let depthRead := atIncoming_spatialDepth payments seed source bounded
    let first := PaidVertices.leftEndpoint saved.radius payments.branch original intervals intervalsRead
      additional depthRead child
    let last := PaidVertices.rightEndpoint saved.radius payments.branch original intervals intervalsRead
      additional depthRead child
    let programs := childRimParameters payments seed source bounded intervals intervalsRead child
    let domain := (retained.seed (anchorPosition payments seed).1).domain
    let firstSample := programs.2.1.val.sample firstStage
    let lastSample := programs.2.2.val.sample lastStage
    let clock := intervals.get child
    let firstPoint := (saved.occurrences.get source).point clock.left.parameter
    let lastPoint := (saved.occurrences.get source).point clock.right.parameter
    let margin := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
    let degree : Nat.Positive.RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
    let tangent := -(degree.value : Canonical) * (lastSample ^ (degree.value + 1))⁻¹
    let firstError := quarterRadius (2 * (first.boundaryBaseErrorScale + 1)) firstStage
    let lastError := quarterRadius (2 * (last.boundaryBaseErrorScale + 1)) lastStage
    normSq (firstPoint - lastPoint - tangent * (firstSample - lastSample)) ≤
      2 * (2 * (firstError + lastError) +
        inversePowerRemainderBound degree domain margin * normSq (firstSample - lastSample) ^ 2) := by
  intros actual original additional depthRead first last programs domain firstSample lastSample clock
    firstPoint lastPoint margin degree tangent firstError lastError
  have read := childRimParameters_programs payments seed source bounded intervals intervalsRead child
  have firstSampleRead : firstSample = first.boundaryParameter.sample firstStage :=
    congrArg (fun parameter : GeometricApproximation => parameter.sample firstStage) read.1
  have lastSampleRead : lastSample = last.boundaryParameter.sample lastStage :=
    congrArg (fun parameter : GeometricApproximation => parameter.sample lastStage) read.2
  have firstPaid := first.boundaryParameter_base_error firstStage
  have lastPaid := last.boundaryParameter_base_error lastStage
  have firstFloor : margin ≤ normSq firstSample :=
    (congrArg (fun z : Canonical => margin ≤ normSq z) firstSampleRead).mpr firstPaid.2.1
  have lastFloor : margin ≤ normSq lastSample :=
    (congrArg (fun z : Canonical => margin ≤ normSq z) lastSampleRead).mpr lastPaid.2.1
  have firstBound : normSq ((firstSample ^ degree.value)⁻¹ - firstPoint) ≤ firstError :=
    (congrArg₂ (fun z x : Canonical => normSq ((z ^ degree.value)⁻¹ - x) ≤ firstError)
      firstSampleRead first.point.property.1.symm).mpr firstPaid.2.2
  have lastBound : normSq ((lastSample ^ degree.value)⁻¹ - lastPoint) ≤ lastError :=
    (congrArg₂ (fun z x : Canonical => normSq ((z ^ degree.value)⁻¹ - x) ≤ lastError)
      lastSampleRead last.point.property.1.symm).mpr lastPaid.2.2
  exact normSq_inversePower_chord_le degree domain firstPaid.1
    (programs.2.1.property firstStage) (programs.2.2.property lastStage) firstFloor lastFloor firstBound lastBound

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
