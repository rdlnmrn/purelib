module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.BaseObservation
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.InversePower

/-! # The inverse-power chord between two original signed boundary points -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

open Purelib.Data.Gaussian.Norm.Basic (normSq)

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (inversePowerRemainderBound normSq_inversePower_chord_le)

namespace ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {endpoint : Subdivision.Endpoint}

/-- Bound the signed affine chord defect from two actual scheduled parameter readings.

Both supplied Points use the same original signed affine source and
component domain. Each endpoint keeps its own geometric observation
stage and base-error scale, while the original ambient floor pays the
inverse-power remainder.
-/
public theorem boundaryParameter_chord_le
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
    {component : Fin prepared.components.components.length}
    (firstComponent : first.component = component) (lastComponent : last.component = component)
    (firstStage lastStage : Nat) :
    let q₀ := first.boundaryParameter.sample firstStage
    let q₁ := last.boundaryParameter.sample lastStage
    let margin := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
    let degree : Nat.Positive.RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
    let tangent := -(degree.value : Canonical) * (q₁ ^ (degree.value + 1))⁻¹
    let firstError := quarterRadius (2 * (first.boundaryBaseErrorScale + 1)) firstStage
    let lastError := quarterRadius (2 * (last.boundaryBaseErrorScale + 1)) lastStage
    normSq (first.point.val - last.point.val - tangent * (q₀ - q₁)) ≤
      2 * (2 * (firstError + lastError) +
        inversePowerRemainderBound degree (retained.seed component).domain margin * normSq (q₀ - q₁) ^ 2) := by
  let firstPaid := first.boundaryParameter_base_error firstStage
  let lastPaid := last.boundaryParameter_base_error lastStage
  let firstChart := first.boundaryParameterIn firstComponent
  let lastChart := last.boundaryParameterIn lastComponent
  let domain := (retained.seed component).domain
  have firstInside : domain.Contains (first.boundaryParameter.sample firstStage) :=
    (congrArg (fun value => domain.Contains (value.sample firstStage)) firstChart.property).mp
      (firstChart.val.property firstStage)
  have lastInside : domain.Contains (last.boundaryParameter.sample lastStage) :=
    (congrArg (fun value => domain.Contains (value.sample lastStage)) lastChart.property).mp
      (lastChart.val.property lastStage)
  exact normSq_inversePower_chord_le ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
    domain firstPaid.1 firstInside lastInside firstPaid.2.1 lastPaid.2.1 firstPaid.2.2 lastPaid.2.2

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
