module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.BaseObservation
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.InversePower
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
import Purelib.Data.Nat.Positive

/-! # One paid inverse-power chord bound on the same original sampled word -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourceVertexPayments

open SourceComponentSampling (BranchPayments)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {branch : BranchPayments retained saved.radius}
  {bank : Fibres.ParameterBank saved requested}

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (inversePowerRemainderBound normSq_inversePower_chord_le)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Rational.Geometric.Search (Selection)

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)

namespace ClockWord

variable {endpoints : List Subdivision.Endpoint} (word : ClockWord payments endpoints)

set_option cleanup.letToHave false in
/-- Read the inverse-power chord at two actual endpoint occurrences of one paid signed word.

Both q samples use the same requested observation stage. The one stored
base payment applies to every indexed point, and the original anchored
component supplies the common model box and positive ambient floor.
-/
public theorem inversePowerChord_le {current : Nat} {target : Rational}
    (payment : Selection (baseObservationScale payments word) current target)
    (firstIndex lastIndex : Fin endpoints.length) (stage : Nat) (later : payment.stage ≤ stage) :
    let first := pointAt payments word firstIndex
    let last := pointAt payments word lastIndex
    let q₀ := first.boundaryParameter.sample stage
    let q₁ := last.boundaryParameter.sample stage
    let component := payments.values.endpoints.val.1.component
    let margin := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
    let degree : RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
    let tangent := -(degree.value : Canonical) * (q₁ ^ (degree.value + 1))⁻¹
    normSq (first.point.val - last.point.val - tangent * (q₀ - q₁)) ≤
      2 * (2 * (target + target) +
        inversePowerRemainderBound degree (retained.seed component).domain margin * normSq (q₀ - q₁) ^ 2) := by
  intro first last q₀ q₁ component _margin degree
  let domain := (retained.seed component).domain
  let firstChart := first.boundaryParameterIn (pointAt_component payments word firstIndex)
  let lastChart := last.boundaryParameterIn (pointAt_component payments word lastIndex)
  have firstWithin : domain.Contains q₀ :=
    (congrArg (fun value : GeometricApproximation => domain.Contains (value.sample stage)) firstChart.property).mp
      (firstChart.val.property stage)
  have lastWithin : domain.Contains q₁ :=
    (congrArg (fun value : GeometricApproximation => domain.Contains (value.sample stage)) lastChart.property).mp
      (lastChart.val.property stage)
  have firstRaw := first.boundaryParameter_base_error stage
  have lastRaw := last.boundaryParameter_base_error stage
  exact normSq_inversePower_chord_le degree domain firstRaw.1 firstWithin lastWithin firstRaw.2.1 lastRaw.2.1
    (base_error_le payments word payment firstIndex stage later)
    (base_error_le payments word payment lastIndex stage later)

end ClockWord

end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
