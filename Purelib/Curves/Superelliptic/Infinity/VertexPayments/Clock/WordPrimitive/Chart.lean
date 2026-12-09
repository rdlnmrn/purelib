module

import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordBaseObservation.Chord
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.BaseObservation
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.Primitive
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The common-chart samples and signed chord of a retained clock word -/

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

open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine (normSq_line_sub)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint EndpointWord dyadicEdges)

/-- Widen the original inverse chord while keeping the same absolute base error. -/
private theorem inverse_chord_budget (value original factor displacement error : Rational)
    (old : value ≤ 2 * (2 * (error + error) + original * displacement ^ 2))
    (wider : 2 * original ≤ factor) :
    value ≤ factor * displacement ^ 2 + 8 * error := by
  have grouped : 2 * (2 * (error + error) + original * displacement ^ 2) =
      (2 * original) * displacement ^ 2 + 8 * error := by ring1
  exact (old.trans_eq grouped).trans
    (Arithmetic.add_le_add_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct wider (Arithmetic.sq_nonneg_direct displacement)) (8 * error))

variable {endpoints : List Endpoint} (word : ClockWord payments endpoints)

set_option cleanup.letToHave false in
/-- Every actual clock reading lies in the original retained anchored reciprocal chart. -/
public theorem parameterSample_inside (vertex : Fin endpoints.length) (stage : Nat) :
    let _point := pointAt payments word vertex
    let sample := reciprocalAt payments word stage vertex
    let domain := (retained.seed payments.values.endpoints.val.1.component).domain
    domain.Contains sample := by
  intro point sample domain
  let chart := point.boundaryParameterIn (pointAt_component payments word vertex)
  have read : chart.val.val.sample stage = sample :=
    congrArg (fun parameter : GeometricApproximation => parameter.sample stage) chart.property
  exact (congrArg domain.Contains read).mp (chart.val.property stage)

set_option cleanup.letToHave false in
/-- The original common-clock inverse chord pays the same absolute base observation. -/
public theorem inverseChord_le {current : Nat} {baseError : Rational}
    (basePaid : Selection (baseObservationScale payments word) current baseError)
    (firstIndex lastIndex : Fin endpoints.length) (stage : Nat) (later : basePaid.stage ≤ stage) :
    let q₀ := reciprocalAt payments word stage firstIndex
    let q₁ := reciprocalAt payments word stage lastIndex
    let tangent := -(curve.infinityBasePower : Canonical) * (q₁ ^ (curve.infinityBasePower + 1))⁻¹
    normSq (ordinaryAt payments word firstIndex - ordinaryAt payments word lastIndex - tangent * (q₀ - q₁)) ≤
      inverseChordFactor payments * normSq (q₀ - q₁) ^ 2 + 8 * baseError := by
  intro q₀ q₁ tangent
  let degree : RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
  let domain := (retained.seed payments.values.endpoints.val.1.component).domain
  let margin := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
  let original := inversePowerRemainderBound degree domain margin
  let displacement := normSq (q₀ - q₁)
  have rawChord := inversePowerChord_le payments word basePaid firstIndex lastIndex stage later
  have widen : 2 * original ≤ inverseChordFactor payments :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right _ _) (by decide : (0 : Rational) ≤ 2)
  exact inverse_chord_budget _ original _ displacement baseError rawChord widen

end ClockWord
end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
