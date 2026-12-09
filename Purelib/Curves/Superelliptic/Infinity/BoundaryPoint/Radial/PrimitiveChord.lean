module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.BaseObservation.Chord
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.BaseObservation
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.InversePower
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.Bounds

/-! # The signed finite primitive bound at two retained chart and ordinary observations -/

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
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound inversePowerRemainderBound)

open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
  (signedPullbackError_le_of_defects signed_pullback_pair_error_le)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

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

/-- The exact finite bound for both signed primitive increments at these original points and stages. -/
@[expose] public def SignedPrimitiveIncrementBound
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
    {component : Fin prepared.components.components.length}
    {qPolynomial xPolynomial : CoefficientPolynomial} {xBox : Box}
    (qPrimitive : DensePrimitive qPolynomial (retained.seed component).domain)
    (xPrimitive : DensePrimitive xPolynomial xBox)
    (firstStage lastStage : Nat) : Prop :=
    let q₀ := first.boundaryParameter.sample firstStage
    let q₁ := last.boundaryParameter.sample lastStage
    let x₀ := first.point.val
    let x₁ := last.point.val
    let margin := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
    let degree : Nat.Positive.RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
    let tangent := -(degree.value : Canonical) * (q₁ ^ (degree.value + 1))⁻¹
    let firstError := quarterRadius (2 * (first.boundaryBaseErrorScale + 1)) firstStage
    let lastError := quarterRadius (2 * (last.boundaryBaseErrorScale + 1)) lastStage
    let chord := 2 * (2 * (firstError + lastError) +
      inversePowerRemainderBound degree (retained.seed component).domain margin * normSq (q₀ - q₁) ^ 2)
    normSq ((qPrimitive.value.eval q₀ - qPrimitive.value.eval q₁) +
      (xPrimitive.value.eval x₁ - xPrimitive.value.eval x₀)) ≤
      4 * (qPrimitive.remainderBound * normSq (q₀ - q₁) ^ 2 + 0 * normSq (q₀ - q₁)) +
      4 * (normSq (qPolynomial.eval q₁ - xPolynomial.eval x₁ * tangent) * normSq (q₀ - q₁) +
        2 * (xPrimitive.remainderBound * normSq (x₀ - x₁) ^ 2 + denseEvalNormBound xPolynomial xBox * chord))

/-- Bound the opposing increments of the actual mixed and ordinary primitives at two signed Points.

The named signed occurrence supplies the original affine values and
independent q samples. The two supplied primitive values are used on
their original domains. The base observation pays the inverse-power
chord defect. The entire measured coefficient difference is retained.
-/
public theorem signedPrimitiveIncrement_le
    (first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint)
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
    {component : Fin prepared.components.components.length}
    (firstComponent : first.component = component) (lastComponent : last.component = component)
    {qPolynomial xPolynomial : CoefficientPolynomial} {xBox : Box}
    (qPrimitive : DensePrimitive qPolynomial (retained.seed component).domain)
    (xPrimitive : DensePrimitive xPolynomial xBox)
    (firstInside : xBox.Contains first.point.val) (lastInside : xBox.Contains last.point.val)
    (firstStage lastStage : Nat) :
    SignedPrimitiveIncrementBound first last qPrimitive xPrimitive firstStage lastStage := by
  unfold SignedPrimitiveIncrementBound
  intro q₀ q₁ x₀ x₁ _margin _degree tangent _firstError _lastError chord
  let domain := (retained.seed component).domain
  let firstChart := first.boundaryParameterIn firstComponent
  let lastChart := last.boundaryParameterIn lastComponent
  have firstDomain : domain.Contains q₀ :=
    (congrArg (fun value : GeometricApproximation => domain.Contains (value.sample firstStage))
      firstChart.property).mp (firstChart.val.property firstStage)
  have lastDomain : domain.Contains q₁ :=
    (congrArg (fun value : GeometricApproximation => domain.Contains (value.sample lastStage))
      lastChart.property).mp (lastChart.val.property lastStage)
  have width : normSq (qPolynomial.eval q₁ - qPolynomial.eval q₁) ≤ (0 : Rational) :=
    (congrArg normSq (Gaussian.Basic.sub_self _)).trans_le (Gaussian.Norm.Basic.normSq_zero.trans_le (Basic.le_refl 0))
  have pulled := signed_pullback_pair_error_le qPrimitive xPrimitive
    lastDomain firstDomain firstInside lastInside tangent (qPolynomial.eval q₁) 0 width
  have measured := Basic.le_refl (normSq (qPolynomial.eval q₁ - xPolynomial.eval x₁ * tangent))
  exact pulled.trans (signedPullbackError_le_of_defects qPrimitive xPrimitive lastInside 0 measured
    (boundaryParameter_chord_le first last firstComponent lastComponent firstStage lastStage))

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
