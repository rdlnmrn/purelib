module

import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordPrimitive.Chart
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.BaseObservation
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.Primitive
import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.EndpointWord
public import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.Observation
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord.Increment.Payment

/-! # Count-adjusted signed primitive increment on the actual endpoint word -/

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
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Rational.Geometric.Search (Selection)

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)

namespace ClockWord

open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
  (signedStepQuartic signedStepResidual)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint EndpointWord dyadicEdges)

open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord (incrementObservationAllowance)
open Purelib.Data.Rat.Fraction.Order.Arithmetic

variable {qPolynomial xPolynomial : CoefficientPolynomial} {qBox xBox : Box}

section

variable {left right : Endpoint}
    (reciprocal : DensePrimitive qPolynomial qBox) (ordinary : DensePrimitive xPolynomial xBox)
    (sourceScale sourceResidual coefficientBound baseError target : Rational) (initialDepth : Nat)
    (payment : Selection (signedStepQuartic reciprocal ordinary sourceScale (ordinarySpanSq saved source)
      (inverseChordFactor payments) * ((right.parameter - left.parameter) ^ 2) ^ 2) initialDepth (target / 2))
    (endpoints : EndpointWord payment.stage left right) (word : ClockWord payments endpoints.val)
    {current : Nat} (basePaid : Selection (baseObservationScale payments word) current baseError)
    (stage : Nat) (later : basePaid.stage ≤ stage)
    (insideQ : ∀ vertex : Fin endpoints.val.length, qBox.Contains (reciprocalAt payments word stage vertex))
    (insideX : ∀ vertex : Fin endpoints.val.length, xBox.Contains (ordinaryAt payments word vertex))

local notation "qReading" => reciprocalAt payments word stage
local notation "xReading" => ordinaryAt payments word
local notation "tangentReading" =>
  (fun index : Fin endpoints.val.length =>
    -(curve.infinityBasePower : Canonical) * ((qReading index) ^ (curve.infinityBasePower + 1))⁻¹)

local notation "signedWordProof" =>
  (EndpointWord.signedPrimitiveIncrement_lt (qBox := qBox) (xBox := xBox)
    (qPolynomial := qPolynomial) (xPolynomial := xPolynomial) reciprocal ordinary
    (sourceScale := sourceScale) (targetScale := ordinarySpanSq saved source)
    (chordFactor := inverseChordFactor payments) (sourceResidual := sourceResidual)
    (chordResidual := 8 * baseError) (coefficientBound := coefficientBound)
    payment endpoints qReading xReading tangentReading insideQ insideX (inverseChordFactor_nonnegative payments) ·
    (fun index => Eq.trans_le (ordinary_edge_span payments endpoints word index) (Basic.le_refl _))
    (fun index => inverseChord_le payments word basePaid
      (endpoints.leftIndex index) (endpoints.rightIndex index) stage later)
    · ·)

include later insideQ insideX in
set_option cleanup.letToHave false in
/-- Specialize the signed endpoint increment theorem to the original clock word at one retained stage.

The two actual bounded sample functions supply the complete signed
word. The saved affine span and original inverse chord pay their
respective terms at the same stage. The remaining arguments pay the
signed q movement, terminal coefficient, and count-adjusted observation.
-/
public theorem signedPrimitiveIncrement_lt
    (sourceMovement : ∀ index : Fin (dyadicEdges payment.stage left right).length,
      let edge := (dyadicEdges payment.stage left right).get index
      let width := edge.right.parameter - edge.left.parameter
      normSq (qReading (endpoints.leftIndex index) - qReading (endpoints.rightIndex index)) ≤
        sourceScale * width ^ 2 + sourceResidual)
    (coefficient : ∀ index : Fin (dyadicEdges payment.stage left right).length,
      let last := endpoints.rightIndex index
      normSq (qPolynomial.eval (qReading last) - xPolynomial.eval (xReading last) * tangentReading last) ≤
        coefficientBound)
    (residual : signedStepResidual reciprocal ordinary 0 coefficientBound (inverseChordFactor payments)
        sourceResidual (8 * baseError) ≤
      incrementObservationAllowance payment.stage target) :
    let value (index : Fin endpoints.val.length) :=
      ordinary.value.eval (xReading index) - reciprocal.value.eval (qReading index)
    normSq (value endpoints.last - value endpoints.first) <
      (4 * coefficientBound * sourceScale) * (right.parameter - left.parameter) ^ 2 + target := by
  exact signedWordProof sourceMovement coefficient residual

end

end ClockWord
end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
