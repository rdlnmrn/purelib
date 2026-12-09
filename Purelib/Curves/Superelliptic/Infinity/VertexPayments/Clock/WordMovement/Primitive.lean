module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.Movement
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordPrimitive.Payment -- shake: keep
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.BaseObservation
public import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.Observation
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord.Increment.Payment
import Purelib.Data.Nat.Order

/-! # The signed primitive total at the paid word's common sampling stage -/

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

open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive (signedStepQuartic)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (EndpointWord ParameterEdge)
open ComponentPoint.NativeSteps.Chords (movementRate)

namespace ClockWord

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
  {qPolynomial xPolynomial : CoefficientPolynomial} {qBox xBox : Box}
  (reciprocal : DensePrimitive qPolynomial qBox) (ordinary : DensePrimitive xPolynomial xBox)
  (intervals : List ParameterEdge) (host : Fin intervals.length)
  (error coefficientBound baseError target : Rational) (initialDepth : Nat)

local notation "span" => List.get intervals host
local notation "rate" => 8 * (movementRate saved source) ^ 2
local notation "residual" => 8 * error ^ 2

variable
  (payment : Selection
    (signedStepQuartic reciprocal ordinary (8 * (movementRate saved source) ^ 2) (ordinarySpanSq saved source)
      (inverseChordFactor payments) *
        (((intervals.get host).right.parameter - (intervals.get host).left.parameter) ^ 2) ^ 2)
    initialDepth (target / 2))
  (endpoints : EndpointWord payment.stage (intervals.get host).left (intervals.get host).right)
  (word : ClockWord payments endpoints.val)
  (movement : Movement payments intervals host endpoints word error)
  {current : Nat} (basePaid : Selection (baseObservationScale payments word) current baseError)
  (stage : Nat) (later : Nat.max basePaid.stage movement.2.val ≤ stage)
  (insideQ : ∀ vertex : Fin endpoints.val.length, qBox.Contains (reciprocalAt payments word stage vertex))
  (insideX : ∀ vertex : Fin endpoints.val.length, xBox.Contains (ordinaryAt payments word vertex))

local notation "baseFloor" => Selection.stage basePaid
local notation "movementFloor" => Subtype.val (Sigma.snd movement)
local notation "paidIncrement" =>
  (signedPrimitiveIncrement_lt (left := ParameterEdge.left span) (right := ParameterEdge.right span)
    payments reciprocal ordinary rate residual coefficientBound baseError target initialDepth
    payment endpoints word basePaid stage
    (Nat.le_trans (Purelib.Data.Nat.Order.le_max_left baseFloor movementFloor) later)
    insideQ insideX
    (fun child => Subtype.property (Sigma.snd movement) stage
      (Nat.le_trans (Purelib.Data.Nat.Order.le_max_right baseFloor movementFloor) later) child))

include movement later insideQ insideX in
set_option cleanup.letToHave false in
/-- Pay the whole signed primitive difference at the same stage as the actual native word and inverse chord.

The existing movement rows supply every adjacent q bound through their
common floor. The remaining arguments are the original terminal
coefficient bound and the count-adjusted observation residual.
-/
public theorem signedPrimitiveIncrement_lt_of_movement : type_of% paidIncrement := paidIncrement

end ClockWord
end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
