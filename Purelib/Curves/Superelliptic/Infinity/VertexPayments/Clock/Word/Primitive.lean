module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.InversePower
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed primitive readings and steps on the original clock word -/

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

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)

namespace ClockWord

open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine (normSq_line_sub)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint EndpointWord dyadicEdges)

/-- The fixed ordinary affine direction of the original signed coarse occurrence. -/
@[expose] public def ordinarySpanSq (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) : Rational :=
  let key := (saved.occurrences.get source).key
  normSq (key.2 - key.1)

/-- The fixed signed inverse-power chord coefficient of the original anchored component. -/
@[expose] public def inverseChordFactor : Rational :=
  let component := payments.values.endpoints.val.1.component
  let margin := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
  let degree : RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
  2 * max 0 (inversePowerRemainderBound degree (retained.seed component).domain margin)

/-- The fixed signed inverse-power chord coefficient is nonnegative. -/
public theorem inverseChordFactor_nonnegative : 0 ≤ inverseChordFactor payments :=
  Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (Basic.le_max_left _ _)

/-- Read the actual ordinary point at a bounded position of the original clock word. -/
@[expose] public def ordinaryAt {endpoints : List Endpoint}
    (word : ClockWord payments endpoints) (index : Fin endpoints.length) : Canonical :=
  (pointAt payments word index).point.val

/-- Read the actual reciprocal sample at a bounded position and observation stage. -/
@[expose] public def reciprocalAt {endpoints : List Endpoint}
    (word : ClockWord payments endpoints) (stage : Nat) (index : Fin endpoints.length) : Canonical :=
  (pointAt payments word index).boundaryParameter.sample stage

/-- Read the difference of the original ordinary and infinity primitive values at one retained clock. -/
@[expose] public def signedPrimitiveReading {endpoints : List Endpoint}
    (word : ClockWord payments endpoints) (ordinary reciprocal : CoefficientPolynomial)
    (stage : Nat) (index : Fin endpoints.length) : Canonical :=
  ordinary.eval (ordinaryAt payments word index) - reciprocal.eval (reciprocalAt payments word stage index)

/-- The squared width is invariant under exchanging its original two clocks. -/
private theorem width_sq_symm (first last : Rational) : (first - last) ^ 2 = (last - first) ^ 2 := by ring1

set_option cleanup.letToHave false in
/-- The two stored Points of a bounded edge retain that edge's exact original affine displacement.

The ordinary direction comes from the original coarse signed key. Both
clock indices read the same adjacent endpoints of the supplied dyadic word.
-/
public theorem ordinary_edge_span {depth : Nat} {left right : Endpoint}
    (endpoints : EndpointWord depth left right) (word : ClockWord payments endpoints.val)
    (index : Fin (dyadicEdges depth left right).length) :
    let edge := (dyadicEdges depth left right).get index
    normSq (ordinaryAt payments word (endpoints.leftIndex index) -
      ordinaryAt payments word (endpoints.rightIndex index)) =
      ordinarySpanSq saved source * (edge.right.parameter - edge.left.parameter) ^ 2 := by
  intro edge
  let first := pointAt payments word (endpoints.leftIndex index)
  let last := pointAt payments word (endpoints.rightIndex index)
  let occurrence := saved.occurrences.get source
  have firstClock : endpoints.val.get (endpoints.leftIndex index) = edge.left := endpoints.get_leftIndex index
  have lastClock : endpoints.val.get (endpoints.rightIndex index) = edge.right := endpoints.get_rightIndex index
  have firstRead := first.point.property.1.trans
    ((congrArg (fun clock : Endpoint => occurrence.point clock.parameter) firstClock).trans
      (occurrence.point_eq edge.left.parameter))
  have lastRead := last.point.property.1.trans
    ((congrArg (fun clock : Endpoint => occurrence.point clock.parameter) lastClock).trans
      (occurrence.point_eq edge.right.parameter))
  have width := width_sq_symm edge.left.parameter edge.right.parameter
  exact (congrArg₂ (fun a b : Canonical => normSq (a - b)) firstRead lastRead).trans
    ((normSq_line_sub _ _ _ _).trans (congrArg (ordinarySpanSq saved source * ·) width))


end ClockWord
end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
