module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Sign.Pair.Cut
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Cut crossings of original contact rays in the same strict half-plane -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

open Purelib.Data (Sign)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Sign.Pair
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (orientedValue)

/-- Read the included positive-real cut of an affine connector through a chosen strict half-plane. -/
@[expose] public def portCut (axis : Axis) (first last : Canonical) : Int :=
  match axis with
  | .x => Cut.crossing (Sign.ofCoordinate first.re) .zero (Sign.ofCoordinate first.im) (Sign.ofCoordinate last.im)
  | .y => 0

/-- Two scalars with the same strict orientation have the same actual sign. -/
private theorem sameSign (forward : Bool) {first last : Rational}
    (firstPositive : 0 < orientedValue forward first) (lastPositive : 0 < orientedValue forward last) :
    Sign.ofCoordinate first = Sign.ofCoordinate last := by
  cases forward
  · have firstNegative := Arithmetic.neg_lt_neg_direct firstPositive
    have lastNegative := Arithmetic.neg_lt_neg_direct lastPositive
    change -(-first) < -(0 : Rational) at firstNegative
    change -(-last) < -(0 : Rational) at lastNegative
    have zero : -(0 : Rational) = 0 := by decide +kernel
    rw [neg_neg, zero] at firstNegative lastNegative
    exact (Sign.ofCoordinate_of_neg firstNegative).trans (Sign.ofCoordinate_of_neg lastNegative).symm
  · exact (Sign.ofCoordinate_of_pos firstPositive).trans (Sign.ofCoordinate_of_pos lastPositive).symm

/-- The signed cut increments telescope through any original intermediate ray in the same half-plane. -/
public theorem portCut_add (axis : Axis) (forward : Bool) (first middle last : Canonical)
    (firstPositive : 0 < orientedValue forward (axis.read first))
    (middlePositive : 0 < orientedValue forward (axis.read middle)) :
    portCut axis first middle + portCut axis middle last = portCut axis first last := by
  cases axis
  · have same := sameSign forward firstPositive middlePositive
    change Sign.ofCoordinate first.re = Sign.ofCoordinate middle.re at same
    unfold portCut
    rw [← same]
    exact Cut.crossing_add _ _ _ _ _
  · rfl

/-- A certified port can always use the scalar real-cut formula on its original endpoint rays. -/
public theorem portCut_real_eq (axis : Axis) (forward : Bool) (first last : Canonical)
    (firstPositive : 0 < orientedValue forward (axis.read first))
    (lastPositive : 0 < orientedValue forward (axis.read last)) :
    portCut .x first last = portCut axis first last := by
  cases axis
  · rfl
  · have same := sameSign forward firstPositive lastPositive
    change Sign.ofCoordinate first.im = Sign.ofCoordinate last.im at same
    change Cut.crossing (Sign.ofCoordinate first.re) .zero
      (Sign.ofCoordinate first.im) (Sign.ofCoordinate last.im) = 0
    rw [same]
    exact Cut.crossing_self _ _ _

/-- Two coordinate choices certifying the same original affine connector give the same actual cut count.

When the axes differ, the imaginary certificate makes both endpoint
imaginary signs identical, so the real-axis reading also has zero change.
-/
public theorem portCut_eq (left right : Axis) (leftForward rightForward : Bool) (first last : Canonical)
    (leftFirst : 0 < orientedValue leftForward (left.read first))
    (leftLast : 0 < orientedValue leftForward (left.read last))
    (rightFirst : 0 < orientedValue rightForward (right.read first))
    (rightLast : 0 < orientedValue rightForward (right.read last)) :
    portCut left first last = portCut right first last := by
  cases left <;> cases right
  · rfl
  · have same := sameSign rightForward rightFirst rightLast
    change Sign.ofCoordinate first.im = Sign.ofCoordinate last.im at same
    unfold portCut
    rw [same, Cut.crossing_self]
  · have same := sameSign leftForward leftFirst leftLast
    change Sign.ofCoordinate first.im = Sign.ofCoordinate last.im at same
    unfold portCut
    rw [same, Cut.crossing_self]
  · rfl

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
