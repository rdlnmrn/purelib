module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Tangent
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.HalfPlane
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Sign.Products
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Tactic.Ring

/-! # Composition of original finite tangent comparison paths in a strict half-plane -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Sign.Products (product_pos_of_two_same)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (orientedValue)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Path.Segment (segment coordinate_real coordinate_imaginary)

/-- A reversed ray remains strict in the corresponding reversed coordinate half-plane. -/
public theorem portComparison_neg_pos (axis : Axis) (forward : Bool) (ray : Canonical)
    (paid : 0 < orientedValue forward (axis.read ray)) :
    0 < orientedValue (!forward) (axis.read (-ray)) := by
  cases axis <;> cases forward
  · exact paid
  · exact paid.trans_eq (neg_neg _).symm
  · exact paid
  · exact paid.trans_eq (neg_neg _).symm

/-- In one directed coordinate half-plane, the exact affine turns compose through the original intermediate ray. -/
public theorem portComparison_compose (axis : Axis) (forward : Bool) (a b c : Canonical)
    (aPos : 0 < orientedValue forward (axis.read a))
    (bPos : 0 < orientedValue forward (axis.read b))
    (cPos : 0 < orientedValue forward (axis.read c)) :
    Lifted.compose (portComparison axis forward a b aPos bPos).val.traversal.turn
      (portComparison axis forward b c bPos cPos).val.traversal.turn =
      (portComparison axis forward a c aPos cPos).val.traversal.turn := by
  let imaginary := match axis with | .x => false | .y => true
  let pivot : Rational := if forward then 1 else -1
  let pair (tag : Canonical) : Pair Rational 1 := ⟨tag.re, tag.im⟩
  have signed (tag : Canonical) (pos : 0 < orientedValue forward (axis.read tag)) :
      0 < pivot * (if imaginary then (pair tag).im else (pair tag).re) := by
    cases axis <;> cases forward
    · change 0 < (-1 : Rational) * tag.re
      exact pos.trans_eq (by change -tag.re = (-1 : Rational) * tag.re; ring1)
    · change 0 < (1 : Rational) * tag.re
      exact pos.trans_eq (by change tag.re = (1 : Rational) * tag.re; ring1)
    · change 0 < (-1 : Rational) * tag.im
      exact pos.trans_eq (by change -tag.im = (-1 : Rational) * tag.im; ring1)
    · change 0 < (1 : Rational) * tag.im
      exact pos.trans_eq (by change tag.im = (1 : Rational) * tag.im; ring1)
  exact Comparison.raySegment_turn_trans (by decide +kernel) (pair a) (pair b) (pair c) _ _ _ imaginary pivot
    (signed a aPos) (signed b bPos) (signed c cPos)

/-- The same affine tangent connector has the same signed lift in either certified half-plane. -/
public theorem portComparison_turn_eq (before after : Axis) (forward later : Bool)
    {a b c d : Canonical} (first : a = c) (last : b = d)
    (h₁ : 0 < orientedValue forward (before.read a)) (h₂ : 0 < orientedValue forward (before.read b))
    (h₃ : 0 < orientedValue later (after.read c)) (h₄ : 0 < orientedValue later (after.read d)) :
    (portComparison before forward a b h₁ h₂).val.traversal.turn =
      (portComparison after later c d h₃ h₄).val.traversal.turn := by
  cases first
  cases last
  exact Comparison.turn_eq _ _

/-- Reverse the two original affine rays and both vector signs, retaining the inverse full lift. -/
public theorem portComparison_reverse_neg (axis : Axis) (forward : Bool) (first last : Canonical)
    (firstPositive : 0 < orientedValue forward (axis.read first))
    (lastPositive : 0 < orientedValue forward (axis.read last)) :
    (portComparison axis (!forward) (-last) (-first) (portComparison_neg_pos axis forward last lastPositive)
      (portComparison_neg_pos axis forward first firstPositive)).val.traversal.turn =
      (portComparison axis forward first last firstPositive lastPositive).val.traversal.turn.inverse := by
  let pair (ray : Canonical) : Pair Rational 1 := ⟨ray.re, ray.im⟩
  let left := Comparison.raySegment (pair first) (pair last)
  let right := Comparison.raySegment (pair (-last)) (pair (-first))
  let raw : Comparison left 1 := (portComparison axis forward first last firstPositive lastPositive).val
  let reversed : Comparison right 1 := (portComparison axis (!forward) (-last) (-first)
    (portComparison_neg_pos axis forward last lastPositive)
    (portComparison_neg_pos axis forward first firstPositive)).val
  let imaginary := match axis with | .x => false | .y => true
  have sign (direction : Bool) {a b : Canonical}
      (aPos : 0 < orientedValue direction (axis.read a)) (bPos : 0 < orientedValue direction (axis.read b)) :
      0 < (if imaginary then a.im else a.re) * (if imaginary then b.im else b.re) := by
    cases axis <;> cases direction
    · exact product_pos_of_two_same (aPos.trans_eq (by change -a.re = a.re * (-1); ring1))
        (bPos.trans_eq (by change -b.re = b.re * (-1); ring1))
    · exact Arithmetic.mul_pos_direct aPos bPos
    · exact product_pos_of_two_same (aPos.trans_eq (by change -a.im = a.im * (-1); ring1))
        (bPos.trans_eq (by change -b.im = b.im * (-1); ring1))
    · exact Arithmetic.mul_pos_direct aPos bPos
  have real (time : Rational) : left.realPart.eval time = first.re + time * (last.re - first.re) := by
    change (segment coordinatePolynomial first last).realPart.eval time = _
    exact coordinate_real first last time
  have imag (time : Rational) : left.imagPart.eval time = first.im + time * (last.im - first.im) := by
    change (segment coordinatePolynomial first last).imagPart.eval time = _
    exact coordinate_imaginary first last time
  have opposed (time : Rational) : value right 1 time = -value left 1 (1 - time) := by
    let source : Pair Rational 1 :=
      ⟨first.re + (1 - time) * (last.re - first.re), first.im + (1 - time) * (last.im - first.im)⟩
    let target : Pair Rational 1 :=
      ⟨-last.re + time * (-first.re - -last.re), -last.im + time * (-first.im - -last.im)⟩
    have sourceRead : value left 1 (1 - time) = source :=
      Comparison.raySegment_value (pair first) (pair last) (1 - time)
    have targetRead : value right 1 time = target :=
      Comparison.raySegment_value (pair (-last)) (pair (-first)) time
    have same : target = -source := by
      apply Pair.ext
      · change -last.re + time * (-first.re - -last.re) = -(first.re + (1 - time) * (last.re - first.re))
        ring1
      · change -last.im + time * (-first.im - -last.im) = -(first.im + (1 - time) * (last.im - first.im))
        ring1
    exact targetRead.trans (same.trans (congrArg (fun ray : Pair Rational 1 => -ray) sourceRead.symm))
  have originalUnit := Comparison.raySegment_unit (pair first) (pair last)
  have reversedUnit := Comparison.raySegment_unit (pair (-last)) (pair (-first))
  have originalProducts : Comparison.CoordinateProducts raw imaginary :=
    Comparison.coordinate_products_of_segment first last raw imaginary (sign forward firstPositive lastPositive)
  have reversedProducts : Comparison.CoordinateProducts reversed imaginary :=
    Comparison.coordinate_products_of_segment (-last) (-first) reversed imaginary
      (sign (!forward) (portComparison_neg_pos axis forward last lastPositive)
        (portComparison_neg_pos axis forward first firstPositive))
  change reversed.traversal.turn = raw.traversal.turn.inverse
  exact Comparison.turn_eq_inverse_of_opposite_affine (parameter := 1) (firstEdge := left) (secondEdge := right)
    raw reversed first last real imag
    originalUnit.1 originalUnit.2 reversedUnit.1 reversedUnit.2 opposed imaginary imaginary
    originalProducts reversedProducts

/-- An original affine port ray together with strict membership in its selected half-plane. -/
public abbrev PortRay (axis : Axis) (forward : Bool) :=
  {ray : Canonical // 0 < orientedValue forward (axis.read ray)}

/-- The actual affine scan of two consecutive original rays in a common strict half-plane. -/
public abbrev PortSegment (axis : Axis) (forward : Bool) :=
  (first : PortRay axis forward) × (last : PortRay axis forward) ×
    Comparison (Comparison.raySegment (⟨first.val.re, first.val.im⟩ : Pair Rational 1)
      (⟨last.val.re, last.val.im⟩ : Pair Rational 1)) 1

variable {axis : Axis} {forward : Bool}

/-- The actual source ray and its original half-plane evidence. -/
public abbrev PortSegment.first (row : PortSegment axis forward) : PortRay axis forward :=
  row.1

/-- The actual target ray and its original half-plane evidence. -/
public abbrev PortSegment.last (row : PortSegment axis forward) : PortRay axis forward :=
  row.2.1

/-- The retained mathematical scan of exactly these two directed affine rays. -/
public abbrev PortSegment.scan (row : PortSegment axis forward) :
    Comparison (Comparison.raySegment (⟨row.first.val.re, row.first.val.im⟩ : Pair Rational 1)
      (⟨row.last.val.re, row.last.val.im⟩ : Pair Rational 1)) 1 :=
  row.2.2

/-- Read an original directed affine scan once, retaining its exact endpoints. -/
public def PortSegment.between {axis : Axis} {forward : Bool} (first last : PortRay axis forward) :
    PortSegment axis forward :=
  ⟨first, last, (portComparison axis forward first.val last.val first.property last.property).val⟩

/-- The actual cached scan retains the supplied original source ray. -/
public theorem PortSegment.between_first (first last : PortRay axis forward) :
    (PortSegment.between first last).first = first := (rfl)

/-- The actual cached scan retains the supplied original target ray. -/
public theorem PortSegment.between_last (first last : PortRay axis forward) :
    (PortSegment.between first last).last = last := (rfl)

/-- Read the exact lifted turn of the retained original affine scan. -/
public def PortSegment.turn {axis : Axis} {forward : Bool} (row : PortSegment axis forward) : Lifted (1 : Rational) :=
  row.scan.traversal.turn

/-- The retained row's lift is the traversal of its original affine scan. -/
public theorem PortSegment.turn_read (row : PortSegment axis forward) :
    row.turn = row.scan.traversal.turn := (rfl)

/-- The cached two-ray row reads exactly the original port comparison. -/
public theorem PortSegment.between_turn (first last : PortRay axis forward) :
    (PortSegment.between first last).turn =
      (portComparison axis forward first.val last.val first.property last.property).val.traversal.turn := (rfl)

/-- The single ray's constant affine scan gives the zero lifted turn. -/
public theorem PortSegment.between_self (ray : PortRay axis forward) :
    (PortSegment.between ray ray).turn = Lifted.zero (by decide +kernel : (0 : Rational) < 1) := by
  rw [PortSegment.between_turn]
  let turn := (portComparison axis forward ray.val ray.val ray.property ray.property).val.traversal.turn
  have same : Lifted.compose turn turn = turn :=
    portComparison_compose axis forward ray.val ray.val ray.val ray.property ray.property ray.property
  exact Lifted.compose_left_cancel turn turn (Lifted.zero (by decide +kernel))
    (same.trans (Lifted.compose_zero (by decide +kernel) turn).symm)

/-- Retain the actual directed affine scan for each consecutive pair in the supplied original ray word. -/
@[expose] public def portWordSegments {axis : Axis} {forward : Bool} (first last : PortRay axis forward) :
    List (PortRay axis forward) → List (PortSegment axis forward)
  | [] => [PortSegment.between first last]
  | next :: inside => PortSegment.between first next :: portWordSegments next last inside

/-- An original affine ray word with no internal ray contains its one direct scan. -/
public theorem portWordSegments_nil (first last : PortRay axis forward) :
    portWordSegments first last [] = [PortSegment.between first last] := (rfl)

/-- The first original inner ray precedes the retained suffix of the affine word. -/
public theorem portWordSegments_cons (first next last : PortRay axis forward) (inside : List (PortRay axis forward)) :
    portWordSegments first last (next :: inside) =
      PortSegment.between first next :: portWordSegments next last inside := (rfl)

/-- The complete original affine word reads its actual retained scans. -/
public def portWordTurn {axis : Axis} {forward : Bool} (first last : PortRay axis forward)
    (inside : List (PortRay axis forward)) : Lifted (1 : Rational) :=
  Lifted.sum (by decide +kernel) PortSegment.turn (portWordSegments first last inside)

/-- The original word's lift sums exactly the scans of its original adjacent rays. -/
public theorem portWordTurn_read {axis : Axis} {forward : Bool} (first last : PortRay axis forward)
    (inside : List (PortRay axis forward)) :
    portWordTurn first last inside =
      Lifted.sum (by decide +kernel) PortSegment.turn (portWordSegments first last inside) := (rfl)

/-- The finite affine ray word in one half-plane has the exact original endpoint turn.

Every intermediate turn is an actual scan of two consecutive rays. Replacing
them by the endpoint scan keeps the whole signed lift, including its carry.
-/
public theorem portWordTurn_eq {axis : Axis} {forward : Bool}
    (first last : PortRay axis forward) (inside : List (PortRay axis forward)) :
    portWordTurn first last inside =
      (portComparison axis forward first.val last.val first.property last.property).val.traversal.turn := by
  induction inside generalizing first with
  | nil =>
    exact Lifted.sum_singleton (by decide +kernel) PortSegment.turn (PortSegment.between first last)
  | cons next inside ih =>
    change Lifted.compose ((PortSegment.between first next).turn) (portWordTurn next last inside) = _
    rw [ih]
    exact portComparison_compose axis forward first.val next.val last.val
      first.property next.property last.property

/-- The two actual endpoint connectors attach a retained affine word to two exterior wall rays. -/
public theorem portWordTurn_attach {axis : Axis} {forward : Bool}
    (entry exit first last : PortRay axis forward) (inside : List (PortRay axis forward)) :
    Lifted.compose
      (portComparison axis forward entry.val first.val entry.property first.property).val.traversal.turn
      (Lifted.compose (portWordTurn first last inside)
        (portComparison axis forward last.val exit.val last.property exit.property).val.traversal.turn) =
      (portComparison axis forward entry.val exit.val entry.property exit.property).val.traversal.turn := by
  rw [portWordTurn_eq, portComparison_compose, portComparison_compose]

end Purelib.Geometry.Surfaces.Implicit.Graph
