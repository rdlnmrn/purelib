module

public import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets
import Purelib.Polynomial.Winding.Polygon.Coordinate.EdgeSides
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Collar.Interpolation
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment

/-! # Local query winding on the original common-width offset sides -/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear

/-- Each strict side of an original edge determines its common-width offset winding near a paid query.

The selected-point clearance and interpolated original direction determine
a smaller positive paid width inside the same retained clearance ball.
Its appropriate signed offset has the query's strict side reading. Local
chord invariance, original edge interpolation and positive-width invariance
then return that reading to the original computed common width.
-/
theorem cyclicSum_eq_offset_sides_of_nearby {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance)
    (selected : Fin count) (parameter : Fraction.Rational)
    (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1)
    (prepared : Boundary.Clearance positive coordinates
      (Boundary.point positive coordinates selected parameter)
      (fun edge => decide (edge ≠ selected)))
    (query : Canonical)
    (queryClose :
      Norm.Basic.normSq (query - Boundary.point positive coordinates selected parameter) <
        prepared.val) :
    let width := Collar.widthRequest positive coordinates (fun index => (directions index).val)
      allowance
    let total (point : Canonical) : Int := (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate point) (coordinates edge)
        (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
    (Triangle.determinant (coordinates selected)
        (coordinates (Successor.cyclicSuccessor positive selected)) query < 0 →
      total query = total (Collar.point (coordinates selected) (directions selected).val width)) ∧
      (0 < Triangle.determinant (coordinates selected)
          (coordinates (Successor.cyclicSuccessor positive selected)) query →
        total query = total (Collar.point (coordinates selected) (-(directions selected).val) width)) := by
  let width := Collar.widthRequest positive coordinates (fun index => (directions index).val)
    allowance
  let total (point : Canonical) : Int := (List.ofFn fun edge : Fin count =>
    (Path.Segment.segment (Translated.translatedCoordinate point) (coordinates edge)
      (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
  let next := Successor.cyclicSuccessor positive selected
  let first := coordinates selected
  let last := coordinates next
  let firstDirection := (directions selected).val
  let lastDirection := (directions next).val
  let normal := line firstDirection (lastDirection - firstDirection) parameter
  let center := Boundary.point positive coordinates selected parameter
  let localWidth := min width (Collar.displacementRequest normal prepared.val)
  let right := Collar.point center normal localWidth
  let left := Collar.point center (-normal) localWidth
  change (Triangle.determinant first last query < 0 →
      total query = total (Collar.point first firstDirection width)) ∧
    (0 < Triangle.determinant first last query →
      total query = total (Collar.point first (-firstDirection) width))
  have forward (edge : Fin count) := Boundary.directions_forward directions edge
  have widthPositive : 0 < width :=
    Collar.widthRequest_positive positive coordinates (fun index => (directions index).val)
      allowancePositive forward
  have localPositive : 0 < localWidth := Basic.lt_min widthPositive
    (Collar.displacementRequest_positive normal prepared.property.1)
  have localPaid : localWidth ≤
      Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance :=
    Basic.min_le_left _ _
  have rightClose : Norm.Basic.normSq (right - center) < prepared.val :=
    Collar.point_close center normal localPositive (Basic.min_le_right _ _)
  have leftPaid : localWidth ≤ Collar.displacementRequest (-normal) prepared.val := by
    rewrite [Collar.displacementRequest_neg]
    exact Basic.min_le_right _ _
  have leftClose : Norm.Basic.normSq (left - center) < prepared.val :=
    Collar.point_close center (-normal) localPositive leftPaid
  have projected := Box.coordinate_between
    ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
    ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ parameterUnit
      (first := Collar.projection first last firstDirection)
      (last := Collar.projection first last lastDirection)
  have normalPositive : 0 < Collar.projection first last normal := by
    rewrite [Collar.projection_direction_line]
    have floorPositive := Basic.lt_min (forward selected).1 (forward selected).2
    exact ⟨Basic.le_trans _ _ _ floorPositive.1 projected.1,
      fun reverse => floorPositive.2 (Basic.le_trans _ _ _ projected.1 reverse)⟩
  have weightedPositive := Arithmetic.mul_pos_direct localPositive normalPositive
  have rightNegative : Triangle.determinant first last right < 0 := by
    change Triangle.determinant first last
      (Collar.point (line first (last - first) parameter) normal localWidth) < 0
    rewrite [(Collar.point_line_determinants first last normal localWidth parameter).1]
    simpa only [neg_zero] using Arithmetic.neg_lt_neg_direct weightedPositive
  have leftPositive : 0 < Triangle.determinant first last left := by
    change 0 < Triangle.determinant first last
      (Collar.point (line first (last - first) parameter) (-normal) localWidth)
    rewrite [(Collar.point_line_determinants first last normal localWidth parameter).2]
    exact weightedPositive
  have along := cyclicSum_offset_edge_eq positive coordinates directions allowance
    allowancePositive separated localPositive localPaid selected parameter parameterUnit
  have widths := cyclicSum_offset_widths_eq positive coordinates directions allowance
    allowancePositive separated localPositive widthPositive localPaid (Basic.le_refl _) selected
  have rightRead :=
    Collar.point_line first last firstDirection lastDirection localWidth parameter
  have leftRead :=
    Collar.point_line_neg first last firstDirection lastDirection localWidth parameter
  have rightSame : total right = total (Collar.point first firstDirection width) :=
    ((congrArg total rightRead).symm.trans along.1).trans widths.1.symm
  have leftSame : total left = total (Collar.point first (-firstDirection) width) :=
    ((congrArg total leftRead).symm.trans along.2).trans widths.2.symm
  constructor
  · intro queryNegative
    have same : total query = total right :=
      cyclicSum_eq_of_edge_sides positive coordinates selected parameter right query prepared
        rightClose queryClose (.inr ⟨rightNegative, queryNegative⟩)
    exact same.trans rightSame
  · intro queryPositive
    have same : total query = total left :=
      cyclicSum_eq_of_edge_sides positive coordinates selected parameter left query prepared
        leftClose queryClose (.inl ⟨leftPositive, queryPositive⟩)
    exact same.trans leftSame

/-- A paid query off an original edge's supporting line has one of its common-width side windings.

The selected-point clearance and interpolated original direction determine
a smaller positive paid width inside the same retained clearance ball.
Its appropriate signed offset has the query's strict side reading. Local
chord invariance, original edge interpolation and positive-width invariance
then return that reading to the original computed common width.
-/
theorem cyclicSum_eq_offset_side_of_nearby {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance)
    (selected : Fin count) (parameter : Fraction.Rational)
    (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1)
    (prepared : Boundary.Clearance positive coordinates
      (Boundary.point positive coordinates selected parameter)
      (fun edge => decide (edge ≠ selected)))
    (query : Canonical)
    (queryClose :
      Norm.Basic.normSq (query - Boundary.point positive coordinates selected parameter) <
        prepared.val)
    (querySideNonzero : Triangle.determinant (coordinates selected)
      (coordinates (Successor.cyclicSuccessor positive selected)) query ≠ 0) :
    let width := Collar.widthRequest positive coordinates (fun index => (directions index).val)
      allowance
    let total (point : Canonical) : Int := (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate point) (coordinates edge)
        (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
    total query = total (Collar.point (coordinates selected) (directions selected).val width) ∨
      total query =
        total (Collar.point (coordinates selected) (-(directions selected).val) width) := by
  have sides := cyclicSum_eq_offset_sides_of_nearby positive coordinates directions allowance
    allowancePositive separated selected parameter parameterUnit prepared query queryClose
  rcases Basic.le_total (Triangle.determinant (coordinates selected)
    (coordinates (Successor.cyclicSuccessor positive selected)) query) 0 with nonpositive | nonnegative
  · have queryNegative : Triangle.determinant (coordinates selected)
        (coordinates (Successor.cyclicSuccessor positive selected)) query < 0 :=
      ⟨nonpositive, fun reverse => querySideNonzero
        (Basic.le_antisymm _ _ nonpositive reverse)⟩
    exact .inl (sides.1 queryNegative)
  · have queryPositive : 0 < Triangle.determinant (coordinates selected)
        (coordinates (Successor.cyclicSuccessor positive selected)) query :=
      ⟨nonnegative, fun reverse => querySideNonzero
        (Basic.le_antisymm _ _ reverse nonnegative)⟩
    exact .inr (sides.2 queryPositive)

end Purelib.Polynomial.Winding.Polygon.Coordinate
