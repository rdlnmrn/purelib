module

public import Purelib.Polynomial.Winding.Box.Basic
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
public import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Winding.Polygon.Subdivision
import Purelib.Polynomial.Winding.Polygon.Reverse
import Purelib.Polynomial.Dense.Gaussian.Path.Box.Sides
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Geometry.Rational.Affine.Axis
import Purelib.Data.Gaussian.Cast.Imaginary
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-!
# Winding of the original dyadic rectangle perimeter words

The retained horizontal and vertical words restrict the same two affine
coordinate lines. Finite index additivity recovers each unsplit side, and
the original reversed words retain the opposite orientation. The complete
ordered perimeter therefore has its original rectangle's exact winding.
-/

public section

namespace Purelib.Polynomial.Winding.Box.Walk

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Path.Box
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)

/-- The original ordered horizontal dyadic word has the full unsplit side's polynomial winding.

The polynomial is nonzero throughout the displayed closed interval. Each
dyadic restriction remains on that same horizontal line, and consecutive
finite Cauchy indices telescope through the retained midpoint.
-/
theorem horizontal_sum (polynomial : CoefficientPolynomial) (depth : Nat)
    (lower upper height : Fraction.Rational) (ordered : lower ≤ upper)
    (nonzero : ∀ time, lower ≤ time ∧ time ≤ upper → polynomial.eval (⟨time, height⟩ : Canonical) ≠ 0) :
    ((PreparedBoxBoundary.horizontalEdges depth lower upper height).map fun edge =>
      (Dense.Gaussian.Path.Segment.segment polynomial edge.1 edge.2).doubledWinding).sum =
        (Sides.horizontalEdge polynomial height lower upper).doubledWinding := by
  induction depth generalizing lower upper with
  | zero =>
      have source := nonzero lower ⟨Fraction.Order.Basic.le_refl _, ordered⟩
      have atSource : Affine.line (Gaussian.Cast.Imaginary.horizontalBase height)
          Gaussian.Constants.horizontalDirection lower = (⟨lower, height⟩ : Canonical) :=
        Affine.Axis.line_horizontal height lower
      have winding := Winding.Polygon.Subdivision.segmentRaw_eq_ofLine polynomial
        (Gaussian.Cast.Imaginary.horizontalBase height) Gaussian.Constants.horizontalDirection lower upper
        (atSource.symm ▸ source)
      rewrite [Affine.Axis.line_horizontal, Affine.Axis.line_horizontal] at winding
      exact (Int.add_zero _).trans winding
  | succ depth previous =>
      have middle := PreparedBoxPartitions.midpoint_between ordered
      rewrite [PreparedBoxBoundary.horizontalEdges, List.Map.map_append,
        List.Fold.sum_append Int.Arithmetic.zero_add Int.Arithmetic.add_assoc,
        previous lower _ middle.1 (fun time inside =>
          nonzero time ⟨inside.1, Fraction.Order.Basic.le_trans _ _ _ inside.2 middle.2⟩),
        previous _ upper middle.2 (fun time inside =>
          nonzero time ⟨Fraction.Order.Basic.le_trans _ _ _ middle.1 inside.1, inside.2⟩)]
      exact Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding_restrict_add
        (Sides.horizontalEdge polynomial height lower upper) lower (PreparedBoxPartitions.midpoint lower upper) upper

/-- The original ordered vertical dyadic word has the full unsplit side's polynomial winding.

The displayed closed interval retains nonzero polynomial values on its
same vertical line. Midpoint restrictions preserve the original coordinate
polynomials, so their finite Cauchy indices add to the complete side index.
-/
theorem vertical_sum (polynomial : CoefficientPolynomial) (depth : Nat)
    (horizontal lower upper : Fraction.Rational) (ordered : lower ≤ upper)
    (nonzero : ∀ time, lower ≤ time ∧ time ≤ upper → polynomial.eval (⟨horizontal, time⟩ : Canonical) ≠ 0) :
    ((PreparedBoxBoundary.verticalEdges depth horizontal lower upper).map fun edge =>
      (Dense.Gaussian.Path.Segment.segment polynomial edge.1 edge.2).doubledWinding).sum =
        (Sides.verticalEdge polynomial horizontal lower upper).doubledWinding := by
  induction depth generalizing lower upper with
  | zero =>
      have source := nonzero lower ⟨Fraction.Order.Basic.le_refl _, ordered⟩
      have atSource : Affine.line (Gaussian.Cast.Winding.verticalBase horizontal)
          Gaussian.Constants.imaginaryUnit lower = (⟨horizontal, lower⟩ : Canonical) :=
        Affine.Axis.line_vertical horizontal lower
      have winding := Winding.Polygon.Subdivision.segmentRaw_eq_ofLine polynomial
        (Gaussian.Cast.Winding.verticalBase horizontal) Gaussian.Constants.imaginaryUnit lower upper
        (atSource.symm ▸ source)
      rewrite [Affine.Axis.line_vertical, Affine.Axis.line_vertical] at winding
      exact (Int.add_zero _).trans winding
  | succ depth previous =>
      have middle := PreparedBoxPartitions.midpoint_between ordered
      rewrite [PreparedBoxBoundary.verticalEdges, List.Map.map_append,
        List.Fold.sum_append Int.Arithmetic.zero_add Int.Arithmetic.add_assoc,
        previous lower _ middle.1 (fun time inside =>
          nonzero time ⟨inside.1, Fraction.Order.Basic.le_trans _ _ _ inside.2 middle.2⟩),
        previous _ upper middle.2 (fun time inside =>
          nonzero time ⟨Fraction.Order.Basic.le_trans _ _ _ middle.1 inside.1, inside.2⟩)]
      exact Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding_restrict_add
        (Sides.verticalEdge polynomial horizontal lower upper) lower (PreparedBoxPartitions.midpoint lower upper) upper

/-- The complete original ordered dyadic perimeter has exactly its rectangle's polynomial winding.

The same retained boundary clearance supplies every side's nonzero values.
Positive bottom and right words and reversed top and left words keep their
original occurrence order and the exact four oriented side contributions.
-/
theorem boundary_sum (polynomial : CoefficientPolynomial) (box : Rational.Box)
    (clearance : BoundaryClearance polynomial box) (depth : Nat) :
    ((PreparedBoxBoundary.boundaryEdges depth box).map fun edge =>
      (Dense.Gaussian.Path.Segment.segment polynomial edge.1 edge.2).doubledWinding).sum =
        Winding.Box.Basic.quadrupledBoxWinding polynomial box := by
  have horizontal (height : Fraction.Rational) (inside : box.yLower ≤ height ∧ height ≤ box.yUpper)
      (side : height = box.yLower ∨ height = box.yUpper) :
      ∀ time, box.xLower ≤ time ∧ time ≤ box.xUpper →
        polynomial.eval (⟨time, height⟩ : Canonical) ≠ 0 := by
    intro time bounds
    apply clearance.eval_ne_zero
    exact ⟨⟨bounds.1, bounds.2, inside.1, inside.2⟩,
      Or.inr (Or.inr side)⟩
  have vertical (horizontal : Fraction.Rational) (inside : box.xLower ≤ horizontal ∧ horizontal ≤ box.xUpper)
      (side : horizontal = box.xLower ∨ horizontal = box.xUpper) :
      ∀ time, box.yLower ≤ time ∧ time ≤ box.yUpper →
        polynomial.eval (⟨horizontal, time⟩ : Canonical) ≠ 0 := by
    intro time bounds
    apply clearance.eval_ne_zero
    refine ⟨⟨inside.1, inside.2, bounds.1, bounds.2⟩, ?_⟩
    cases side with
    | inl same => exact Or.inl same
    | inr same => exact Or.inr (Or.inl same)
  rewrite [PreparedBoxBoundary.boundaryEdges, List.Map.map_append, List.Map.map_append, List.Map.map_append,
    List.Fold.sum_append Int.Arithmetic.zero_add Int.Arithmetic.add_assoc,
    List.Fold.sum_append Int.Arithmetic.zero_add Int.Arithmetic.add_assoc,
    List.Fold.sum_append Int.Arithmetic.zero_add Int.Arithmetic.add_assoc,
    PreparedBoxBoundary.reverseEdges, PreparedBoxBoundary.reverseEdges,
    Winding.Polygon.Basic.pathSum_reverse, Winding.Polygon.Basic.pathSum_reverse,
    horizontal_sum polynomial depth _ _ _ box.x_valid
      (horizontal box.yLower ⟨Fraction.Order.Basic.le_refl _, box.y_valid⟩ (Or.inl rfl)),
    horizontal_sum polynomial depth _ _ _ box.x_valid
      (horizontal box.yUpper ⟨box.y_valid, Fraction.Order.Basic.le_refl _⟩ (Or.inr rfl)),
    vertical_sum polynomial depth _ _ _ box.y_valid
      (vertical box.xLower ⟨Fraction.Order.Basic.le_refl _, box.x_valid⟩ (Or.inl rfl)),
    vertical_sum polynomial depth _ _ _ box.y_valid
      (vertical box.xUpper ⟨box.x_valid, Fraction.Order.Basic.le_refl _⟩ (Or.inr rfl)),
    Winding.Box.Basic.quadrupledBoxWinding_eq]
  have top := Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding_reverse
    (Sides.horizontalEdge polynomial box.yUpper box.xLower box.xUpper)
  have left := Dense.Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding_reverse
    (Sides.verticalEdge polynomial box.xLower box.yLower box.yUpper)
  change (Sides.horizontalEdge polynomial box.yUpper box.xUpper box.xLower).doubledWinding = _ at top
  change (Sides.verticalEdge polynomial box.xLower box.yUpper box.yLower).doubledWinding = _ at left
  rewrite [top, left]
  ring1

/-- Reversing the same complete dyadic perimeter negates its rectangle's exact polynomial winding. -/
theorem inward_sum (polynomial : CoefficientPolynomial) (box : Rational.Box)
    (clearance : BoundaryClearance polynomial box) (depth : Nat) :
    ((PreparedBoxBoundary.reverseEdges (PreparedBoxBoundary.boundaryEdges depth box)).map fun edge =>
      (Dense.Gaussian.Path.Segment.segment polynomial edge.1 edge.2).doubledWinding).sum =
        -Winding.Box.Basic.quadrupledBoxWinding polynomial box :=
  (Winding.Polygon.Basic.pathSum_reverse polynomial _).trans (congrArg Neg.neg (boundary_sum _ _ clearance depth))

end Purelib.Polynomial.Winding.Box.Walk
