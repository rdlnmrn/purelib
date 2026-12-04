module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenChart
-- Use the exact retained contact window strip and its polynomial ordinates.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillChart
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Box
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Signed period Green on the original filled contact window -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_of_nonnegative)
open Interval (Bounds)
open Interval.Bisection (midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow signedPivot windowMap windowMap_defined windowMap_eval windowMap_determinant
  windowMatrix windowStrip windowStrip_membership windowStrip_upperAt point pivotSpan tubeBox tubeBox_contains)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {window : Bounds} (saved : FilledWindow piece window rootDepth)

/-- Compose the original forward strip interpolation with its positive physical contact map. -/
@[expose] public def contactWindowMap : RationalMap := (windowMap piece).compose saved.strip.forward

/-- The retained physical contact chart uses the same unit denominators as the two constituent maps. -/
private theorem contactWindow_unit : (contactWindowMap saved).UnitDenominators := by
  have units := saved.strip.forward_unit rfl rfl
  have composed (index : Fin 2) : (environment (contactWindowMap saved) index).denominator = Sparse.constant 1 := by
    have outer : (environment (windowMap piece) index).denominator = Sparse.constant 1 :=
      RationalMap.Affine.coordinate_denominator (windowMatrix piece) ⟨0, 0⟩ index
    unfold contactWindowMap
    rw [RationalMap.coordinate_compose, RationalFunction.compose_of_unit_coordinates _ _ units.coordinate_denominator]
    change ((environment (windowMap piece) index).denominator.compose _) = _
    rw [outer, Sparse.compose_constant]
  exact ⟨composed 0, composed 1⟩

/-- Orienting the original pivot twice recovers exactly the original coordinate. -/
private theorem signedPivot_twice (value : Rational) : signedPivot piece (signedPivot piece value) = value := by
  unfold signedPivot
  cases (piece.port false).rising <;>
    simp only [-eq_self, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- The original checked midpoint is contained in its unchanged contact pivot span. -/
private theorem retainedMidpoint {range : Bounds} (inside : range.Refines (pivotSpan piece)) :
    (pivotSpan piece).Contains (midpoint range) :=
  ⟨inside.1.trans (lower_le_midpoint range), (midpoint_le_upper range).trans inside.2⟩

/-- The same original strip point is a filled physical point at its original clock and pivot. -/
private theorem stripPoint (tag : Canonical) (inside : saved.strip.box.Contains tag) :
    saved.strip.Contains (saved.strip.forward.eval ⟨tag.re, tag.im⟩) := by
  have x : saved.strip.horizontal.Contains tag.re := ⟨inside.1, inside.2.1⟩
  have y : (0 : Rational) ≤ tag.im ∧ tag.im ≤ 1 := ⟨inside.2.2.1, inside.2.2.2⟩
  let low := saved.strip.lowerAt tag.re
  let high := saved.strip.upperAt tag.re
  have height : 0 ≤ high - low := Arithmetic.sub_nonneg_direct (saved.regular.ordered _ x).le
  rw [GraphStrip.forward_eval saved.regular _ x]
  refine ⟨x, ?_, ?_⟩
  · change low ≤ low + tag.im * (high - low)
    exact (show low = low + (0 : Rational) by ring1).trans_le
      (Arithmetic.add_le_add_direct le_rfl (Arithmetic.mul_nonneg_direct y.1 height))
  · change low + tag.im * (high - low) ≤ high
    have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct y.2 height
    exact (Arithmetic.add_le_add_direct le_rfl upper).trans_eq (by ring1)

/-- Each original coordinate of the window map remains in the original clock and pivot rectangle. -/
private theorem contactWindow_contains (tag : Canonical) (inside : saved.strip.box.Contains tag) :
    let image := (contactWindowMap saved).eval ⟨tag.re, tag.im⟩
    (tubeBox piece window (pivotSpan piece)).Contains ⟨image.x, image.y⟩ := by
  let original : Point Rational := ⟨tag.re, tag.im⟩
  let chart := saved.strip.forward.eval original
  let pivot := signedPivot piece chart.y
  have atChart : chart = ⟨chart.x, signedPivot piece pivot⟩ := by
    apply Point.ext
    · rfl
    · exact (signedPivot_twice chart.y).symm
  have retained : saved.strip.Contains chart := stripPoint saved tag inside
  rw [atChart] at retained
  have membership := (windowStrip_membership piece window saved.positive (retainedMidpoint saved.tube.within)
    (retainedMidpoint saved.lastWithin) chart.x pivot).mp retained
  dsimp only
  unfold contactWindowMap
  rw [RationalMap.compose_eval _ _ original ((saved.strip.forward_unit rfl rfl).defined original)
    (windowMap_defined piece chart)]
  change (tubeBox piece window (pivotSpan piece)).Contains
    ⟨((windowMap piece).eval chart).x, ((windowMap piece).eval chart).y⟩
  rw [atChart, windowMap_eval]
  exact tubeBox_contains piece membership.1 membership.2.1

/-- The exact physical contact chart Jacobian is the original polynomial strip height. -/
public theorem contactWindow_determinant (tag : Canonical) (inside : saved.strip.box.Contains tag) :
    (RationalMap.Expressions.ofMap (contactWindowMap saved)).determinant.eval (environment
      (⟨tag.re, tag.im⟩ : Point Rational)) = saved.strip.upperAt tag.re - saved.strip.lowerAt tag.re := by
  have x : saved.strip.horizontal.Contains tag.re := ⟨inside.1, inside.2.1⟩
  let original : Point Rational := ⟨tag.re, tag.im⟩
  have value := RationalMap.Expressions.determinant_compose
    (RationalMap.Expressions.ofMap (windowMap piece)) (RationalMap.Expressions.ofMap saved.strip.forward)
    (RationalMap.Expressions.ofMap (contactWindowMap saved)) original
    ((saved.strip.forward_unit rfl rfl).defined original) (windowMap_defined piece (saved.strip.forward.eval original))
  rw [windowMap_determinant, one_mul, GraphStrip.determinant_eval saved.regular _ _ x] at value
  exact value

/-- The original physical pivot span gives a nonnegative Jacobian ceiling on every canvas tag. -/
private theorem contactWindow_bound (tag : Canonical) (inside : saved.strip.box.Contains tag) :
    Fraction.abs ((RationalMap.Expressions.ofMap (contactWindowMap saved)).determinant.eval (environment
      (⟨tag.re, tag.im⟩ : Point Rational))) ≤ (pivotSpan piece).width := by
  rw [contactWindow_determinant saved tag inside]
  let lo := saved.strip.lowerAt tag.re
  let hi := saved.strip.upperAt tag.re
  have x : saved.strip.horizontal.Contains tag.re := ⟨inside.1, inside.2.1⟩
  have ordered : lo ≤ hi := (saved.regular.ordered _ x).le
  let pivot := signedPivot piece lo
  have pointIn : saved.strip.Contains ⟨tag.re, signedPivot piece pivot⟩ := by
    change saved.strip.Contains ⟨tag.re, signedPivot piece (signedPivot piece lo)⟩
    rw [signedPivot_twice]
    exact ⟨x, le_rfl, ordered⟩
  have membership := (windowStrip_membership piece window saved.positive (retainedMidpoint saved.tube.within)
    (retainedMidpoint saved.lastWithin) tag.re pivot).mp pointIn
  have lower : (orientedRange (!(piece.port false).rising) (pivotSpan piece)).lower ≤ lo := by
    have oriented := orientedRange_contains (!(piece.port false).rising) membership.2.1
    dsimp only [pivot] at oriented
    change (orientedRange (!(piece.port false).rising) (pivotSpan piece)).Contains
      (signedPivot piece (signedPivot piece lo)) at oriented
    rw [signedPivot_twice] at oriented
    exact oriented.1
  have upper : hi = (orientedRange (!(piece.port false).rising) (pivotSpan piece)).upper :=
    windowStrip_upperAt piece window _ _ tag.re
  have scale : (orientedRange (!(piece.port false).rising) (pivotSpan piece)).width = (pivotSpan piece).width := by
    cases (piece.port false).rising
    · rfl
    · change -(pivotSpan piece).lower - -(pivotSpan piece).upper = (pivotSpan piece).upper - (pivotSpan piece).lower
      ring1
  change Fraction.abs (hi - lo) ≤ _
  rw [abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered), ← scale, upper]
  exact Arithmetic.sub_le_sub_left_direct lower _

/-- Read the original signed Gaussian lower-anchor area of the retained contact window. -/
@[expose] public def periodContactWindowArea (height : Sparse Rational 2) (grid : Quadrature)
    (depth : Nat) : Rational :=
  graphMappedArea saved.strip.box height (RationalMap.Expressions.ofMap (contactWindowMap saved)) grid depth

/-- Read the original positive directed boundary of the same retained contact window. -/
@[expose] public def periodContactWindowBoundary (height : Sparse Rational 2) (grid clock : Quadrature) :
    Rational :=
  graphMappedBoundary saved.strip.box height (RationalMap.Expressions.ofMap (contactWindowMap saved)) grid clock

/-- A computed normalized Green fee for the original regular kept contact window.

The area and directed boundary use the very same original composite map on
its original horizontal clock domain and unit vertical coordinate.
-/
public def periodContactWindowGreen (height : Sparse Rational 2) (grid clock : Quadrature) :
    {fee : Rational // 0 ≤ fee ∧
      Fraction.abs (periodContactWindowArea saved height grid clock.depth +
        periodContactWindowBoundary saved height grid clock) ≤ fee} :=
  graphMappedGreen saved.strip.box height (RationalMap.Expressions.ofMap (contactWindowMap saved))
    (contactWindow_unit saved) (tubeBox piece window (pivotSpan piece)) (contactWindow_contains saved)
    (pivotSpan piece).width (contactWindow_bound saved) grid clock

end Purelib.Geometry.Surfaces.Implicit.Graph
