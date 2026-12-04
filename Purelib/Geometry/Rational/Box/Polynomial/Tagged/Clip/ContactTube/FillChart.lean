module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillWindow
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip
public import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Positive graph charts for the original affine contact fillings -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval
open Interval.Bisection (Bracket lower_lt_midpoint midpoint_lt_upper)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth)

/-- A signed pivot turns the original forward-clock coordinates into a positive physical chart. -/
@[expose] public def signedPivot (coordinate : Rational) : Rational :=
  orientedValue (!(piece.port false).rising) coordinate

/-- The same original planar signed-permutation matrix maps the forward clock and pivot to the physical graph plane. -/
@[expose] public def windowMatrix : Matrix Rational :=
  let across := orientedValue piece.forwardClock 1
  let up := signedPivot piece 1
  match (piece.port false).axis with
  | .x => ⟨0, up, across, 0⟩
  | .y => ⟨across, 0, 0, up⟩

/-- The physical affine chart has positive unit area and orientation. -/
public theorem windowMatrix_det : (windowMatrix piece).determinant = 1 := by
  unfold windowMatrix signedPivot ContactPiece.forwardClock
  dsimp only
  cases (piece.port false).axis <;> cases (piece.port false).rising <;>
    simp only [-eq_self, Matrix.determinant, orientedValue, Bool.not,
      ite_eq_left (rfl : true = true), ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> decide +kernel

/-- The exact affine map of the original contact window to the physical parameter plane. -/
@[expose] public def windowMap : RationalMap := RationalMap.Affine.ofMatrix (windowMatrix piece) ⟨0, 0⟩

/-- Derivatives of the actual original affine map give positive unit determinant at every point. -/
public theorem windowMap_determinant (expressions : RationalMap.Expressions (windowMap piece))
    (native : Point Rational) : expressions.determinant.eval (Point.environment native) = 1 :=
  (RationalMap.Affine.determinant (windowMatrix piece) ⟨0, 0⟩ rfl expressions native).trans (windowMatrix_det piece)

/-- The original affine map is defined on its entire rational parameter plane. -/
public theorem windowMap_defined (native : Point Rational) : (windowMap piece).Defined native :=
  RationalMap.Affine.defined (windowMatrix piece) ⟨0, 0⟩ native

/-- The affine chart reads the original fibre at the same signed clock and physical pivot. -/
public theorem windowMap_eval (time pivot : Rational) :
    (windowMap piece).eval ⟨time, signedPivot piece pivot⟩ =
      ⟨(point piece time pivot).re, (point piece time pivot).im⟩ := by
  unfold windowMap
  rw [RationalMap.Affine.eval]
  unfold windowMatrix signedPivot point coordinate ContactPiece.forwardClock
  cases axis : (piece.port false).axis <;> cases rising : (piece.port false).rising <;>
    apply Point.ext <;>
    simp only [-eq_self, axis, rising, Point.Affine.translationPoint, Point.Vector.transform, fiberPoint,
      Axis.replace, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- The clipping chord is an affine ordinate in the genuine positive contact coordinates. -/
@[expose] public def chordOrdinate (window : Bounds) (firstPivot lastPivot : Rational) : Sparse Rational 2 :=
  let first := signedPivot piece firstPivot
  let last := signedPivot piece lastPivot
  let slope := (last - first) / window.width
  (Sparse.constant (first - slope * window.lower)).add ((Sparse.atom 0).mul (Sparse.constant slope))

/-- The existing regular-strip owner represents the kept affine filling in positive original clock coordinates. -/
@[expose] public def windowStrip (window : Bounds) (firstPivot lastPivot : Rational) : GraphStrip :=
  ⟨window, RationalFunction.ofPolynomial (chordOrdinate piece window firstPivot lastPivot),
    RationalFunction.constant (orientedRange (!(piece.port false).rising) (pivotSpan piece)).upper⟩

/-- The lower chart coordinate reads the literal chord interpolation. -/
public theorem windowStrip_lowerAt (window : Bounds) (firstPivot lastPivot time : Rational) :
    (windowStrip piece window firstPivot lastPivot).lowerAt time = signedPivot piece firstPivot +
      (time - window.lower) / window.width * (signedPivot piece lastPivot - signedPivot piece firstPivot) := by
  unfold windowStrip GraphStrip.lowerAt chordOrdinate
  dsimp only
  rw [RationalFunction.eval_ofPolynomial, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_atom,
    Sparse.eval_constant, Sparse.eval_constant, Point.environment_zero]
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The upper chart coordinate is the original constant kept pivot face. -/
public theorem windowStrip_upperAt (window : Bounds) (firstPivot lastPivot time : Rational) :
    (windowStrip piece window firstPivot lastPivot).upperAt time =
      (orientedRange (!(piece.port false).rising) (pivotSpan piece)).upper :=
  RationalFunction.eval_constant _ _

/-- Physical chord filling and the corresponding original strip agree at the actual point. -/
public theorem windowStrip_contains_iff (window : Bounds) (firstPivot lastPivot time pivot : Rational)
    (pivotInside : (pivotSpan piece).Contains pivot) :
    (windowStrip piece window firstPivot lastPivot).Contains ⟨time, signedPivot piece pivot⟩ ↔
      window.Contains time ∧ filled piece window firstPivot lastPivot (point piece time pivot) := by
  let fraction := (time - window.lower) / window.width
  let affine := firstPivot + fraction * (lastPivot - firstPivot)
  have chartUpper := (orientedRange_contains (!(piece.port false).rising) pivotInside).2
  have chord : signedPivot piece firstPivot + fraction * (signedPivot piece lastPivot - signedPivot piece firstPivot) =
      signedPivot piece affine := by
    unfold signedPivot affine
    cases (piece.port false).rising <;>
      simp only [-eq_self, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
        ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1
  have saved := read_point piece time pivot
  unfold GraphStrip.Contains filled
  dsimp only
  rw [windowStrip_lowerAt, windowStrip_upperAt, saved.1, saved.2]
  rw [show _ + _ / _ * _ = signedPivot piece affine from chord]
  change _ ∧ signedPivot piece affine ≤ signedPivot piece pivot ∧ _ ↔ _
  unfold signedPivot at chartUpper ⊢
  cases rising : (piece.port false).rising <;> rw [rising] at chartUpper
  · refine ⟨fun inside => ⟨inside.1, inside.2.1⟩, fun inside => ⟨inside.1, inside.2, ?_⟩⟩
    exact chartUpper
  · have directed : -affine ≤ -pivot ↔ pivot ≤ affine := Arithmetic.neg_le_neg_iff_direct _ _
    refine ⟨fun inside => ⟨inside.1, directed.mp inside.2.1⟩,
      fun inside => ⟨inside.1, directed.mpr inside.2, ?_⟩⟩
    exact chartUpper

/-- The positive strip has exactly the original filled points of its finite clock rectangle.

Both displayed endpoints stay in the original pivot span. The entire
interpolated ordinate is consequently inside that span, so the positive
native region also supplies the missing physical pivot membership.
-/
public theorem windowStrip_membership (window : Bounds) (positive : 0 < window.width)
    {firstPivot lastPivot : Rational} (firstInside : (pivotSpan piece).Contains firstPivot)
    (lastInside : (pivotSpan piece).Contains lastPivot) (time pivot : Rational) :
    (windowStrip piece window firstPivot lastPivot).Contains ⟨time, signedPivot piece pivot⟩ ↔
      window.Contains time ∧ (pivotSpan piece).Contains pivot ∧
        filled piece window firstPivot lastPivot (point piece time pivot) := by
  constructor
  · intro inside
    let original := orientedRange (!(piece.port false).rising) (pivotSpan piece)
    let fraction := (time - window.lower) / window.width
    have clock : window.Contains time := inside.1
    have part : 0 ≤ fraction ∧ fraction ≤ 1 := by
      refine ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct clock.1) positive.le, ?_⟩
      apply (Field.div_le_iff_pos positive).mpr
      rw [one_mul]
      exact Arithmetic.sub_le_sub_right_direct clock.2 window.lower
    have a : original.Contains (signedPivot piece firstPivot) :=
      orientedRange_contains (!(piece.port false).rising) firstInside
    have b : original.Contains (signedPivot piece lastPivot) :=
      orientedRange_contains (!(piece.port false).rising) lastInside
    have chord : original.Contains ((windowStrip piece window firstPivot lastPivot).lowerAt time) := by
      rw [windowStrip_lowerAt]
      exact Box.coordinate_between a b part
    have upper := inside.2.2
    change signedPivot piece pivot ≤ (windowStrip piece window firstPivot lastPivot).upperAt time at upper
    rw [windowStrip_upperAt] at upper
    have selected : original.Contains (signedPivot piece pivot) := ⟨chord.1.trans inside.2.1, upper⟩
    have pivotInside : (pivotSpan piece).Contains pivot := by
      unfold original signedPivot at selected
      cases rising : (piece.port false).rising <;> rw [rising] at selected
      · exact selected
      · have lo := Arithmetic.neg_le_neg_direct selected.2
        have hi := Arithmetic.neg_le_neg_direct selected.1
        change -(-(pivotSpan piece).lower) ≤ -(-pivot) at lo
        change -(-pivot) ≤ -(-(pivotSpan piece).upper) at hi
        rw [neg_neg, neg_neg] at lo hi
        exact ⟨lo, hi⟩
    exact ⟨clock, pivotInside, ((windowStrip_contains_iff piece window firstPivot lastPivot time pivot pivotInside).mp
      inside).2⟩
  · intro inside
    exact (windowStrip_contains_iff piece window firstPivot lastPivot time pivot inside.2.1).mpr
      ⟨inside.1, inside.2.2⟩

/-- Strictly interior kept pivots make the same original affine chart regular throughout its full window. -/
public theorem windowStrip_regular (window : Bounds) (positive : 0 < window.width) {firstPivot lastPivot : Rational}
    (first : signedPivot piece firstPivot < (orientedRange (!(piece.port false).rising) (pivotSpan piece)).upper)
    (last : signedPivot piece lastPivot < (orientedRange (!(piece.port false).rising) (pivotSpan piece)).upper) :
    (windowStrip piece window firstPivot lastPivot).Regular := by
  refine ⟨fun _ _ => RationalFunction.defined_ofPolynomial _ _, fun _ _ => RationalFunction.defined_constant _ _, ?_⟩
  intro time inside
  change window.Contains time at inside
  rw [windowStrip_lowerAt, windowStrip_upperAt]
  let fraction := (time - window.lower) / window.width
  let a := signedPivot piece firstPivot
  let b := signedPivot piece lastPivot
  let higher := (orientedRange (!(piece.port false).rising) (pivotSpan piece)).upper
  have part : 0 ≤ fraction ∧ fraction ≤ 1 := by
    refine ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct inside.1) positive.le, ?_⟩
    apply (Field.div_le_iff_pos positive).mpr
    rw [one_mul]
    exact Arithmetic.sub_le_sub_right_direct inside.2 window.lower
  have bounded : a + fraction * (b - a) ≤ max a b :=
    (Box.coordinate_between ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
      ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ part).2
  change a + fraction * (b - a) < higher
  exact bounded.trans_lt (Basic.max_lt first last)

/-- A genuine finite dyadic pivot bracket places its midpoint strictly below the positive chart's kept face. -/
public theorem bracketMidpoint_below_kept_face {time : Rational} (rootDepth : Nat)
    (bracket : Bracket (value piece time) 0) (inside : bracket.interval.Refines (pivotSpan piece))
    (actual : checkFiber piece time rootDepth = .bracketed bracket inside) :
    signedPivot piece (Bisection.midpoint bracket.interval) <
      (orientedRange (!(piece.port false).rising) (pivotSpan piece)).upper := by
  have width := checkFiber_width_eq piece time rootDepth bracket inside actual
  have positive : 0 < bracket.interval.width := width.symm ▸ rootBracketWidth_pos piece rootDepth
  have proper := Arithmetic.lt_of_sub_pos_direct positive
  unfold signedPivot
  cases rising : (piece.port false).rising
  · exact (midpoint_lt_upper bracket.interval proper).trans_le inside.2
  · exact Arithmetic.neg_lt_neg_direct (inside.1.trans_lt (lower_lt_midpoint bracket.interval proper))

/-- Preparing both original endpoint root checks makes the affine filling a regular graph strip. -/
public theorem windowStrip_regular_of_checked (window : Bounds) (positive : 0 < window.width)
    {firstDepth lastDepth : Nat} (first : Bracket (value piece window.lower) 0)
    (last : Bracket (value piece window.upper) 0) (firstWithin : first.interval.Refines (pivotSpan piece))
    (lastWithin : last.interval.Refines (pivotSpan piece))
    (firstSaved : checkFiber piece window.lower firstDepth = .bracketed first firstWithin)
    (lastSaved : checkFiber piece window.upper lastDepth = .bracketed last lastWithin) :
    (windowStrip piece window (Bisection.midpoint first.interval) (Bisection.midpoint last.interval)).Regular :=
  windowStrip_regular piece window positive
    (bracketMidpoint_below_kept_face piece firstDepth first firstWithin firstSaved)
    (bracketMidpoint_below_kept_face piece lastDepth last lastWithin lastSaved)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
