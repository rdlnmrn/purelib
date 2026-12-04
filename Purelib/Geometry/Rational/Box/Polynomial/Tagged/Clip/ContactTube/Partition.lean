module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Box
public import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Data.Rat.Interval.Width
import Purelib.Tactic.Ring

/-! # Paid tube observations on the original finite clock subdivision -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (piece : ContactPiece cell depth)

set_option genInjectivity false in
/-- An original clock-cell tube stores its exact anchor bisection and the paid original parameter box. -/
public structure Tube (window : Bounds) (rootDepth : Nat) where
  /-- The same original clipping polynomial, at the original left clock tag. -/
  anchor : Bracket (value piece window.lower) 0
  /-- The stored actual pivot interval stays in the original leaf. -/
  within : anchor.interval.Refines (pivotSpan piece)
  /-- The anchor is the reusable original root attempt at this depth. -/
  anchor_eq : checkFiber piece window.lower rootDepth = .bracketed anchor within
  /-- The paid pivot span, including the finite later bracket width. -/
  pivot : Bounds
  /-- The paid span comes from the same anchor and original derivative clearance. -/
  pivot_eq : pivot = tubePivot piece window anchor within (rootBracketWidth piece rootDepth)
    (rootBracketWidth_nonneg piece rootDepth)

set_option genInjectivity false in
/-- A finite original tube check preserves either the actual tube or the two unsuccessful pivot-face observations. -/
public inductive TubeCheck (window : Bounds) (rootDepth : Nat)
  | ready (tube : Tube piece window rootDepth)
  | unresolved (lower upper : Rational)
      (lower_eq : lower = value piece window.lower (pivotSpan piece).lower)
      (upper_eq : upper = value piece window.lower (pivotSpan piece).upper)
      (failed : ¬ (lower ≤ 0 ∧ 0 ≤ upper))
      (readback : checkFiber piece window.lower rootDepth = .unresolved lower upper lower_eq upper_eq failed)

/-- Prepare the original pivot tube by consuming the same actual anchor root check. -/
public def checkTube (window : Bounds) (rootDepth : Nat) : TubeCheck piece window rootDepth :=
  match anchored : checkFiber piece window.lower rootDepth with
  | .bracketed anchor within =>
    let pivot := tubePivot piece window anchor within (rootBracketWidth piece rootDepth)
      (rootBracketWidth_nonneg piece rootDepth)
    .ready ⟨anchor, within, anchored, pivot, rfl⟩
  | .unresolved lower upper lower_eq upper_eq failed => .unresolved lower upper lower_eq upper_eq failed anchored

namespace Tube

variable {piece} {window : Bounds} {rootDepth : Nat} (tube : Tube piece window rootDepth)

/-- The actual original tube uses the same transverse clock and paid pivot span. -/
@[expose] public def box : Box := tubeBox piece window tube.pivot

/-- Every parameter in the original tube lies inside the original contact leaf. -/
public theorem box_inside (clock : piece.Clock) (windowInside : window.Refines (clock.fullSpan piece))
    {tag : Purelib.Data.Gaussian.Basic.Canonical} (inside : tube.box.Contains tag) : cell.sample.box.Contains tag := by
  apply tubeBox_inside piece clock windowInside _ inside
  rw [tube.pivot_eq]
  exact tubePivot_refines piece _ _ _ _ _

/-- Every later original sampled root bracket at or above this resolution lies in the retained tube. -/
public theorem contains_bracket (clock : piece.Clock) (windowInside : window.Refines (clock.fullSpan piece))
    {time parameter : Rational} (timeInside : window.Contains time)
    {laterDepth : Nat} (resolved : rootDepth ≤ laterDepth)
    (later : Bracket (value piece time) 0) (within : later.interval.Refines (pivotSpan piece))
    (actual : checkFiber piece time laterDepth = .bracketed later within)
    (included : later.interval.Contains parameter) : tube.box.Contains (point piece time parameter) := by
  apply tubeBox_contains piece timeInside
  rw [tube.pivot_eq]
  have width := (checkFiber_width_eq piece time laterDepth later within actual).trans_le
    (rootBracketWidth_le piece resolved)
  exact tubePivot_contains_bracket piece clock window windowInside timeInside
    tube.anchor tube.within later within included width (rootBracketWidth_nonneg piece rootDepth)

/-- The same retained original tube covers each exact zero on its original clock cell. -/
public theorem contains_zero (clock : piece.Clock) (windowInside : window.Refines (clock.fullSpan piece))
    {time parameter : Rational} (timeInside : window.Contains time)
    (inside : (pivotSpan piece).Contains parameter) (zero : value piece time parameter = 0) :
    tube.box.Contains (point piece time parameter) := by
  apply tubeBox_contains piece timeInside
  rw [tube.pivot_eq]
  exact tubePivot_contains_zero piece clock window windowInside timeInside tube.anchor tube.within inside zero
    (rootBracketWidth_nonneg piece rootDepth)

/-- The pivot width is bounded by three actual root widths and twice the paid transverse motion. -/
public theorem pivot_width_le : tube.pivot.width ≤
    3 * rootBracketWidth piece rootDepth + 2 * transverseAllowance piece window.width := by
  rw [tube.pivot_eq]
  have paid := tubePivot_width_le piece window tube.anchor tube.within (rootBracketWidth piece rootDepth)
    (rootBracketWidth_nonneg piece rootDepth)
  rw [checkFiber_width_eq piece _ _ _ _ tube.anchor_eq] at paid
  exact paid.trans_eq (by ring1)

end Tube

/-- The pivot width allowance on any cell of the original dyadic clock schedule. -/
@[expose] public def dyadicTubeWidth (domain : Bounds) (clockDepth rootDepth : Nat) : Rational :=
  3 * rootBracketWidth piece rootDepth +
    2 * transverseAllowance piece (domain.width * (1 / 2 : Rational) ^ clockDepth)

/-- A prepared tube on an actual dyadic clock cell obeys its uniform original schedule allowance. -/
public theorem dyadicTubeWidth_paid (domain : Bounds) (clockDepth rootDepth : Nat)
    {interval : ClockCell} (member : interval ∈ ClockCell.dyadic domain clockDepth)
    (tube : Tube piece
      ⟨interval.start, interval.finish, ClockCell.dyadic_ordered domain clockDepth interval member⟩ rootDepth) :
    tube.pivot.width ≤ dyadicTubeWidth piece domain clockDepth rootDepth := by
  have paid := tube.pivot_width_le
  change tube.pivot.width ≤ 3 * rootBracketWidth piece rootDepth +
    2 * transverseAllowance piece interval.signedLength at paid
  rw [ClockCell.dyadic_signedLength domain clockDepth member] at paid
  exact paid

/-- Subdividing the original clock once and bisecting each original fiber once halves the allowance. -/
public theorem dyadicTubeWidth_halve (domain : Bounds) (clockDepth rootDepth : Nat) :
    dyadicTubeWidth piece domain (clockDepth + 1) (rootDepth + 1) =
      (1 / 2 : Rational) * dyadicTubeWidth piece domain clockDepth rootDepth := by
  unfold dyadicTubeWidth rootBracketWidth transverseAllowance
  simp only [-eq_self, -iff_self, pow_succ, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The allowance strictly decreases on every admitted original contact when the two depths advance. -/
public theorem dyadicTubeWidth_strict (domain : Bounds) (clockDepth rootDepth : Nat) :
    dyadicTubeWidth piece domain (clockDepth + 1) (rootDepth + 1) <
      dyadicTubeWidth piece domain clockDepth rootDepth := by
  let width := dyadicTubeWidth piece domain clockDepth rootDepth
  have wide : 0 < width := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.mul_pos_direct (by decide +kernel) (rootBracketWidth_pos piece rootDepth))
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (transverseAllowance_nonneg piece
      (Arithmetic.mul_nonneg_direct domain.width_nonneg (Arithmetic.pow_nonneg_direct (by decide +kernel) _))))
  rw [dyadicTubeWidth_halve]
  exact (Arithmetic.mul_lt_mul_of_pos_right_direct (by decide +kernel : (1 / 2 : Rational) < 1) wide).trans_eq
    (by ring1)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
