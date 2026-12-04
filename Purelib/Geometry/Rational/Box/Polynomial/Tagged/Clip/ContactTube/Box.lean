module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Tube
-- The width law reads the exact midpoint refinement performed by the recorded fiber check.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Clock
import Purelib.Tactic.Ring

/-! # Original clock-cell root tubes with finite width bounds -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (piece : ContactPiece cell depth)

/-- Refining the same original root bracket halves its width at every step. -/
private theorem refined_width {f : Rational → Rational} {target : Rational} (initial : Bracket f target)
    (rootDepth : Nat) :
    (Bracket.latest (initial.refine rootDepth)).interval.width = (1 / 2 : Rational) ^ rootDepth *
      initial.interval.width := by
  induction rootDepth with
  | zero => rw [Bracket.refine_latest_zero, pow_zero, one_mul]
  | succ depth previous =>
    rw [Bracket.refine_latest_succ, Bracket.bisect_width, previous, pow_succ]
    ring1

/-- The exact width of any successful original pivot bracket at the displayed bisection resolution. -/
@[expose] public def rootBracketWidth (rootDepth : Nat) : Rational :=
  (1 / 2 : Rational) ^ rootDepth * (pivotSpan piece).width

/-- Original pivot bracket widths are nonnegative. -/
public theorem rootBracketWidth_nonneg (rootDepth : Nat) : 0 ≤ rootBracketWidth piece rootDepth :=
  Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) _) (pivotSpan piece).width_nonneg

/-- The original admitted contact leaf has positive width in its selected pivot. -/
public theorem rootBracketWidth_pos (rootDepth : Nat) : 0 < rootBracketWidth piece rootDepth := by
  have proper : cell.sample.box.Proper := by
    cases piece with
    | sweep _ arc => exact arc.sweep.proper
    | turn observed => exact observed.turn.proper
  have width : 0 < (pivotSpan piece).width := by
    unfold pivotSpan
    apply Bounds.width_pos
    cases (piece.port false).axis
    · exact proper.1
    · exact proper.2
  exact Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct (by decide +kernel) _) width

/-- Increasing the original bisection depth never widens a successful pivot bracket. -/
public theorem rootBracketWidth_le {first last : Nat} (ordered : first ≤ last) :
    rootBracketWidth piece last ≤ rootBracketWidth piece first := by
  induction ordered with
  | refl => exact le_rfl
  | @step depth below covered =>
    have contracted : rootBracketWidth piece (depth + 1) =
        (1 / 2 : Rational) * rootBracketWidth piece depth := by
      unfold rootBracketWidth
      rw [pow_succ]
      ring1
    rw [contracted]
    exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (1 / 2 : Rational) ≤ 1)
      (rootBracketWidth_nonneg piece depth)).trans_eq (by ring1)).trans covered

/-- A recorded successful finite root check has its actual original dyadic pivot width. -/
public theorem checkFiber_width_eq (time : Rational) (rootDepth : Nat) (bracket : Bracket (value piece time) 0)
    (within : bracket.interval.Refines (pivotSpan piece))
    (actual : checkFiber piece time rootDepth = .bracketed bracket within) :
    bracket.interval.width = rootBracketWidth piece rootDepth := by
  unfold checkFiber at actual
  dsimp only at actual
  split at actual
  · cases actual
    exact refined_width _ rootDepth
  · cases actual

/-- Widen the actual anchor bracket and intersect with the original pivot span.

The retained displacement is paid by the whole original clock-cell
width. An extra width covers the uncertainty of any later finite
bracket, including all of its rational tags.
-/
@[expose] public def tubePivot (window : Bounds) (anchor : Bracket (value piece window.lower) 0)
    (within : anchor.interval.Refines (pivotSpan piece)) (laterWidth : Rational) (nonnegative : 0 ≤ laterWidth) :
    Bounds :=
  let original := pivotSpan piece
  let padding := transverseAllowance piece window.width + laterWidth
  have paddingNonnegative : 0 ≤ padding :=
    (by decide +kernel : (0 : Rational) = 0 + 0).trans_le
      (Arithmetic.add_le_add_direct (transverseAllowance_nonneg piece window.width_nonneg) nonnegative)
  let lower := max original.lower (anchor.interval.lower - padding)
  let upper := min original.upper (anchor.interval.upper + padding)
  have lowerCertified : lower ≤ anchor.interval.lower := Basic.max_le within.1
    ((Arithmetic.sub_le_sub_left_direct paddingNonnegative _).trans_eq (by ring1))
  have upperCertified : anchor.interval.upper ≤ upper := Basic.le_min within.2
    ((show anchor.interval.upper = anchor.interval.upper + (0 : Rational) by ring1).trans_le
      (Arithmetic.add_le_add_direct le_rfl paddingNonnegative))
  ⟨lower, upper, lowerCertified.trans (anchor.interval.valid.trans upperCertified)⟩

/-- The new root tube stays in the original pivot span. -/
public theorem tubePivot_refines (window : Bounds) (anchor : Bracket (value piece window.lower) 0)
    (within : anchor.interval.Refines (pivotSpan piece)) (laterWidth : Rational) (nonnegative : 0 ≤ laterWidth) :
    (tubePivot piece window anchor within laterWidth nonnegative).Refines (pivotSpan piece) :=
  ⟨Basic.le_max_left _ _, Basic.min_le_left _ _⟩

/-- The tube width is paid by the actual anchor width and twice the transverse and later-fiber allowances. -/
public theorem tubePivot_width_le (window : Bounds) (anchor : Bracket (value piece window.lower) 0)
    (within : anchor.interval.Refines (pivotSpan piece)) (laterWidth : Rational) (nonnegative : 0 ≤ laterWidth) :
    (tubePivot piece window anchor within laterWidth nonnegative).width ≤
      anchor.interval.width + 2 * (transverseAllowance piece window.width + laterWidth) := by
  let padding := transverseAllowance piece window.width + laterWidth
  change min _ (anchor.interval.upper + padding) - max _ (anchor.interval.lower - padding) ≤ _
  have widened := Arithmetic.sub_le_sub_direct (Basic.min_le_right (pivotSpan piece).upper
    (anchor.interval.upper + padding)) (Basic.le_max_right (pivotSpan piece).lower (anchor.interval.lower - padding))
  exact widened.trans_eq (by dsimp only [Bounds.width, padding]; ring1)

/-- Every parameter of each later finite bracket lies in the same paid original cell tube.

The original signed crossing inequalities compare the near ends of the
brackets. The later bracket width then pays either far endpoint, so the
bound covers the retained rational samples even without an exact root.
-/
public theorem tubePivot_contains_bracket (observed : piece.Clock) (window : Bounds)
    (windowInside : window.Refines (observed.fullSpan piece)) {time pivot : Rational}
    (timeInside : window.Contains time) (anchor : Bracket (value piece window.lower) 0)
    (anchorInside : anchor.interval.Refines (pivotSpan piece)) (later : Bracket (value piece time) 0)
    (laterInside : later.interval.Refines (pivotSpan piece)) (pivotInside : later.interval.Contains pivot)
    {laterWidth : Rational} (widthPaid : later.interval.width ≤ laterWidth) (nonnegative : 0 ≤ laterWidth) :
    (tubePivot piece window anchor anchorInside laterWidth nonnegative).Contains pivot := by
  have near := bracketEndpoints_near piece observed window windowInside timeInside anchor later anchorInside laterInside
  let delta := transverseAllowance piece window.width
  have lower : anchor.interval.lower - (delta + laterWidth) ≤ later.interval.lower := by
    have paid := Arithmetic.sub_le_sub_direct near.1 widthPaid
    exact (show anchor.interval.lower - (delta + laterWidth) =
      (anchor.interval.lower - delta) - laterWidth by ring1).trans_le
      (paid.trans_eq (by dsimp only [Bounds.width]; ring1))
  have upper : later.interval.upper ≤ anchor.interval.upper + (delta + laterWidth) := by
    have paid := Arithmetic.add_le_add_direct near.2 widthPaid
    exact (show later.interval.upper = later.interval.lower + later.interval.width by
      dsimp only [Bounds.width]; ring1).trans_le (paid.trans_eq (by ring1))
  exact ⟨Basic.max_le (laterInside.1.trans pivotInside.1) (lower.trans pivotInside.1),
    Basic.le_min (pivotInside.2.trans laterInside.2) (pivotInside.2.trans upper)⟩

/-- The same tube contains an actual rational zero, whenever that original fiber has one.

The singleton is used only in the proof. The tube construction consumes
the retained anchor bracket and never requests a rational root.
-/
public theorem tubePivot_contains_zero (observed : piece.Clock) (window : Bounds)
    (windowInside : window.Refines (observed.fullSpan piece)) {time pivot : Rational}
    (timeInside : window.Contains time) (anchor : Bracket (value piece window.lower) 0)
    (anchorInside : anchor.interval.Refines (pivotSpan piece)) (pivotInside : (pivotSpan piece).Contains pivot)
    (zero : value piece time pivot = 0) {laterWidth : Rational} (nonnegative : 0 ≤ laterWidth) :
    (tubePivot piece window anchor anchorInside laterWidth nonnegative).Contains pivot := by
  let singleton : Bounds := ⟨pivot, pivot, le_rfl⟩
  let isolated := Bracket.ofInterval (value piece time) 0 singleton
    (zero.trans_le le_rfl) (zero.symm.trans_le le_rfl)
  have noWidth : isolated.interval.width = 0 := by
    change pivot - pivot = 0
    ring1
  exact tubePivot_contains_bracket piece observed window windowInside timeInside anchor anchorInside isolated
    pivotInside ⟨le_rfl, le_rfl⟩ (noWidth.symm ▸ nonnegative) nonnegative

/-- The same original transverse interval and paid pivot window occupy one parameter box. -/
@[expose] public def tubeBox (window pivot : Bounds) : Box :=
  let across := orientedRange piece.forwardClock window
  match (piece.port false).axis with
  | .x => ⟨pivot.lower, pivot.upper, across.lower, across.upper, pivot.valid, across.valid⟩
  | .y => ⟨across.lower, across.upper, pivot.lower, pivot.upper, across.valid, pivot.valid⟩

/-- The new tube box encloses every original point assembled from the two retained intervals. -/
public theorem tubeBox_contains {window pivot : Bounds} {time parameter : Rational}
    (timeInside : window.Contains time) (pivotInside : pivot.Contains parameter) :
    (tubeBox piece window pivot).Contains (point piece time parameter) := by
  have across := orientedRange_contains piece.forwardClock timeInside
  simp only [tubeBox, point, fiberPoint]
  cases (piece.port false).axis
  · exact ⟨pivotInside.1, pivotInside.2, across.1, across.2⟩
  · exact ⟨across.1, across.2, pivotInside.1, pivotInside.2⟩

/-- The entire paid tube box stays in its original contact leaf. -/
public theorem tubeBox_inside (observed : piece.Clock) {window pivot : Bounds}
    (windowInside : window.Refines (observed.fullSpan piece)) (pivotInside : pivot.Refines (pivotSpan piece))
    {tag : Canonical} (inside : (tubeBox piece window pivot).Contains tag) : cell.sample.box.Contains tag := by
  let across := axisSpan (piece.port false).axis.other cell.sample.box
  have early := coordinate_inside piece observed ⟨windowInside.1, window.valid.trans windowInside.2⟩
  have late := coordinate_inside piece observed ⟨windowInside.1.trans window.valid, windowInside.2⟩
  have clocks : (orientedRange piece.forwardClock window).Refines across := by
    cases orientation : piece.forwardClock
    · change across.Contains (orientedValue piece.forwardClock window.lower) at early
      change across.Contains (orientedValue piece.forwardClock window.upper) at late
      rw [orientation] at early late
      exact ⟨late.1, early.2⟩
    · change across.Contains (orientedValue piece.forwardClock window.lower) at early
      change across.Contains (orientedValue piece.forwardClock window.upper) at late
      rw [orientation] at early late
      exact ⟨early.1, late.2⟩
  change (orientedRange piece.forwardClock window).Refines
    (axisSpan (piece.port false).axis.other cell.sample.box) at clocks
  simp only [tubeBox] at inside
  unfold pivotSpan at pivotInside
  cases axis : (piece.port false).axis <;> rw [axis] at pivotInside clocks inside
  · exact ⟨pivotInside.1.trans inside.1, inside.2.1.trans pivotInside.2,
      clocks.1.trans inside.2.2.1, inside.2.2.2.trans clocks.2⟩
  · exact ⟨clocks.1.trans inside.1, inside.2.1.trans clocks.2,
      pivotInside.1.trans inside.2.2.1, inside.2.2.2.trans pivotInside.2⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
