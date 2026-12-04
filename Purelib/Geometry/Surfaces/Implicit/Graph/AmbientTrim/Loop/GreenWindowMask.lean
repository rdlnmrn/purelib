module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowArea
-- Recover the original two midpoint ordinate expressions and the exact retained fiber fold.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Quantitative comparison of the original affine window area against its physical slice mask -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Interval (Bounds)
open Interval.Bisection (midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow pivotSpan windowStrip_lowerAt windowStrip_upperAt)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {window : Bounds} (saved : FilledWindow piece window rootDepth)

/-- The full retained signed pivot interval of the original contact plane. -/
@[expose] public def contactWindowPivotSpan (piece : ContactPiece cell contactDepth) : Bounds :=
  orientedRange (!(piece.port false).rising) (pivotSpan piece)

/-- Every original kept affine fiber stays within the original full pivot span. -/
public theorem contactWindowFiber_refines (time : Rational) (inside : window.Contains time) :
    (contactWindowFiber saved time inside).Refines (contactWindowPivotSpan piece) := by
  let signed := contactWindowPivotSpan piece
  let u := (time - window.lower) / window.width
  have part : 0 ≤ u ∧ u ≤ 1 := by
    refine ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct inside.1) saved.positive.le, ?_⟩
    apply (Field.div_le_iff_pos saved.positive).mpr
    rw [Fraction.Field.one_mul]
    exact Arithmetic.sub_le_sub_right_direct inside.2 window.lower
  have midpointInside {range : Bounds} (refines : range.Refines (pivotSpan piece)) :
      (pivotSpan piece).Contains (midpoint range) :=
    ⟨refines.1.trans (lower_le_midpoint range), (midpoint_le_upper range).trans refines.2⟩
  have a := orientedRange_contains (!(piece.port false).rising) (midpointInside saved.tube.within)
  have b := orientedRange_contains (!(piece.port false).rising) (midpointInside saved.lastWithin)
  change signed.Contains (ContactPiece.Clock.signedPivot piece (midpoint saved.tube.anchor.interval)) at a
  change signed.Contains (ContactPiece.Clock.signedPivot piece (midpoint saved.last.interval)) at b
  have chord : signed.Contains (saved.strip.lowerAt time) := by
    have read : saved.strip.lowerAt time = _ := windowStrip_lowerAt piece window
      (midpoint saved.tube.anchor.interval) (midpoint saved.last.interval) time
    rw [read]
    exact Box.coordinate_between a b part
  change signed.lower ≤ saved.strip.lowerAt time ∧ saved.strip.upperAt time ≤ signed.upper
  exact ⟨chord.1, (windowStrip_upperAt piece window _ _ time).le⟩

/-- Read the same original horizontal tags with a closed affine mask on the full signed pivot canvas. -/
@[expose] public def periodWindowAffineMaskArea (height : Sparse Rational 2) (grid : Quadrature)
    (transverse pivotDepth : Nat) : Rational :=
  ClockCell.taggedReading (ClockCell.dyadic window transverse) (fun time =>
    if inside : window.Contains time then
      let span := contactWindowFiber saved time inside
      ClockCell.taggedReading (ClockCell.dyadic (contactWindowPivotSpan piece) pivotDepth) (fun pivot =>
        if span.Contains pivot then contactWindowGaussian (piece := piece) height grid time pivot else 0)
    else 0)

/-- The actual mapped window Gaussian tags compare to the original fixed-canvas affine membership mask.

Both readings use the very same transverse tags. Positive interval
overlap pairs their actual pivot tags, with the supplied secant paying
the two widths. Endpoint clipping of the closed mask pays at most two
original full-span pivot cells using the supplied magnitude ceiling.
-/
public theorem periodContactWindowArea_sub_affineMask_le
    (height : Sparse Rational 2) (grid : Quadrature) (depth pivotDepth : Nat) {slope ceiling : Rational}
    (slopeNonnegative : 0 ≤ slope) (ceilingNonnegative : 0 ≤ ceiling)
    (secant : ∀ time, window.Contains time → ∀ first last,
      (contactWindowPivotSpan piece).Contains first → (contactWindowPivotSpan piece).Contains last →
      Fraction.abs (contactWindowGaussian (piece := piece) height grid time first -
        contactWindowGaussian (piece := piece) height grid time last) ≤ slope * Fraction.abs (first - last))
    (bounded : ∀ time, window.Contains time → ∀ pivot, (contactWindowPivotSpan piece).Contains pivot →
      Fraction.abs (contactWindowGaussian (piece := piece) height grid time pivot) ≤ ceiling) :
    let width := (contactWindowPivotSpan piece).width
    let chartStep := width * (1 / 2 : Rational) ^ depth
    let maskStep := width * (1 / 2 : Rational) ^ pivotDepth
    Fraction.abs (periodContactWindowArea saved height grid depth -
        periodWindowAffineMaskArea saved height grid depth pivotDepth) ≤
      window.width * (width * (slope * (chartStep + maskStep)) + (maskStep + maskStep) * ceiling) := by
  let whole := contactWindowPivotSpan piece
  let chartStep := whole.width * (1 / 2 : Rational) ^ depth
  let maskStep := whole.width * (1 / 2 : Rational) ^ pivotDepth
  let error := whole.width * (slope * (chartStep + maskStep)) + (maskStep + maskStep) * ceiling
  let sourceAt (time : Rational) := contactWindowGaussian (piece := piece) height grid time
  let first (time : Rational) := if inside : window.Contains time then
    ClockCell.taggedReading (ClockCell.dyadic (contactWindowFiber saved time inside) depth) (sourceAt time) else 0
  let last (time : Rational) := if inside : window.Contains time then
    let span := contactWindowFiber saved time inside
    ClockCell.taggedReading (ClockCell.dyadic whole pivotDepth) (fun pivot =>
      if span.Contains pivot then sourceAt time pivot else 0) else 0
  have chartNonnegative : 0 ≤ chartStep := Arithmetic.mul_nonneg_direct whole.width_nonneg
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
  have maskNonnegative : 0 ≤ maskStep := Arithmetic.mul_nonneg_direct whole.width_nonneg
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
  have localBound (time : Rational) (timeInside : window.Contains time) :
      Fraction.abs (first time - last time) ≤ error := by
    let span := contactWindowFiber saved time timeInside
    let region : ClockCell := ⟨span.lower, span.upper⟩
    let ambient : ClockCell := ⟨whole.lower, whole.upper⟩
    let left := ClockCell.dyadic span depth
    let right := ClockCell.dyadic whole pivotDepth
    have refine := contactWindowFiber_refines saved time timeInside
    have width : span.width ≤ whole.width := Arithmetic.sub_le_sub_direct refine.2 refine.1
    have firstChain : ClockCell.Chain region.start region.finish left := ClockCell.dyadic_chain span depth
    have lastChain : ClockCell.Chain ambient.start ambient.finish right := ClockCell.dyadic_chain whole pivotDepth
    have compare := firstChain.tagged_clipped_reading_le lastChain span.valid (fun cell member =>
      let inside := ClockCell.dyadic_contained span depth member
      ⟨inside.1.1, ClockCell.dyadic_ordered span depth cell member, inside.2.2⟩)
      (ClockCell.dyadic_ordered whole pivotDepth) refine.1 refine.2 (sourceAt time)
      (error := slope * (chartStep + maskStep)) (fun a aMember b bMember overlap => by
        have inA := (ClockCell.dyadic_contained span depth aMember).1
        have inB := (ClockCell.dyadic_contained whole pivotDepth bMember).1
        have small := ClockCell.abs_sub_start_le (ClockCell.dyadic_ordered span depth a aMember)
          (ClockCell.dyadic_ordered whole pivotDepth b bMember) overlap
        have actualWidth : a.signedLength ≤ chartStep := by
          rw [ClockCell.dyadic_signedLength span depth aMember]
          exact Arithmetic.mul_le_mul_of_nonneg_right_direct width (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
        have targetWidth : b.signedLength = maskStep := ClockCell.dyadic_signedLength whole pivotDepth bMember
        exact (secant time timeInside a.start b.start ⟨refine.1.trans inA.1, inA.2.trans refine.2⟩ inB).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (small.trans
            (Arithmetic.add_le_add_direct actualWidth targetWidth.le)) slopeNonnegative))
    have positive : 0 ≤ chartStep + maskStep :=
      (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct chartNonnegative maskNonnegative)
    have comparison := compare.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct width
      (Arithmetic.mul_nonneg_direct slopeNonnegative positive))
    have maskPaid := lastChain.tagged_mask_clipped_le (region := region) span.valid
      (ClockCell.dyadic_ordered whole pivotDepth)
      (sourceAt time) maskNonnegative ceilingNonnegative
      (fun _ belongs => (ClockCell.dyadic_signedLength whole pivotDepth belongs).le)
      (fun cell belongs => bounded time timeInside cell.start (ClockCell.dyadic_contained whole pivotDepth belongs).1)
    let a := ClockCell.taggedReading left (sourceAt time)
    let b := region.clippedReading right (sourceAt time)
    let c := ClockCell.taggedReading right (fun pivot => if span.Contains pivot then sourceAt time pivot else 0)
    unfold first last
    rw [dite_eq_left timeInside, dite_eq_left timeInside]
    change Fraction.abs (a - c) ≤ error
    rw [show a - c = (a - b) + -(c - b) by ring1]
    exact (abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct comparison ((abs_neg_direct _).trans_le maskPaid))
  rw [periodContactWindowArea_eq_fibers]
  change Fraction.abs (ClockCell.taggedReading (ClockCell.dyadic window depth) first -
      ClockCell.taggedReading (ClockCell.dyadic window depth) last) ≤ window.width * error
  exact (ClockCell.dyadic_chain window depth).weightedReading_sub_le (ClockCell.dyadic_ordered window depth)
    (fun cell => first cell.start) (fun cell => last cell.start)
    (fun cell belongs => localBound cell.start (ClockCell.dyadic_contained window depth belongs).1)

end Purelib.Geometry.Surfaces.Implicit.Graph
