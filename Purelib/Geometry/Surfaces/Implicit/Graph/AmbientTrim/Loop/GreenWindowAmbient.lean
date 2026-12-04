module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowMask
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.AreaBounds
-- Read the actual window and pivot mask on the retained physical signed coordinate tables.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowArea
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Mask
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The original ambient clipping mask of the same oriented Gaussian window -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Interval (Bounds)
open Interval.Bisection (midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow windowMap windowMap_eval signedPivot point pivotSpan tubeBox tubeBox_contains
  windowStrip_membership)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {window : Bounds} (saved : FilledWindow piece window rootDepth)

/-- The unchanged physical graph tag of an original signed clock and pivot observation. -/
@[expose] public def contactWindowPhysical (piece : ContactPiece cell contactDepth) (time pivot : Rational) :
    Canonical :=
  let physical := (windowMap piece).eval ⟨time, pivot⟩
  ⟨physical.x, physical.y⟩

/-- The original ambient polynomial mask evaluated at the actual signed canvas tags. -/
@[expose] public def periodWindowAmbientMaskArea (height : Sparse Rational 2) (grid : Quadrature)
    (transverse pivotDepth : Nat) : Rational :=
  Cell.taggedReading (Cell.dyadic window transverse) (fun time =>
    Cell.taggedReading (Cell.dyadic (contactWindowPivotSpan piece) pivotDepth) (fun pivot =>
      if clipValue model (contactWindowPhysical piece time pivot) ≤ 0 then
        contactWindowGaussian (piece := piece) height grid time pivot else 0))

/-- The exact signed pivot range enclosing the original unresolved curve. -/
private def ribbon : Bounds := orientedRange (!(piece.port false).rising) saved.tube.pivot

/-- Opposite changes of pivot sign recover the actual original coordinate. -/
private theorem signTwice (pivot : Rational) : signedPivot piece (signedPivot piece pivot) = pivot := by
  unfold signedPivot
  cases (piece.port false).rising <;>
    simp only [-eq_self, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- Every signed in-range tag has the original pivot coordinate before orientation. -/
private theorem unsigned {span : Bounds} {tag : Rational}
    (inside : (orientedRange (!(piece.port false).rising) span).Contains tag) :
    span.Contains (signedPivot piece tag) := by
  unfold signedPivot
  cases rising : (piece.port false).rising <;> rw [rising] at inside
  · exact inside
  · have lo := Arithmetic.neg_le_neg_direct inside.2
    have hi := Arithmetic.neg_le_neg_direct inside.1
    change -(-span.lower) ≤ -tag at lo
    change -tag ≤ -(-span.upper) at hi
    rw [neg_neg] at lo hi
    exact ⟨lo, hi⟩

/-- The original positive coordinate chart returns exactly the unchanged physical fiber tag. -/
public theorem contactWindowPhysical_eq (time pivot : Rational) :
    contactWindowPhysical piece time pivot = point piece time (signedPivot piece pivot) := by
  unfold contactWindowPhysical
  have seen := windowMap_eval piece time (signedPivot piece pivot)
  rw [signTwice] at seen
  rw [seen]

/-- The affine and original ambient memberships agree off the actual signed ribbon at the same tag. -/
private theorem kept_iff (clock : piece.Clock) (inside : window.Refines (clock.fullSpan piece))
    {time pivot : Rational} (timeInside : window.Contains time)
    (pivotInside : (contactWindowPivotSpan piece).Contains pivot) (clear : ¬ (ribbon saved).Contains pivot) :
    (contactWindowFiber saved time timeInside).Contains pivot ↔
      clipValue model (contactWindowPhysical piece time pivot) ≤ 0 := by
  let physical := signedPivot piece pivot
  have raw : (pivotSpan piece).Contains physical := unsigned pivotInside
  have boxInside : (tubeBox piece window (pivotSpan piece)).Contains (point piece time physical) :=
    tubeBox_contains piece timeInside raw
  have outside : ¬ saved.tube.box.Contains (point piece time physical) := by
    intro covered
    change (tubeBox piece window saved.tube.pivot).Contains (point piece time physical) at covered
    have rawInside : saved.tube.pivot.Contains physical := by
      unfold tubeBox ContactPiece.Clock.point fiberPoint at covered
      generalize sideEq : (piece.port false).axis = side at covered
      cases side
      · exact ⟨covered.1, covered.2.1⟩
      · exact ⟨covered.2.2.1, covered.2.2.2⟩
    have oriented := orientedRange_contains (!(piece.port false).rising) rawInside
    change (ribbon saved).Contains (signedPivot piece (signedPivot piece pivot)) at oriented
    rw [signTwice] at oriented
    exact clear oriented
  have firstInside := saved.tube.contains_bracket clock inside ⟨le_rfl, window.valid⟩ le_rfl
    saved.tube.anchor saved.tube.within saved.tube.anchor_eq ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have lastInside := saved.tube.contains_bracket clock inside ⟨window.valid, le_rfl⟩ le_rfl
    saved.last saved.lastWithin saved.last_eq ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have side := saved.tube.filled_iff_clip clock saved.positive inside _ _ firstInside lastInside boxInside outside
  have correspondence := windowStrip_membership piece window saved.positive
    ⟨saved.tube.within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans saved.tube.within.2⟩
    ⟨saved.lastWithin.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans saved.lastWithin.2⟩ time physical
  rw [show signedPivot piece physical = pivot from signTwice _] at correspondence
  rw [contactWindowPhysical_eq]
  constructor
  · intro affine
    exact side.mpr (correspondence.mp ⟨timeInside, affine.1, affine.2⟩).2.2
  · intro ambient
    have chart := correspondence.mpr ⟨timeInside, raw, side.mp ambient⟩
    exact ⟨chart.2.1, chart.2.2⟩

/-- The actual nonrational ribbon's signed pivot enclosure stays in the original fixed pivot canvas. -/
private theorem ribbon_refines : (ribbon saved).Refines (contactWindowPivotSpan piece) := by
  have kept := saved.tube.pivot_refines
  unfold ribbon contactWindowPivotSpan
  cases (piece.port false).rising
  · exact kept
  · exact ⟨Arithmetic.neg_le_neg_direct kept.2, Arithmetic.neg_le_neg_direct kept.1⟩

/-- The fixed pivot mask can charge the actual enclosed ribbon plus two original endpoint cells. -/
private theorem ribbon_mass (depth : Nat) :
    let whole := contactWindowPivotSpan piece
    let step := whole.width * (1 / 2 : Rational) ^ depth
    Cell.taggedReading (Cell.dyadic whole depth) (fun pivot => if (ribbon saved).Contains pivot then 1 else 0) ≤
      (ribbon saved).width + (step + step) := by
  let whole := contactWindowPivotSpan piece
  let step := whole.width * (1 / 2 : Rational) ^ depth
  let span := ribbon saved
  let region : Cell := ⟨span.lower, span.upper⟩
  let cells := Cell.dyadic whole depth
  have ordered := Cell.dyadic_ordered whole depth
  have stepNonnegative : 0 ≤ step := Arithmetic.mul_nonneg_direct whole.width_nonneg
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
  let original : Cell := ⟨whole.lower, whole.upper⟩
  have chain : Cell.Chain original.start original.finish cells := Cell.dyadic_chain whole depth
  have gate := chain.tagged_mask_clipped_le (region := region) span.valid ordered (fun _ => 1)
    stepNonnegative (by decide +kernel : (0 : Rational) ≤ 1)
    (fun _ belongs => (Cell.dyadic_signedLength whole depth belongs).le)
    (fun _ _ => (by decide +kernel : Fraction.abs (1 : Rational) ≤ 1))
  have paid : region.clippedReading cells (fun _ => 1) = span.width := by
    unfold Cell.clippedReading
    rw [sum_congr (fun atom : Cell => region.overlap atom * 1) region.overlap cells (fun _ _ =>
      Fraction.Field.mul_one_direct _)]
    exact (Cell.dyadic_chain whole depth).overlap_sum ordered region span.valid (ribbon_refines saved).1
      (ribbon_refines saved).2
  let mass := Cell.taggedReading cells (fun pivot => if span.Contains pivot then 1 else 0)
  change Fraction.abs (mass - region.clippedReading cells (fun _ => 1)) ≤ (step + step) * 1 at gate
  rw [paid, Fraction.Field.mul_one_direct] at gate
  have upper := (Basic.le_max_left _ _).trans gate
  change mass ≤ span.width + (step + step)
  exact (show mass = (mass - span.width) + span.width by ring1).trans_le
    ((Arithmetic.add_le_add_direct upper le_rfl).trans_eq (by ring1))

/-- The original uncertain signed pivot ribbon and two endpoint cells have an automatic rational Gaussian allowance. -/
public def periodWindowRibbonAllowance (height : Sparse Rational 2) (pivotDepth : Nat) : Rational :=
  let step := (contactWindowPivotSpan piece).width * (1 / 2 : Rational) ^ pivotDepth
  window.width * (((ribbon saved).width + (step + step)) * graphGaussianCeiling height cell.sample.box)

attribute [local irreducible] contactWindowMap contactWindowFiber in
/-- The actual finite ribbon and two endpoint cells pay the unchanged ambient-versus-affine mask error.

Both masks read the same retained signed coordinate tags and the same
original Gaussian density. The automatic magnitude ceiling comes from
the unchanged clipping leaf. No rational meet is supplied.
-/
public theorem periodWindowAffineMask_sub_ambient_le (clock : piece.Clock)
    (inside : window.Refines (clock.fullSpan piece)) (height : Sparse Rational 2) (grid : Quadrature)
    (transverse pivotDepth : Nat) :
    Fraction.abs (periodWindowAffineMaskArea saved height grid transverse pivotDepth -
        periodWindowAmbientMaskArea (piece := piece) (window := window) height grid transverse pivotDepth) ≤
      periodWindowRibbonAllowance saved height pivotDepth := by
  let whole := contactWindowPivotSpan piece
  let cells := Cell.dyadic whole pivotDepth
  let step := whole.width * (1 / 2 : Rational) ^ pivotDepth
  let ceiling := graphGaussianCeiling height cell.sample.box
  let cost := ((ribbon saved).width + (step + step)) * ceiling
  let sourceAt (time : Rational) := contactWindowGaussian (piece := piece) height grid time
  let affine (time : Rational) := if timeInside : window.Contains time then
    Cell.taggedReading cells (fun pivot => if (contactWindowFiber saved time timeInside).Contains pivot then
      sourceAt time pivot else 0) else 0
  let ambient (time : Rational) := Cell.taggedReading cells (fun pivot =>
    if clipValue model (contactWindowPhysical piece time pivot) ≤ 0 then sourceAt time pivot else 0)
  have row (time : Rational) (timeInside : window.Contains time) :
      Fraction.abs (affine time - ambient time) ≤ cost := by
    let span := contactWindowFiber saved time timeInside
    let original (position : Cell) := position.signedLength *
      (if clipValue model (contactWindowPhysical piece time position.start) ≤ 0 then
        sourceAt time position.start else 0)
    let approximation (position : Cell) := position.signedLength *
      (if span.Contains position.start then sourceAt time position.start else 0)
    let fee (position : Cell) : Rational := if (ribbon saved).Contains position.start then 1 else 0
    have pointwise (position : Cell) (belongs : position ∈ cells) :
        Fraction.abs (approximation position - original position) ≤ position.signedLength * fee position * ceiling := by
      let tag := position.start
      have inPivot := (Cell.dyadic_contained whole pivotDepth belongs).1
      have positive : 0 ≤ position.signedLength :=
        Arithmetic.sub_nonneg_direct (Cell.dyadic_ordered whole pivotDepth position belongs)
      by_cases near : (ribbon saved).Contains tag
      · have timeOriginal : (clock.fullSpan piece).Contains time :=
          ⟨inside.1.trans timeInside.1, timeInside.2.trans inside.2⟩
        have pointIn : cell.sample.box.Contains (contactWindowPhysical piece time tag) := by
          rw [contactWindowPhysical_eq]
          exact ContactPiece.Clock.point_inside piece clock timeOriginal (unsigned inPivot)
        have magnitude : Fraction.abs (sourceAt time tag) ≤ ceiling :=
          graphGaussianPeriodSource_abs_le height grid cell.sample.box pointIn
        have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct magnitude positive
        have bounds : 0 ≤ position.signedLength * ceiling := Arithmetic.mul_nonneg_direct positive
          (graphGaussianCeiling_nonneg height cell.sample.box)
        unfold approximation original fee
        change _ ≤ position.signedLength * (if (ribbon saved).Contains tag then 1 else 0) * ceiling
        rw [ite_eq_left near, Fraction.Field.mul_one_direct]
        by_cases a : span.Contains tag <;> by_cases b : clipValue model (contactWindowPhysical piece time tag) ≤ 0
        · rw [ite_eq_left a, ite_eq_left b, show position.signedLength * sourceAt time tag -
              position.signedLength * sourceAt time tag = 0 by ring1]
          exact (show Fraction.abs (0 : Rational) = 0 by decide +kernel).trans_le bounds
        · rw [ite_eq_left a, ite_eq_right b, show position.signedLength * sourceAt time tag -
              position.signedLength * 0 = position.signedLength * sourceAt time tag by ring1]
          rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative positive]
          exact paid
        · rw [ite_eq_right a, ite_eq_left b, show position.signedLength * 0 -
              position.signedLength * sourceAt time tag = -(position.signedLength * sourceAt time tag) by ring1,
            abs_neg_direct, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative positive]
          exact paid
        · rw [ite_eq_right a, ite_eq_right b, show position.signedLength * 0 -
              position.signedLength * 0 = 0 by ring1]
          exact (show Fraction.abs (0 : Rational) = 0 by decide +kernel).trans_le bounds
      · have agrees := kept_iff saved clock inside timeInside inPivot near
        have readback : approximation position = original position := by
          unfold approximation original
          by_cases a : span.Contains tag
          · rw [ite_eq_left a, ite_eq_left (agrees.mp a)]
          · rw [ite_eq_right a, ite_eq_right (fun b => a (agrees.mpr b))]
        unfold fee
        change _ ≤ position.signedLength * (if (ribbon saved).Contains tag then 1 else 0) * ceiling
        rw [readback, ite_eq_right near, show original position - original position = 0 by ring1]
        rw [show position.signedLength * 0 * ceiling = 0 by ring1]
        decide +kernel
    have estimate := sum_sub_le approximation original (fun pos => pos.signedLength * fee pos * ceiling)
      cells pointwise
    unfold affine ambient
    rw [dite_eq_left timeInside]
    change Fraction.abs ((cells.map approximation).sum - (cells.map original).sum) ≤ cost
    rw [sum_mul_right] at estimate
    exact estimate.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct (ribbon_mass saved pivotDepth)
      (graphGaussianCeiling_nonneg height cell.sample.box))
  unfold periodWindowAffineMaskArea periodWindowAmbientMaskArea periodWindowRibbonAllowance
  change Fraction.abs (Cell.taggedReading (Cell.dyadic window transverse) affine -
      Cell.taggedReading (Cell.dyadic window transverse) ambient) ≤ window.width * cost
  exact (Cell.dyadic_chain window transverse).weightedReading_sub_le (Cell.dyadic_ordered window transverse)
    (fun cell => affine cell.start) (fun cell => ambient cell.start)
    (fun cell belongs => row cell.start (Cell.dyadic_contained window transverse belongs).1)

/-- Read the exact finite area retag difference on the two actual physical pivot schedules. -/
public def periodWindowAreaRetagAllowance (height : Sparse Rational 2) (grid : Quadrature)
    (depth pivotDepth : Nat) : Rational :=
  Fraction.abs (periodWindowFiberArea saved height grid depth -
    periodWindowAffineMaskArea saved height grid depth pivotDepth)

/-- The original chart and unchanged ambient inequality have a computed local Gaussian area comparison.

Both readings keep their common transverse tags. The retagging amount
uses the actual affine fiber and full-canvas pivot schedules. The original
nonrational contact ribbon contributes its own separate geometric fee.
-/
public theorem periodContactWindowArea_sub_ambient_le (clock : piece.Clock)
    (inside : window.Refines (clock.fullSpan piece)) (height : Sparse Rational 2) (grid : Quadrature)
    (depth pivotDepth : Nat) :
    Fraction.abs (periodContactWindowArea saved height grid depth -
        periodWindowAmbientMaskArea (piece := piece) (window := window) height grid depth pivotDepth) ≤
      periodWindowAreaRetagAllowance saved height grid depth pivotDepth +
        periodWindowRibbonAllowance saved height pivotDepth := by
  rw [periodContactWindowArea_eq_fibers]
  let first := periodWindowFiberArea saved height grid depth
  let masked := periodWindowAffineMaskArea saved height grid depth pivotDepth
  let last := periodWindowAmbientMaskArea (piece := piece) (window := window) height grid depth pivotDepth
  change Fraction.abs (first - last) ≤ _
  rw [show first - last = (first - masked) + (masked - last) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct le_rfl
    (periodWindowAffineMask_sub_ambient_le saved clock inside height grid depth pivotDepth))

end Purelib.Geometry.Surfaces.Implicit.Graph
