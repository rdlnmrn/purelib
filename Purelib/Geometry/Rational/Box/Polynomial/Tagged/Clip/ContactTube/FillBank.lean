module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillChart
-- Read the original strip's horizontal extent while preparing its existing slab owner.
public import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.List.Map
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
public import Purelib.Data.Vector.Dependent
public import Purelib.Integration.Partition.Interval.Dyadic.Refinement
-- The retained knot cache reads the same materialized original dyadic parts.
import Purelib.Integration.Partition.Interval.Chain
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillCut
import Purelib.Tactic.QuotientFreeOmega

/-! # Original finite contact windows and their shared checked knots -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval
open Interval.Bisection (parts lower_le_midpoint midpoint_le_upper)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth)

set_option genInjectivity false in
/-- A positive original contact window admits exactly the affine filling of its two retained root observations. -/
public structure FilledWindow (window : Bounds) (rootDepth : Nat) where
  /-- The original transverse interval is positive. -/
  positive : 0 < window.width
  /-- The original ribbon tube retains the same left bracket as the sampled contact clock. -/
  tube : Tube piece window rootDepth
  /-- The original right knot retains its checked bracket of the same clipping equation. -/
  last : Bisection.Bracket (value piece window.upper) 0
  /-- The right bracket remains in the same original contact pivot span. -/
  lastWithin : last.interval.Refines (pivotSpan piece)
  /-- The right bracket is the original finite observation at the stated depth. -/
  last_eq : checkFiber piece window.upper rootDepth = .bracketed last lastWithin

namespace FilledWindow

variable {piece} {window : Bounds} {rootDepth : Nat} (saved : FilledWindow piece window rootDepth)

/-- The original affine filled strip uses the two retained knot midpoints. -/
@[expose] public def strip : GraphStrip :=
  windowStrip piece window (Bisection.midpoint saved.tube.anchor.interval) (Bisection.midpoint saved.last.interval)

/-- The retained regular strip is strictly positive on the entire original clock window. -/
public theorem regular : saved.strip.Regular :=
  windowStrip_regular_of_checked piece window saved.positive saved.tube.anchor saved.last
    saved.tube.within saved.lastWithin saved.tube.anchor_eq saved.last_eq

/-- The original window is one existing graph slab before further requested side cuts. -/
public def slabs (cuts : List Rational) : GraphStrip.Slabs saved.strip cuts :=
  GraphStrip.Slabs.ofCuts saved.strip cuts (Arithmetic.lt_of_sub_pos_direct saved.positive)

end FilledWindow

set_option genInjectivity false in
/-- The window check keeps either the actual strip or the original unresolved endpoint test. -/
public inductive WindowCheck (window : Bounds) (rootDepth : Nat)
  | ready (saved : FilledWindow piece window rootDepth)
  | unresolvedFirst (lower upper : Rational)
      (lower_eq : lower = value piece window.lower (pivotSpan piece).lower)
      (upper_eq : upper = value piece window.lower (pivotSpan piece).upper)
      (failed : ¬ (lower ≤ 0 ∧ 0 ≤ upper))
      (actual : checkFiber piece window.lower rootDepth = .unresolved lower upper lower_eq upper_eq failed)
  | unresolvedLast (tube : Tube piece window rootDepth) (lower upper : Rational)
      (lower_eq : lower = value piece window.upper (pivotSpan piece).lower)
      (upper_eq : upper = value piece window.upper (pivotSpan piece).upper)
      (failed : ¬ (lower ≤ 0 ∧ 0 ≤ upper))
      (actual : checkFiber piece window.upper rootDepth = .unresolved lower upper lower_eq upper_eq failed)

/-- Build one affine filling from the already retained original knot checks. -/
private def assembleWindow (window : Bounds) (positive : 0 < window.width) (rootDepth : Nat)
    (first : FiberCheck piece window.lower rootDepth) (last : FiberCheck piece window.upper rootDepth)
    (first_eq : checkFiber piece window.lower rootDepth = first)
    (last_eq : checkFiber piece window.upper rootDepth = last) : WindowCheck piece window rootDepth :=
  match first, first_eq with
  | .unresolved lower upper lower_eq upper_eq failed, actual =>
    .unresolvedFirst lower upper lower_eq upper_eq failed actual
  | .bracketed anchor within, anchor_eq =>
    let pivot := tubePivot piece window anchor within (rootBracketWidth piece rootDepth)
      (rootBracketWidth_nonneg piece rootDepth)
    let tube : Tube piece window rootDepth := ⟨anchor, within, anchor_eq, pivot, rfl⟩
    match last, last_eq with
    | .unresolved lower upper lower_eq upper_eq failed, actual =>
      .unresolvedLast tube lower upper lower_eq upper_eq failed actual
    | .bracketed right within, actual => .ready ⟨positive, tube, right, within, actual⟩

/-- Consecutive original dyadic windows share the same exact endpoint. -/
public theorem nextLower (domain : Bounds) (depth : Nat) (index : Fin (2 ^ depth))
    (next : index.val + 1 < 2 ^ depth) :
    (ClockCell.dyadicPart domain depth index).upper =
      (ClockCell.dyadicPart domain depth ⟨index.val + 1, next⟩).lower := by
  have bound : index.val + 1 < (ClockCell.dyadic domain depth).length :=
    (ClockCell.dyadic_count domain depth).symm ▸ next
  have adjacent := (ClockCell.dyadic_chain domain depth).adjacent index.val bound
  have first := congrArg ClockCell.finish (ClockCell.dyadicCell_eq_part domain depth index)
  have last := congrArg ClockCell.start (ClockCell.dyadicCell_eq_part domain depth ⟨index.val + 1, next⟩)
  dsimp only at first last
  rw [← first, ← last]
  rw [ClockCell.dyadicCell_get, ClockCell.dyadicCell_get]
  exact adjacent

/-- The original last dyadic window ends at the supplied original clock endpoint. -/
public theorem finalUpper (domain : Bounds) (depth : Nat) (index : Fin (2 ^ depth))
    (last : ¬ index.val + 1 < 2 ^ depth) : (ClockCell.dyadicPart domain depth index).upper = domain.upper := by
  have finalIndex : index.val + 1 = 2 ^ depth := by have valid := index.isLt; omega0
  have endpoint := congrArg ClockCell.finish (ClockCell.dyadicCell_eq_part domain depth index)
  dsimp only at endpoint
  rw [← endpoint, ClockCell.dyadicCell_get]
  exact (ClockCell.dyadic_chain domain depth).last_finish index.val _
    (finalIndex.trans (ClockCell.dyadic_count domain depth).symm)

/-- The first indexed central chart starts at the exact original entry port coordinate. -/
public theorem firstWindow_lower (clock : piece.Clock) (depth : Nat) (index : Fin (2 ^ depth))
    (first : index.val = 0) : (ClockCell.dyadicPart (clock.span piece) depth index).lower = piece.entryClock := by
  obtain ⟨position, valid⟩ := index
  change position = 0 at first
  subst position
  let domain := clock.span piece
  let initial : Fin (2 ^ depth) := ⟨0, valid⟩
  have endpoint := congrArg ClockCell.start (ClockCell.dyadicCell_eq_part domain depth initial)
  dsimp only at endpoint
  change (ClockCell.dyadicPart domain depth initial).lower = domain.lower
  rw [← endpoint, ClockCell.dyadicCell_get]
  exact (ClockCell.dyadic_chain domain depth).first_start _

/-- The last indexed central chart ends at the exact start of the original uncertain terminal ribbon. -/
public theorem lastWindow_upper (clock : piece.Clock) (depth : Nat) (index : Fin (2 ^ depth))
    (last : ¬ index.val + 1 < 2 ^ depth) :
    (ClockCell.dyadicPart (clock.span piece) depth index).upper = piece.exitClock.lower :=
  finalUpper (clock.span piece) depth index last

/-- Transport an actual root check along equality of the original clock coordinate. -/
private theorem transportFiber {first last : Rational} (same : first = last) {rootDepth : Nat}
    (checked : FiberCheck piece last rootDepth) (actual : checkFiber piece last rootDepth = checked) :
    checkFiber piece first rootDepth = (same.symm ▸ checked) := by
  cases same
  exact actual

set_option genInjectivity false in
/-- The exact ordered affine filling attempts for a positive original central clock.

The central window index is that of the original dyadic chain. Each
interior knot serves its two adjacent windows from one cached observation.
The separate terminal bracket after the certain span belongs to the same
original contact piece.
-/
public structure WindowBank (clock : piece.Clock) (clockDepth rootDepth : Nat) where
  /-- Every original ordered dyadic window has its own exact outcome. -/
  windows : DependentVector fun index : Fin (2 ^ clockDepth) =>
    WindowCheck piece (ClockCell.dyadicPart (clock.span piece) clockDepth index) rootDepth

/-- Materialize the checked root knots once and assemble all the original adjacent windows. -/
public def assembleWindows (clock : piece.Clock) (clockDepth rootDepth : Nat)
    (positive : 0 < (clock.span piece).width) : WindowBank piece clock clockDepth rootDepth := by
  let domain := clock.span piece
  let partition := parts clockDepth domain
  have count : partition.length = 2 ^ clockDepth := by
    have original := ClockCell.dyadic_count domain clockDepth
    unfold ClockCell.dyadic at original
    rw [Purelib.Data.List.Map.length_map] at original
    exact original
  let part (index : Fin (2 ^ clockDepth)) := partition.get (Fin.cast count.symm index)
  let left (index : Fin (2 ^ clockDepth)) := (part index).lower
  let readKnot (index : Fin (2 ^ clockDepth)) := checkFiber piece (left index) rootDepth
  let knots := DependentVector.ofFn readKnot
  let terminal := checkFiber piece domain.upper rootDepth
  refine ⟨DependentVector.ofFn (fun index => ?_)⟩
  let window := part index
  have proper : 0 < window.width := by
    change 0 < (ClockCell.dyadicPart domain clockDepth index).width
    rw [ClockCell.dyadicPart_width]
    exact Arithmetic.mul_pos_direct positive (Arithmetic.pow_pos_direct (by decide +kernel) _)
  have atLeft : checkFiber piece window.lower rootDepth = knots.get index :=
    (DependentVector.ofFn_get readKnot index).symm
  exact if next : index.val + 1 < 2 ^ clockDepth then
    let target : Fin (2 ^ clockDepth) := ⟨index.val + 1, next⟩
    let same : window.upper = left target := nextLower domain clockDepth index next
    assembleWindow piece window proper rootDepth (knots.get index) (same.symm ▸ knots.get target) atLeft
      (transportFiber piece same (knots.get target) (DependentVector.ofFn_get readKnot target).symm)
  else
    let same : window.upper = domain.upper := finalUpper domain clockDepth index next
    assembleWindow piece window proper rootDepth (knots.get index) (same.symm ▸ terminal) atLeft
      (transportFiber piece same terminal rfl)


/-- Read the actual root midpoint if the original finite pivot check was bracketed. -/
private def observedMidpoint {time : Rational} {rootDepth : Nat} :
    FiberCheck piece time rootDepth → Option Rational
  | .bracketed bracket _ => some (Bisection.midpoint bracket.interval)
  | .unresolved .. => none

/-- The endpoints of two consecutive ready windows use exactly the same original sampled root midpoint. -/
public theorem FilledWindow.adjacent_midpoint {first last : Bounds} {rootDepth : Nat}
    (a : FilledWindow piece first rootDepth) (b : FilledWindow piece last rootDepth)
    (join : first.upper = last.lower) :
    Bisection.midpoint a.last.interval = Bisection.midpoint b.tube.anchor.interval := by
  have atFirst := congrArg (observedMidpoint piece) a.last_eq
  have atLast := congrArg (observedMidpoint piece) b.tube.anchor_eq
  have shared : observedMidpoint piece (checkFiber piece first.upper rootDepth) =
      observedMidpoint piece (checkFiber piece last.lower rootDepth) :=
    congrArg (fun time => observedMidpoint piece (checkFiber piece time rootDepth)) join
  exact Option.some.inj (atFirst.symm.trans (shared.trans atLast))


/-- Both exact original midpoint tags lie in the retained leaf's pivot interval. -/
public theorem midpoint_inside {knot : Bounds} (within : knot.Refines (pivotSpan piece)) :
    (pivotSpan piece).Contains (Bisection.midpoint knot) :=
  ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩

/-- Read the original initial vertical cut of the affine filled window. -/
@[expose] public def FilledWindow.entryCut {window : Bounds} {rootDepth : Nat}
    (saved : FilledWindow piece window rootDepth)
    (depth : Nat) (coefficient : Canonical → Rational) : Rational :=
  directedCut piece false window.lower _ (midpoint_inside piece saved.tube.within) depth coefficient

/-- Read the original terminal vertical cut of the affine filled window. -/
@[expose] public def FilledWindow.exitCut {window : Bounds} {rootDepth : Nat}
    (saved : FilledWindow piece window rootDepth)
    (depth : Nat) (coefficient : Canonical → Rational) : Rational :=
  directedCut piece true window.upper _ (midpoint_inside piece saved.lastWithin) depth coefficient

/-- Equality of the actual rational cut coordinate preserves its retained signed reading. -/
private theorem entryCut_congr {time first last : Rational} (same : first = last)
    (firstInside : (pivotSpan piece).Contains first) (lastInside : (pivotSpan piece).Contains last)
    (depth : Nat) (coefficient : Canonical → Rational) :
    directedCut piece false time first firstInside depth coefficient =
      directedCut piece false time last lastInside depth coefficient := by
  cases same
  rfl

/-- The two original adjacent window charts cancel their common vertical cut on the same actual physical tags. -/
public theorem FilledWindow.adjacent_cancel {first last : Bounds} {rootDepth : Nat}
    (a : FilledWindow piece first rootDepth) (b : FilledWindow piece last rootDepth) (join : first.upper = last.lower)
    (depth : Nat) (coefficient : Canonical → Rational) :
    a.exitCut piece depth coefficient + b.entryCut piece depth coefficient = 0 := by
  unfold FilledWindow.exitCut FilledWindow.entryCut
  rw [← entryCut_congr piece (FilledWindow.adjacent_midpoint piece a b join)
    (midpoint_inside piece a.lastWithin) (midpoint_inside piece b.tube.within) depth coefficient]
  exact (adjacent_filled_cut_cancel piece join a.positive (Bisection.midpoint a.tube.anchor.interval)
    (Bisection.midpoint b.last.interval) a.last a.lastWithin depth coefficient).2

/-- Two consecutive original dyadic windows share one exactly cancelling physical cut. -/
public theorem FilledWindow.dyadic_adjacent_cancel (domain : Bounds) (clockDepth : Nat) (index : Fin (2 ^ clockDepth))
    (next : index.val + 1 < 2 ^ clockDepth) {rootDepth : Nat}
    (first : FilledWindow piece (ClockCell.dyadicPart domain clockDepth index) rootDepth)
    (last : FilledWindow piece (ClockCell.dyadicPart domain clockDepth ⟨index.val + 1, next⟩) rootDepth)
    (sideDepth : Nat) (coefficient : Canonical → Rational) :
    first.exitCut piece sideDepth coefficient + last.entryCut piece sideDepth coefficient = 0 :=
  FilledWindow.adjacent_cancel piece first last (nextLower domain clockDepth index next) sideDepth coefficient

set_option genInjectivity false in
/-- The original contact piece retains its attempted central windows or a precise unresolved original clock. -/
public inductive FillingCheck (clockDepth rootDepth : Nat)
  | ready (clock : piece.Clock) (saved : WindowBank piece clock clockDepth rootDepth)
  | stationary (clock : piece.Clock) (zero : (clock.span piece).width = 0)
  | orderUnresolved (failed : ¬ piece.entryClock ≤ piece.exitClock.lower)
  | extentUnresolved (failed : ¬ (piece.clockExtent.lower ≤ piece.entryClock ∧
      piece.exitClock.upper ≤ piece.clockExtent.upper))

/-- Assemble every original central window once the retained contact clock has positive length. -/
public def checkFilling (clockDepth rootDepth : Nat) : FillingCheck piece clockDepth rootDepth :=
  match piece.checkClock with
  | .orderUnresolved failed => .orderUnresolved failed
  | .extentUnresolved failed => .extentUnresolved failed
  | .admitted clock =>
    if positive : 0 < (clock.span piece).width then
      .ready clock (assembleWindows piece clock clockDepth rootDepth positive)
    else .stationary clock (Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct positive)
      (clock.span piece).width_nonneg)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
