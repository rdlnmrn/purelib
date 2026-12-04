module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap
-- Read the native bracket’s original refinement when applying its existing nesting law.
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch
import Purelib.Data.Rat.Interval.Intersection
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Restricting original certified graph fibers to a common ambient slice -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_neg_direct abs_sub_comm_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box other : Box} {normal : Fin 3} {anchor : Fin 3 → Rational}

/-- Use the existing rational intersection on the displayed endpoints of the original bounds. -/
private def asInterval (bounds : Bounds) : Interval :=
  ⟨bounds.lower, bounds.upper, bounds.valid⟩

/-- The normal interval of the exact common slice through the supplied original ambient anchor. -/
public def overlapInterval (_patch : Patch equation box normal) (here : box.Contains anchor)
    (there : other.Contains anchor) : Bounds :=
  let first := asInterval (box.axis normal)
  let last := asInterval (other.axis normal)
  let overlap := Interval.overlaps_of_common (left := first) (right := last) (here normal) (there normal)
  let shared := first.intersect last overlap
  ⟨shared.lower, shared.upper, shared.valid⟩

/-- The retained common interval refines the original graph's normal interval. -/
public theorem overlapInterval_refines (patch : Patch equation box normal) (here : box.Contains anchor)
    (there : other.Contains anchor) :
    (patch.overlapInterval here there).Refines (box.axis normal) := by
  let first := asInterval (box.axis normal)
  let last := asInterval (other.axis normal)
  let agreement := Interval.overlaps_of_common (left := first) (right := last) (here normal) (there normal)
  have refines := Interval.intersect_refines_left first last agreement
  exact ⟨refines.lower, refines.upper⟩

/-- A clock is in the common interval just when both original normal intervals contain it. -/
public theorem overlapInterval_clock (patch : Patch equation box normal) (here : box.Contains anchor)
    (there : other.Contains anchor) (time : Rational) :
    (patch.overlapInterval here there).Contains time ↔
      (box.axis normal).Contains time ∧ (other.axis normal).Contains time :=
  let first := asInterval (box.axis normal)
  let last := asInterval (other.axis normal)
  let agreement := Interval.overlaps_of_common (left := first) (right := last) (here normal) (there normal)
  Interval.intersect_contains_iff first last agreement time

/-- Use the original graph's coordinate fiber over the projection of the common anchor. -/
public abbrev overlapFiber (patch : Patch equation box normal) (here : box.Contains anchor) : Fiber box :=
  patch.fiber (patch.project anchor) (patch.project_inside here)

/-- The same graph evaluation and orientation are used on the common slice. -/
public abbrev overlapEval (patch : Patch equation box normal) (here : box.Contains anchor) :
    Rational → Rational :=
  (patch.tests.secants normal).orientedEval (fiber := patch.overlapFiber here) patch.orientation

/-- Changing the clock leaves every transverse coordinate of the original anchor fixed. -/
public theorem overlapFiber_transverse (patch : Patch equation box normal) (here : box.Contains anchor)
    (time : Rational) (axis : Fin 3) (off : axis ≠ normal) :
    (patch.overlapFiber here).point time axis = anchor axis :=
  let fiber := patch.overlapFiber here
  (fiber.point_transverse time axis off).trans
    ((fiber.point_transverse (anchor normal) axis off).symm.trans (patch.fiber_project_point here axis))

/-- The exact common slice consists of the original fiber points lying in both ambient boxes. -/
public theorem overlapInterval_contains (patch : Patch equation box normal) (here : box.Contains anchor)
    (there : other.Contains anchor) (time : Rational) :
    (patch.overlapInterval here there).Contains time ↔
      box.Contains ((patch.overlapFiber here).point time) ∧ other.Contains ((patch.overlapFiber here).point time) := by
  let fiber := patch.overlapFiber here
  have atAxis := fiber.point_direction time
  have clock := patch.overlapInterval_clock here there time
  constructor
  · intro contained
    have inside := clock.mp contained
    refine ⟨fiber.point_inside inside.1, ?_⟩
    intro axis
    by_cases same : axis = normal
    · subst axis
      rw [atAxis]
      exact inside.2
    · rw [patch.overlapFiber_transverse here time axis same]
      exact there axis
  · intro inside
    have first := inside.1 normal
    have last := inside.2 normal
    rw [atAxis] at first last
    exact clock.mpr ⟨first, last⟩

set_option genInjectivity false in
/-- An original graph fiber bracketed on exactly its slice through the second ambient box. -/
public structure SliceCrossing (patch : Patch equation box normal) (here : box.Contains anchor)
    (there : other.Contains anchor) where
  /-- The exact signed endpoint observations on the overlapping normal interval. -/
  bracket : Bracket (patch.overlapEval here) 0
  /-- The original interval is exactly the intersection on the selected normal axis. -/
  interval_eq : bracket.interval = patch.overlapInterval here there

set_option genInjectivity false in
/-- The original common slice brackets a crossing or has one uniformly signed orientation. -/
public inductive SliceInspection (patch : Patch equation box normal) (here : box.Contains anchor)
    (there : other.Contains anchor) where
  /-- Keep both original endpoint observations of the actual common interval. -/
  | crossing (saved : SliceCrossing patch here there)
  /-- The actual initial endpoint strictly excludes zero on the entire increasing slice. -/
  | positive (lower : 0 < patch.overlapEval here (patch.overlapInterval here there).lower)
      (excludes : ∀ time, (patch.overlapInterval here there).Contains time → 0 < patch.overlapEval here time)
  /-- The actual final endpoint strictly excludes zero on the entire increasing slice. -/
  | negative (upper : patch.overlapEval here (patch.overlapInterval here there).upper < 0)
      (excludes : ∀ time, (patch.overlapInterval here there).Contains time → patch.overlapEval here time < 0)

/-- The retained original orientation is strictly increasing on its full graph interval. -/
private theorem overlapEval_lt (patch : Patch equation box normal) (here : box.Contains anchor)
    {first last : Rational} (firstInside : (box.axis normal).Contains first)
    (lastInside : (box.axis normal).Contains last) (ordered : first < last) :
    patch.overlapEval here first < patch.overlapEval here last :=
  (patch.tests.secants normal).orientedEval_lt (fiber := patch.overlapFiber here) patch.orientation
    firstInside lastInside ordered

/-- Test both original endpoints of the exact common slice through any rational anchor in the box intersection.

Endpoint equality is allowed, including a degenerate common interval with
an exact zero. Each failed test gives its original one-sided exclusion on
the whole common slice.
-/
public def inspectOverlapSlice (patch : Patch equation box normal) (here : box.Contains anchor)
    (there : other.Contains anchor) : SliceInspection patch here there := by
  let domain := patch.overlapInterval here there
  let read := patch.overlapEval here
  let lower := read domain.lower
  if below : lower ≤ 0 then
    let upper := read domain.upper
    if above : 0 ≤ upper then
      exact .crossing ⟨Bracket.ofValues domain lower upper rfl rfl below above, rfl⟩
    else
      have signed := Arithmetic.lt_of_not_ge_direct above
      refine .negative signed (fun time inside => ?_)
      have endpoint := ((patch.overlapInterval_clock here there domain.upper).mp
        ⟨domain.valid, le_rfl⟩).1
      have contained := ((patch.overlapInterval_clock here there time).mp inside).1
      by_cases same : time = domain.upper
      · exact same.symm ▸ signed
      · have strict : time < domain.upper :=
          ⟨inside.2, fun reverse => same (Basic.le_antisymm _ _ inside.2 reverse)⟩
        exact (patch.overlapEval_lt here contained endpoint strict).trans signed
  else
    have signed := Arithmetic.lt_of_not_ge_direct below
    refine .positive signed (fun time inside => ?_)
    have endpoint := ((patch.overlapInterval_clock here there domain.lower).mp
      ⟨le_rfl, domain.valid⟩).1
    have contained := ((patch.overlapInterval_clock here there time).mp inside).1
    by_cases same : domain.lower = time
    · exact same ▸ signed
    · have strict : domain.lower < time :=
        ⟨inside.1, fun reverse => same (Basic.le_antisymm _ _ inside.1 reverse)⟩
      exact signed.trans (patch.overlapEval_lt here endpoint contained strict)

/-- The original clipped inspection retains its crossing whenever the actual endpoints have strict opposite signs. -/
public theorem inspectOverlapSlice_crossing_of_signs (patch : Patch equation box normal) (here : box.Contains anchor)
    (there : other.Contains anchor)
    (signs : patch.overlapEval here (patch.overlapInterval here there).lower < 0 ∧
      0 < patch.overlapEval here (patch.overlapInterval here there).upper) :
    ∃ saved, patch.inspectOverlapSlice here there = .crossing saved := by
  cases found : patch.inspectOverlapSlice here there with
  | crossing saved => exact ⟨saved, rfl⟩
  | positive lower _ => exact (lower.2 signs.1.le).elim
  | negative upper _ => exact (upper.2 signs.2.le).elim

/-- The common slice retains its crossing whenever it contains a rational zero of the original equation. -/
public theorem inspectOverlapSlice_crossing_of_zero (patch : Patch equation box normal)
    (here : box.Contains anchor) (there : other.Contains anchor) {time : Rational}
    (inside : (patch.overlapInterval here there).Contains time)
    (zero : equation.eval ((patch.overlapFiber here).point time) = 0) :
    ∃ saved, patch.inspectOverlapSlice here there = .crossing saved := by
  have oriented : patch.overlapEval here time = 0 := by
    let fiber := patch.overlapFiber here
    change (patch.tests.secants normal).orientedEval (fiber := fiber) patch.orientation time = 0
    generalize patch.orientation = sign
    cases sign with
    | positive positive =>
      exact ((patch.tests.secants normal).orientedEval_positive (fiber := fiber) positive time).trans zero
    | negative negative =>
      exact ((patch.tests.secants normal).orientedEval_negative (fiber := fiber) negative time).trans
        ((congrArg Neg.neg zero).trans neg_zero)
  cases checked : patch.inspectOverlapSlice here there with
  | crossing saved => exact ⟨saved, rfl⟩
  | positive lower excludes =>
    have strict := excludes time inside
    rw [oriented] at strict
    exact (strict.2 le_rfl).elim
  | negative upper excludes =>
    have strict := excludes time inside
    rw [oriented] at strict
    exact (strict.2 le_rfl).elim

/-- Every exact rational zero in both original boxes is found by its own projected common slice. -/
public theorem inspectOverlapSlice_crossing_of_point (patch : Patch equation box normal)
    (here : box.Contains anchor) (there : other.Contains anchor) (zero : equation.eval anchor = 0) :
    ∃ saved, patch.inspectOverlapSlice here there = .crossing saved := by
  have same := patch.fiber_project_point here
  have inside := (patch.overlapInterval_contains here there (anchor normal)).mpr
    ⟨fun axis => (same axis).symm ▸ here axis, fun axis => (same axis).symm ▸ there axis⟩
  exact patch.inspectOverlapSlice_crossing_of_zero here there inside
    ((equation.eval_congr _ _ same).trans zero)

set_option genInjectivity false in
/-- A finite sample retains the exact refined original slice bracket. -/
public structure SliceSample {patch : Patch equation box normal} {here : box.Contains anchor}
    {there : other.Contains anchor} (crossing : SliceCrossing patch here there) (depth : Nat) where
  /-- The two original endpoint observations at the requested finite depth. -/
  bracket : Bracket (patch.overlapEval here) 0
  /-- The retained bracket comes from the exact same original clipped slice. -/
  original : bracket = Bracket.latest (crossing.bracket.refine depth)

namespace SliceCrossing

/-- Refine the original clipped bracket once and retain its endpoint observations. -/
public def sample {patch : Patch equation box normal} {here : box.Contains anchor}
    {there : other.Contains anchor} (crossing : SliceCrossing patch here there) (depth : Nat) :
    SliceSample crossing depth :=
  ⟨Bracket.latest (crossing.bracket.refine depth), rfl⟩

end SliceCrossing

namespace SliceSample

variable {patch : Patch equation box normal} {here : box.Contains anchor} {there : other.Contains anchor}
  {crossing : SliceCrossing patch here there} {depth : Nat} (saved : SliceSample crossing depth)

/-- The exact spatial position of the retained lower parameter on the original fiber. -/
public def point : Fin 3 → Rational :=
  (patch.overlapFiber here).point saved.bracket.interval.lower

/-- The retained common sample changes only its own original normal coordinate. -/
public theorem point_transverse (axis : Fin 3) (off : axis ≠ normal) :
    saved.point axis = anchor axis :=
  patch.overlapFiber_transverse here saved.bracket.interval.lower axis off

/-- The exact absolute residual from the retained original endpoint value. -/
public def residual : Rational :=
  Fraction.abs saved.bracket.lowerValue

/-- Every refined slice bracket remains in the original common axis interval. -/
public theorem refines : saved.bracket.interval.Refines (patch.overlapInterval here there) := by
  rw [saved.original, ← crossing.interval_eq]
  exact crossing.bracket.refine_latest_refines depth

/-- The retained slice sample lies in both original ambient boxes. -/
public theorem inside : box.Contains saved.point ∧ other.Contains saved.point := by
  have contained := saved.refines
  exact (patch.overlapInterval_contains here there saved.bracket.interval.lower).mp
    ⟨contained.1, saved.bracket.interval.valid.trans contained.2⟩

/-- The cached residual is the absolute value of the original equation at the same common sample. -/
public theorem residual_eq : saved.residual = Fraction.abs (equation.eval saved.point) := by
  let fiber := patch.overlapFiber here
  let value := equation.eval saved.point
  have read := saved.bracket.lower_eq
  unfold residual
  rw [read]
  change Fraction.abs ((patch.tests.secants normal).orientedEval (fiber := fiber) patch.orientation
    saved.bracket.interval.lower) = Fraction.abs value
  generalize patch.orientation = sign
  cases sign with
  | positive positive =>
    rw [(patch.tests.secants normal).orientedEval_positive (fiber := fiber) positive saved.bracket.interval.lower]
    rfl
  | negative negative =>
    rw [(patch.tests.secants normal).orientedEval_negative (fiber := fiber) negative saved.bracket.interval.lower]
    exact abs_neg_direct value

/-- The refined slice bracket stays in the original normal interval of its graph. -/
private theorem refines_axis : saved.bracket.interval.Refines (box.axis normal) :=
  let sliced := saved.refines
  let original := patch.overlapInterval_refines here there
  ⟨original.1.trans sliced.1, sliced.2.trans original.2⟩

/-- The same original normal secant ceiling pays the cached residual at every finite slice depth. -/
public theorem residual_le :
    saved.residual ≤ max (-(patch.tests.secants normal).range.lower) (patch.tests.secants normal).range.upper *
      saved.bracket.interval.width := by
  have read := (patch.tests.secants normal).lower_residual_le (fiber := patch.overlapFiber here)
    patch.orientation saved.bracket
  rw [saved.residual_eq]
  exact read.trans ((patch.tests.secants normal).image_width_le (fiber := patch.overlapFiber here)
    patch.orientation saved.bracket saved.refines_axis)

/-- Each refined common slice still contains any exact rational zero that belongs to the original slice. -/
public theorem contains_zero {time : Rational} (inside : (patch.overlapInterval here there).Contains time)
    (zero : equation.eval ((patch.overlapFiber here).point time) = 0) :
    saved.bracket.interval.Contains time :=
  (patch.tests.secants normal).zero_inside (fiber := patch.overlapFiber here) patch.orientation
    saved.bracket saved.refines_axis ((patch.overlapInterval_clock here there time).mp inside).1 zero

/-- Strict monotonicity forces any two brackets for the same original fiber to overlap. -/
private theorem ordered_endpoints (left right : Bracket (patch.overlapEval here) 0)
    (first : left.interval.Refines (box.axis normal)) (last : right.interval.Refines (box.axis normal)) :
    left.interval.lower ≤ right.interval.upper := by
  apply Arithmetic.le_of_not_gt_direct
  intro separated
  have strict := patch.overlapEval_lt here
    ⟨last.1.trans right.interval.valid, last.2⟩
    ⟨first.1, left.interval.valid.trans first.2⟩ separated
  rw [← right.upper_eq, ← left.lower_eq] at strict
  exact strict.2 (left.below.trans right.above)

/-- The clipped bracket and the native full-fiber bracket cannot represent different roots.

At every independent pair of depths the intervals overlap. Neither
bracket requires an exact rational zero.
-/
public theorem native_overlaps (nativeDepth : Nat) :
    let native := patch.selectedBracket (patch.project anchor) (patch.project_inside here) nativeDepth
    native.interval.lower ≤ saved.bracket.interval.upper ∧
      saved.bracket.interval.lower ≤ native.interval.upper := by
  let tag := patch.project anchor
  let base := patch.project_inside here
  let native := patch.selectedBracket tag base nativeDepth
  have original : native.interval.Refines (box.axis normal) :=
    patch.refine_nested tag base nativeDepth
  exact ⟨ordered_endpoints native saved.bracket original saved.refines_axis,
    ordered_endpoints saved.bracket native saved.refines_axis original⟩

/-- The refined overlap interval has the exact dyadic width of its original common slice. -/
public theorem width_eq :
    saved.bracket.interval.width = (1 / 2 : Rational) ^ depth * (patch.overlapInterval here there).width := by
  rw [saved.original, ← crossing.interval_eq]
  have width (steps : Nat) : (Bracket.latest (crossing.bracket.refine steps)).interval.width =
      (1 / 2 : Rational) ^ steps * crossing.bracket.interval.width := by
    induction steps with
    | zero => rw [Bracket.refine_latest_zero, pow_zero, one_mul]
    | succ steps narrowed =>
      rw [Bracket.refine_latest_succ, Bracket.bisect_width, narrowed, pow_succ]
      ring1
  exact width depth

/-- The coordinate allowance between the original full-fiber lift and the common lower sample. -/
@[expose] public def nativeAllowance (nativeDepth : Nat) (axis : Fin 3) : Rational :=
  if axis = normal then
    max ((1 / 2 : Rational) ^ nativeDepth * (box.axis normal).width) saved.bracket.interval.width
  else 0

/-- Comparing the two lower endpoints costs at most the larger width and preserves the transverse coordinates. -/
public theorem native_lift_gap (nativeDepth : Nat) (axis : Fin 3) :
    Fraction.abs (patch.liftAt (patch.project anchor) (patch.project_inside here) nativeDepth axis -
      saved.point axis) ≤ saved.nativeAllowance nativeDepth axis := by
  rw [nativeAllowance]
  by_cases same : axis = normal
  · subst axis
    let tag := patch.project anchor
    let base := patch.project_inside here
    let native := patch.selectedBracket tag base nativeDepth
    let common := saved.bracket
    have overlaps := saved.native_overlaps nativeDepth
    have first : native.interval.lower - common.interval.lower ≤ common.interval.width :=
      Arithmetic.sub_le_sub_right_direct overlaps.1 common.interval.lower
    have last : -(native.interval.lower - common.interval.lower) ≤ native.interval.width :=
      calc
        -(native.interval.lower - common.interval.lower) =
            common.interval.lower - native.interval.lower := by ring1
        _ ≤ native.interval.width := Arithmetic.sub_le_sub_right_direct overlaps.2 native.interval.lower
    rw [ite_eq_left rfl, patch.liftAt_height, point, (patch.overlapFiber here).point_direction,
      ← patch.selectedBracket_width tag base nativeDepth]
    exact Basic.max_le (first.trans (Basic.le_max_right _ _)) (last.trans (Basic.le_max_left _ _))
  · rw [ite_eq_right same, patch.liftAt_project_transverse here nativeDepth axis same, point,
      patch.overlapFiber_transverse here saved.bracket.interval.lower axis same, sub_self]
    decide +kernel

/-- The native lift and the other chart's lift of the common sample agree to a finite coordinate allowance.

The first lift uses the original anchor, while the second uses the
projection of the retained common sample. The allowance includes the first
chart and common bracket widths, the second chart width, and the exact
common sample residual divided by the second chart's normal margin.
-/
public theorem transition_le {otherNormal : Fin 3} (last : Patch equation other otherNormal)
    (firstDepth lastDepth : Nat) (axis : Fin 3) :
    let firstPoint := patch.liftAt (patch.project anchor) (patch.project_inside here) firstDepth
    let lastPoint := last.liftAt (last.project saved.point) (last.project_inside saved.inside.2) lastDepth
    Fraction.abs (firstPoint axis - lastPoint axis) ≤
      saved.nativeAllowance firstDepth axis + last.liftAtAllowance saved.residual lastDepth axis := by
  let left := patch.liftAt (patch.project anchor) (patch.project_inside here) firstDepth axis
  let right := last.liftAt (last.project saved.point) (last.project_inside saved.inside.2) lastDepth axis
  let center := saved.point axis
  have sum := abs_add_le_direct (left - center) (center - right)
  rw [show left - center + (center - right) = left - right by ring1, abs_sub_comm_direct center right] at sum
  exact sum.trans (Arithmetic.add_le_add_direct (saved.native_lift_gap firstDepth axis)
    (last.liftAtAllowance_covers saved.inside.2 saved.residual_eq.ge lastDepth axis))

end SliceSample

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
