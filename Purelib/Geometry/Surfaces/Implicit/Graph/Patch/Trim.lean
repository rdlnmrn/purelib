module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch
import Purelib.Data.Rat.Interval.Arithmetic.Positive
import Purelib.Data.Rat.Interval.Arithmetic.Square
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Original ambient trimming secants on an implicit graph -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Interval.Arithmetic
  (add add_contains dividePositive dividePositive_contains mul mul_contains scale scale_contains sub sub_contains)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}

/-- Divide two original intervals using the signed denominator and its positive square. -/
private def signedQuotient (numerator denominator : Bounds) (sign : StrictSign denominator) : Bounds :=
  dividePositive (mul numerator denominator) denominator.square
    (denominator.square_lower_pos (fun inside => sign.ne_zero inside rfl))

/-- The original signed quotient lies in the interval computed with its squared denominator. -/
private theorem signedQuotient_contains {numerator denominator : Bounds} (sign : StrictSign denominator)
    {top bottom : Rational} (topInside : numerator.Contains top) (bottomInside : denominator.Contains bottom) :
    (signedQuotient numerator denominator sign).Contains (top / bottom) := by
  have paid := dividePositive_contains (denominator.square_lower_pos (fun inside => sign.ne_zero inside rfl))
    (mul_contains numerator denominator topInside bottomInside) (Bounds.square_contains bottomInside)
  have exactQuotient : (top * bottom) / bottom ^ 2 = top / bottom := by
    rw [pow_two, Fraction.Field.mul_comm top bottom]
    exact Fraction.Field.mul_div_mul_left_direct bottom top bottom (sign.ne_zero bottomInside)
  exact exactQuotient ▸ paid

/-- The trim slope on the graph uses the original secant minor over the original normal secant.

Both polynomials use the same transverse and normal axis steps. The
minor cancels the movement in the normal coordinate at equal original
equation values. The signed normal interval comes from the graph test.
-/
public def trimSlopeRange (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (axis : Fin 3) : Bounds :=
  let original := patch.tests.secants
  let pivot := (original normal).range
  let minor := sub (mul (ranges axis).range pivot) (mul (original axis).range (ranges normal).range)
  signedQuotient minor pivot patch.orientation

/-- The normal secant quotient bounds the effect of an original equation residual on the trim. -/
public def trimResidualRange (patch : Patch equation box normal) (ranges : SecantRanges trim box) : Bounds :=
  signedQuotient (ranges normal).range (patch.tests.secants normal).range patch.orientation

/-- A ratio of original coordinate factors lies in the retained graph trim slope interval.

Both factors for the original equation and both for the original trim
lie in their coordinate secant intervals. The same normal factor is
used in the minor and as its denominator.
-/
public theorem trimSlopeRange_contains (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (axis : Fin 3) {f h g k : Rational}
    (along : (patch.tests.secants axis).range.Contains f) (height : (patch.tests.secants normal).range.Contains h)
    (trimAlong : (ranges axis).range.Contains g) (trimHeight : (ranges normal).range.Contains k) :
    (patch.trimSlopeRange ranges axis).Contains ((g * h - f * k) / h) :=
  signedQuotient_contains patch.orientation
    (sub_contains (mul_contains _ _ trimAlong height) (mul_contains _ _ along trimHeight)) height

/-- Two original normal coordinate factors give the residual transfer interval. -/
public theorem trimResidualRange_contains (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    {h k : Rational} (height : (patch.tests.secants normal).range.Contains h)
    (trimHeight : (ranges normal).range.Contains k) :
    (patch.trimResidualRange ranges).Contains (k / h) :=
  signedQuotient_contains patch.orientation trimHeight height

/-- The same retained slope range contains the corrected transverse derivative at an original point. -/
public theorem trimSlopeRange_contains_derivative (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (axis : Fin 3) {point : Fin 3 → Rational} (inside : box.Contains point) :
    let f := fun coordinate => (equation.coordinateDerivative coordinate).eval point
    let g := fun coordinate => (trim.coordinateDerivative coordinate).eval point
    (patch.trimSlopeRange ranges axis).Contains ((g axis * f normal - f axis * g normal) / f normal) := by
  let original := patch.tests.secants
  have f (coordinate : Fin 3) := (original coordinate).derivative_contains inside
  have g (coordinate : Fin 3) := (ranges coordinate).derivative_contains inside
  exact patch.trimSlopeRange_contains ranges axis (f axis) (f normal) (g axis) (g normal)

/-- Two selected coordinate steps recover the original polynomial increment with both retained factors. -/
private theorem twoAxisFactors (saved : SecantRanges equation box)
    {first last : Fin 3 → Rational} {axis : Fin 3} (transverse : axis ≠ normal)
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (agree : ∀ coordinate, coordinate ≠ axis → coordinate ≠ normal → first coordinate = last coordinate) :
    ∃ along height, (saved axis).range.Contains along ∧ (saved normal).range.Contains height ∧
      equation.eval last - equation.eval first =
        (last axis - first axis) * along + (last normal - first normal) * height := by
  let middle := fun coordinate => if coordinate = axis then last coordinate else first coordinate
  have inside : box.Contains middle := fun coordinate => by
    unfold middle
    split
    · exact lastInside coordinate
    · exact firstInside coordinate
  have before (coordinate : Fin 3) (different : coordinate ≠ axis) : first coordinate = middle coordinate :=
    (ite_eq_right different).symm
  have after (coordinate : Fin 3) (different : coordinate ≠ normal) : middle coordinate = last coordinate := by
    unfold middle
    by_cases along : coordinate = axis
    · exact ite_eq_left along
    · rw [ite_eq_right along]
      exact agree coordinate along different
  obtain ⟨along, alongInside, alongRead⟩ := saved.axisFactor axis firstInside inside before
  obtain ⟨height, heightInside, heightRead⟩ := saved.axisFactor normal inside lastInside after
  have middleAlong : middle axis = last axis := ite_eq_left rfl
  have middleHeight : middle normal = first normal := ite_eq_right (Ne.symm transverse)
  refine ⟨along, height, alongInside, heightInside, ?_⟩
  calc
    _ = (equation.eval middle - equation.eval first) + (equation.eval last - equation.eval middle) := by ring1
    _ = _ := by rw [alongRead, heightRead, middleAlong, middleHeight]

/-- Recover the actual trim increment using the transverse step and the change in original equation residual.

The two points stay in the original chart box and agree in the other
transverse coordinate. The formula applies to exact graph roots and to
rational points sampled from their retained finite brackets.
-/
public theorem trim_factors (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (axis : Fin 3) (transverse : axis ≠ normal) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (agree : ∀ coordinate, coordinate ≠ axis → coordinate ≠ normal → first coordinate = last coordinate) :
    ∃ slope residual, (patch.trimSlopeRange ranges axis).Contains slope ∧
      (patch.trimResidualRange ranges).Contains residual ∧
      trim.eval last - trim.eval first = (last axis - first axis) * slope +
        (equation.eval last - equation.eval first) * residual := by
  obtain ⟨f, pivot, fInside, pivotInside, fRead⟩ :=
    twoAxisFactors patch.tests.secants transverse firstInside lastInside agree
  obtain ⟨g, vertical, gInside, verticalInside, gRead⟩ :=
    twoAxisFactors ranges transverse firstInside lastInside agree
  let minor := g * pivot - f * vertical
  let slope := minor / pivot
  let residual := vertical / pivot
  have pivotNonzero := patch.orientation.ne_zero pivotInside
  refine ⟨slope, residual, patch.trimSlopeRange_contains ranges axis fInside pivotInside gInside verticalInside,
    patch.trimResidualRange_contains ranges pivotInside verticalInside, ?_⟩
  have slopeCleared : slope * pivot = minor := Fraction.Field.div_mul_cancel_of_ne _ _ pivotNonzero
  have residualCleared : residual * pivot = vertical := Fraction.Field.div_mul_cancel_of_ne _ _ pivotNonzero
  apply Fraction.Field.mul_right_cancel_of_ne pivotNonzero
  calc
    _ = (last axis - first axis) * minor + (equation.eval last - equation.eval first) * vertical := by
      rw [fRead, gRead]
      unfold minor
      ring1
    _ = ((last axis - first axis) * slope + (equation.eval last - equation.eval first) * residual) * pivot := by
      rw [show ((last axis - first axis) * slope + (equation.eval last - equation.eval first) * residual) * pivot =
        (last axis - first axis) * (slope * pivot) +
          (equation.eval last - equation.eval first) * (residual * pivot) by ring1,
        slopeCleared, residualCleared]

/-- The explicit signed intervals bound the actual trim increment, including at finite graph samples. -/
public theorem trim_increment_contains (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (axis : Fin 3) (transverse : axis ≠ normal) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (agree : ∀ coordinate, coordinate ≠ axis → coordinate ≠ normal → first coordinate = last coordinate) :
    (add (scale (last axis - first axis) (patch.trimSlopeRange ranges axis))
      (scale (equation.eval last - equation.eval first) (patch.trimResidualRange ranges))).Contains
        (trim.eval last - trim.eval first) := by
  obtain ⟨slope, residual, slopeInside, residualInside, read⟩ :=
    patch.trim_factors ranges axis transverse firstInside lastInside agree
  rw [read]
  exact add_contains _ _ (scale_contains _ _ slopeInside) (scale_contains _ _ residualInside)

/-- At equal original equation values the trim increment uses only the selected transverse slope. -/
public theorem trim_level_increment_contains (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (axis : Fin 3) (transverse : axis ≠ normal) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (sameLevel : equation.eval first = equation.eval last)
    (agree : ∀ coordinate, coordinate ≠ axis → coordinate ≠ normal → first coordinate = last coordinate) :
    (scale (last axis - first axis) (patch.trimSlopeRange ranges axis)).Contains
      (trim.eval last - trim.eval first) := by
  obtain ⟨slope, residual, slopeInside, _, read⟩ :=
    patch.trim_factors ranges axis transverse firstInside lastInside agree
  rw [sameLevel, sub_self, zero_mul, add_zero] at read
  exact read.symm ▸ scale_contains _ _ slopeInside

/-- A positive trimmed slope certifies strict increase along the selected side of the original graph. -/
public theorem trim_increasing (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (axis : Fin 3) (transverse : axis ≠ normal) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (sameLevel : equation.eval first = equation.eval last)
    (agree : ∀ coordinate, coordinate ≠ axis → coordinate ≠ normal → first coordinate = last coordinate)
    (advance : first axis < last axis) (positive : 0 < (patch.trimSlopeRange ranges axis).lower) :
    trim.eval first < trim.eval last := by
  obtain ⟨slope, residual, slopeInside, _, read⟩ :=
    patch.trim_factors ranges axis transverse firstInside lastInside agree
  rw [sameLevel, sub_self, zero_mul, add_zero] at read
  exact Arithmetic.lt_of_sub_pos_direct (read.symm ▸
    Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct advance) (positive.trans_le slopeInside.1))

/-- A negative trimmed slope certifies strict decrease along the selected side of the original graph. -/
public theorem trim_decreasing (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (axis : Fin 3) (transverse : axis ≠ normal) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (sameLevel : equation.eval first = equation.eval last)
    (agree : ∀ coordinate, coordinate ≠ axis → coordinate ≠ normal → first coordinate = last coordinate)
    (advance : first axis < last axis) (negative : (patch.trimSlopeRange ranges axis).upper < 0) :
    trim.eval last < trim.eval first := by
  obtain ⟨slope, residual, slopeInside, _, read⟩ :=
    patch.trim_factors ranges axis transverse firstInside lastInside agree
  rw [sameLevel, sub_self, zero_mul, add_zero] at read
  have descends := Arithmetic.mul_neg_of_pos_of_neg_direct (Arithmetic.sub_pos_direct advance)
    (slopeInside.2.trans_lt negative)
  exact Arithmetic.lt_of_sub_neg_direct (read.symm ▸ descends)

/-- A nonzero exact factor with zero original coordinate step product forces equal endpoints. -/
private theorem equal_of_zero_step {first last factor : Rational} (nonzero : factor ≠ 0)
    (zero : (last - first) * factor = 0) : first = last := by
  have difference : last - first = 0 := Fraction.Field.mul_right_cancel_of_ne nonzero
    (zero.trans (Fraction.Field.zero_mul_direct _).symm)
  calc
    first = last - (last - first) := by ring1
    _ = last := by rw [difference]; ring1

/-- A strict trim slope gives at most one common level point at a fixed remaining coordinate.

The comparison uses the actual two original rational level readings.
The same proof compares common zeros when both readings are zero.
-/
public theorem trim_level_unique (patch : Patch equation box normal) (ranges : SecantRanges trim box)
    (axis : Fin 3) (transverse : axis ≠ normal) {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (sameLevel : equation.eval first = equation.eval last) (sameTrim : trim.eval first = trim.eval last)
    (agree : ∀ coordinate, coordinate ≠ axis → coordinate ≠ normal → first coordinate = last coordinate)
    (ordered : StrictSign (patch.trimSlopeRange ranges axis)) :
    ∀ coordinate, first coordinate = last coordinate := by
  obtain ⟨slope, residual, slopeInside, _, read⟩ :=
    patch.trim_factors ranges axis transverse firstInside lastInside agree
  rw [sameLevel, sameTrim, sub_self, sub_self, zero_mul, add_zero] at read
  have along := equal_of_zero_step (ordered.ne_zero slopeInside) read.symm
  have onFiber (coordinate : Fin 3) (different : coordinate ≠ normal) : first coordinate = last coordinate := by
    by_cases selected : coordinate = axis
    · exact selected.symm ▸ along
    · exact agree coordinate selected different
  obtain ⟨pivot, pivotInside, height⟩ := patch.tests.secants.axisFactor normal firstInside lastInside onFiber
  rw [sameLevel, sub_self] at height
  have atNormal := equal_of_zero_step (patch.orientation.ne_zero pivotInside) height.symm
  intro coordinate
  by_cases selected : coordinate = normal
  · exact selected.symm ▸ atNormal
  · exact onFiber coordinate selected

/-- Evaluate the trim on a retained normal interval at exactly one original transverse point. -/
public def trimOnHeightInterval (patch : Patch equation box normal) (trim : Sparse Rational 3)
    (point : Point Rational) (inside : patch.Contains point) (interval : Bounds) :
    {range : Bounds // ∀ time, interval.Contains time →
      range.Contains (trim.eval ((patch.fiber point inside).point time))} := by
  let fiber := patch.fiber point inside
  let anchor := fiber.point interval.lower
  let singleton := Box.between anchor anchor
  let region := singleton.withAxis normal interval
  refine ⟨trim.enclose region.axis, ?_⟩
  intro time retained
  apply trim.eval_mem_enclose
  intro coordinate
  by_cases same : coordinate = normal
  · subst coordinate
    rw [Box.withAxis_same]
    exact (fiber.point_direction time).symm ▸ retained
  · rw [Box.withAxis_other _ _ _ _ same, fiber.point_transverse time coordinate same]
    have original := Box.between_contains_first anchor anchor coordinate
    change (singleton.axis coordinate).Contains (fiber.point interval.lower coordinate) at original
    rw [fiber.point_transverse interval.lower coordinate same] at original
    exact original

/-- Read the trim polynomial over the actual original graph bracket above the selected base.

The range uses rational interval evaluation and keeps the original
transverse coordinates. A strict range sign applies to every retained
clock, including when the implicit root has no rational representative.
-/
public def trimBracketRange (patch : Patch equation box normal) (trim : Sparse Rational 3)
    (point : Point Rational) (inside : patch.Contains point) (depth : Nat) :
    let fiber := patch.fiber point inside
    let saved := Bracket.latest ((patch.bracket point inside).refine depth)
    {range : Bounds // ∀ time, saved.interval.Contains time → range.Contains (trim.eval (fiber.point time))} :=
  let saved := Bracket.latest ((patch.bracket point inside).refine depth)
  patch.trimOnHeightInterval trim point inside saved.interval

/-- Every exact original graph root has its trim value in the enclosure on its own retained bracket. -/
public theorem trimBracketRange_contains_root (patch : Patch equation box normal) (trim : Sparse Rational 3)
    {root : Fin 3 → Rational} (inBox : box.Contains root) (zero : equation.eval root = 0) (depth : Nat) :
    (patch.trimBracketRange trim (patch.project root) (patch.project_inside inBox) depth).val.Contains
      (trim.eval root) := by
  let reading := patch.trimBracketRange trim (patch.project root) (patch.project_inside inBox) depth
  have enclosed := patch.cover inBox zero depth
  exact (trim.eval_congr _ _ enclosed.2) ▸ reading.property (root normal) enclosed.1

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
