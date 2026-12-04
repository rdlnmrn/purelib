module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip
public import Purelib.Geometry.Rational.Box.Boundary.Curve.Request
public import Purelib.Data.Rat.Interval.Bisection.Bracket
public import Purelib.Geometry.Surfaces.Implicit.ValueRange
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Tactic.Ring

/-! # Strictly transverse fibers of a polynomial clip in its original leaf -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Surfaces.Implicit (StrictSign)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The polynomial coordinate corresponding to a displayed axis. -/
@[expose] public def axisIndex : Axis → Fin 2
  | .x => 0
  | .y => 1

/-- The original closed interval in the displayed direction. -/
@[expose] public def axisSpan (axis : Axis) (box : Box) : Bounds :=
  clipCoordinates box (axisIndex axis)

/-- Fix the transverse coordinate and vary the original pivot. -/
@[expose] public def fiberPoint (axis : Axis) (clock parameter : Rational) : Canonical :=
  axis.replace ⟨clock, clock⟩ parameter

/-- Original coordinate intervals admit the corresponding fiber point. -/
public theorem fiberPoint_mem {axis : Axis} {box : Box} {clock parameter : Rational}
    (across : (axisSpan axis.other box).Contains clock) (along : (axisSpan axis box).Contains parameter) :
    box.Contains (fiberPoint axis clock parameter) := by
  cases axis
  · exact ⟨along.1, along.2, across.1, across.2⟩
  · exact ⟨across.1, across.2, along.1, along.2⟩

/-- The fixed pivot face has the given representative endpoint. -/
@[expose] public def faceCoordinate (axis : Axis) (box : Box) (upper : Bool) : Rational :=
  if upper then (axisSpan axis box).upper else (axisSpan axis box).lower

/-- Enclose the same polynomial on one complete original pivot face. -/
public def faceRange (model : Sparse Rational 2) (axis : Axis) (box : Box) (upper : Bool) : Bounds :=
  model.enclose fun index =>
    if index = axisIndex axis then Interval.Arithmetic.constant (faceCoordinate axis box upper) else
      clipCoordinates box index

/-- The original value at a face point lies in the retained face range. -/
private theorem faceRange_contains (model : Sparse Rational 2) (axis : Axis) (box : Box) (upper : Bool)
    {clock : Rational} (inside : (axisSpan axis.other box).Contains clock) :
    (faceRange model axis box upper).Contains
      (clipValue model (fiberPoint axis clock (faceCoordinate axis box upper))) :=
  model.eval_mem_enclose _ _ (fun index => by
    have endpoint : (axisSpan axis box).Contains (faceCoordinate axis box upper) := by
      cases upper
      · exact ⟨le_rfl, (axisSpan axis box).valid⟩
      · exact ⟨(axisSpan axis box).valid, le_rfl⟩
    have inBox := fiberPoint_mem inside endpoint
    by_cases pivot : index = axisIndex axis
    · rw [ite_eq_left pivot, pivot]
      cases axis <;> exact ⟨le_rfl, le_rfl⟩
    · rw [ite_eq_right pivot]
      exact clipCoordinates_mem inBox index)

/-- Reverse a decreasing fiber's original values so bisection always runs in increasing order. -/
@[expose] public def orientedValue (rising : Bool) (value : Rational) : Rational :=
  if rising then value else -value

/-- The coordinate sign convention reverses both actual endpoints when necessary. -/
@[expose] public def orientedRange (rising : Bool) (range : Bounds) : Bounds :=
  if rising then range
  else ⟨-range.upper, -range.lower, Arithmetic.neg_le_neg_direct range.valid⟩

/-- Signed orientation transports the interval membership of the same actual value. -/
public theorem orientedRange_contains (rising : Bool) {range : Bounds} {value : Rational}
    (inside : range.Contains value) : (orientedRange rising range).Contains (orientedValue rising value) := by
  cases rising
  · exact ⟨Arithmetic.neg_le_neg_direct inside.2, Arithmetic.neg_le_neg_direct inside.1⟩
  · exact inside

/-- The bisection evaluator is the exact signed restriction to the original fiber. -/
@[expose] public def fiberValue (model : Sparse Rational 2) (axis : Axis) (rising : Bool)
    (clock parameter : Rational) : Rational :=
  orientedValue rising (clipValue model (fiberPoint axis clock parameter))

set_option genInjectivity false in
/-- The actual whole-leaf derivative-secant range and both original pivot face ranges. -/
public structure FiberRanges (model : Sparse Rational 2) (box : Box) (axis : Axis) where
  /-- The interval for the original polynomial directional differences and coincident derivative. -/
  secants : Bounds
  /-- The interval was computed on the original box and direction. -/
  secants_eq : secants = model.encloseSecant (clipCoordinates box) (axisIndex axis)
  /-- The two actual ranges of the original polynomial at the original lower and upper pivot faces. -/
  faceBounds : Bounds × Bounds
  /-- Both ranges come from the original faces. -/
  faceBounds_eq : faceBounds = (faceRange model axis box false, faceRange model axis box true)

namespace FiberRanges

/-- Compute the original two face intervals and whole-cell secant interval. -/
public def ofBox (model : Sparse Rational 2) (box : Box) (axis : Axis) : FiberRanges model box axis :=
  ⟨model.encloseSecant (clipCoordinates box) (axisIndex axis), rfl,
    (faceRange model axis box false, faceRange model axis box true), rfl⟩

variable {model : Sparse Rational 2} {box : Box} {axis : Axis} (saved : FiberRanges model box axis)

/-- Read the corresponding already retained pivot-face interval. -/
@[expose] public def faces (upper : Bool) : Bounds :=
  if upper then saved.faceBounds.2 else saved.faceBounds.1

/-- The coincident original secant is the original coordinate derivative. -/
public theorem derivative_inside {tag : Canonical} (inside : box.Contains tag) :
    saved.secants.Contains ((model.coordinateDerivative (axisIndex axis)).eval
      (⟨tag.re, tag.im⟩ : Point Rational).environment) := by
  rw [saved.secants_eq]
  exact model.derivative_mem_encloseSecant _ _ _ (clipCoordinates_mem inside)

/-- The retained whole-pivot face interval contains its original clock's actual value. -/
public theorem face_inside (upper : Bool) {clock : Rational} (inside : (axisSpan axis.other box).Contains clock) :
    (saved.faces upper).Contains (clipValue model (fiberPoint axis clock (faceCoordinate axis box upper))) := by
  unfold faces
  rw [saved.faceBounds_eq]
  cases upper
  · exact faceRange_contains model axis box false inside
  · exact faceRange_contains model axis box true inside

/-- Every literal fiber difference is its positive-coordinate change times an enclosed original secant. -/
public theorem factor {clock first last : Rational} (clockInside : (axisSpan axis.other box).Contains clock)
    (firstInside : (axisSpan axis box).Contains first) (lastInside : (axisSpan axis box).Contains last) :
    ∃ slope, saved.secants.Contains slope ∧
      clipValue model (fiberPoint axis clock last) - clipValue model (fiberPoint axis clock first) =
        (last - first) * slope := by
  let initial := fiberPoint axis clock first
  let final := fiberPoint axis clock last
  let start := (⟨initial.re, initial.im⟩ : Point Rational).environment
  let finish := (⟨final.re, final.im⟩ : Point Rational).environment
  have agreement (index : Fin 2) (other : index ≠ axisIndex axis) : start index = finish index := by
    revert other
    cases axis
    · refine Fin.cases (fun other => False.elim (other rfl))
        (Fin.cases (fun _ => rfl) (fun none => Fin.elim0 none)) index
    · refine Fin.cases (fun _ => rfl)
        (Fin.cases (fun other => False.elim (other rfl)) (fun none => Fin.elim0 none)) index
  have found := model.eval_sub_eq_mul_secant (clipCoordinates box) (axisIndex axis) start finish
    (clipCoordinates_mem (fiberPoint_mem clockInside firstInside))
    (clipCoordinates_mem (fiberPoint_mem clockInside lastInside)) agreement
  rw [saved.secants_eq]
  cases axis
  · exact found
  · exact found

/-- An original whole-cell secant interval of strict sign makes every corresponding fiber strictly monotone. -/
public theorem oriented_lt (rising : Bool) (regular : 0 < (orientedRange rising saved.secants).lower)
    {clock first last : Rational} (clockInside : (axisSpan axis.other box).Contains clock)
    (firstInside : (axisSpan axis box).Contains first) (lastInside : (axisSpan axis box).Contains last)
    (ordered : first < last) :
    fiberValue model axis rising clock first < fiberValue model axis rising clock last := by
  obtain ⟨slope, member, difference⟩ := saved.factor clockInside firstInside lastInside
  have positive := regular.trans_le (orientedRange_contains rising member).1
  have scalar (rising : Bool) (a b gap coefficient : Rational) (eq : b - a = gap * coefficient) :
      orientedValue rising b - orientedValue rising a = gap * orientedValue rising coefficient := by
    cases rising
    · change -b - (-a) = gap * -coefficient
      calc
        _ = -(b - a) := by ring1
        _ = _ := by rw [eq]; ring1
    · exact eq
  apply Arithmetic.lt_of_sub_pos_direct
  unfold fiberValue
  rw [scalar rising _ _ _ _ difference]
  exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) positive

end FiberRanges

/-- The exact derivative of the original pulled-back clipping polynomial. -/
@[expose] public def clipDerivative (model : Sparse Rational 2) (axis : Axis) (tag : Canonical) : Rational :=
  (model.coordinateDerivative (axisIndex axis)).eval (⟨tag.re, tag.im⟩ : Point Rational).environment

/-- The original level's tangent is the positive quarter-turn of its outward gradient. -/
@[expose] public def clipTangent (model : Sparse Rational 2) (tag : Canonical) : Canonical :=
  ⟨-clipDerivative model .y tag, clipDerivative model .x tag⟩

set_option genInjectivity false in
/-- A certified transverse clip portion crosses every original fiber of one rectangular leaf.

Both complete pivot faces have strict opposite signs after orientation.
One original coordinate derivative has uniform strict sign. Together
these conditions isolate the same level on every original transverse
fiber, including the two actual edges of its transverse clock.
-/
public structure FiberSweep (model : Sparse Rational 2) (box : Box) (axis : Axis) where
  /-- The original leaf has strictly positive side lengths. -/
  proper : box.Proper
  /-- The original ranges of the chosen direction. -/
  ranges : FiberRanges model box axis
  /-- True when the original directional derivative is positive. -/
  rising : Bool
  /-- The derivative and every original secant are strictly positive after this orientation. -/
  regular : 0 < (orientedRange rising ranges.secants).lower
  /-- The original lower and upper pivot faces strictly bracket the level. -/
  straddles : (orientedRange rising (ranges.faces false)).upper < 0 ∧
    0 < (orientedRange rising (ranges.faces true)).lower

namespace FiberSweep

variable {model : Sparse Rational 2} {box : Box} {axis : Axis} (saved : FiberSweep model box axis)

/-- The original derivative is strictly positive in the retained value orientation. -/
public theorem orientedDerivative_pos {tag : Canonical} (inside : box.Contains tag) :
    0 < orientedValue saved.rising (clipDerivative model axis tag) :=
  saved.regular.trans_le (orientedRange_contains saved.rising (saved.ranges.derivative_inside inside)).1

/-- True when the positive boundary tangent traverses the original clock in increasing order. -/
@[expose] public def increasingClock : Bool :=
  match axis with
  | .x => saved.rising
  | .y => !saved.rising

/-- The actual tangent's transverse coordinate is increasing in the chosen boundary orientation. -/
public theorem tangent_clock {tag : Canonical} (inside : box.Contains tag) :
    0 < orientedValue saved.increasingClock (axis.other.read (clipTangent model tag)) := by
  have positive := saved.orientedDerivative_pos inside
  cases axis with
  | x => exact positive
  | y =>
    change 0 < orientedValue (!saved.rising) (-clipDerivative model .y tag)
    cases orientation : saved.rising with
    | false =>
      rw [orientation] at positive
      exact positive
    | true =>
      rw [orientation] at positive
      change 0 < -(-clipDerivative model .y tag)
      rw [neg_neg]
      exact positive

/-- The original outward gradient lies strictly to the right of the positive tangent. -/
public theorem tangent_kept_left (saved : FiberSweep model box axis) {tag : Canonical} (inside : box.Contains tag) :
    (clipTangent model tag).re * clipDerivative model .y tag -
      (clipTangent model tag).im * clipDerivative model .x tag < 0 := by
  have projected := saved.orientedDerivative_pos inside
  have nonzero : clipDerivative model axis tag ≠ 0 := by
    intro zero
    have orientedZero (rising : Bool) : orientedValue rising 0 = 0 := by
      cases rising <;> decide +kernel
    rw [zero, orientedZero] at projected
    exact (show ¬ (0 : Rational) < 0 by decide +kernel) projected
  have sx := Arithmetic.sq_nonneg_direct (clipDerivative model .x tag)
  have sy := Arithmetic.sq_nonneg_direct (clipDerivative model .y tag)
  have norm : 0 < clipDerivative model .x tag ^ 2 + clipDerivative model .y tag ^ 2 := by
    cases axis
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.exact_rational_sq_pos nonzero) sy
    · exact Arithmetic.add_pos_of_nonneg_of_pos_direct sx (Arithmetic.exact_rational_sq_pos nonzero)
  have outward := Arithmetic.neg_lt_neg_direct norm
  have exactDeterminant : (clipTangent model tag).re * clipDerivative model .y tag -
      (clipTangent model tag).im * clipDerivative model .x tag =
      -(clipDerivative model .x tag ^ 2 + clipDerivative model .y tag ^ 2) := by
    dsimp only [clipTangent]
    ring1
  rw [exactDeterminant]
  exact outward

/-- The retained orientation is strictly increasing along the original fiber. -/
public theorem strict_mono {clock first last : Rational} (clockInside : (axisSpan axis.other box).Contains clock)
    (firstInside : (axisSpan axis box).Contains first) (lastInside : (axisSpan axis box).Contains last)
    (ordered : first < last) :
    fiberValue model axis saved.rising clock first < fiberValue model axis saved.rising clock last :=
  saved.ranges.oriented_lt saved.rising saved.regular clockInside firstInside lastInside ordered

/-- The exact oriented original endpoints bracket zero on every transverse fiber. -/
public theorem endpoint_signs {clock : Rational} (inside : (axisSpan axis.other box).Contains clock) :
    fiberValue model axis saved.rising clock (axisSpan axis box).lower < 0 ∧
    0 < fiberValue model axis saved.rising clock (axisSpan axis box).upper :=
  ⟨(orientedRange_contains saved.rising (saved.ranges.face_inside false inside)).2.trans_lt saved.straddles.1,
    saved.straddles.2.trans_le (orientedRange_contains saved.rising (saved.ranges.face_inside true inside)).1⟩

/-- Start the original bracket on its entire pivot interval. -/
@[expose] public def initial (clock : Rational) (inside : (axisSpan axis.other box).Contains clock) :
    Bracket (fiberValue model axis saved.rising clock) 0 :=
  Bracket.ofInterval _ 0 (axisSpan axis box) (saved.endpoint_signs inside).1.le (saved.endpoint_signs inside).2.le

/-- Read an independently chosen finite depth on the original fiber. -/
@[expose] public def bracket (clock : Rational) (inside : (axisSpan axis.other box).Contains clock) (depth : Nat) :
    Bracket (fiberValue model axis saved.rising clock) 0 :=
  Bracket.latest ((saved.initial clock inside).refine depth)

/-- Any actual original zero on the fiber lies within its retained finite parameter bracket. -/
public theorem zero_in_bracket {clock parameter : Rational} (clockInside : (axisSpan axis.other box).Contains clock)
    (inside : (axisSpan axis box).Contains parameter) (zero : clipValue model (fiberPoint axis clock parameter) = 0)
    (depth : Nat) : (saved.bracket clock clockInside depth).interval.Contains parameter := by
  let retained := saved.bracket clock clockInside depth
  have within : retained.interval.Refines (axisSpan axis box) :=
    (saved.initial clock clockInside).refine_latest_refines depth
  have first : (axisSpan axis box).Contains retained.interval.lower :=
    ⟨within.1, retained.interval.valid.trans within.2⟩
  have last : (axisSpan axis box).Contains retained.interval.upper :=
    ⟨within.1.trans retained.interval.valid, within.2⟩
  have orientedZero : fiberValue model axis saved.rising clock parameter = 0 := by
    unfold fiberValue
    rw [zero]
    cases saved.rising <;> decide +kernel
  constructor
  · apply Arithmetic.le_of_not_gt_direct
    intro early
    have ordered := saved.strict_mono clockInside inside first early
    rw [orientedZero, ← retained.lower_eq] at ordered
    exact ordered.2 retained.below
  · apply Arithmetic.le_of_not_gt_direct
    intro late
    have ordered := saved.strict_mono clockInside last inside late
    rw [orientedZero, ← retained.upper_eq] at ordered
    exact ordered.2 retained.above

end FiberSweep

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
