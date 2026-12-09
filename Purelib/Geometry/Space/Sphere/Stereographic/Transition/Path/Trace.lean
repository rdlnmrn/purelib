module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Denominator
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Differential
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Geometry.Rational.Plane.Turn.Path.Cut
import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# The actual quotient frame edge and its original polynomial phase

Both original edges retain their own denominator scales. Their geometric
comparison uses the same actual equatorial frame pair, without deriving a
scanner from equality of differential rates.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.Geometry.Rational.Plane
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Data.Vector (DependentVector)

variable {boundaries : Sector.Boundaries} {index : Quadrant}
variable (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational)
variable {admission : expressions.Admitted (boundaries.point index 1 time)}
variable (mapData : RationalMap.Differential expressions (boundaries.point index 1 time) admission)
variable {targetAdmitted : metric.Admitted mapData.image}
variable {data : Field.Differential metric mapData.image targetAdmitted}
variable (frame : Gram.Frame data.form (densityFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
variable {metricPartials : Field.Expressions metric}
variable {connectionExpressions : Connection.Expressions metric metricPartials}
variable {curvatureExpressions : Curvature.Expressions connectionExpressions}
variable {scaled : Connection.Scaled curvatureExpressions densityFactor.factorization}
variable {change : FrameChange scaled pullback}

include mapData frame

/-- The retained composed frame coefficients have their actual equatorial readings on the original quarter.

The trace keeps its original guarded or literal form composition and source
clearing. This pointwise readback uses the genuine overlap differential,
target frame and connection; it does not identify rational expressions away
from the original quarter or replace their construction provenance.
-/
theorem quotient_forms_on_circle (trace : FrameChange.Trace change prepared)
    (connection : Connection data) (direction : Fin 2) :
    (trace.integrand.forms.get direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      2 * ((boundaries.point index 1 time).y * (if (0 : Fin 2) = direction then 1 else 0) -
        (boundaries.point index 1 time).x * (if (1 : Fin 2) = direction then 1 else 0)) := by
  exact (trace.forms_eval time (boundaries.defined index 1 time) mapData frame direction).trans
    (frame_forms_on_circle mapData frame connection change (boundaries.arc_radius index time) direction)

/-- The actual new quotient edge is its own positive denominator scale times the original equatorial frame pair. -/
theorem quotient_value (trace : FrameChange.Trace change prepared) :
    Turn.Path.value trace.output.outputPrepared.edge 1 time =
      Pair.scale (trace.output.outputCurve.denominatorAt time).normSq
        ⟨(boundaries.point index 1 time).y * (boundaries.point index 1 time).y -
            (boundaries.point index 1 time).x * (boundaries.point index 1 time).x,
          2 * (boundaries.point index 1 time).x * (boundaries.point index 1 time).y⟩ := by
  have defined := change.coordinates_defined (factor := densityFactor) mapData (targetAdmitted := targetAdmitted)
  have source : prepared.chartPoint time = boundaries.point index 1 time := rfl
  rewrite [trace.output.outputPrepared.value_eq 1 time (trace.defined time (boundaries.defined index 1 time) defined),
    trace.position time (boundaries.defined index 1 time) defined, source,
    frame_coordinates_unit mapData frame change (boundaries.arc_radius index time)]
  rfl

/-- Both actual frame edges agree after their respective original positive denominator scales are crossed.

The original prepared quarter, new quotient realization, supplied overlap
differential and original metric frame remain unchanged. This polynomial
phase relation does not identify their independently retained scanner banks.
-/
theorem quotient_scaled_value (trace : FrameChange.Trace change prepared) :
    Pair.scale (((boundaries.curve index 1).denominatorAt time).normSq *
        ((boundaries.curve index 1).denominatorAt time).normSq)
      (Turn.Path.value trace.output.outputPrepared.edge 1 time) =
    Pair.scale (trace.output.outputCurve.denominatorAt time).normSq
      (Turn.Path.value prepared.edge.negativeConjugateSquare 1 time) := by
  rewrite [quotient_value prepared time mapData frame trace, value_eq prepared time]
  apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1

/-- The actual new quotient edge has squared norm equal to the square of its own retained denominator norm.

The original sphere quarter has unit radius. The same equatorial coordinate
formula therefore has unit norm before its actual denominator clearing.
-/
theorem quotient_norm (trace : FrameChange.Trace change prepared) :
    (trace.output.outputPrepared.edge.realPart.eval time) ^ 2 +
      (trace.output.outputPrepared.edge.imagPart.eval time) ^ 2 =
        (trace.output.outputCurve.denominatorAt time).normSq ^ 2 := by
  have phase := quotient_value prepared time mapData frame trace
  have first := congrArg Pair.re phase
  have second := congrArg Pair.im phase
  change trace.output.outputPrepared.edge.realPart.eval time = _ at first
  change trace.output.outputPrepared.edge.imagPart.eval time = _ at second
  have radius := boundaries.arc_radius index time
  rewrite [radiusSquared_eval] at radius
  rewrite [first, second]
  dsimp only [Pair.scale]
  calc
    _ = (trace.output.outputCurve.denominatorAt time).normSq ^ 2 *
        ((boundaries.point index 1 time).x * (boundaries.point index 1 time).x +
          (boundaries.point index 1 time).y * (boundaries.point index 1 time).y) ^ 2 := by ring1
    _ = _ := by rewrite [radius]; ring1

section

omit mapData frame

/-- The same original quarter denominator has quadrance at least one at every rational parameter. -/
private theorem source_denominator_one_le :
    1 ≤ ((boundaries.curve index 1).denominatorAt time).normSq := by
  have lower : (1 : Rational) ≤ time ^ 2 + 1 := by
    have translated := Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct time) 1
    rewrite [Fraction.Field.zero_add] at translated
    exact translated
  have power := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 2
  rewrite [one_pow] at power
  rewrite [boundaries.arc_curve, Circle.circle_denominatorAt]
  change 1 ≤ (time ^ 2 + 1) * (time ^ 2 + 1) + 0 * 0
  exact power.trans_eq (by ring1)

/-- Both actual retained composite coordinate denominators are uniformly at least four on the original quarter.

The proof consumes the literal or guarded construction provenance of each
same original result coordinate. It retains the original source denominator
guards and the original frame denominator reading, rather than deriving a
uniform bound from rational pointwise nonvanishing.
-/
theorem quotient_coordinate_denominators (trace : FrameChange.Trace change prepared)
    (composition : trace.FullComposition) :
    4 ≤ trace.coordinate.coordinates.x.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ∧
      4 ≤ trace.coordinate.coordinates.y.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  let point : Point Rational := ⟨time, 0⟩
  have sourceLower (axis : Fin 2) :
      1 ≤ (Point.environment trace.coordinate.source axis).denominator.eval (Point.environment point) := by
    rewrite [trace.coordinate.source_eq, prepared.rationalMap_denominator]
    exact source_denominator_one_le (boundaries := boundaries) (index := index) time
  have source := trace.source_eval time (boundaries.defined index 1 time)
  have first : change.coordinates.x.denominator.eval
      (fun axis => (Point.environment trace.coordinate.source axis).eval (Point.environment point)) = 4 := by
    rewrite [← Sparse.eval_congr _ _ _ (trace.coordinate.source.coordinate_eval point)]
    rewrite [source]
    exact (coordinates_denominator_on_circle change (boundaries.point index 1 time)
      (boundaries.arc_radius index time)).1
  have second : change.coordinates.y.denominator.eval
      (fun axis => (Point.environment trace.coordinate.source axis).eval (Point.environment point)) = 4 := by
    rewrite [← Sparse.eval_congr _ _ _ (trace.coordinate.source.coordinate_eval point)]
    rewrite [source]
    exact (coordinates_denominator_on_circle change (boundaries.point index 1 time)
      (boundaries.arc_radius index time)).2
  constructor
  · have lower := composition.val.first.denominator_lower (Point.environment point) sourceLower
      (first.symm ▸ (by decide : (0 : Rational) ≤ 4))
    rewrite [first] at lower
    exact lower
  · have lower := composition.val.second.denominator_lower (Point.environment point) sourceLower
      (second.symm ▸ (by decide : (0 : Rational) ≤ 4))
    rewrite [second] at lower
    exact lower

/-- The original horizontal output has denominator quadrance at least one on the original quarter.

The equality binds the actual selected output curve to the original composite
horizontal curve whose coordinate denominators provide the lower bound.
-/
theorem quotient_denominator_one_le (trace : FrameChange.Trace change prepared)
    (composition : trace.FullComposition) (same : trace.output.outputCurve = trace.output.horizontal.curve) :
    1 ≤ (trace.output.outputCurve.denominatorAt time).normSq := by
  rewrite [same]
  have lower := quotient_coordinate_denominators prepared time trace composition
  have first := (by decide : (1 : Rational) ≤ 4).trans lower.1
  have second := (by decide : (1 : Rational) ≤ 4).trans lower.2
  have product := Arithmetic.mul_le_mul_direct first second (by decide : (0 : Rational) ≤ 1)
    ((by decide : (0 : Rational) ≤ 1).trans first)
  rewrite [Fraction.Field.one_mul] at product
  have power := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) product 2
  rewrite [one_pow] at power
  rewrite [trace.output.horizontal.denominator_coordinates]
  change 1 ≤ (_ * _) * (_ * _) + 0 * 0
  exact power.trans_eq (by ring1)

/-- The original supplied metric bank gives the actual new quotient phase at every original quarter parameter. -/
private theorem quotient_value_cached (trace : FrameChange.Trace change prepared) :
    Turn.Path.value trace.output.outputPrepared.edge 1 time =
      Pair.scale (trace.output.outputCurve.denominatorAt time).normSq
        ⟨(boundaries.point index 1 time).y * (boundaries.point index 1 time).y -
            (boundaries.point index 1 time).x * (boundaries.point index 1 time).x,
          2 * (boundaries.point index 1 time).x * (boundaries.point index 1 time).y⟩ := by
  let originalMap := Transition.differential (boundaries.point index 1 time) (boundaries.arc_overlap index time)
  let originalData := Field.Differential.ofPoint metricPartials originalMap.image (metric_admitted originalMap.image)
  exact quotient_value prepared time originalMap (densityFactor.frame originalData) trace

/-- The same actual retained source and chart banks determine the new quotient edge norm at each original parameter. -/
private theorem quotient_norm_cached (trace : FrameChange.Trace change prepared) :
    trace.output.outputPrepared.edge.realPart.eval time ^ 2 + trace.output.outputPrepared.edge.imagPart.eval time ^ 2 =
      (trace.output.outputCurve.denominatorAt time).normSq ^ 2 := by
  let originalMap := Transition.differential (boundaries.point index 1 time) (boundaries.arc_overlap index time)
  let originalData := Field.Differential.ofPoint metricPartials originalMap.image (metric_admitted originalMap.image)
  exact quotient_norm prepared time originalMap (densityFactor.frame originalData) trace

/-- The actual new quotient edge retains the original quarter's two parameter endpoints. -/
theorem quotient_endpoints (trace : FrameChange.Trace change prepared) :
    trace.output.outputPrepared.edge.start = 0 ∧ trace.output.outputPrepared.edge.stop = 1 := by
  constructor
  all_goals rewrite [trace.output.outputPrepared.edge_eq]; rfl

/-- The actual new quotient curve has strictly positive original denominator quadrance at every parameter. -/
theorem quotient_scale_positive (trace : FrameChange.Trace change prepared) :
    0 < (trace.output.outputCurve.denominatorAt time).normSq := by
  let originalMap := Transition.differential (boundaries.point index 1 time) (boundaries.arc_overlap index time)
  have domain := change.coordinates_defined (factor := densityFactor) originalMap
    (targetAdmitted := metric_admitted originalMap.image)
  exact trace.output.outputPrepared.scale_positive time (trace.defined time (boundaries.defined index 1 time) domain)

/-- Construct uniform clearance for the actual quotient edge from its own positive denominator floor.

The supplied bound concerns the retained output denominator throughout the
original interval. The same unit-radius phase converts that bound into a
squared polynomial clearance; no winding or scanner result is assumed.
-/
@[expose] def quotientClearance (trace : FrameChange.Trace change prepared) (interval : Interval.Bounds)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ time, interval.Contains time → floor ≤ (trace.output.outputCurve.denominatorAt time).normSq) :
    Purelib.Polynomial.Clearance.Pair.Basic.Certificate
      trace.output.outputPrepared.edge.realPart trace.output.outputPrepared.edge.imagPart interval where
  bound := floor ^ 2
  positive := Arithmetic.pow_pos_direct positive 2
  lower := by
    intro time inside
    have power := Arithmetic.pow_le_pow_direct positive.le (lower time inside) 2
    exact power.trans_eq (quotient_norm_cached prepared time trace).symm

/-- The quotient-edge clearance keeps the squared floor of its actual output denominator. -/
theorem quotientClearance_bound (trace : FrameChange.Trace change prepared) (interval : Interval.Bounds)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ time, interval.Contains time → floor ≤ (trace.output.outputCurve.denominatorAt time).normSq) :
    (quotientClearance prepared trace interval floor positive lower).bound = floor ^ 2 := rfl

/-- Independently scan the actual output edge using its own positive uniform denominator floor. -/
@[expose] def quotientComparison (trace : FrameChange.Trace change prepared)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ time, (⟨0, 1, by decide⟩ : Interval.Bounds).Contains time →
      floor ≤ (trace.output.outputCurve.denominatorAt time).normSq) :
    Turn.Path.Winding.Comparison trace.output.outputPrepared.edge 1 :=
  let proper : trace.output.outputPrepared.edge.start < trace.output.outputPrepared.edge.stop := by
    rewrite [(quotient_endpoints prepared trace).1, (quotient_endpoints prepared trace).2]
    decide
  let interval : Interval.Bounds :=
    ⟨trace.output.outputPrepared.edge.start, trace.output.outputPrepared.edge.stop, proper.le⟩
  let intervalLower : ∀ time, interval.Contains time →
      floor ≤ (trace.output.outputCurve.denominatorAt time).normSq := by
    intro time inside
    apply lower time
    change 0 ≤ time ∧ time ≤ 1
    change trace.output.outputPrepared.edge.start ≤ time ∧ time ≤ trace.output.outputPrepared.edge.stop at inside
    rewrite [(quotient_endpoints prepared trace).1, (quotient_endpoints prepared trace).2] at inside
    exact inside
  let clearance := quotientClearance prepared trace interval floor positive intervalLower
  Turn.Path.Winding.Comparison.scan trace.output.outputPrepared.edge (by decide) proper clearance

/-- The new original quotient comparison covers the same original quarter interval. -/
theorem quotient_interval (trace : FrameChange.Trace change prepared)
    (comparison : Turn.Path.Winding.Comparison trace.output.outputPrepared.edge 1) :
    comparison.interval.lower = 0 ∧ comparison.interval.upper = 1 :=
  ⟨comparison.start_eq.trans (quotient_endpoints prepared trace).1,
    comparison.stop_eq.trans (quotient_endpoints prepared trace).2⟩

/-- The two actual polynomial imaginary tables agree after their own original positive denominator scales. -/
private theorem quotient_imaginary_relation (trace : FrameChange.Trace change prepared) :
    (((boundaries.curve index 1).denominatorAt time).normSq *
      ((boundaries.curve index 1).denominatorAt time).normSq) * trace.output.outputPrepared.edge.imagPart.eval time =
    (trace.output.outputCurve.denominatorAt time).normSq *
      prepared.edge.negativeConjugateSquare.imagPart.eval time := by
  have original := congrArg Pair.im (value_eq prepared time)
  have quotient := congrArg Pair.im (quotient_value_cached prepared time trace)
  change prepared.edge.negativeConjugateSquare.imagPart.eval time = _ at original
  change trace.output.outputPrepared.edge.imagPart.eval time = _ at quotient
  rewrite [original, quotient]
  dsimp only [Pair.scale]
  ring1

/-- On every even original quarter the new actual quotient imaginary table is nonnegative on the entire interval. -/
theorem quotient_imaginary_nonnegative (trace : FrameChange.Trace change prepared)
    (even : index.val = 0 ∨ index.val = 2) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ trace.output.outputPrepared.edge.imagPart.eval time := by
  have product := Arithmetic.mul_nonneg_direct (quotient_scale_positive prepared time trace).le
    (imaginary_nonnegative prepared even time lower upper)
  have relation := quotient_imaginary_relation prepared time trace
  have comparison : 0 * (((boundaries.curve index 1).denominatorAt time).normSq *
      ((boundaries.curve index 1).denominatorAt time).normSq) ≤
    trace.output.outputPrepared.edge.imagPart.eval time * (((boundaries.curve index 1).denominatorAt time).normSq *
      ((boundaries.curve index 1).denominatorAt time).normSq) := by
    rewrite [Fraction.Field.zero_mul_direct, Fraction.Field.mul_comm _
      (((boundaries.curve index 1).denominatorAt time).normSq *
        ((boundaries.curve index 1).denominatorAt time).normSq), relation]
    exact product
  exact Arithmetic.le_of_mul_le_mul_right_direct comparison (scale_positive prepared time)

/-- Each odd original quarter has strictly negative new quotient imaginary readings in its interval interior. -/
theorem quotient_imaginary_negative (trace : FrameChange.Trace change prepared)
    (odd : ¬(index.val = 0 ∨ index.val = 2)) (lower : 0 < time) (upper : time < 1) :
    trace.output.outputPrepared.edge.imagPart.eval time < 0 := by
  have product := Arithmetic.mul_neg_of_pos_of_neg_direct (quotient_scale_positive prepared time trace)
    (imaginary_negative prepared odd time lower upper)
  have relation := quotient_imaginary_relation prepared time trace
  have comparison : trace.output.outputPrepared.edge.imagPart.eval time *
      (((boundaries.curve index 1).denominatorAt time).normSq *
        ((boundaries.curve index 1).denominatorAt time).normSq) <
    0 * (((boundaries.curve index 1).denominatorAt time).normSq *
      ((boundaries.curve index 1).denominatorAt time).normSq) := by
    rewrite [Fraction.Field.zero_mul_direct, Fraction.Field.mul_comm _
      (((boundaries.curve index 1).denominatorAt time).normSq *
        ((boundaries.curve index 1).denominatorAt time).normSq), relation]
    exact product
  exact Arithmetic.lt_of_mul_lt_mul_right_direct comparison (scale_positive prepared time)

/-- The actual new quotient source value is a positive scale of the same original frame axis. -/
theorem quotient_initial_value (trace : FrameChange.Trace change prepared) :
    Turn.Path.value trace.output.outputPrepared.edge 1 0 =
      Pair.scale (trace.output.outputCurve.denominatorAt 0).normSq (axis index).value := by
  rewrite [quotient_value_cached prepared 0 trace, (boundaries.arc_endpoints index).1, axis_value]
  rfl

/-- The actual new quotient target value is a positive scale of the same original next frame axis. -/
theorem quotient_terminal_value (trace : FrameChange.Trace change prepared) :
    Turn.Path.value trace.output.outputPrepared.edge 1 1 =
      Pair.scale (trace.output.outputCurve.denominatorAt 1).normSq (axis (Quadrant.next index)).value := by
  rewrite [quotient_value_cached prepared 1 trace, (boundaries.arc_endpoints index).2, axis_value]
  rfl

/-- Every supplied actual new comparison retains the same original source axis in its normalization cache. -/
theorem quotient_initial_direction (trace : FrameChange.Trace change prepared)
    (comparison : Turn.Path.Winding.Comparison trace.output.outputPrepared.edge 1) :
    comparison.traversal.initial.direction = axis index := by
  apply comparison.traversal.initial.direction_eq_of_scale _
    (quotient_scale_positive prepared comparison.interval.lower trace) (axis index)
  rewrite [(quotient_interval prepared trace comparison).1]
  exact quotient_initial_value prepared trace

/-- Every supplied actual new comparison retains the same original target axis in its normalization cache. -/
theorem quotient_terminal_direction (trace : FrameChange.Trace change prepared)
    (comparison : Turn.Path.Winding.Comparison trace.output.outputPrepared.edge 1) :
    comparison.traversal.terminal.direction = axis (Quadrant.next index) := by
  apply comparison.traversal.terminal.direction_eq_of_scale _
    (quotient_scale_positive prepared comparison.interval.upper trace) (axis (Quadrant.next index))
  rewrite [(quotient_interval prepared trace comparison).2]
  exact quotient_terminal_value prepared trace

/-- The independently scanned actual new quotient quarter has its geometric signed cut count. -/
theorem quotient_crossings (trace : FrameChange.Trace change prepared)
    (comparison : Turn.Path.Winding.Comparison trace.output.outputPrepared.edge 1) :
    comparison.traversal.crossings = if index.val = 0 ∨ index.val = 2 then 0 else -1 := by
  rewrite [comparison.traversal.crossings_eq]
  by_cases even : index.val = 0 ∨ index.val = 2
  · rewrite [ite_eq_left even]
    apply comparison.traversal.cover.crossings_of_imaginary_nonnegative
    intro time inside
    have original := quotient_interval prepared trace comparison
    change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at inside
    rewrite [original.1, original.2] at inside
    exact quotient_imaginary_nonnegative prepared time trace even inside.1 inside.2
  · rewrite [ite_eq_right even]
    apply comparison.traversal.cover.crossings_of_lowerArc
    · have original := congrArg Pair.im (quotient_initial_value prepared trace)
      rewrite [(quotient_interval prepared trace comparison).1]
      change trace.output.outputPrepared.edge.imagPart.eval 0 = 0
      exact original.trans (by
        unfold axis
        rewrite [ite_eq_right even]
        change _ * 0 = 0
        ring1)
    · have original := congrArg Pair.re (quotient_initial_value prepared trace)
      rewrite [(quotient_interval prepared trace comparison).1]
      change 0 < trace.output.outputPrepared.edge.realPart.eval 0
      change trace.output.outputPrepared.edge.realPart.eval 0 = _ * (axis index).value.re at original
      rewrite [original]
      unfold axis
      rewrite [ite_eq_right even]
      change 0 < _ * 1
      rewrite [Fraction.Field.mul_one_direct]
      exact quotient_scale_positive prepared 0 trace
    · have original := congrArg Pair.re (quotient_terminal_value prepared trace)
      rewrite [(quotient_interval prepared trace comparison).2]
      change trace.output.outputPrepared.edge.realPart.eval 1 < 0
      change trace.output.outputPrepared.edge.realPart.eval 1 = _ * (axis (Quadrant.next index)).value.re at original
      rewrite [original]
      have nextEven : (Quadrant.next index).val = 0 ∨ (Quadrant.next index).val = 2 := by
        have cases : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
        rcases cases index with rfl | rfl | rfl | rfl
        · exact (even (Or.inl rfl)).elim
        · decide
        · exact (even (Or.inr rfl)).elim
        · decide
      unfold axis
      rewrite [ite_eq_left nextEven]
      change _ * (-1) < 0
      exact Arithmetic.mul_neg_of_pos_of_neg_direct (quotient_scale_positive prepared 1 trace) (by decide)
    · intro time lower upper
      have original := quotient_interval prepared trace comparison
      rewrite [original.1] at lower
      rewrite [original.2] at upper
      exact quotient_imaginary_negative prepared time trace even lower upper

/-- The actual new quotient comparison has the same clockwise half-turn lift on each original quarter. -/
theorem quotient_quarter_turn (trace : FrameChange.Trace change prepared)
    (comparison : Turn.Path.Winding.Comparison trace.output.outputPrepared.edge 1) :
    comparison.traversal.turn = (Turn.Lifted.halfTurn (by decide : (0 : Rational) < 1)).inverse := by
  unfold Turn.Path.Traversal.turn
  rewrite [quotient_initial_direction prepared trace comparison, quotient_terminal_direction prepared trace comparison,
    quotient_crossings prepared trace comparison]
  change Turn.Lifted.compose
    (Turn.Lifted.compose (Turn.Lifted.positiveTurn (by decide) (axis index)).inverse
      (Turn.Lifted.positiveTurn (by decide) (axis (Quadrant.next index))))
    (Turn.Lifted.integerTurns (by decide) (if index.val = 0 ∨ index.val = 2 then 0 else -1)) = _
  have cases : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases index with rfl | rfl | rfl | rfl
  all_goals apply Turn.Lifted.ext <;> decide

/-- The original polynomial phase scan and actual new quotient scan agree by their derived geometric lifts. -/
theorem quotient_turn_eq (trace : FrameChange.Trace change prepared)
    (original : Turn.Path.Winding.Comparison prepared.edge.negativeConjugateSquare 1)
    (quotient : Turn.Path.Winding.Comparison trace.output.outputPrepared.edge 1) :
    quotient.traversal.turn = original.traversal.turn :=
  (quotient_quarter_turn prepared trace quotient).trans (quarter_turn prepared original).symm

/-- The actual new quotient quarter retains raw reading minus two independently of its differential rate. -/
theorem quotient_quarter_raw (trace : FrameChange.Trace change prepared)
    (comparison : Turn.Path.Winding.Comparison trace.output.outputPrepared.edge 1) :
    trace.output.outputPrepared.edge.doubledWinding = -2 := by
  have initial := comparison.traversal.initial.quarterPhase_readback
  have terminal := comparison.traversal.terminal.quarterPhase_readback
  rewrite [quotient_initial_direction prepared trace comparison] at initial
  rewrite [quotient_terminal_direction prepared trace comparison] at terminal
  have raw := comparison.raw_eq
  rewrite [← comparison.start_eq, ← comparison.stop_eq, initial, terminal,
    quotient_crossings prepared trace comparison] at raw
  have cases : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases index with rfl | rfl | rfl | rfl
  all_goals exact raw

/-- The four actual quotient realizations retain their original quarter preparations and frame change. -/
abbrev Traces (preparations : boundaries.Preparations) :=
  DependentVector (fun index => FrameChange.Trace change (preparations.get index))

namespace Traces

variable {preparations : boundaries.Preparations}

/-- The original quotient realizations index their own independently retained comparison bank. -/
abbrev Comparisons (traces : Traces (change := change) preparations) :=
  DependentVector (fun index => Turn.Path.Winding.Comparison (traces.get index).output.outputPrepared.edge 1)

/-- Read the original raw winding values in their actual four-quarter order. -/
def raw (traces : Traces (change := change) preparations) : Int :=
  (traces.get 0).output.outputPrepared.edge.doubledWinding + (traces.get 1).output.outputPrepared.edge.doubledWinding +
    (traces.get 2).output.outputPrepared.edge.doubledWinding + (traces.get 3).output.outputPrepared.edge.doubledWinding

namespace Comparisons

variable {traces : Traces (change := change) preparations}

/-- Consecutive supplied quotient comparisons meet at the same original frame axis. -/
theorem meeting (comparisons : Comparisons traces) (index : Quadrant) :
    (comparisons.get index).traversal.terminal.direction =
      (comparisons.get (Quadrant.next index)).traversal.initial.direction :=
  (quotient_terminal_direction (preparations.get index) (traces.get index) (comparisons.get index)).trans
    (quotient_initial_direction (preparations.get (Quadrant.next index))
      (traces.get (Quadrant.next index)) (comparisons.get (Quadrant.next index))).symm

/-- Compose the retained quotient displacements in the original cyclic order without another scan. -/
def wholeTurn (comparisons : Comparisons traces) : Turn.Lifted 1 :=
  Turn.Lifted.compose
    (Turn.Lifted.compose (comparisons.get 0).traversal.turn (comparisons.get 1).traversal.turn)
    (Turn.Lifted.compose (comparisons.get 2).traversal.turn (comparisons.get 3).traversal.turn)

/-- Sum the actual signed cut counts from the same four retained quotient comparisons. -/
def wholeCrossings (comparisons : Comparisons traces) : Int :=
  (comparisons.get 0).traversal.crossings + (comparisons.get 1).traversal.crossings +
    (comparisons.get 2).traversal.crossings + (comparisons.get 3).traversal.crossings

/-- The independently scanned quotient word has displacement minus two complete turns. -/
theorem wholeTurn_eq (comparisons : Comparisons traces) :
    comparisons.wholeTurn = Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) (-2) := by
  dsimp only [wholeTurn]
  rewrite [quotient_quarter_turn (preparations.get 0) (traces.get 0) (comparisons.get 0),
    quotient_quarter_turn (preparations.get 1) (traces.get 1) (comparisons.get 1),
    quotient_quarter_turn (preparations.get 2) (traces.get 2) (comparisons.get 2),
    quotient_quarter_turn (preparations.get 3) (traces.get 3) (comparisons.get 3)]
  apply Turn.Lifted.ext <;> decide

/-- The actual half-open quotient cut counts add to the same signed complete-turn integer. -/
theorem wholeCrossings_eq (comparisons : Comparisons traces) : comparisons.wholeCrossings = -2 := by
  dsimp only [wholeCrossings]
  rewrite [quotient_crossings (preparations.get 0) (traces.get 0) (comparisons.get 0),
    quotient_crossings (preparations.get 1) (traces.get 1) (comparisons.get 1),
    quotient_crossings (preparations.get 2) (traces.get 2) (comparisons.get 2),
    quotient_crossings (preparations.get 3) (traces.get 3) (comparisons.get 3)]
  decide

/-- The quotient word retains raw winding minus eight in the original normalization. -/
theorem wholeRaw_eq (comparisons : Comparisons traces) : traces.raw = -8 := by
  dsimp only [raw]
  rewrite [quotient_quarter_raw (preparations.get 0) (traces.get 0) (comparisons.get 0),
    quotient_quarter_raw (preparations.get 1) (traces.get 1) (comparisons.get 1),
    quotient_quarter_raw (preparations.get 2) (traces.get 2) (comparisons.get 2),
    quotient_quarter_raw (preparations.get 3) (traces.get 3) (comparisons.get 3)]
  decide

/-- The original quotient raw winding is four times its independently computed signed cut count. -/
theorem raw_eq_four_mul (comparisons : Comparisons traces) : traces.raw = 4 * comparisons.wholeCrossings := by
  rewrite [comparisons.wholeRaw_eq, comparisons.wholeCrossings_eq]
  decide

set_option genInjectivity false in
/-- A walk along the four retained quotient scans, starting from one supplied lift.

Each branch retains the complete original traversal and starts from the exact
final lift of its predecessor. The first lift remains the caller's original
anchor.
-/
structure Branches (comparisons : Comparisons traces) (anchor : Turn.Lifted 1) where
  /-- The first quarter traversal branch starting at the supplied anchor. -/
  first : Turn.Path.Branch (comparisons.get 0).traversal anchor
  /-- The second quarter traversal branch starting at the first branch's final lift. -/
  second : Turn.Path.Branch (comparisons.get 1).traversal first.final
  /-- The third quarter traversal branch starting at the second branch's final lift. -/
  third : Turn.Path.Branch (comparisons.get 2).traversal second.final
  /-- The fourth quarter traversal branch starting at the third branch's final lift. -/
  fourth : Turn.Path.Branch (comparisons.get 3).traversal third.final

namespace Branches

/-- Continue the supplied anchor along the four original scans in quarter order. -/
def ofInitial (comparisons : Comparisons traces) (anchor : Turn.Lifted 1)
    (original : anchor.direction = (comparisons.get 0).traversal.initial.direction) :
    Branches comparisons anchor :=
  let first := Turn.Path.Branch.ofComparison (comparisons.get 0) anchor original
  let second := Turn.Path.Branch.ofComparison (comparisons.get 1) first.final
    (first.terminal_eq.trans (comparisons.meeting 0))
  let third := Turn.Path.Branch.ofComparison (comparisons.get 2) second.final
    (second.terminal_eq.trans (comparisons.meeting 1))
  let fourth := Turn.Path.Branch.ofComparison (comparisons.get 3) third.final
    (third.terminal_eq.trans (comparisons.meeting 2))
  ⟨first, second, third, fourth⟩

variable {comparisons : Comparisons traces} {anchor : Turn.Lifted 1}

/-- Select an original quarter branch together with its exact inherited initial lift. -/
def get (branches : Branches comparisons anchor) (index : Quadrant) :
    (initial : Turn.Lifted 1) × Turn.Path.Branch (comparisons.get index).traversal initial := by
  refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun rest => Fin.cases ?_
    (fun rest => Fin.cases ?_ (fun empty => Fin.elim0 empty) rest) rest) rest) index
  · exact ⟨anchor, branches.first⟩
  · exact ⟨branches.first.final, branches.second⟩
  · exact ⟨branches.second.final, branches.third⟩
  · exact ⟨branches.third.final, branches.fourth⟩

/-- The whole walk's final lift is the stored final lift of its fourth branch. -/
abbrev final (branches : Branches comparisons anchor) : Turn.Lifted 1 :=
  branches.fourth.final

/-- The four actual branch windings add the retained signed count to the supplied anchor. -/
theorem final_winding (branches : Branches comparisons anchor) :
    branches.final.winding = anchor.winding + comparisons.wholeCrossings := by
  change branches.fourth.final.winding = _
  rewrite [branches.fourth.winding_eq, branches.third.winding_eq,
    branches.second.winding_eq, branches.first.winding_eq]
  dsimp only [wholeCrossings]
  omega0

/-- The final lift projects to the original anchor ray after the fourth actual quarter. -/
theorem final_direction (branches : Branches comparisons anchor) :
    branches.final.direction = anchor.direction :=
  branches.fourth.terminal_eq.trans ((comparisons.meeting 3).trans branches.first.initial_eq.symm)

/-- The lifted quotient walk returns to its original ray with a signed change of minus two turns. -/
theorem final_eq (branches : Branches comparisons anchor) :
    branches.final = Turn.Lifted.compose anchor (Turn.Lifted.integerTurns (by decide) (-2)) := by
  rewrite [Turn.Lifted.compose_integerTurns]
  apply Turn.Lifted.ext
  · exact branches.final_direction
  · exact branches.final_winding.trans (congrArg (anchor.winding + ·) comparisons.wholeCrossings_eq)

end Branches

/-- The canonical anchor has zero winding and the first scan's retained source direction. -/
@[expose] def anchor (comparisons : Comparisons traces) : Turn.Lifted 1 :=
  Turn.Lifted.positiveTurn (comparisons.get 0).traversal.positive (comparisons.get 0).traversal.initial.direction

/-- The canonical anchor is the original negative-real axis of the sphere's first overlap quarter. -/
theorem anchor_original (comparisons : Comparisons traces) :
    comparisons.anchor = Turn.Lifted.positiveTurn (by decide) (axis 0) := by
  apply Turn.Lifted.ext
  · exact quotient_initial_direction (preparations.get 0) (traces.get 0) (comparisons.get 0)
  · rfl

/-- Traverse the four original quotient comparisons from the first scan's own canonical anchor. -/
def anchoredWalk (comparisons : Comparisons traces) : Branches comparisons comparisons.anchor :=
  Branches.ofInitial comparisons comparisons.anchor rfl

end Comparisons

end Traces

end

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath
