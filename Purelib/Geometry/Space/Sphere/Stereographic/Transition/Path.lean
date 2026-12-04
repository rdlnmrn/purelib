module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
public import Purelib.RationalFunctions.Curve.Turning.Quadratic
import Purelib.Geometry.Rational.Plane.Turn.Path.Cut
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Actual equatorial tangent-frame paths

Each supplied original prepared quarter arc supplies its actual quadratic
polynomial image. The original curve's positive denominator scale links
that image to the retained overlap frame coordinates. Actual coordinate
signs determine the independent cover count and both original axis samples.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.Geometry.Rational.Plane
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

namespace FramePath

variable {boundaries : Sector.Boundaries} {index : Quadrant}

/-- The same supplied preparation reads the original stored boundary point in parameter one. -/
theorem position_eq (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    prepared.position 1 time =
      (⟨(boundaries.point index 1 time).x, (boundaries.point index 1 time).y⟩ : Pair Rational 1) := rfl

/-- The actual quadratic edge reads the retained negative conjugate-square boundary phase with its original scale. -/
theorem value_eq (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    Turn.Path.value prepared.edge.negativeConjugateSquare 1 time =
      Pair.scale (((boundaries.curve index 1).denominatorAt time).normSq *
        ((boundaries.curve index 1).denominatorAt time).normSq)
        ⟨(boundaries.point index 1 time).y * (boundaries.point index 1 time).y -
            (boundaries.point index 1 time).x * (boundaries.point index 1 time).x,
          2 * (boundaries.point index 1 time).x * (boundaries.point index 1 time).y⟩ := by
  rewrite [prepared.negativeConjugateSquare_value time (boundaries.defined index 1 time), position_eq]
  apply Pair.ext
  all_goals
    dsimp only [Pair.scale]
    simp only [Pair.neg_re, Pair.neg_im]
    dsimp only [Pair.multiply, Pair.conjugate]
    ring1

/-- Every actual quadratic phase value has the strictly positive same original denominator scale squared. -/
theorem scale_positive (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    0 < ((boundaries.curve index 1).denominatorAt time).normSq *
      ((boundaries.curve index 1).denominatorAt time).normSq :=
  prepared.negativeConjugateSquare_scale_positive time (boundaries.defined index 1 time)

section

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

include mapData frame

/-- The actual quadratic polynomial value reads the same retained overlap frame coordinates with positive scale.

The original prepared arc, supplied original map differential and opposite
metric frame, and retained frame-change bank remain the inputs. Their actual
equatorial coordinate law identifies the phase along the entire arc.
-/
theorem frame_value (change : Connection.Scaled.FrameChange scaled pullback) :
    Turn.Path.value prepared.edge.negativeConjugateSquare 1 time =
      Pair.scale (((boundaries.curve index 1).denominatorAt time).normSq *
        ((boundaries.curve index 1).denominatorAt time).normSq)
        ⟨(change.coordinates.eval (boundaries.point index 1 time)).x,
          (change.coordinates.eval (boundaries.point index 1 time)).y⟩ := by
  rewrite [value_eq, frame_coordinates_unit mapData frame change (boundaries.arc_radius index time)]
  rfl

end

/-- The actual prepared quarter retains its original source and target parameters in both quadratic image endpoints. -/
theorem endpoints (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) :
    prepared.edge.negativeConjugateSquare.start = 0 ∧ prepared.edge.negativeConjugateSquare.stop = 1 := by
  constructor
  · change prepared.edge.start = 0
    rewrite [prepared.edge_eq]
    rfl
  · change prepared.edge.stop = 1
    rewrite [prepared.edge_eq]
    rfl

/-- The original retained comparison covers the same actual quarter parameter interval. -/
theorem interval_eq (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge.negativeConjugateSquare 1) :
    comparison.interval.lower = 0 ∧ comparison.interval.upper = 1 :=
  ⟨comparison.start_eq.trans (endpoints prepared).1, comparison.stop_eq.trans (endpoints prepared).2⟩

/-- Strict interior quarter parameters have two strictly positive original unit-quarter coordinates. -/
private theorem interior_coordinates (time : Rational) (lower : 0 < time) (upper : time < 1) :
    0 < (1 - time ^ 2) / (time ^ 2 + 1) ∧ 0 < (2 * time) / (time ^ 2 + 1) := by
  have denominator : 0 < time ^ 2 + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct time) (by decide)
  have first := Arithmetic.sub_pos_direct upper
  have second : 0 < 1 + time :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) lower.le
  have product := Arithmetic.mul_pos_direct first second
  have numerator : 0 < 1 - time ^ 2 := by
    have same : (1 - time) * (1 + time) = 1 - time ^ 2 := by ring1
    exact same ▸ product
  exact ⟨Field.div_pos_direct numerator denominator,
    Field.div_pos_direct (Arithmetic.mul_pos_direct (by decide) lower) denominator⟩

/-- The actual unit-quarter coordinates stay nonnegative on their original closed parameter interval. -/
private theorem nonnegative_coordinates (boundaries : Sector.Boundaries) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ (1 - time ^ 2) / (time ^ 2 + 1) ∧ 0 ≤ (2 * time) / (time ^ 2 + 1) := by
  have original := (boundaries.arc_contains 0 time lower upper).2
  rewrite [boundaries.arc_coordinates, Quadrant.rotate_zero] at original
  exact original

/-- The actual imaginary table reads the same original positive scale and the quarter's signed coordinate product. -/
theorem imaginary_value (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    prepared.edge.negativeConjugateSquare.imagPart.eval time =
      (((boundaries.curve index 1).denominatorAt time).normSq *
        ((boundaries.curve index 1).denominatorAt time).normSq) *
      (if index.val = 0 ∨ index.val = 2 then
        2 * ((1 - time ^ 2) / (time ^ 2 + 1)) * ((2 * time) / (time ^ 2 + 1)) else
        -(2 * ((1 - time ^ 2) / (time ^ 2 + 1)) * ((2 * time) / (time ^ 2 + 1)))) := by
  have original := congrArg Pair.im (value_eq prepared time)
  rewrite [boundaries.arc_coordinates] at original
  have cases : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases index with rfl | rfl | rfl | rfl
  all_goals
    simp only [Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two, Quadrant.rotate_three] at original
    apply original.trans
  · rewrite [ite_eq_left (by decide)]
    rfl
  · rewrite [ite_eq_right (by decide)]
    dsimp only [Pair.scale]
    ring1
  · rewrite [ite_eq_left (by decide)]
    dsimp only [Pair.scale]
    ring1
  · rewrite [ite_eq_right (by decide)]
    dsimp only [Pair.scale]
    ring1

/-- The original even quarters' actual quadratic imaginary tables are nonnegative on the entire original interval. -/
theorem imaginary_nonnegative (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (even : index.val = 0 ∨ index.val = 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ prepared.edge.negativeConjugateSquare.imagPart.eval time := by
  rewrite [imaginary_value, ite_eq_left even]
  have coordinates := nonnegative_coordinates boundaries time lower upper
  exact Arithmetic.mul_nonneg_direct (scale_positive prepared time).le
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) coordinates.1) coordinates.2)

/-- The original odd quarters' actual quadratic imaginary tables are strictly negative in the interval interior. -/
theorem imaginary_negative (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (odd : ¬(index.val = 0 ∨ index.val = 2)) (time : Rational) (lower : 0 < time) (upper : time < 1) :
    prepared.edge.negativeConjugateSquare.imagPart.eval time < 0 := by
  rewrite [imaginary_value, ite_eq_right odd]
  have coordinates := interior_coordinates time lower upper
  have product := Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2)
    coordinates.1) coordinates.2
  have negative := Arithmetic.neg_lt_neg_direct product
  have zero : -(0 : Rational) = 0 := by decide
  rewrite [zero] at negative
  exact Arithmetic.mul_neg_of_pos_of_neg_direct (scale_positive prepared time) negative

/-- The same retained quarter's actual negative-conjugate-square source axis alternates with its original quadrant. -/
@[expose] def axis (index : Quadrant) : Turn.Direction 1 :=
  if index.val = 0 ∨ index.val = 2 then Turn.Direction.one.opposite else Turn.Direction.one

/-- The actual negative conjugate square of each original unit axis is its alternating frame axis. -/
theorem axis_value : ∀ index : Quadrant,
    (⟨(Quadrant.axis index).y * (Quadrant.axis index).y -
        (Quadrant.axis index).x * (Quadrant.axis index).x,
      2 * (Quadrant.axis index).x * (Quadrant.axis index).y⟩ : Pair Rational 1) = (axis index).value := by decide

/-- At the original quarter source the actual polynomial value is a positive scale of its actual frame axis. -/
theorem initial_value (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) :
    Turn.Path.value prepared.edge.negativeConjugateSquare 1 0 =
      Pair.scale (((boundaries.curve index 1).denominatorAt 0).normSq *
        ((boundaries.curve index 1).denominatorAt 0).normSq) (axis index).value := by
  rewrite [value_eq, (boundaries.arc_endpoints index).1, axis_value]
  rfl

/-- At the original quarter target the actual polynomial value is a positive scale of the next actual frame axis. -/
theorem terminal_value (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) :
    Turn.Path.value prepared.edge.negativeConjugateSquare 1 1 =
      Pair.scale (((boundaries.curve index 1).denominatorAt 1).normSq *
        ((boundaries.curve index 1).denominatorAt 1).normSq) (axis (Quadrant.next index)).value := by
  rewrite [value_eq, (boundaries.arc_endpoints index).2, axis_value]
  rfl

/-- The original cached initial normalization reads the actual source frame axis without constructing another sample. -/
theorem initial_direction (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge.negativeConjugateSquare 1) :
    comparison.traversal.initial.direction = axis index := by
  apply comparison.traversal.initial.direction_eq_of_scale _
    (scale_positive prepared comparison.interval.lower) (axis index)
  rewrite [(interval_eq prepared comparison).1]
  exact initial_value prepared

/-- The original cached terminal normalization reads the next actual frame axis without recomputing its cache. -/
theorem terminal_direction (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge.negativeConjugateSquare 1) :
    comparison.traversal.terminal.direction = axis (Quadrant.next index) := by
  apply comparison.traversal.terminal.direction_eq_of_scale _
    (scale_positive prepared comparison.interval.upper) (axis (Quadrant.next index))
  rewrite [(interval_eq prepared comparison).2]
  exact terminal_value prepared

/-- Every supplied independent cover computes the actual even/odd quarter cut count from whole-arc geometry. -/
theorem crossings (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge.negativeConjugateSquare 1) :
    comparison.traversal.crossings = if index.val = 0 ∨ index.val = 2 then 0 else -1 := by
  rewrite [comparison.traversal.crossings_eq]
  by_cases even : index.val = 0 ∨ index.val = 2
  · rewrite [ite_eq_left even]
    apply comparison.traversal.cover.crossings_of_imaginary_nonnegative
    intro time inside
    have original := interval_eq prepared comparison
    change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at inside
    rewrite [original.1, original.2] at inside
    exact imaginary_nonnegative prepared even time inside.1 inside.2
  · rewrite [ite_eq_right even]
    apply comparison.traversal.cover.crossings_of_lowerArc
    · have original := congrArg Pair.im (initial_value prepared)
      rewrite [(interval_eq prepared comparison).1]
      change prepared.edge.negativeConjugateSquare.imagPart.eval 0 = 0
      exact original.trans (by
        unfold axis
        rewrite [ite_eq_right even]
        change _ * 0 = 0
        ring1)
    · have original := congrArg Pair.re (initial_value prepared)
      rewrite [(interval_eq prepared comparison).1]
      change 0 < prepared.edge.negativeConjugateSquare.realPart.eval 0
      change prepared.edge.negativeConjugateSquare.realPart.eval 0 =
        _ * (axis index).value.re at original
      rewrite [original]
      unfold axis
      rewrite [ite_eq_right even]
      change 0 < _ * 1
      rewrite [Fraction.Field.mul_one_direct]
      exact scale_positive prepared 0
    · have original := congrArg Pair.re (terminal_value prepared)
      rewrite [(interval_eq prepared comparison).2]
      change prepared.edge.negativeConjugateSquare.realPart.eval 1 < 0
      change prepared.edge.negativeConjugateSquare.realPart.eval 1 =
        _ * (axis (Quadrant.next index)).value.re at original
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
      exact Arithmetic.mul_neg_of_pos_of_neg_direct (scale_positive prepared 1) (by decide)
    · intro time lower upper
      have original := interval_eq prepared comparison
      rewrite [original.1] at lower
      rewrite [original.2] at upper
      exact imaginary_negative prepared even time lower upper

/-- Every actual original quarter-frame path is a clockwise half turn, including its signed lift. -/
theorem quarter_turn (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge.negativeConjugateSquare 1) :
    comparison.traversal.turn = (Turn.Lifted.halfTurn (by decide : (0 : Rational) < 1)).inverse := by
  unfold Turn.Path.Traversal.turn
  rewrite [initial_direction prepared comparison, terminal_direction prepared comparison, crossings prepared comparison]
  change Turn.Lifted.compose
    (Turn.Lifted.compose (Turn.Lifted.positiveTurn (by decide) (axis index)).inverse
      (Turn.Lifted.positiveTurn (by decide) (axis (Quadrant.next index))))
    (Turn.Lifted.integerTurns (by decide) (if index.val = 0 ∨ index.val = 2 then 0 else -1)) = _
  have cases : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases index with rfl | rfl | rfl | rfl
  all_goals apply Turn.Lifted.ext <;> decide

/-- Every actual quarter retains raw reading minus two under the original doubled-winding normalization. -/
theorem quarter_raw (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge.negativeConjugateSquare 1) :
    prepared.edge.negativeConjugateSquare.doubledWinding = -2 := by
  have initial := comparison.traversal.initial.quarterPhase_readback
  have terminal := comparison.traversal.terminal.quarterPhase_readback
  rewrite [initial_direction prepared comparison] at initial
  rewrite [terminal_direction prepared comparison] at terminal
  have raw := comparison.raw_eq
  rewrite [← comparison.start_eq, ← comparison.stop_eq, initial, terminal, crossings prepared comparison] at raw
  have cases : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  rcases cases index with rfl | rfl | rfl | rfl
  all_goals exact raw

end FramePath

end Purelib.Geometry.Space.Sphere.Stereographic.Transition
