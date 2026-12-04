module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Norm.Basic

/-!
# Retained original quarter-boundary differential and comparison banks

The existing dependent-vector owner stores four original curve-indexed
differentials, preparations, comparisons and reductions. Each preparation
adopts its supplied differential; each reduction adopts its supplied
comparison and the actual original circle-kernel pullback. The original
boundary coefficient bank remains the index throughout.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

/-- Four stored original derivative caches retain their exact same boundary-curve indices. -/
abbrev Differentials (boundaries : Boundaries) :=
  DependentVector (fun index : Quadrant => Differential (boundaries.curve index 1))

namespace Differentials

/-- Compute the four actual boundary-curve derivative caches once in their retained dependent spine. -/
@[expose] def ofCurves (boundaries : Boundaries) : Differentials boundaries :=
  DependentVector.ofFn (fun index => Differential.ofCurve (boundaries.curve index 1))

/-- Each stored derivative cache reads the original same-curve constructor at its retained bounded index. -/
theorem ofCurves_get (boundaries : Boundaries) (index : Quadrant) :
    (ofCurves boundaries).get index = Differential.ofCurve (boundaries.curve index 1) :=
  DependentVector.ofFn_get _ index

end Differentials

/-- Four stored original preparations retain the same boundary curves and original quarter-interval endpoints. -/
abbrev Preparations (boundaries : Boundaries) :=
  DependentVector (fun index : Quadrant => Turning.Prepared (boundaries.curve index 1) 0 1)

namespace Preparations

/-- Adopt the same four supplied original derivative caches and store each newly cleared path once. -/
@[expose] def ofDifferentials {boundaries : Boundaries} (differentials : Differentials boundaries) :
    Preparations boundaries :=
  DependentVector.ofFn (fun index => Turning.Prepared.ofDifferential (differentials.get index) 0 1)

/-- Reading a preparation consumes its same original stored derivative cache. -/
theorem ofDifferentials_differential {boundaries : Boundaries} (differentials : Differentials boundaries)
    (index : Quadrant) : ((ofDifferentials differentials).get index).differential = differentials.get index := by
  dsimp only [ofDifferentials]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- The retained prepared position reads precisely the same original stored boundary curve point. -/
theorem position_eq {boundaries : Boundaries} (preparations : Preparations boundaries)
    (index : Quadrant) (time : Rational) :
    (⟨((preparations.get index).position 1 time).re,
      ((preparations.get index).position 1 time).im⟩ : Point Rational) = boundaries.point index 1 time := rfl

/-- The actual same original prepared point lies in its original closed curved sector on the retained interval. -/
theorem position_contains {boundaries : Boundaries} (preparations : Preparations boundaries)
    (index : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Contains index (⟨((preparations.get index).position 1 time).re,
      ((preparations.get index).position 1 time).im⟩ : Point Rational) := by
  rewrite [preparations.position_eq]
  exact boundaries.arc_contains index time lower upper

end Preparations

/-- Each original quadrant base is nonzero by its actual unit-axis quadrance. -/
theorem base_nonzero (index : Quadrant) : base index ≠ 0 := by
  have norm : Canonical.normSq (base index) = 1 := Quadrant.axis_radius index
  intro zero
  have same := congrArg Canonical.normSq zero
  rewrite [norm] at same
  change (1 : Rational) = 0 at same
  exact (by decide : (1 : Rational) ≠ 0) same

/-- The supplied original stored-arc preparation has the actual circle-kernel pullback on its supplied interval.

The exact coefficient-bank readback identifies the original circle owner.
Its genuine quotient-rule differential law supplies the pullback while the
same supplied derivative and cleared-path caches remain the preparation.
-/
theorem pullback (boundaries : Boundaries) (index : Quadrant)
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (interval : Interval.Bounds) :
    Turning.Pullback prepared Circle.kernel 1 interval := by
  have fromEquation (curve : RationalCurve) (same : curve = Circle.circle (base index))
      (original : Turning.Prepared curve 0 1) : Turning.Pullback original Circle.kernel 1 interval := by
    cases same
    exact Circle.pullback (base index) (base_nonzero index) original interval
  exact fromEquation _ (boundaries.arc_curve index) prepared

/-- Four actual supplied comparisons retain each same stored preparation's original cleared path. -/
abbrev Comparisons {boundaries : Boundaries} (preparations : Preparations boundaries) :=
  DependentVector (fun index : Quadrant => Turn.Path.Winding.Comparison (preparations.get index).edge 1)

/-- Four retained reductions keep each same original preparation, kernel and actual comparison. -/
abbrev Reductions {boundaries : Boundaries} (preparations : Preparations boundaries) :=
  DependentVector (fun index : Quadrant => Turning.Reduction (preparations.get index) Circle.kernel 1)

namespace Reductions

/-- Adopt the same supplied comparisons and actual original differential pullbacks in their retained dependent spine. -/
@[expose] def ofComparisons {boundaries : Boundaries} {preparations : Preparations boundaries}
    (comparisons : Comparisons preparations) : Reductions preparations :=
  DependentVector.ofFn (fun index => Turning.Reduction.ofComparison (comparisons.get index)
    (boundaries.pullback index (preparations.get index) (comparisons.get index).interval))

/-- Every retained reduction contains its exact original supplied comparison and all its caches. -/
theorem ofComparisons_comparison {boundaries : Boundaries} {preparations : Preparations boundaries}
    (comparisons : Comparisons preparations) (index : Quadrant) :
    ((ofComparisons comparisons).get index).val = comparisons.get index := by
  dsimp only [ofComparisons]
  rewrite [DependentVector.ofFn_get]
  rfl

end Reductions

open Purelib.Data

/-- The supplied original outward radial differential reads its actual stored axis at every parameter. -/
theorem radial_out_tangent (boundaries : Boundaries) (index : Quadrant)
    (differential : Differential (boundaries.curve index 0)) (time : Rational) :
    differential.tangent time = base index := by
  have fromEquation (curve : RationalCurve) (same : curve = Line.segment 0 (base index))
      (original : Differential curve) : original.tangent time = base index := by
    cases same
    exact (Line.segment_tangent 0 (base index) original time).trans (by
      apply Gaussian.Basic.ext <;>
        simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re,
          Gaussian.Basic.sub_im, Gaussian.Basic.zero_re,
          Gaussian.Basic.zero_im] <;> ring1)
  exact fromEquation _ (boundaries.radial_out_curve index) differential

/-- The supplied original returning radial differential retains its genuine negative next-axis velocity. -/
theorem radial_in_tangent (boundaries : Boundaries) (index : Quadrant)
    (differential : Differential (boundaries.curve index 2)) (time : Rational) :
    differential.tangent time = -base (Quadrant.next index) := by
  have fromEquation (curve : RationalCurve) (same : curve = Line.segment (base (Quadrant.next index)) 0)
      (original : Differential curve) : original.tangent time = -base (Quadrant.next index) := by
    cases same
    exact (Line.segment_tangent _ 0 original time).trans (by
      apply Gaussian.Basic.ext <;>
        simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re,
          Gaussian.Basic.sub_im, Gaussian.Basic.neg_re,
          Gaussian.Basic.neg_im, Gaussian.Basic.zero_re,
          Gaussian.Basic.zero_im] <;> ring1)
  exact fromEquation _ (boundaries.radial_in_curve index) differential

/-- The actual supplied arc differential clears its retained denominator to the genuine polynomial velocity. -/
theorem arc_tangent_denominator_square (boundaries : Boundaries) (index : Quadrant)
    (differential : Differential (boundaries.curve index 1)) (time : Rational) :
    differential.tangent time * (⟨(time ^ 2 + 1) * (time ^ 2 + 1), 0⟩ : Canonical) =
      base index * (⟨-(4 * time), 2 * (1 - time ^ 2)⟩ : Canonical) := by
  have fromEquation (curve : RationalCurve) (same : curve = Circle.circle (base index))
      (original : Differential curve) : original.tangent time *
        (⟨(time ^ 2 + 1) * (time ^ 2 + 1), 0⟩ : Canonical) =
          base index * (⟨-(4 * time), 2 * (1 - time ^ 2)⟩ : Canonical) := by
    cases same
    exact Circle.tangent_denominator_square _ original time
  exact fromEquation _ (boundaries.arc_curve index) differential

/-- The same supplied curved arc begins with twice the positive transverse axis, before normalization. -/
theorem arc_tangent_initial (boundaries : Boundaries) (index : Quadrant)
    (differential : Differential (boundaries.curve index 1)) :
    differential.tangent 0 = base index * (⟨0, 2⟩ : Canonical) := by
  have actual := boundaries.arc_tangent_denominator_square index differential 0
  have scale : (⟨((0 : Rational) ^ 2 + 1) * (0 ^ 2 + 1), 0⟩ : Canonical) = 1 := by decide
  rewrite [scale, Gaussian.Basic.mul_one] at actual
  exact actual.trans (congrArg (fun vector : Canonical => base index * vector) (by decide))

/-- The same supplied curved arc ends with the negative original axis, retaining its true endpoint speed. -/
theorem arc_tangent_terminal (boundaries : Boundaries) (index : Quadrant)
    (differential : Differential (boundaries.curve index 1)) :
    differential.tangent 1 = base index * (⟨-1, 0⟩ : Canonical) := by
  have actual := boundaries.arc_tangent_denominator_square index differential 1
  have scale : (⟨((1 : Rational) ^ 2 + 1) * (1 ^ 2 + 1), 0⟩ : Canonical) = ⟨4, 0⟩ := by decide
  have value : (⟨-(4 * (1 : Rational)), 2 * (1 - 1 ^ 2)⟩ : Canonical) = ⟨-4, 0⟩ := by decide
  rewrite [scale, value] at actual
  apply Gaussian.Field.mul_right_cancel_of_ne (factor := (⟨4, 0⟩ : Canonical)) (by decide)
  exact actual.trans (by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1)

/-- The same actual original curved-arc scan derives its positive quarter lift from whole-interval geometry.

The original curve equation and genuine denominator domain identify the
based canonical circle throughout the interval. The supplied preparation
and independently completed comparison keep both endpoint samples and
cut conventions. Their actual endpoint product, followed by the original
circle scan law, derives the quarter lift without a winding premise.
-/
theorem arc_turn (boundaries : Boundaries) (index : Quadrant)
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge 1) :
    comparison.traversal.turn =
      Turn.Lifted.positiveTurn comparison.traversal.positive Turn.Direction.imaginary := by
  have points (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
      (boundaries.curve index 1).point time =
        base index * (Circle.circle 1).point (1 * (time - 0)) := by
    rewrite [boundaries.arc_curve index, Circle.circle_point_scale]
    rewrite [show (1 : Rational) * (time - 0) = time by ring1]
    rfl
  have defined (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
      (boundaries.curve index 1).denominatorAt time ≠ 0 := boundaries.defined index 1 time
  have relative : (Turn.Direction.imaginary : Turn.Direction (1 : Rational)).value =
      Turn.Direction.normalizedPair
        (⟨((Circle.circle 1).point (1 * (1 - 0))).re,
          ((Circle.circle 1).point (1 * (1 - 0))).im⟩ : Purelib.Algebra.Quadratic.Pair Rational 1) := by
    rewrite [show (1 : Rational) * (1 - 0) = 1 by decide,
      Circle.circle_point_one, Gaussian.Basic.one_mul]
    decide
  have product := Circle.parameter_product_mul prepared (by decide) (base index) (base_nonzero index) 1
    defined points comparison Turn.Direction.imaginary relative
  have actual := Circle.parameter_turn_mul prepared (by decide) (base index) (base_nonzero index) 1
    defined points comparison Turn.Direction.imaginary product
  rewrite [ite_eq_right (by decide : ¬ (1 : Rational) < 0)] at actual
  exact actual.trans (Turn.Lifted.compose_zero comparison.traversal.positive _)

namespace Reductions

open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

/-- The retained original quarter reduction has exactly its original unit parameter interval. -/
theorem interval_eq {boundaries : Boundaries} {preparations : Preparations boundaries}
    (reductions : Reductions preparations) (index : Quadrant) :
    (reductions.get index).1.interval.lower = 0 ∧ (reductions.get index).1.interval.upper = 1 :=
  ⟨(reductions.get index).1.start_eq.trans (preparations.get index).edge_start,
    (reductions.get index).1.stop_eq.trans (preparations.get index).edge_stop⟩

/-- Consecutive original quarter reductions retain the same actual endpoint direction, including the closing quarter.

The original curve endpoints meet in their actual boundary-bank coordinates.
Their retained sample normalizations are transported through the supplied
preparations' positive denominator clearing; no endpoint cache is rebuilt
and no winding equality is inferred from the meeting alone.
-/
theorem meeting {boundaries : Boundaries} {preparations : Preparations boundaries}
    (reductions : Reductions preparations) (index : Quadrant) :
    (reductions.get index).1.traversal.terminal.direction =
      (reductions.get (Quadrant.next index)).1.traversal.initial.direction := by
  have first := interval_eq reductions index
  have second := interval_eq reductions (Quadrant.next index)
  have joined : boundaries.point index 1 (reductions.get index).1.interval.upper =
      boundaries.point (Quadrant.next index) 1 (reductions.get (Quadrant.next index)).1.interval.lower :=
    (congrArg (boundaries.point index 1) first.2).trans
      (((boundaries.arc_endpoints index).2.trans (boundaries.arc_endpoints (Quadrant.next index)).1.symm).trans
        (congrArg (boundaries.point (Quadrant.next index) 1) second.1).symm)
  have original : (boundaries.curve index 1).point (reductions.get index).1.interval.upper =
      (boundaries.curve (Quadrant.next index) 1).point (reductions.get (Quadrant.next index)).1.interval.lower := by
    apply Canonical.ext
    · exact congrArg Point.x joined
    · exact congrArg Point.y joined
  exact (preparations.get index).sample_direction_eq_of_point_eq (preparations.get (Quadrant.next index)) 1 _ _
    (reductions.get index).1.traversal.terminal (reductions.get (Quadrant.next index)).1.traversal.initial
    (boundaries.defined index 1 _) (boundaries.defined (Quadrant.next index) 1 _) original

/-- Actual polynomial tests of the retained four tangent forms test the same canonical quarter kernel.

Both the comparison and pullback are the original reduction entries. Their
actual unit-interval endpoint laws transport the requested parameter; the
original reduction's scalar residual law then reads its checked kernel.
-/
theorem kernel_residual {boundaries : Boundaries} {preparations : Preparations boundaries}
    (reductions : Reductions preparations) (polynomials : Quadrant → CoefficientPolynomial)
    (errors : Quadrant → Rational)
    (uniform : ∀ index time, 0 ≤ time → time ≤ 1 →
      (Turn.Differential.eta ((preparations.get index).position 1 time)
          ((preparations.get index).tangent 1 time) -
        Evaluation.scalarEval time (polynomials index)) ^ 2 ≤ errors index)
    (index : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((Circle.kernel.eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate time)).re -
      Evaluation.scalarEval time (polynomials index)) ^ 2 ≤ errors index := by
  have endpoints := interval_eq reductions index
  have inside : (reductions.get index).1.interval.Contains time := by
    constructor
    · exact endpoints.1.trans_le lower
    · exact upper.trans_eq endpoints.2.symm
  exact ((reductions.get index).scalar_residual_eq (polynomials index) time inside).trans_le
    (uniform index time lower upper)

/-- The same four independently scanned original quarter reductions form one complete positive period word.

Whole-interval based-circle geometry determines each actual quarter lift.
Their original order and canonical carry laws compose to one full turn;
no integral, winding or curvature total is supplied as a premise.
-/
theorem full_turn {boundaries : Boundaries} {preparations : Preparations boundaries}
    (reductions : Reductions preparations) :
    Turn.Lifted.sum (by decide : (0 : Rational) < 1)
      (fun index : Quadrant => (reductions.get index).turn) [0, 1, 2, 3] =
        Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) 1 := by
  let positive : (0 : Rational) < 1 := by decide
  let quarter := Turn.Lifted.positiveTurn positive (Turn.Direction.imaginary : Turn.Direction (1 : Rational))
  let values : Quadrant → Turn.Lifted (1 : Rational) := fun _ => quarter
  have actual := Turn.Lifted.sum_congr positive ([0, 1, 2, 3] : List Quadrant)
    (fun index => (reductions.get index).turn) values
    (fun index _ => boundaries.arc_turn index (preparations.get index) (reductions.get index).1)
  have pair : Turn.Lifted.compose quarter quarter = Turn.Lifted.halfTurn positive := by
    apply Turn.Lifted.ext
    · exact Turn.Direction.imaginary_multiply positive
    · change 0 + 0 + Turn.Direction.branchCarry Turn.Direction.imaginary
        (Turn.Direction.multiply positive Turn.Direction.imaginary Turn.Direction.imaginary) = (0 : Int)
      rewrite [Turn.Direction.imaginary_multiply]
      decide
  have two (first last : Quadrant) :
      Turn.Lifted.sum positive values [first, last] = Turn.Lifted.halfTurn positive := by
    change Turn.Lifted.compose quarter (Turn.Lifted.compose quarter (Turn.Lifted.zero positive)) = _
    rewrite [Turn.Lifted.compose_zero]
    exact pair
  have order : ([0, 1, 2, 3] : List Quadrant) = [0, 1] ++ [2, 3] := rfl
  have split := (congrArg (Turn.Lifted.sum positive values) order).trans
    (Turn.Lifted.sum_append positive values [0, 1] [2, 3])
  have halves := congrArg₂ Turn.Lifted.compose (two 0 1) (two 2 3)
  exact actual.trans (split.trans (halves.trans (Turn.Lifted.halfTurn_compose positive)))

end Reductions

section ArcTransition

open Purelib.Data.Rat

/-- The same supplied stored-arc differential reads the original circle generator. -/
private theorem arc_generator (boundaries : Boundaries) (preparations : Preparations boundaries)
    (index : Quadrant) (time : Rational) :
    (preparations.get index).differential.tangent time =
      (⟨0, 2 / (1 + time ^ 2)⟩ : Canonical) * (boundaries.curve index 1).point time := by
  have fromEquation (curve : RationalCurve) (same : curve = Circle.circle (base index))
      (original : Differential curve) : original.tangent time / curve.point time =
        (⟨0, 2 / (1 + time ^ 2)⟩ : Canonical) := by
    cases same
    exact Circle.logarithmic_derivative _ (base_nonzero index) original time
  have actual := fromEquation _ (boundaries.arc_curve index) (preparations.get index).differential
  have nonzero : (boundaries.curve index 1).point time ≠ 0 := by
    intro zero
    have unit := boundaries.arc_radius index time
    rewrite [radiusSquared_eval] at unit
    change ((boundaries.curve index 1).point time).re * ((boundaries.curve index 1).point time).re +
      ((boundaries.curve index 1).point time).im * ((boundaries.curve index 1).point time).im = 1 at unit
    rewrite [zero] at unit
    exact (by decide : (0 : Rational) ≠ 1) unit
  apply (Purelib.Algebra.Field.ExplicitField.div_mul_cancel
    ((preparations.get index).differential.tangent time) nonzero).symm.trans
  exact congrArg (fun value : Canonical => value * (boundaries.curve index 1).point time) actual

/-- The original nonlinear quarter reversal transports the two actual circle generators with its signed factor. -/
private theorem reverseQuarter_generator (time : Rational) (lower : 0 ≤ time) :
    (2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (-2 / (1 + time) ^ 2) =
      -2 / (1 + time ^ 2) := by
  have circlePositive (parameter : Rational) : 0 < 1 + parameter ^ 2 := by
    have floor := Fraction.Order.Arithmetic.add_le_add_direct
      (Fraction.Order.Basic.le_refl (1 : Rational)) (Fraction.Order.Arithmetic.sq_nonneg_direct parameter)
    change (1 : Rational) ≤ 1 + parameter ^ 2 at floor
    exact (by decide : (0 : Rational) < 1).trans_le floor
  have squarePositive : 0 < (1 + time) ^ 2 := by
    have positive := Circle.reverseQuarter_denominator time lower
    exact (Fraction.Order.Arithmetic.mul_pos_direct positive positive).trans_eq (by ring1)
  have denominators : (1 + (Circle.reverseQuarter time) ^ 2) * (1 + time) ^ 2 =
      2 * (1 + time ^ 2) := by
    have actual := Circle.reverseQuarter_product time (Circle.reverseQuarter_denominator time lower).ne'
    calc
      _ = (1 + time) ^ 2 + (Circle.reverseQuarter time * (1 + time)) ^ 2 := by ring1
      _ = (1 + time) ^ 2 + (1 - time) ^ 2 :=
        congrArg (fun value : Rational => (1 + time) ^ 2 + value ^ 2) actual
      _ = _ := by ring1
  apply Fraction.Field.mul_right_cancel_of_ne
    (Fraction.Order.Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) (circlePositive time)).ne'
  calc
    _ = ((2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (-2 / (1 + time) ^ 2)) *
        ((1 + (Circle.reverseQuarter time) ^ 2) * (1 + time) ^ 2) :=
      congrArg (fun value : Rational =>
        ((2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (-2 / (1 + time) ^ 2)) * value) denominators.symm
    _ = ((2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (1 + (Circle.reverseQuarter time) ^ 2)) *
        ((-2 / (1 + time) ^ 2) * (1 + time) ^ 2) := by ring1
    _ = -4 := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (circlePositive _).ne',
        Fraction.Field.div_mul_cancel_of_ne _ _ squarePositive.ne']
      decide
    _ = (-2 / (1 + time ^ 2)) * (2 * (1 + time ^ 2)) := by
      have actual := Fraction.Field.div_mul_cancel_of_ne (-2) (1 + time ^ 2) (circlePositive time).ne'
      calc
        _ = ((-2 / (1 + time ^ 2)) * (1 + time ^ 2)) * 2 := by rewrite [actual]; decide
        _ = _ := by ring1

/-- The original reflected arc tangent retains both supplied differential caches and the exact nonlinear sign. -/
private theorem arc_reflected_tangent (boundaries : Boundaries) (preparations : Preparations boundaries)
    (index : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    (preparations.get (Quadrant.reflected index)).differential.tangent (Circle.reverseQuarter time) *
        (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical) =
      ((preparations.get index).differential.tangent time).conj := by
  have points : (boundaries.curve (Quadrant.reflected index) 1).point (Circle.reverseQuarter time) =
      ((boundaries.curve index 1).point time).conj := by
    have actual := boundaries.arc_reflected index time lower
    apply Canonical.ext
    · exact congrArg Point.x actual
    · exact congrArg Point.y actual
  rewrite [arc_generator, points]
  have regroup (position : Canonical) (rate factor : Rational) :
      ((⟨0, rate⟩ : Canonical) * position.conj) * ⟨factor, 0⟩ =
        (⟨0, rate * factor⟩ : Canonical) * position.conj := by
    apply Gaussian.Basic.ext <;> dsimp only [Canonical.conj]
    all_goals simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]; ring1
  rewrite [regroup, reverseQuarter_generator time lower, arc_generator]
  have negative : (-2 : Rational) / (1 + time ^ 2) = -(2 / (1 + time ^ 2)) := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [negative]
  apply Canonical.ext <;> dsimp only [Canonical.conj]
  all_goals simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]; ring1

/-- The same original overlap differential acts on the retained circle tangent by its true reflected direction. -/
private theorem arc_jacobian_tangent (boundaries : Boundaries) (preparations : Preparations boundaries)
    (index : Quadrant) (time : Rational)
    {admission : Transition.expressions.Admitted (boundaries.point index 1 time)}
    (data : Point.RationalMap.Differential Transition.expressions (boundaries.point index 1 time) admission) :
    Point.Vector.transform data.jacobian
        ⟨((preparations.get index).differential.tangent time).re,
          ((preparations.get index).differential.tangent time).im⟩ =
      ⟨((preparations.get index).differential.tangent time).re,
        -((preparations.get index).differential.tangent time).im⟩ := by
  have actual := Transition.jacobian_cached data (boundaries.arc_overlap index time)
  have unit := boundaries.arc_radius index time
  rewrite [radiusSquared_eval] at unit
  rewrite [unit] at actual
  dsimp only at actual
  have quotients (value : Rational) : value / (1 * 1) = value := by
    change value / 1 = value
    rewrite [Fraction.Field.div_eq_mul_inv_direct, (by decide : (1 : Rational)⁻¹ = 1)]
    exact Fraction.Field.mul_one_direct value
  rewrite [quotients, quotients, quotients] at actual
  rewrite [actual]
  dsimp only [point]
  have radial : ((boundaries.curve index 1).point time).re *
      ((preparations.get index).differential.tangent time).re +
      ((boundaries.curve index 1).point time).im *
      ((preparations.get index).differential.tangent time).im = 0 := by
    have fromEquation (curve : RationalCurve) (same : curve = Circle.circle (base index))
        (original : Differential curve) :
        (curve.point time).re * (original.tangent time).re +
          (curve.point time).im * (original.tangent time).im = 0 := by
      cases same
      exact Circle.tangent_orthogonal _ original time
    exact fromEquation _ (boundaries.arc_curve index) (preparations.get index).differential
  change ((boundaries.curve index 1).point time).re * ((boundaries.curve index 1).point time).re +
    ((boundaries.curve index 1).point time).im * ((boundaries.curve index 1).point time).im = 1 at unit
  apply Point.ext
  · change (_ * _ - _ * _) * _ + (-2 * _ * _) * _ = _
    calc
      _ = (((boundaries.curve index 1).point time).re * ((boundaries.curve index 1).point time).re +
          ((boundaries.curve index 1).point time).im * ((boundaries.curve index 1).point time).im) *
          ((preparations.get index).differential.tangent time).re -
        2 * ((boundaries.curve index 1).point time).re *
          (((boundaries.curve index 1).point time).re * ((preparations.get index).differential.tangent time).re +
            ((boundaries.curve index 1).point time).im * ((preparations.get index).differential.tangent time).im) := by
              ring1
      _ = _ := by rewrite [unit, radial]; ring1
  · change (2 * _ * _) * _ + (_ * _ - _ * _) * _ = _
    calc
      _ = -(((boundaries.curve index 1).point time).re * ((boundaries.curve index 1).point time).re +
          ((boundaries.curve index 1).point time).im * ((boundaries.curve index 1).point time).im) *
          ((preparations.get index).differential.tangent time).im +
        2 * ((boundaries.curve index 1).point time).im *
          (((boundaries.curve index 1).point time).re * ((preparations.get index).differential.tangent time).re +
            ((boundaries.curve index 1).point time).im * ((preparations.get index).differential.tangent time).im) := by
              ring1
      _ = _ := by rewrite [unit, radial]; ring1

/-- The two retained sphere-chart arcs have the same whole tangent under their original nonlinear overlap.

The source and reflected target keep their supplied original preparations
and differential caches. The actual overlap Jacobian and the exact signed
quarter-reversal factor identify their formal tangents at every nonnegative
source parameter. No replacement curve, frame charge or source comparison
is introduced.
-/
theorem arc_transition_tangent (boundaries : Boundaries) (preparations : Preparations boundaries)
    (index : Quadrant) (time : Rational)
    {admission : Transition.expressions.Admitted (boundaries.point index 1 time)}
    (data : Point.RationalMap.Differential Transition.expressions (boundaries.point index 1 time) admission)
    (lower : 0 ≤ time) :
    Point.Vector.transform data.jacobian
        ⟨((preparations.get index).differential.tangent time).re,
          ((preparations.get index).differential.tangent time).im⟩ =
      let target := (preparations.get (Quadrant.reflected index)).differential.tangent
        (Circle.reverseQuarter time) * (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical)
      (⟨target.re, target.im⟩ : Point Rational) := by
  apply (arc_jacobian_tangent boundaries preparations index time data).trans
  have actual := arc_reflected_tangent boundaries preparations index time lower
  exact (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) actual).symm

end ArcTransition

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
