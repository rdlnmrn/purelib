module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Tactic.QuotientFreeOmega

/-!
# Nondecreasing reparameterization of original path scans

Both original comparisons, full covers and endpoint caches stay supplied.
Actual positive mapped values identify endpoint rays and coordinate signs.
Finite preimages of the original source-cover cuts identify the geometric
crossings before either original raw reading is used. The map need not
have a rational inverse or nonzero derivative at every parameter.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data (Sign)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Rat.Sign.Typed.Compatibility (ofCoordinate_mul_pos_left)

variable {firstEdge secondEdge : PolynomialEdge} {parameter : Rational}

/-- Actual positive mapped values preserve both original coordinate signs on the complete target interval. -/
theorem coordinateSigns_eq_of_reparameterization (_first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (map factor : Rational → Rational)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (map time)))
    (time : Rational) (inside : second.interval.Contains time) :
    Sign.ofCoordinate (secondEdge.realPart.eval time) = Sign.ofCoordinate (firstEdge.realPart.eval (map time)) ∧
      Sign.ofCoordinate (secondEdge.imagPart.eval time) = Sign.ofCoordinate (firstEdge.imagPart.eval (map time)) := by
  have real := congrArg Pair.re (scaled time inside)
  have imaginary := congrArg Pair.im (scaled time inside)
  change secondEdge.realPart.eval time = factor time * firstEdge.realPart.eval (map time) at real
  change secondEdge.imagPart.eval time = factor time * firstEdge.imagPart.eval (map time) at imaginary
  exact ⟨(congrArg Sign.ofCoordinate real).trans (ofCoordinate_mul_pos_left _ _ (positive time inside)),
    (congrArg Sign.ofCoordinate imaginary).trans (ofCoordinate_mul_pos_left _ _ (positive time inside))⟩

/-- The same supplied original normalization caches agree at the actual mapped source and target endpoints. -/
theorem directions_eq_of_reparameterization (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (map factor : Rational → Rational)
    (initial : map second.interval.lower = first.interval.lower)
    (terminal : map second.interval.upper = first.interval.upper)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (map time))) :
    second.traversal.initial.direction = first.traversal.initial.direction ∧
      second.traversal.terminal.direction = first.traversal.terminal.direction := by
  have lower := scaled second.interval.lower ⟨Basic.le_refl _, second.interval.valid⟩
  have upper := scaled second.interval.upper ⟨second.interval.valid, Basic.le_refl _⟩
  rewrite [initial] at lower
  rewrite [terminal] at upper
  exact ⟨Sample.direction_eq_of_positive_scale first.traversal.initial second.traversal.initial _
      (positive _ ⟨Basic.le_refl _, second.interval.valid⟩) lower,
    Sample.direction_eq_of_positive_scale first.traversal.terminal second.traversal.terminal _
      (positive _ ⟨second.interval.valid, Basic.le_refl _⟩) upper⟩

/-- Both original endpoint phases agree under the actual mapped positive ray relation, including all axes. -/
theorem quarterPhases_eq_of_reparameterization (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (map factor : Rational → Rational)
    (initial : map second.interval.lower = first.interval.lower)
    (terminal : map second.interval.upper = first.interval.upper)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (map time))) :
    quarterPhase secondEdge secondEdge.start = quarterPhase firstEdge firstEdge.start ∧
      quarterPhase secondEdge secondEdge.stop = quarterPhase firstEdge firstEdge.stop := by
  have directions := first.directions_eq_of_reparameterization second map factor initial terminal positive scaled
  have lower := second.traversal.initial.quarterPhase_eq_of_direction_eq first.traversal.initial directions.1
  have upper := second.traversal.terminal.quarterPhase_eq_of_direction_eq first.traversal.terminal directions.2
  rewrite [first.start_eq, second.start_eq] at lower
  rewrite [first.stop_eq, second.stop_eq] at upper
  exact ⟨lower, upper⟩

/-- Two retained original scans have equal geometric crossings under a nondecreasing map and finite source-cut lifts.

The finite cut relation concerns the actual original source cover. The
target cover may have completely different retained cuts. Both covers and
all actual whole-cell certificates are consumed unchanged, without using
a desired winding or any raw-index equality.
-/
theorem crossings_eq_of_reparameterization (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (map factor : Rational → Rational)
    (initial : map second.interval.lower = first.interval.lower)
    (terminal : map second.interval.upper = first.interval.upper)
    (monotone : ∀ first last, second.interval.Contains first → second.interval.Contains last →
      first ≤ last → map first ≤ map last)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (map time)))
    (cuts : Cover.CutLift first.traversal.cover map second.interval.lower second.interval.upper) :
    second.traversal.crossings = first.traversal.crossings := by
  have geometric := Cover.crossings_eq_of_cutLift first.traversal.cover second.traversal.cover map
    initial terminal monotone (fun time inside => by
      have same := first.coordinateSigns_eq_of_reparameterization second map factor positive scaled time inside
      exact ⟨same.1.symm, same.2.symm⟩) cuts
  exact second.traversal.crossings_eq.trans (geometric.trans first.traversal.crossings_eq.symm)

/-- The two actual original open raw readings agree with their endpoint phases and factor-four normalization. -/
theorem raw_eq_of_reparameterization (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (map factor : Rational → Rational)
    (initial : map second.interval.lower = first.interval.lower)
    (terminal : map second.interval.upper = first.interval.upper)
    (monotone : ∀ first last, second.interval.Contains first → second.interval.Contains last →
      first ≤ last → map first ≤ map last)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (map time)))
    (cuts : Cover.CutLift first.traversal.cover map second.interval.lower second.interval.upper) :
    secondEdge.doubledWinding = firstEdge.doubledWinding := by
  have firstRaw := first.raw_eq
  have secondRaw := second.raw_eq
  have counts := first.crossings_eq_of_reparameterization second map factor initial terminal
    monotone positive scaled cuts
  have phases := first.quarterPhases_eq_of_reparameterization second map factor initial terminal positive scaled
  omega0

/-- The complete original signed lifted traversals agree under the same finite nondecreasing mapped-path evidence. -/
theorem turn_eq_of_reparameterization (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (map factor : Rational → Rational)
    (initial : map second.interval.lower = first.interval.lower)
    (terminal : map second.interval.upper = first.interval.upper)
    (monotone : ∀ first last, second.interval.Contains first → second.interval.Contains last →
      first ≤ last → map first ≤ map last)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (map time)))
    (cuts : Cover.CutLift first.traversal.cover map second.interval.lower second.interval.upper) :
    second.traversal.turn = first.traversal.turn := by
  have directions := first.directions_eq_of_reparameterization second map factor initial terminal positive scaled
  have counts := first.crossings_eq_of_reparameterization second map factor initial terminal
    monotone positive scaled cuts
  apply Lifted.compose_left_cancel (Lifted.positiveTurn first.traversal.positive first.traversal.initial.direction)
  have reading := second.traversal.initial_compose_turn
  rewrite [directions.1, directions.2, counts] at reading
  exact reading.trans first.traversal.initial_compose_turn.symm

/-- Both retained geometric crossing sums agree through finite exact lifts or genuine inverse-bracket half-planes.

The additional original-source certificate on each mapped bracket is
consumed only by the prefix proof. Neither independent comparison, scan
payload, endpoint sample nor original whole-cell certificate changes.
-/
theorem crossings_eq_of_cutBridge (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (map factor : Rational → Rational)
    (initial : map second.interval.lower = first.interval.lower)
    (terminal : map second.interval.upper = first.interval.upper)
    (monotone : ∀ first last, second.interval.Contains first → second.interval.Contains last →
      first ≤ last → map first ≤ map last)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (map time)))
    (cuts : Cover.CutBridge first.traversal.cover map second.interval.lower second.interval.upper) :
    second.traversal.crossings = first.traversal.crossings := by
  have geometric := Cover.crossings_eq_of_cutBridge first.traversal.cover second.traversal.cover map
    initial terminal monotone (fun time inside => by
      have same := first.coordinateSigns_eq_of_reparameterization second map factor positive scaled time inside
      exact ⟨same.1.symm, same.2.symm⟩) cuts
  exact second.traversal.crossings_eq.trans (geometric.trans first.traversal.crossings_eq.symm)

/-- Original raw readings agree through certified inverse brackets with their actual endpoint phases and factor four. -/
theorem raw_eq_of_cutBridge (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (map factor : Rational → Rational)
    (initial : map second.interval.lower = first.interval.lower)
    (terminal : map second.interval.upper = first.interval.upper)
    (monotone : ∀ first last, second.interval.Contains first → second.interval.Contains last →
      first ≤ last → map first ≤ map last)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (map time)))
    (cuts : Cover.CutBridge first.traversal.cover map second.interval.lower second.interval.upper) :
    secondEdge.doubledWinding = firstEdge.doubledWinding := by
  have firstRaw := first.raw_eq
  have secondRaw := second.raw_eq
  have counts := first.crossings_eq_of_cutBridge second map factor initial terminal monotone positive scaled cuts
  have phases := first.quarterPhases_eq_of_reparameterization second map factor initial terminal positive scaled
  omega0

/-- Original signed lifted turns agree through certified inverse brackets, including axis and cut endpoints. -/
theorem turn_eq_of_cutBridge (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (map factor : Rational → Rational)
    (initial : map second.interval.lower = first.interval.lower)
    (terminal : map second.interval.upper = first.interval.upper)
    (monotone : ∀ first last, second.interval.Contains first → second.interval.Contains last →
      first ≤ last → map first ≤ map last)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (map time)))
    (cuts : Cover.CutBridge first.traversal.cover map second.interval.lower second.interval.upper) :
    second.traversal.turn = first.traversal.turn := by
  have directions := first.directions_eq_of_reparameterization second map factor initial terminal positive scaled
  have counts := first.crossings_eq_of_cutBridge second map factor initial terminal monotone positive scaled cuts
  apply Lifted.compose_left_cancel (Lifted.positiveTurn first.traversal.positive first.traversal.initial.direction)
  have reading := second.traversal.initial_compose_turn
  rewrite [directions.1, directions.2, counts] at reading
  exact reading.trans first.traversal.initial_compose_turn.symm

/-- Genuine reflected positive values identify the actual retained endpoint directions in reverse order. -/
private theorem directions_reflected (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (reflection : Rational) (factor : Rational → Rational)
    (initial : reflection - second.interval.lower = first.interval.upper)
    (terminal : reflection - second.interval.upper = first.interval.lower)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time)
        (value firstEdge parameter (reflection - time))) :
    second.traversal.initial.direction = first.traversal.terminal.direction ∧
      second.traversal.terminal.direction = first.traversal.initial.direction := by
  have lower := scaled second.interval.lower ⟨Basic.le_refl _, second.interval.valid⟩
  have upper := scaled second.interval.upper ⟨second.interval.valid, Basic.le_refl _⟩
  rewrite [initial] at lower
  rewrite [terminal] at upper
  exact ⟨Sample.direction_eq_of_positive_scale first.traversal.terminal second.traversal.initial _
      (positive _ ⟨Basic.le_refl _, second.interval.valid⟩) lower,
    Sample.direction_eq_of_positive_scale first.traversal.initial second.traversal.terminal _
      (positive _ ⟨second.interval.valid, Basic.le_refl _⟩) upper⟩

/-- Two original independently retained scans have opposite crossings under actual reflected positive values.

The exact reflected source cuts and actual coordinate signs derive the
negative crossing count on the SAME supplied covers. Neither scan nor
any raw-index or desired count is constructed or assumed.
-/
theorem crossings_eq_neg_of_reflected_scale (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (origin : Rational) (factor : Rational → Rational)
    (initial : origin - second.interval.lower = first.interval.upper)
    (terminal : origin - second.interval.upper = first.interval.lower)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (origin - time))) :
    second.traversal.crossings = -first.traversal.crossings := by
  have actual := Cover.crossings_eq_neg_of_reflected_signs first.traversal.cover second.traversal.cover origin
    initial terminal (fun time inside => by
      have signs := first.coordinateSigns_eq_of_reparameterization second (fun time => origin - time)
        factor positive scaled time inside
      exact ⟨signs.1.symm, signs.2.symm⟩)
  exact second.traversal.crossings_eq.trans
    (actual.trans (congrArg Int.neg first.traversal.crossings_eq.symm))

/-- Actual reflected positive values negate both original raw readings with their retained cut/axis endpoint phases. -/
theorem raw_eq_neg_of_reflected_scale (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (origin : Rational) (factor : Rational → Rational)
    (initial : origin - second.interval.lower = first.interval.upper)
    (terminal : origin - second.interval.upper = first.interval.lower)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (origin - time))) :
    secondEdge.doubledWinding = -firstEdge.doubledWinding := by
  have directions := directions_reflected first second origin factor
    initial terminal positive scaled
  have lower := second.traversal.initial.quarterPhase_eq_of_direction_eq first.traversal.terminal directions.1
  have upper := second.traversal.terminal.quarterPhase_eq_of_direction_eq first.traversal.initial directions.2
  rewrite [second.start_eq, first.stop_eq] at lower
  rewrite [second.stop_eq, first.start_eq] at upper
  have counts := first.crossings_eq_neg_of_reflected_scale second origin factor initial terminal positive scaled
  have firstRaw := first.raw_eq
  have secondRaw := second.raw_eq
  omega0

/-- Actual reflection and positive scaling derive the inverse FULL turn of two independently retained original scans.

The same strict covers and original endpoint normalization samples derive
both the reversed directions and negative crossing count. The original
whole-path reversal law identifies the resulting signed lift, including
arbitrary full winding and the fixed half-open cut convention.
-/
theorem turn_eq_inverse_of_reflected_scale (first : Comparison firstEdge parameter)
    (second : Comparison secondEdge parameter) (origin : Rational) (factor : Rational → Rational)
    (initial : origin - second.interval.lower = first.interval.upper)
    (terminal : origin - second.interval.upper = first.interval.lower)
    (positive : ∀ time, second.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, second.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter (origin - time))) :
    second.traversal.turn = first.traversal.turn.inverse := by
  cases firstEdge
  have directions := directions_reflected first second origin factor
    initial terminal positive scaled
  have counts := first.crossings_eq_neg_of_reflected_scale second origin factor initial terminal positive scaled
  have original := (Reversal.ofComparison first).initial_compose_turn
  change Lifted.compose (Lifted.positiveTurn first.traversal.positive first.traversal.terminal.direction)
    first.traversal.turn.inverse = Lifted.compose
      (Lifted.positiveTurn first.traversal.positive first.traversal.initial.direction)
      (Lifted.integerTurns first.traversal.positive (-first.traversal.crossings)) at original
  apply Lifted.compose_left_cancel
    (Lifted.positiveTurn first.traversal.positive first.traversal.terminal.direction)
  have target := second.traversal.initial_compose_turn
  rewrite [directions.1, directions.2, counts] at target
  exact target.trans original.symm

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
