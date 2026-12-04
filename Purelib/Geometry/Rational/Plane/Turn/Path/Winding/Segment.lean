module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Sector
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Original affine ray segments and their lifted turns

Constant cofactors construct quantitative clearance for the original affine
coordinate path. Positive endpoint determinant derives its whole-path sector
order and identifies its independently computed traversal with the canonical
positive turn between the same retained endpoint rays.
-/

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Integration.Partition renaming Interval → EndpointInterval

variable {parameter : Rational}

/-- Increasing original affine parameters preserve the positive endpoint determinant after actual normalization. -/
private theorem sample_cross (edge : PolynomialEdge) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (oriented : 0 < start.re * finish.im - start.im * finish.re) {firstTime lastTime : Rational}
    (first : Sample edge parameter firstTime) (last : Sample edge parameter lastTime)
    (ordered : firstTime < lastTime) : 0 < Direction.cross first.direction last.direction := by
  have firstReal := congrArg (fun value : Pair Rational parameter => value.re) first.source_eq
  have firstImaginary := congrArg (fun value : Pair Rational parameter => value.im) first.source_eq
  have lastReal := congrArg (fun value : Pair Rational parameter => value.re) last.source_eq
  have lastImaginary := congrArg (fun value : Pair Rational parameter => value.im) last.source_eq
  change edge.realPart.eval firstTime = first.length * first.direction.value.re at firstReal
  change edge.imagPart.eval firstTime = first.length * first.direction.value.im at firstImaginary
  change edge.realPart.eval lastTime = last.length * last.direction.value.re at lastReal
  change edge.imagPart.eval lastTime = last.length * last.direction.value.im at lastImaginary
  rewrite [real firstTime] at firstReal
  rewrite [real lastTime] at lastReal
  rewrite [imaginary firstTime] at firstImaginary
  rewrite [imaginary lastTime] at lastImaginary
  have determinant : (first.length * last.length) * Direction.cross first.direction last.direction =
      (lastTime - firstTime) * (start.re * finish.im - start.im * finish.re) := by
    calc
      _ = (first.length * first.direction.value.re) * (last.length * last.direction.value.im) -
          (first.length * first.direction.value.im) * (last.length * last.direction.value.re) := by
        unfold Direction.cross
        ring1
      _ = _ := by
        rewrite [← firstReal, ← firstImaginary, ← lastReal, ← lastImaginary]
        ring1
  have positive := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) oriented
  rewrite [← determinant] at positive
  exact Arithmetic.pos_of_mul_pos_right_direct positive
    (Arithmetic.mul_pos_direct first.positive last.positive).le

/-- Positive endpoint orientation derives the same original affine segment's entire directed sector order. -/
private theorem segment_sector (edge : PolynomialEdge) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (oriented : 0 < start.re * finish.im - start.im * finish.re)
    {baseTime : Rational}
    (base : Sample edge parameter baseTime)
    (baseTime_eq : baseTime = 0) :
    SectorSteps edge ⟨0, 1, by decide⟩ base.direction := by
  intro firstTime lastTime first last firstInside _lastInside ordered
  have step := sample_cross edge start finish real imaginary oriented first last ordered
  refine ⟨step, ?_⟩
  rcases lt_trichotomy firstTime 0 with negative | zero | positive
  · exact False.elim (negative.not_ge firstInside.1)
  · exact .inl (Sample.direction_eq_of_value_eq first base
      (congrArg (Path.value edge parameter) (zero.trans baseTime_eq.symm)))
  · have afterBase : baseTime < firstTime := by rewrite [baseTime_eq]; exact positive
    exact .inr (.inl ⟨sample_cross edge start finish real imaginary oriented base first afterBase, step⟩)

/-- Increasing original affine parameters give positive determinant when the actual samples are read backwards. -/
private theorem sample_cross_reverse (edge : PolynomialEdge) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (oriented : start.re * finish.im - start.im * finish.re < 0) {firstTime lastTime : Rational}
    (first : Sample edge parameter firstTime) (last : Sample edge parameter lastTime)
    (ordered : firstTime < lastTime) : 0 < Direction.cross last.direction first.direction := by
  have firstReal := congrArg (fun value : Pair Rational parameter => value.re) first.source_eq
  have firstImaginary := congrArg (fun value : Pair Rational parameter => value.im) first.source_eq
  have lastReal := congrArg (fun value : Pair Rational parameter => value.re) last.source_eq
  have lastImaginary := congrArg (fun value : Pair Rational parameter => value.im) last.source_eq
  change edge.realPart.eval firstTime = first.length * first.direction.value.re at firstReal
  change edge.imagPart.eval firstTime = first.length * first.direction.value.im at firstImaginary
  change edge.realPart.eval lastTime = last.length * last.direction.value.re at lastReal
  change edge.imagPart.eval lastTime = last.length * last.direction.value.im at lastImaginary
  rewrite [real firstTime] at firstReal
  rewrite [real lastTime] at lastReal
  rewrite [imaginary firstTime] at firstImaginary
  rewrite [imaginary lastTime] at lastImaginary
  have determinant : (first.length * last.length) * Direction.cross last.direction first.direction =
      (lastTime - firstTime) * -(start.re * finish.im - start.im * finish.re) := by
    calc
      _ = (last.length * last.direction.value.re) * (first.length * first.direction.value.im) -
          (last.length * last.direction.value.im) * (first.length * first.direction.value.re) := by
        unfold Direction.cross
        ring1
      _ = _ := by
        rewrite [← firstReal, ← firstImaginary, ← lastReal, ← lastImaginary]
        ring1
  have oppositePositive := Arithmetic.neg_lt_neg_direct oriented
  rewrite [show -(0 : Rational) = 0 by decide] at oppositePositive
  have positive := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) oppositePositive
  rewrite [← determinant] at positive
  exact Arithmetic.pos_of_mul_pos_right_direct positive
    (Arithmetic.mul_pos_direct first.positive last.positive).le

/-- Negative actual endpoint orientation derives reverse-sector order on the SAME original affine path. -/
private theorem segment_reverse_sector (edge : PolynomialEdge) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (oriented : start.re * finish.im - start.im * finish.re < 0)
    {baseTime : Rational} (base : Sample edge parameter baseTime) (baseTime_eq : baseTime = 1) :
    ReverseSectorSteps edge ⟨0, 1, by decide⟩ base.direction := by
  intro firstTime lastTime first last _firstInside lastInside ordered
  have step := sample_cross_reverse edge start finish real imaginary oriented first last ordered
  refine ⟨step, ?_⟩
  rcases lt_trichotomy lastTime 1 with negative | zero | positive
  · have beforeBase : lastTime < baseTime := by rewrite [baseTime_eq]; exact negative
    exact .inr (.inl ⟨sample_cross_reverse edge start finish real imaginary oriented last base beforeBase, step⟩)
  · exact .inl (Sample.direction_eq_of_value_eq last base
      (congrArg (Path.value edge parameter) (zero.trans baseTime_eq.symm)))
  · exact False.elim (positive.not_ge lastInside.2)

/-- Opposite actual endpoint rays have the same original relative direction in their retained positive parameter. -/
private theorem opposite_relative (positive : 0 < parameter) (first last : Direction parameter) :
    Direction.multiply positive first.opposite.conjugate last.opposite =
      Direction.multiply positive first.conjugate last := by
  apply Direction.multiply_left_cancel positive first.opposite
  calc
    _ = last.opposite := by
      rewrite [← Direction.multiply_assoc, Direction.multiply_conjugate, Direction.one_multiply]
      rfl
    _ = Direction.multiply positive first.opposite (Direction.multiply positive first.conjugate last) := by
      rewrite [← Direction.multiply_assoc, Direction.multiply_opposite_left, Direction.multiply_conjugate,
        Direction.multiply_opposite_left, Direction.one_multiply]
      rfl

/-- A collinear original affine path inside its genuine coordinate half-plane has zero retained full turn. -/
private theorem affine_collinear_turn_zero (edge : PolynomialEdge) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (start_eq : edge.start = 0) (stop_eq : edge.stop = 1) (comparison : Comparison edge parameter)
    (axis : Bool) (products : CoordinateProducts comparison axis)
    (collinear : start.re * finish.im - start.im * finish.re = 0) :
    comparison.traversal.turn = Lifted.zero comparison.traversal.positive := by
  have lower := comparison.start_eq.trans start_eq
  have upper := comparison.stop_eq.trans stop_eq
  have determinant : (Path.value edge parameter comparison.interval.lower).re *
        (Path.value edge parameter comparison.interval.upper).im -
      (Path.value edge parameter comparison.interval.lower).im *
        (Path.value edge parameter comparison.interval.upper).re = 0 := by
    change edge.realPart.eval comparison.interval.lower * edge.imagPart.eval comparison.interval.upper -
      edge.imagPart.eval comparison.interval.lower * edge.realPart.eval comparison.interval.upper = 0
    rewrite [lower, upper, real 0, imaginary 0, real 1, imaginary 1]
    exact (show (start.re + 0 * (finish.re - start.re)) * (start.im + 1 * (finish.im - start.im)) -
      (start.im + 0 * (finish.im - start.im)) * (start.re + 1 * (finish.re - start.re)) =
        start.re * finish.im - start.im * finish.re by ring1).trans collinear
  have endpointProduct : 0 < (if axis then (Path.value edge parameter comparison.interval.lower).im
        else (Path.value edge parameter comparison.interval.lower).re) *
      (if axis then (Path.value edge parameter comparison.interval.upper).im
        else (Path.value edge parameter comparison.interval.upper).re) := by
    cases axis <;> exact products comparison.interval.upper ⟨comparison.interval.valid, Basic.le_refl _⟩
  have closed := Sample.direction_eq_of_collinear_product comparison.traversal.initial
    comparison.traversal.terminal axis determinant endpointProduct
  exact comparison.turn_eq_zero_of_coordinate_products axis products closed

public section

/-- Scan the actual supplied affine edge using its original coordinate readbacks and a derived uniform clearance.

Both original polynomials and their original zero-to-one parameter interval
remain retained. Nonzero endpoint determinant constructs constant cofactors;
the original scanner computes the actual resolution and traversal.
-/
@[expose] def ofAffine (edge : PolynomialEdge) (positive : 0 < parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (start_eq : edge.start = 0) (stop_eq : edge.stop = 1)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) : Comparison edge parameter :=
  let proper : edge.start < edge.stop := by rewrite [start_eq, stop_eq]; decide
  let clearance := Gaussian.Path.Segment.affine_clearance edge start finish real imaginary noncollinear
    ⟨edge.start, edge.stop, proper.le⟩
  scan edge positive proper clearance

/-- Independently scan a genuine nonzero constant edge from its actual original point and coordinate readbacks.

The same original polynomial edge and true whole-interval norm floor feed
the original finite scanner. Its physical parameter is the proper unit
interval, even when the original source interval represented by it has
zero width. No proposed count or lifted turn supplies a premise.
-/
def ofConstant (edge : PolynomialEdge) (positive : 0 < parameter) (point : Canonical)
    (real : ∀ time, edge.realPart.eval time = point.re)
    (imaginary : ∀ time, edge.imagPart.eval time = point.im)
    (start_eq : edge.start = 0) (stop_eq : edge.stop = 1) (nonzero : point ≠ 0) :
    Comparison edge parameter :=
  let proper : edge.start < edge.stop := by rewrite [start_eq, stop_eq]; decide
  let clearance := Gaussian.Path.Segment.constant_clearance edge point real imaginary nonzero
    ⟨edge.start, edge.stop, proper.le⟩
  scan edge positive proper clearance

/-- Every independently retained genuine constant-edge comparison has zero actual signed displacement.

The supplied original comparison and endpoint caches are consumed directly.
Its whole original coordinate functions are constant, so its same cover's
cut sum vanishes. No new scan, normalization or curve is constructed here.
-/
theorem turn_of_constant (edge : PolynomialEdge) (point : Canonical)
    (real : ∀ time, edge.realPart.eval time = point.re)
    (imaginary : ∀ time, edge.imagPart.eval time = point.im)
    (comparison : Comparison edge parameter) :
    comparison.traversal.turn = Lifted.zero comparison.traversal.positive := by
  apply comparison.traversal.turn_of_constant
  intro first last _ _
  apply Pair.ext
  · exact (real first).trans (real last).symm
  · exact (imaginary first).trans (imaginary last).symm

/-- The independently scanned original affine edge has the positive turn between its actual endpoint rays.

The whole affine path supplies strict determinant order on every increasing
parameter pair. The retained cover and its own endpoint normalization caches
then compute the lifted turn, rather than taking it as an input.
-/
theorem turn_of_affine (edge : PolynomialEdge) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (start_eq : edge.start = 0) (stop_eq : edge.stop = 1)
    (comparison : Comparison edge parameter)
    (oriented : 0 < start.re * finish.im - start.im * finish.re) :
    comparison.traversal.turn = Lifted.positiveTurn comparison.traversal.positive
      (Direction.multiply comparison.traversal.positive comparison.traversal.initial.direction.conjugate
        comparison.traversal.terminal.direction) := by
  have startTime : comparison.interval.lower = 0 := comparison.start_eq.trans start_eq
  have stopTime : comparison.interval.upper = 1 := comparison.stop_eq.trans stop_eq
  apply comparison.traversal.turn_of_sector
  · rewrite [startTime, stopTime]
    decide
  · intro firstTime lastTime first last firstInside lastInside ordered
    change comparison.interval.lower ≤ firstTime ∧ firstTime ≤ comparison.interval.upper at firstInside
    change comparison.interval.lower ≤ lastTime ∧ lastTime ≤ comparison.interval.upper at lastInside
    rewrite [startTime, stopTime] at firstInside lastInside
    exact segment_sector edge start finish real imaginary oriented comparison.traversal.initial startTime
      first last firstInside lastInside ordered

/-- The independently scanned negatively oriented original affine edge retains the inverse positive endpoint turn.

Actual coordinate readbacks derive reverse-sector order throughout the
same original interval. The existing cover and normalized endpoint
samples determine the full signed lift, including its cut correction.
-/
theorem turn_of_affine_negative (edge : PolynomialEdge) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (start_eq : edge.start = 0) (stop_eq : edge.stop = 1)
    (comparison : Comparison edge parameter)
    (oriented : start.re * finish.im - start.im * finish.re < 0) :
    comparison.traversal.turn = (Lifted.positiveTurn comparison.traversal.positive
      (Direction.multiply comparison.traversal.positive comparison.traversal.terminal.direction.conjugate
        comparison.traversal.initial.direction)).inverse := by
  have startTime : comparison.interval.lower = 0 := comparison.start_eq.trans start_eq
  have stopTime : comparison.interval.upper = 1 := comparison.stop_eq.trans stop_eq
  apply comparison.traversal.turn_of_reverse_sector
  · rewrite [startTime, stopTime]
    decide
  · intro firstTime lastTime first last firstInside lastInside ordered
    change comparison.interval.lower ≤ firstTime ∧ firstTime ≤ comparison.interval.upper at firstInside
    change comparison.interval.lower ≤ lastTime ∧ lastTime ≤ comparison.interval.upper at lastInside
    rewrite [startTime, stopTime] at firstInside lastInside
    exact segment_reverse_sector edge start finish real imaginary oriented comparison.traversal.terminal stopTime
      first last firstInside lastInside ordered

/-- Two positive endpoint multiples by the same actual quadratic factor preserve their relative direction. -/
private theorem relative_direction_of_multiply {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (factor : Pair Rational parameter) (factorNonzero : factor ≠ 0)
    (initialFactor terminalFactor : Rational) (initialPositive : 0 < initialFactor)
    (terminalPositive : 0 < terminalFactor)
    (initial : Path.value secondEdge parameter second.interval.lower =
      Pair.scale initialFactor (factor * Path.value firstEdge parameter first.interval.lower))
    (terminal : Path.value secondEdge parameter second.interval.upper =
      Pair.scale terminalFactor (factor * Path.value firstEdge parameter first.interval.upper)) :
    Direction.multiply first.traversal.positive second.traversal.initial.direction.conjugate
      second.traversal.terminal.direction =
      Direction.multiply first.traversal.positive first.traversal.initial.direction.conjugate
        first.traversal.terminal.direction := by
  let start := Path.value firstEdge parameter first.interval.lower
  let finish := Path.value firstEdge parameter first.interval.upper
  have conjugateNonzero : start.conjugate ≠ 0 := by
    intro zero
    apply first.traversal.initial.nonzero
    apply Pair.ext
    · have real := congrArg (fun value : Pair Rational parameter => value.re) zero
      change start.re = 0 at real
      exact real
    · have imaginary := congrArg (fun value : Pair Rational parameter => value.im) zero
      change -start.im = 0 at imaginary
      have opposite := congrArg (fun value : Rational => -value) imaginary
      change -(-start.im) = -(0 : Rational) at opposite
      rewrite [neg_neg, neg_zero] at opposite
      exact opposite
  have sourceNonzero : start.conjugate * finish ≠ 0 :=
    Pair.mul_ne_zero_of_pos_parameter first.traversal.positive _ _ conjugateNonzero
      first.traversal.terminal.nonzero
  have normPositive := Pair.norm_pos first.traversal.positive factor factorNonzero
  have scalePositive := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct initialPositive terminalPositive) normPositive
  have product : (Path.value secondEdge parameter second.interval.lower).conjugate *
      Path.value secondEdge parameter second.interval.upper =
      Pair.scale ((initialFactor * terminalFactor) * factor.norm) (start.conjugate * finish) := by
    rewrite [initial, terminal]
    apply Pair.ext
    all_goals
      dsimp only [Pair.conjugate, Pair.mul_re, Pair.mul_im, Pair.norm, Pair.scale]
      ring1
  have targetNonzero : (Path.value secondEdge parameter second.interval.lower).conjugate *
      Path.value secondEdge parameter second.interval.upper ≠ 0 := by
    intro zero
    exact Direction.scale_nonzero _ scalePositive _ sourceNonzero (product.symm.trans zero)
  have target := second.traversal.initial.relative_direction second.traversal.terminal
    first.traversal.positive targetNonzero
  have source := first.traversal.initial.relative_direction first.traversal.terminal
    first.traversal.positive sourceNonzero
  exact target.trans ((Direction.ext (congrArg Direction.normalizedPair product)).trans
    ((Direction.ofPair_scale _ scalePositive _ sourceNonzero).trans source.symm))

/-- A fixed nonzero pair multiple preserves the full turn of an independently scanned positive affine path.

Both original edges, resolutions and endpoint normalization caches remain
retained. The true whole-parameter factor relation derives the target affine
sector and relative endpoint direction. Open cut crossing counts are not
identified by this full lifted displacement equality.
-/
theorem turn_eq_of_multiply_affine {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (start finish : Canonical)
    (real : ∀ time, firstEdge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, firstEdge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (firstStart : firstEdge.start = 0) (firstStop : firstEdge.stop = 1)
    (secondStart : secondEdge.start = 0) (secondStop : secondEdge.stop = 1)
    (factor : Pair Rational parameter) (factorNonzero : factor ≠ 0)
    (multiple : ∀ time, Path.value secondEdge parameter time = factor * Path.value firstEdge parameter time)
    (oriented : 0 < start.re * finish.im - start.im * finish.re) :
    second.traversal.turn = first.traversal.turn := by
  let targetStart : Canonical := ⟨factor.re * start.re - parameter * factor.im * start.im,
    factor.re * start.im + factor.im * start.re⟩
  let targetFinish : Canonical := ⟨factor.re * finish.re - parameter * factor.im * finish.im,
    factor.re * finish.im + factor.im * finish.re⟩
  have targetReal (time : Rational) : secondEdge.realPart.eval time =
      targetStart.re + time * (targetFinish.re - targetStart.re) := by
    have actual := congrArg (fun value : Pair Rational parameter => value.re) (multiple time)
    change secondEdge.realPart.eval time =
      factor.re * firstEdge.realPart.eval time - parameter * factor.im * firstEdge.imagPart.eval time at actual
    rewrite [real time, imaginary time] at actual
    exact actual.trans (by dsimp only [targetStart, targetFinish]; ring1)
  have targetImaginary (time : Rational) : secondEdge.imagPart.eval time =
      targetStart.im + time * (targetFinish.im - targetStart.im) := by
    have actual := congrArg (fun value : Pair Rational parameter => value.im) (multiple time)
    change secondEdge.imagPart.eval time =
      factor.re * firstEdge.imagPart.eval time + factor.im * firstEdge.realPart.eval time at actual
    rewrite [real time, imaginary time] at actual
    exact actual.trans (by dsimp only [targetStart, targetFinish]; ring1)
  have determinant : targetStart.re * targetFinish.im - targetStart.im * targetFinish.re =
      factor.norm * (start.re * finish.im - start.im * finish.re) := by
    dsimp only [targetStart, targetFinish, Pair.norm]
    ring1
  have targetOriented : 0 < targetStart.re * targetFinish.im - targetStart.im * targetFinish.re :=
    (Arithmetic.mul_pos_direct (Pair.norm_pos first.traversal.positive factor factorNonzero) oriented).trans_eq
      determinant.symm
  have interval : first.interval = second.interval :=
    (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨(first.start_eq.trans firstStart).trans (second.start_eq.trans secondStart).symm,
        (first.stop_eq.trans firstStop).trans (second.stop_eq.trans secondStop).symm⟩
  have directions := relative_direction_of_multiply first second factor factorNonzero 1 1
    (by decide) (by decide) (by rewrite [← interval, multiple]; apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1)
    (by rewrite [← interval, multiple]; apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1)
  have source := turn_of_affine firstEdge start finish real imaginary firstStart firstStop first oriented
  have target := turn_of_affine secondEdge targetStart targetFinish targetReal targetImaginary
    secondStart secondStop second targetOriented
  exact target.trans ((congrArg (Lifted.positiveTurn first.traversal.positive) directions).trans source.symm)

/-- Two independently scanned affine half-plane paths retain the same complete turn under actual ray negation.

Actual coordinate formulas and the original opposite value relation
retain both path owners, covers and endpoint caches. Positive or negative
whole-path sector geometry determines noncollinear lifts; actual coordinate
products derive zero in the collinear case, including constant and axis paths.
-/
theorem turn_eq_of_opposite_affine {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (start finish : Canonical)
    (real : ∀ time, firstEdge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, firstEdge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (firstStart : firstEdge.start = 0) (firstStop : firstEdge.stop = 1)
    (secondStart : secondEdge.start = 0) (secondStop : secondEdge.stop = 1)
    (opposite : ∀ time, Path.value secondEdge parameter time = -Path.value firstEdge parameter time)
    (firstAxis secondAxis : Bool) (firstProducts : CoordinateProducts first firstAxis)
    (secondProducts : CoordinateProducts second secondAxis) :
    second.traversal.turn = first.traversal.turn := by
  let negativeStart := -start
  let negativeFinish := -finish
  have targetReal (time : Rational) : secondEdge.realPart.eval time =
      negativeStart.re + time * (negativeFinish.re - negativeStart.re) := by
    have actual := congrArg (fun value : Pair Rational parameter => value.re) (opposite time)
    change secondEdge.realPart.eval time = -firstEdge.realPart.eval time at actual
    rewrite [real time] at actual
    exact actual.trans (by change -(start.re + time * (finish.re - start.re)) =
      -start.re + time * (-finish.re - -start.re); ring1)
  have targetImaginary (time : Rational) : secondEdge.imagPart.eval time =
      negativeStart.im + time * (negativeFinish.im - negativeStart.im) := by
    have actual := congrArg (fun value : Pair Rational parameter => value.im) (opposite time)
    change secondEdge.imagPart.eval time = -firstEdge.imagPart.eval time at actual
    rewrite [imaginary time] at actual
    exact actual.trans (by change -(start.im + time * (finish.im - start.im)) =
      -start.im + time * (-finish.im - -start.im); ring1)
  have interval_eq : first.interval = second.interval :=
    (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨(first.start_eq.trans firstStart).trans (second.start_eq.trans secondStart).symm,
        (first.stop_eq.trans firstStop).trans (second.stop_eq.trans secondStop).symm⟩
  have scale_eq (value : Pair Rational parameter) : -value = Pair.scale (-1) value := by
    apply Pair.ext <;> change -_ = (-1 : Rational) * _ <;> ring1
  have directions := first.directions_eq_of_negative_scale second interval_eq (fun _ => -1)
    (fun _ _ => by decide) (fun time _ => (opposite time).trans (scale_eq _))
  have forward : Direction.multiply first.traversal.positive second.traversal.initial.direction.conjugate
      second.traversal.terminal.direction =
        Direction.multiply first.traversal.positive first.traversal.initial.direction.conjugate
          first.traversal.terminal.direction := by
    rewrite [directions.1, directions.2]
    exact opposite_relative _ _ _
  have backward : Direction.multiply first.traversal.positive second.traversal.terminal.direction.conjugate
      second.traversal.initial.direction =
        Direction.multiply first.traversal.positive first.traversal.terminal.direction.conjugate
          first.traversal.initial.direction := by
    rewrite [directions.1, directions.2]
    exact opposite_relative _ _ _
  have determinant : negativeStart.re * negativeFinish.im - negativeStart.im * negativeFinish.re =
      start.re * finish.im - start.im * finish.re := by
    change (-start.re) * (-finish.im) - (-start.im) * (-finish.re) = _
    ring1
  rcases lt_trichotomy (start.re * finish.im - start.im * finish.re) 0 with negative | zero | positive
  · have sourceTurn := turn_of_affine_negative firstEdge start finish real imaginary
        firstStart firstStop first negative
    have targetTurn := turn_of_affine_negative secondEdge negativeStart negativeFinish targetReal targetImaginary
      secondStart secondStop second (determinant.trans_lt negative)
    exact targetTurn.trans ((congrArg (fun direction =>
      (Lifted.positiveTurn first.traversal.positive direction).inverse) backward).trans sourceTurn.symm)
  · have sourceZero := affine_collinear_turn_zero firstEdge start finish real imaginary firstStart firstStop
      first firstAxis firstProducts zero
    have targetZero := affine_collinear_turn_zero secondEdge negativeStart negativeFinish targetReal targetImaginary
      secondStart secondStop second secondAxis secondProducts (determinant.trans zero)
    exact targetZero.trans sourceZero.symm
  · have sourceTurn := turn_of_affine firstEdge start finish real imaginary firstStart firstStop first positive
    have targetTurn := turn_of_affine secondEdge negativeStart negativeFinish targetReal targetImaginary
      secondStart secondStop second (positive.trans_eq determinant.symm)
    exact targetTurn.trans ((congrArg (Lifted.positiveTurn first.traversal.positive) forward).trans sourceTurn.symm)

/-- Two independently scanned affine connectors have inverse full turns under actual reversed ray negation.

Both retained covers and their original endpoint normalization banks remain
unchanged. True affine formulas derive opposite sector orientations and their
cut corrections; whole-coordinate products derive the collinear zero case.
-/
theorem turn_eq_inverse_of_opposite_affine {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (start finish : Canonical)
    (real : ∀ time, firstEdge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, firstEdge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (firstStart : firstEdge.start = 0) (firstStop : firstEdge.stop = 1)
    (secondStart : secondEdge.start = 0) (secondStop : secondEdge.stop = 1)
    (opposite : ∀ time, Path.value secondEdge parameter time = -Path.value firstEdge parameter (1 - time))
    (firstAxis secondAxis : Bool) (firstProducts : CoordinateProducts first firstAxis)
    (secondProducts : CoordinateProducts second secondAxis) :
    second.traversal.turn = first.traversal.turn.inverse := by
  let negativeStart := -finish
  let negativeFinish := -start
  have targetReal (time : Rational) : secondEdge.realPart.eval time =
      negativeStart.re + time * (negativeFinish.re - negativeStart.re) := by
    have actual := congrArg (fun value : Pair Rational parameter => value.re) (opposite time)
    change secondEdge.realPart.eval time = -firstEdge.realPart.eval (1 - time) at actual
    rewrite [real (1 - time)] at actual
    exact actual.trans (by change -(start.re + (1 - time) * (finish.re - start.re)) =
      -finish.re + time * (-start.re - -finish.re); ring1)
  have targetImaginary (time : Rational) : secondEdge.imagPart.eval time =
      negativeStart.im + time * (negativeFinish.im - negativeStart.im) := by
    have actual := congrArg (fun value : Pair Rational parameter => value.im) (opposite time)
    change secondEdge.imagPart.eval time = -firstEdge.imagPart.eval (1 - time) at actual
    rewrite [imaginary (1 - time)] at actual
    exact actual.trans (by change -(start.im + (1 - time) * (finish.im - start.im)) =
      -finish.im + time * (-start.im - -finish.im); ring1)
  have firstLower := first.start_eq.trans firstStart
  have firstUpper := first.stop_eq.trans firstStop
  have secondLower := second.start_eq.trans secondStart
  have secondUpper := second.stop_eq.trans secondStop
  have scale_eq (value : Pair Rational parameter) : -value = Pair.scale (-1) value := by
    apply Pair.ext <;> change -_ = (-1 : Rational) * _ <;> ring1
  have initial : second.traversal.initial.direction = first.traversal.terminal.direction.opposite := by
    apply Sample.direction_eq_of_negative_scale first.traversal.terminal second.traversal.initial (-1) (by decide)
    rewrite [secondLower, firstUpper, opposite 0, show (1 : Rational) - 0 = 1 by decide]
    exact scale_eq _
  have terminal : second.traversal.terminal.direction = first.traversal.initial.direction.opposite := by
    apply Sample.direction_eq_of_negative_scale first.traversal.initial second.traversal.terminal (-1) (by decide)
    rewrite [secondUpper, firstLower, opposite 1, show (1 : Rational) - 1 = 0 by decide]
    exact scale_eq _
  have forward : Direction.multiply first.traversal.positive second.traversal.initial.direction.conjugate
      second.traversal.terminal.direction =
        Direction.multiply first.traversal.positive first.traversal.terminal.direction.conjugate
          first.traversal.initial.direction := by
    rewrite [initial, terminal]
    exact opposite_relative _ _ _
  have backward : Direction.multiply first.traversal.positive second.traversal.terminal.direction.conjugate
      second.traversal.initial.direction =
        Direction.multiply first.traversal.positive first.traversal.initial.direction.conjugate
          first.traversal.terminal.direction := by
    rewrite [initial, terminal]
    exact opposite_relative _ _ _
  have determinant : negativeStart.re * negativeFinish.im - negativeStart.im * negativeFinish.re =
      -(start.re * finish.im - start.im * finish.re) := by
    change (-finish.re) * (-start.im) - (-finish.im) * (-start.re) = _
    ring1
  rcases lt_trichotomy (start.re * finish.im - start.im * finish.re) 0 with negative | zero | positive
  · have sourceTurn := turn_of_affine_negative firstEdge start finish real imaginary
        firstStart firstStop first negative
    have oppositePositive := Arithmetic.neg_lt_neg_direct negative
    rewrite [show -(0 : Rational) = 0 by decide] at oppositePositive
    have targetTurn := turn_of_affine secondEdge negativeStart negativeFinish targetReal targetImaginary
      secondStart secondStop second (oppositePositive.trans_eq determinant.symm)
    have inverse := congrArg Lifted.inverse sourceTurn
    rewrite [Lifted.inverse_inverse] at inverse
    exact targetTurn.trans ((congrArg (Lifted.positiveTurn first.traversal.positive) forward).trans inverse.symm)
  · have sourceZero := affine_collinear_turn_zero firstEdge start finish real imaginary firstStart firstStop
      first firstAxis firstProducts zero
    have targetCollinear : negativeStart.re * negativeFinish.im - negativeStart.im * negativeFinish.re = 0 :=
      determinant.trans ((congrArg (fun value : Rational => -value) zero).trans (by decide))
    have targetZero := affine_collinear_turn_zero secondEdge negativeStart negativeFinish targetReal targetImaginary
      secondStart secondStop second secondAxis secondProducts targetCollinear
    exact targetZero.trans ((congrArg Lifted.inverse sourceZero).trans (Lifted.inverse_zero _)).symm
  · have sourceTurn := turn_of_affine firstEdge start finish real imaginary firstStart firstStop first positive
    have oppositeNegative := Arithmetic.neg_lt_neg_direct positive
    rewrite [show -(0 : Rational) = 0 by decide] at oppositeNegative
    have targetTurn := turn_of_affine_negative secondEdge negativeStart negativeFinish targetReal targetImaginary
      secondStart secondStop second (determinant.trans_lt oppositeNegative)
    exact targetTurn.trans ((congrArg (fun direction =>
      (Lifted.positiveTurn first.traversal.positive direction).inverse) backward).trans
        (congrArg Lifted.inverse sourceTurn).symm)

/-- Construct independent original-path winding comparison for a noncollinear affine coordinate segment.

The original endpoint determinant constructs constant cofactors and positive
whole-path clearance. The finite scanner constructs its actual resolution;
no candidate winding or crossing count is supplied.
-/
@[expose] def ofSegment (positive : 0 < parameter) (start finish : Canonical)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    Comparison (Gaussian.Path.Segment.segment coordinatePolynomial start finish) parameter :=
  let edge := Gaussian.Path.Segment.segment coordinatePolynomial start finish
  let clearance := Gaussian.Path.Segment.coordinate_clearance start finish noncollinear ⟨0, 1, by decide⟩
  ofClearance edge positive (by change (0 : Rational) < 1; decide) clearance

/-- Adopt an actual retained affine edge and derive its whole-path comparison from its true endpoint determinant.

The original edge and both supplied endpoint values are consumed unchanged.
The same constant-cofactor clearance construction supplies the finite scan;
only the provenance equation is erased. The original segment factory is
not replayed by this adopter.
-/
def ofSegmentEdge (positive : 0 < parameter) (edge : PolynomialEdge) (start finish : Canonical)
    (original : edge = Gaussian.Path.Segment.segment coordinatePolynomial start finish)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) : Comparison edge parameter :=
  have first : edge.start = 0 := (congrArg PolynomialEdge.start original).trans
    (Gaussian.Path.Segment.coordinate_parameters start finish).1
  have last : edge.stop = 1 := (congrArg PolynomialEdge.stop original).trans
    (Gaussian.Path.Segment.coordinate_parameters start finish).2
  have proper : edge.start < edge.stop := by rewrite [first, last]; decide
  let retained := Gaussian.Path.Segment.coordinate_clearance start finish noncollinear ⟨0, 1, by decide⟩
  let clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart
      ⟨edge.start, edge.stop, proper.le⟩ := by
    refine ⟨retained.bound, retained.positive, ?_⟩
    intro time inside
    have unitInside : (⟨0, 1, by decide⟩ : Interval.Bounds).Contains time := by
      change edge.start ≤ time ∧ time ≤ edge.stop at inside
      rewrite [first, last] at inside
      exact inside
    have paid := retained.lower time unitInside
    exact paid.trans_eq (congrArg
      (fun path : PolynomialEdge => path.realPart.eval time ^ 2 + path.imagPart.eval time ^ 2) original).symm
  scan edge positive proper clearance

/-- The actual affine coordinate pair is read from its original two retained evaluation laws. -/
theorem segment_value (start finish : Canonical) (time : Rational) :
    Path.value (Gaussian.Path.Segment.segment coordinatePolynomial start finish) parameter time =
      ⟨start.re + time * (finish.re - start.re), start.im + time * (finish.im - start.im)⟩ :=
  congrArg₂ (fun real imaginary : Rational => (⟨real, imaginary⟩ : Pair Rational parameter))
    (Gaussian.Path.Segment.coordinate_real start finish time)
    (Gaussian.Path.Segment.coordinate_imaginary start finish time)

/-- A retained original affine segment's actual endpoint samples read its original conjugate endpoint product.

Both original samples, their positive normalization lengths and the actual
coordinate-polynomial endpoints determine the normalized relative direction.
No signed turn, crossing count or replacement scan is supplied.
-/
theorem relative_direction_of_segment (start finish : Canonical)
    (comparison : Comparison (Gaussian.Path.Segment.segment coordinatePolynomial start finish) parameter)
    (nonzero : (⟨start.re, start.im⟩ : Pair Rational parameter).conjugate * ⟨finish.re, finish.im⟩ ≠ 0) :
    Direction.multiply comparison.traversal.positive comparison.traversal.initial.direction.conjugate
      comparison.traversal.terminal.direction =
      Direction.ofPair ((⟨start.re, start.im⟩ : Pair Rational parameter).conjugate * ⟨finish.re, finish.im⟩)
        nonzero := by
  let edge := Gaussian.Path.Segment.segment coordinatePolynomial start finish
  have initialTime : comparison.interval.lower = 0 :=
    comparison.start_eq.trans (Gaussian.Path.Segment.coordinate_parameters start finish).1
  have terminalTime : comparison.interval.upper = 1 :=
    comparison.stop_eq.trans (Gaussian.Path.Segment.coordinate_parameters start finish).2
  have atZero : (⟨start.re + 0 * (finish.re - start.re),
      start.im + 0 * (finish.im - start.im)⟩ : Pair Rational parameter) = ⟨start.re, start.im⟩ := by
    apply Pair.ext <;> ring1
  have atOne : (⟨start.re + 1 * (finish.re - start.re),
      start.im + 1 * (finish.im - start.im)⟩ : Pair Rational parameter) = ⟨finish.re, finish.im⟩ := by
    apply Pair.ext <;> ring1
  have initial : Path.value edge parameter comparison.interval.lower = ⟨start.re, start.im⟩ :=
    (congrArg (Path.value edge parameter) initialTime).trans ((segment_value start finish 0).trans atZero)
  have terminal : Path.value edge parameter comparison.interval.upper = ⟨finish.re, finish.im⟩ :=
    (congrArg (Path.value edge parameter) terminalTime).trans ((segment_value start finish 1).trans atOne)
  have product := congrArg₂ (fun left right : Pair Rational parameter => left.conjugate * right) initial terminal
  have actualNonzero : (Path.value edge parameter comparison.interval.lower).conjugate *
      Path.value edge parameter comparison.interval.upper ≠ 0 := by
    intro zero
    exact nonzero (product.symm.trans zero)
  have retained := comparison.traversal.initial.relative_direction comparison.traversal.terminal
    comparison.traversal.positive actualNonzero
  exact retained.trans (Direction.ext (congrArg Direction.normalizedPair product))

/-- The original segment constructor retains the original unit parameter interval exactly. -/
theorem ofSegment_interval (positive : 0 < parameter) (start finish : Canonical)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    (ofSegment positive start finish noncollinear).interval = ⟨0, 1, by decide⟩ := rfl

/-- A retained comparison of a positively oriented original segment has the canonical positive endpoint turn. -/
theorem turn_of_segment (start finish : Canonical)
    (comparison : Comparison (Gaussian.Path.Segment.segment coordinatePolynomial start finish) parameter)
    (oriented : 0 < start.re * finish.im - start.im * finish.re) :
    comparison.traversal.turn = Lifted.positiveTurn comparison.traversal.positive
      (Direction.multiply comparison.traversal.positive comparison.traversal.initial.direction.conjugate
        comparison.traversal.terminal.direction) := by
  have start_eq : comparison.interval.lower = 0 := comparison.start_eq
  have stop_eq : comparison.interval.upper = 1 := comparison.stop_eq
  apply comparison.traversal.turn_of_sector
  · rewrite [start_eq, stop_eq]
    decide
  · intro firstTime lastTime first last firstInside lastInside ordered
    change comparison.interval.lower ≤ firstTime ∧ firstTime ≤ comparison.interval.upper at firstInside
    change comparison.interval.lower ≤ lastTime ∧ lastTime ≤ comparison.interval.upper at lastInside
    rewrite [start_eq, stop_eq] at firstInside lastInside
    exact segment_sector _ start finish (Gaussian.Path.Segment.coordinate_real start finish)
      (Gaussian.Path.Segment.coordinate_imaginary start finish) oriented comparison.traversal.initial start_eq
      first last firstInside lastInside ordered

/-- Two independent noncollinear affine scans retain full turn and raw index under positive endpoint rescaling.

The actual endpoint pairs retain their original positive scale factors.
Their genuine nonzero determinant derives the same strict sector sign on
both whole segments. The two supplied covers and normalized endpoint
samples determine the signed lifts, including the cut and axis cases;
no turn or crossing equality is an input.
-/
theorem readings_eq_of_affine_endpoint_scale {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (start finish targetStart targetFinish : Canonical)
    (real : ∀ time, firstEdge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, firstEdge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (targetReal : ∀ time, secondEdge.realPart.eval time = targetStart.re + time * (targetFinish.re - targetStart.re))
    (targetImaginary : ∀ time, secondEdge.imagPart.eval time =
      targetStart.im + time * (targetFinish.im - targetStart.im))
    (firstStart : firstEdge.start = 0) (firstStop : firstEdge.stop = 1)
    (secondStart : secondEdge.start = 0) (secondStop : secondEdge.stop = 1)
    (initialFactor terminalFactor : Rational) (initialPositive : 0 < initialFactor)
    (terminalPositive : 0 < terminalFactor)
    (initial : (⟨targetStart.re, targetStart.im⟩ : Pair Rational parameter) =
      Pair.scale initialFactor ⟨start.re, start.im⟩)
    (terminal : (⟨targetFinish.re, targetFinish.im⟩ : Pair Rational parameter) =
      Pair.scale terminalFactor ⟨finish.re, finish.im⟩)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    second.traversal.turn = first.traversal.turn ∧ secondEdge.doubledWinding = firstEdge.doubledWinding := by
  have sourceInitial : Path.value firstEdge parameter first.interval.lower =
      (⟨start.re, start.im⟩ : Pair Rational parameter) := by
    apply Pair.ext
    · change firstEdge.realPart.eval first.interval.lower = start.re
      rewrite [first.start_eq, firstStart, real 0]
      ring1
    · change firstEdge.imagPart.eval first.interval.lower = start.im
      rewrite [first.start_eq, firstStart, imaginary 0]
      ring1
  have sourceTerminal : Path.value firstEdge parameter first.interval.upper =
      (⟨finish.re, finish.im⟩ : Pair Rational parameter) := by
    apply Pair.ext
    · change firstEdge.realPart.eval first.interval.upper = finish.re
      rewrite [first.stop_eq, firstStop, real 1]
      ring1
    · change firstEdge.imagPart.eval first.interval.upper = finish.im
      rewrite [first.stop_eq, firstStop, imaginary 1]
      ring1
  have targetInitial : Path.value secondEdge parameter second.interval.lower =
      (⟨targetStart.re, targetStart.im⟩ : Pair Rational parameter) := by
    apply Pair.ext
    · change secondEdge.realPart.eval second.interval.lower = targetStart.re
      rewrite [second.start_eq, secondStart, targetReal 0]
      ring1
    · change secondEdge.imagPart.eval second.interval.lower = targetStart.im
      rewrite [second.start_eq, secondStart, targetImaginary 0]
      ring1
  have targetTerminal : Path.value secondEdge parameter second.interval.upper =
      (⟨targetFinish.re, targetFinish.im⟩ : Pair Rational parameter) := by
    apply Pair.ext
    · change secondEdge.realPart.eval second.interval.upper = targetFinish.re
      rewrite [second.stop_eq, secondStop, targetReal 1]
      ring1
    · change secondEdge.imagPart.eval second.interval.upper = targetFinish.im
      rewrite [second.stop_eq, secondStop, targetImaginary 1]
      ring1
  have initialDirection := Sample.direction_eq_of_positive_scale first.traversal.initial second.traversal.initial
    initialFactor initialPositive (targetInitial.trans (initial.trans
      (congrArg (Pair.scale initialFactor) sourceInitial).symm))
  have terminalDirection := Sample.direction_eq_of_positive_scale first.traversal.terminal second.traversal.terminal
    terminalFactor terminalPositive (targetTerminal.trans (terminal.trans
      (congrArg (Pair.scale terminalFactor) sourceTerminal).symm))
  have firstReal := congrArg (fun value : Pair Rational parameter => value.re) initial
  have firstImaginary := congrArg (fun value : Pair Rational parameter => value.im) initial
  have lastReal := congrArg (fun value : Pair Rational parameter => value.re) terminal
  have lastImaginary := congrArg (fun value : Pair Rational parameter => value.im) terminal
  change targetStart.re = initialFactor * start.re at firstReal
  change targetStart.im = initialFactor * start.im at firstImaginary
  change targetFinish.re = terminalFactor * finish.re at lastReal
  change targetFinish.im = terminalFactor * finish.im at lastImaginary
  have determinant : targetStart.re * targetFinish.im - targetStart.im * targetFinish.re =
      (initialFactor * terminalFactor) * (start.re * finish.im - start.im * finish.re) := by
    rewrite [firstReal, firstImaginary, lastReal, lastImaginary]
    ring1
  have factorPositive := Arithmetic.mul_pos_direct initialPositive terminalPositive
  have same : second.traversal.turn = first.traversal.turn := by
    rcases lt_trichotomy (start.re * finish.im - start.im * finish.re) 0 with negative | zero | positive
    · have targetNegative : targetStart.re * targetFinish.im - targetStart.im * targetFinish.re < 0 :=
        determinant.trans_lt (Arithmetic.mul_neg_of_pos_of_neg_direct factorPositive negative)
      have sourceTurn := turn_of_affine_negative firstEdge start finish real imaginary
        firstStart firstStop first negative
      have targetTurn := turn_of_affine_negative secondEdge targetStart targetFinish targetReal targetImaginary
        secondStart secondStop second targetNegative
      rewrite [initialDirection, terminalDirection] at targetTurn
      exact targetTurn.trans sourceTurn.symm
    · exact False.elim (noncollinear zero)
    · have targetPositive : 0 < targetStart.re * targetFinish.im - targetStart.im * targetFinish.re :=
        (Arithmetic.mul_pos_direct factorPositive positive).trans_eq determinant.symm
      have sourceTurn := turn_of_affine firstEdge start finish real imaginary
        firstStart firstStop first positive
      have targetTurn := turn_of_affine secondEdge targetStart targetFinish targetReal targetImaginary
        secondStart secondStop second targetPositive
      rewrite [initialDirection, terminalDirection] at targetTurn
      exact targetTurn.trans sourceTurn.symm
  constructor
  · exact same
  · have initialPhase := second.traversal.initial.quarterPhase_eq_of_direction_eq
      first.traversal.initial initialDirection
    have terminalPhase := second.traversal.terminal.quarterPhase_eq_of_direction_eq
      first.traversal.terminal terminalDirection
    rewrite [first.start_eq, second.start_eq] at initialPhase
    rewrite [first.stop_eq, second.stop_eq] at terminalPhase
    have retained := second.raw_eq_final_winding
    rewrite [initialPhase, terminalPhase, initialDirection, same] at retained
    exact retained.trans first.raw_eq_final_winding.symm

/-- Two actual affine scans retain their full lift and cut corrections under positive endpoint similarity.

A fixed nonzero quadratic factor and two independently positive endpoint
scales preserve the strict sector of the entire affine interpolation.
Both original covers and endpoint samples remain the operands; the raw
formula keeps their own endpoint phases and factor-four normalization.
-/
theorem readings_eq_of_affine_endpoint_similarity {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (start finish targetStart targetFinish : Canonical)
    (real : ∀ time, firstEdge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, firstEdge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (targetReal : ∀ time, secondEdge.realPart.eval time = targetStart.re + time * (targetFinish.re - targetStart.re))
    (targetImaginary : ∀ time, secondEdge.imagPart.eval time =
      targetStart.im + time * (targetFinish.im - targetStart.im))
    (firstStart : firstEdge.start = 0) (firstStop : firstEdge.stop = 1)
    (secondStart : secondEdge.start = 0) (secondStop : secondEdge.stop = 1)
    (factor : Pair Rational parameter) (factorNonzero : factor ≠ 0)
    (initialFactor terminalFactor : Rational) (initialPositive : 0 < initialFactor)
    (terminalPositive : 0 < terminalFactor)
    (initial : (⟨targetStart.re, targetStart.im⟩ : Pair Rational parameter) =
      Pair.scale initialFactor (factor * ⟨start.re, start.im⟩))
    (terminal : (⟨targetFinish.re, targetFinish.im⟩ : Pair Rational parameter) =
      Pair.scale terminalFactor (factor * ⟨finish.re, finish.im⟩))
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    second.traversal.turn = first.traversal.turn ∧
      second.traversal.crossings - first.traversal.crossings =
        Direction.branchCarry second.traversal.initial.direction second.traversal.terminal.direction -
          Direction.branchCarry first.traversal.initial.direction first.traversal.terminal.direction ∧
      secondEdge.doubledWinding = firstEdge.doubledWinding +
        (quarterPhase secondEdge secondEdge.stop - quarterPhase secondEdge secondEdge.start) -
        (quarterPhase firstEdge firstEdge.stop - quarterPhase firstEdge firstEdge.start) +
        4 * (Direction.branchCarry second.traversal.initial.direction second.traversal.terminal.direction -
          Direction.branchCarry first.traversal.initial.direction first.traversal.terminal.direction) := by
  have sourceInitial : Path.value firstEdge parameter first.interval.lower =
      (⟨start.re, start.im⟩ : Pair Rational parameter) := by
    apply Pair.ext
    · change firstEdge.realPart.eval _ = _
      rewrite [first.start_eq, firstStart, real 0]
      ring1
    · change firstEdge.imagPart.eval _ = _
      rewrite [first.start_eq, firstStart, imaginary 0]
      ring1
  have sourceTerminal : Path.value firstEdge parameter first.interval.upper =
      (⟨finish.re, finish.im⟩ : Pair Rational parameter) := by
    apply Pair.ext
    · change firstEdge.realPart.eval _ = _
      rewrite [first.stop_eq, firstStop, real 1]
      ring1
    · change firstEdge.imagPart.eval _ = _
      rewrite [first.stop_eq, firstStop, imaginary 1]
      ring1
  have imageInitial : Path.value secondEdge parameter second.interval.lower =
      (⟨targetStart.re, targetStart.im⟩ : Pair Rational parameter) := by
    apply Pair.ext
    · change secondEdge.realPart.eval _ = _
      rewrite [second.start_eq, secondStart, targetReal 0]
      ring1
    · change secondEdge.imagPart.eval _ = _
      rewrite [second.start_eq, secondStart, targetImaginary 0]
      ring1
  have imageTerminal : Path.value secondEdge parameter second.interval.upper =
      (⟨targetFinish.re, targetFinish.im⟩ : Pair Rational parameter) := by
    apply Pair.ext
    · change secondEdge.realPart.eval _ = _
      rewrite [second.stop_eq, secondStop, targetReal 1]
      ring1
    · change secondEdge.imagPart.eval _ = _
      rewrite [second.stop_eq, secondStop, targetImaginary 1]
      ring1
  have directions := relative_direction_of_multiply first second factor factorNonzero
    initialFactor terminalFactor initialPositive terminalPositive
    (imageInitial.trans (initial.trans (congrArg (fun value => Pair.scale initialFactor (factor * value))
      sourceInitial).symm))
    (imageTerminal.trans (terminal.trans (congrArg (fun value => Pair.scale terminalFactor (factor * value))
      sourceTerminal).symm))
  have initialReal := congrArg (fun value : Pair Rational parameter => value.re) initial
  have initialImaginary := congrArg (fun value : Pair Rational parameter => value.im) initial
  have terminalReal := congrArg (fun value : Pair Rational parameter => value.re) terminal
  have terminalImaginary := congrArg (fun value : Pair Rational parameter => value.im) terminal
  have determinant : targetStart.re * targetFinish.im - targetStart.im * targetFinish.re =
      ((initialFactor * terminalFactor) * factor.norm) * (start.re * finish.im - start.im * finish.re) := by
    change targetStart.re = initialFactor * (factor.re * start.re - parameter * factor.im * start.im)
      at initialReal
    change targetStart.im = initialFactor * (factor.re * start.im + factor.im * start.re) at initialImaginary
    change targetFinish.re = terminalFactor * (factor.re * finish.re - parameter * factor.im * finish.im)
      at terminalReal
    change targetFinish.im = terminalFactor * (factor.re * finish.im + factor.im * finish.re) at terminalImaginary
    rewrite [initialReal, initialImaginary, terminalReal, terminalImaginary]
    dsimp only [Pair.norm]
    ring1
  have positive := Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct initialPositive terminalPositive)
    (Pair.norm_pos first.traversal.positive factor factorNonzero)
  have turn : second.traversal.turn = first.traversal.turn := by
    rcases lt_trichotomy (start.re * finish.im - start.im * finish.re) 0 with negative | zero | oriented
    · have targetNegative := determinant.trans_lt (Arithmetic.mul_neg_of_pos_of_neg_direct positive negative)
      have sourceTurn := turn_of_affine_negative firstEdge start finish real imaginary
        firstStart firstStop first negative
      have targetTurn := turn_of_affine_negative secondEdge targetStart targetFinish targetReal targetImaginary
        secondStart secondStop second targetNegative
      have inverse (left right : Direction parameter) :
          Direction.multiply first.traversal.positive
            (Direction.multiply first.traversal.positive left.conjugate right)
            (Direction.multiply first.traversal.positive right.conjugate left) = Direction.one := by
        rewrite [Direction.multiply_assoc, ← Direction.multiply_assoc first.traversal.positive right,
          Direction.multiply_conjugate, Direction.one_multiply, Direction.conjugate_multiply]
        rfl
      have targetInverse := inverse second.traversal.initial.direction second.traversal.terminal.direction
      have sourceInverse := inverse first.traversal.initial.direction first.traversal.terminal.direction
      rewrite [directions] at targetInverse
      have reverse := Direction.multiply_left_cancel first.traversal.positive
        (Direction.multiply first.traversal.positive first.traversal.initial.direction.conjugate
          first.traversal.terminal.direction)
        (Direction.multiply first.traversal.positive second.traversal.terminal.direction.conjugate
          second.traversal.initial.direction)
        (Direction.multiply first.traversal.positive first.traversal.terminal.direction.conjugate
          first.traversal.initial.direction) (targetInverse.trans sourceInverse.symm)
      exact targetTurn.trans ((congrArg (fun direction =>
        (Lifted.positiveTurn first.traversal.positive direction).inverse) reverse).trans sourceTurn.symm)
    · exact False.elim (noncollinear zero)
    · have targetPositive := (Arithmetic.mul_pos_direct positive oriented).trans_eq determinant.symm
      have sourceTurn := turn_of_affine firstEdge start finish real imaginary firstStart firstStop first oriented
      have targetTurn := turn_of_affine secondEdge targetStart targetFinish targetReal targetImaginary
        secondStart secondStop second targetPositive
      exact targetTurn.trans ((congrArg (Lifted.positiveTurn first.traversal.positive) directions).trans
        sourceTurn.symm)
  have counted : second.traversal.crossings - first.traversal.crossings =
      Direction.branchCarry second.traversal.initial.direction second.traversal.terminal.direction -
        Direction.branchCarry first.traversal.initial.direction first.traversal.terminal.direction := by
    have before := first.crossings_eq_winding_add_cut
    have after := second.crossings_eq_winding_add_cut
    rewrite [turn] at after
    omega0
  refine ⟨turn, counted, ?_⟩
  rewrite [second.raw_eq, first.raw_eq, ← counted]
  ring1

/-- Construct the original segment scan from a genuine selected-coordinate squared floor.

The original endpoint owners and coordinate polynomial are unchanged.
The supplied positive floor and same-sign endpoint product prove actual
whole-segment clearance, including collinear endpoints. The existing finite
scanner then constructs its own comparison without a prescribed turn.
The supplied original edge remains the runtime input; its actual segment
provenance is consumed only by the erased coordinate and endpoint proofs.
-/
@[expose] def ofSegmentPivot (positive : 0 < parameter) (edge : PolynomialEdge) (start finish : Canonical)
    (original : edge = Gaussian.Path.Segment.segment coordinatePolynomial start finish)
    (imaginary : Bool) (floor : Rational) (floorPositive : 0 < floor)
    (initial : floor ≤ (if imaginary then start.im else start.re) ^ 2)
    (terminal : floor ≤ (if imaginary then finish.im else finish.re) ^ 2)
    (sameSign : 0 ≤ (if imaginary then start.im else start.re) *
      (if imaginary then finish.im else finish.re)) :
    Comparison edge parameter :=
  have first := (congrArg PolynomialEdge.start original).trans
    (Gaussian.Path.Segment.coordinate_parameters start finish).1
  have last := (congrArg PolynomialEdge.stop original).trans
    (Gaussian.Path.Segment.coordinate_parameters start finish).2
  have proper : edge.start < edge.stop := by rewrite [first, last]; decide
  let clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart
      ⟨edge.start, edge.stop, proper.le⟩ := by
    refine ⟨floor, floorPositive, ?_⟩
    intro time inside
    have actualInside : (⟨0, 1, by decide⟩ : Interval.Bounds).Contains time := by
      change edge.start ≤ time ∧ time ≤ edge.stop at inside
      rewrite [first, last] at inside
      exact inside
    have actual := (Gaussian.Path.Segment.coordinate_pivot_clearance start finish imaginary floor
      floorPositive initial terminal sameSign).lower time actualInside
    exact actual.trans_eq (congrArg
      (fun path : PolynomialEdge => path.realPart.eval time ^ 2 + path.imagPart.eval time ^ 2) original).symm
  scan edge positive proper clearance

/-- The selected-coordinate segment constructor retains the original unit parameter interval. -/
theorem ofSegmentPivot_interval (positive : 0 < parameter) (edge : PolynomialEdge) (start finish : Canonical)
    (original : edge = Gaussian.Path.Segment.segment coordinatePolynomial start finish)
    (imaginary : Bool) (floor : Rational) (floorPositive : 0 < floor)
    (initial : floor ≤ (if imaginary then start.im else start.re) ^ 2)
    (terminal : floor ≤ (if imaginary then finish.im else finish.re) ^ 2)
    (sameSign : 0 ≤ (if imaginary then start.im else start.re) *
      (if imaginary then finish.im else finish.re)) :
    (ofSegmentPivot positive edge start finish original imaginary floor floorPositive
      initial terminal sameSign).interval =
      ⟨0, 1, by decide⟩ := by
  have first := (congrArg PolynomialEdge.start original).trans
    (Gaussian.Path.Segment.coordinate_parameters start finish).1
  have last := (congrArg PolynomialEdge.stop original).trans
    (Gaussian.Path.Segment.coordinate_parameters start finish).2
  change (⟨edge.start, edge.stop, _⟩ : Interval.Bounds) = _
  exact (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr ⟨first, last⟩

/-- A supplied original segment comparison inherits genuine half-plane products from its actual endpoints.

The comparison keeps its independently retained cover and endpoint samples.
The true endpoint product and original affine coordinate formulas establish
semantic whole-interval evidence without invoking a strict-sign checker.
-/
theorem coordinate_products_of_segment (start finish : Canonical)
    (comparison : Comparison (Gaussian.Path.Segment.segment coordinatePolynomial start finish) parameter)
    (imaginary : Bool)
    (sameSign : 0 < (if imaginary then start.im else start.re) *
      (if imaginary then finish.im else finish.re)) : CoordinateProducts comparison imaginary := by
  intro time inside
  have first := comparison.start_eq
  have last := comparison.stop_eq
  change comparison.interval.lower = 0 at first
  change comparison.interval.upper = 1 at last
  have retainedInside : (⟨0, 1, by decide⟩ : Interval.Bounds).Contains time := by
    change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at inside
    rewrite [first, last] at inside
    exact inside
  have retained := Gaussian.Path.Segment.coordinate_product_pos start finish imaginary sameSign time retainedInside
  rewrite [first]
  cases imaginary with
  | false =>
      change 0 < start.re * (Gaussian.Path.Segment.segment coordinatePolynomial start finish).realPart.eval time
        at retained
      change 0 < (Gaussian.Path.Segment.segment coordinatePolynomial start finish).realPart.eval 0 *
        (Gaussian.Path.Segment.segment coordinatePolynomial start finish).realPart.eval time
      rewrite [Gaussian.Path.Segment.coordinate_real]
      simpa only [zero_mul, add_zero] using retained
  | true =>
      change 0 < start.im * (Gaussian.Path.Segment.segment coordinatePolynomial start finish).imagPart.eval time
        at retained
      change 0 < (Gaussian.Path.Segment.segment coordinatePolynomial start finish).imagPart.eval 0 *
        (Gaussian.Path.Segment.segment coordinatePolynomial start finish).imagPart.eval time
      rewrite [Gaussian.Path.Segment.coordinate_imaginary]
      simpa only [zero_mul, add_zero] using retained

/-- A genuine signed affine interval chain determines the original independent word traversal.

The actual path values and unit domains identify the same affine image.
Each original subinterval is proper and starts nonnegatively; the genuine
endpoint determinant derives all sector inequalities. The retained covers
then telescope their cut phases and full lifted turns, including axes.
-/
private theorem affine_chain {count : Nat} {wholeEdge : PolynomialEdge}
    (positive : 0 < parameter) (reversedPieces : Bool) (whole : Comparison wholeEdge parameter)
    (edges : Fin count → PolynomialEdge) (comparisons : ∀ index, Comparison (edges index) parameter)
    (intervals : Fin count → EndpointInterval)
    (chain : EndpointInterval.Chain (if reversedPieces then 1 else 0)
      (if reversedPieces then 0 else 1) (List.ofFn intervals))
    (first last : Pair Rational parameter)
    (oriented : 0 < first.re * last.im - first.im * last.re)
    (wholeUnit : wholeEdge.start = 0 ∧ wholeEdge.stop = 1)
    (pieceUnit : ∀ index, (edges index).start = 0 ∧ (edges index).stop = 1)
    (wholeValues : ∀ time, value wholeEdge parameter time =
      ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩)
    (pieceValues : ∀ index time, value (edges index) parameter time =
      ⟨first.re + ((intervals index).start + time * ((intervals index).finish - (intervals index).start)) *
          (last.re - first.re),
        first.im + ((intervals index).start + time * ((intervals index).finish - (intervals index).start)) *
          (last.im - first.im)⟩)
    (nonnegative : ∀ index, 0 ≤ (if reversedPieces then (intervals index).finish else (intervals index).start))
    (proper : ∀ index, if reversedPieces then (intervals index).finish < (intervals index).start
      else (intervals index).start < (intervals index).finish) :
    Lifted.sum positive (fun index => (comparisons index).traversal.turn)
      (List.ofFn (fun index : Fin count => index)) =
        (if reversedPieces then whole.traversal.turn.inverse else whole.traversal.turn) := by
  let position := fun scale : Rational =>
    (⟨first.re + scale * (last.re - first.re), first.im + scale * (last.im - first.im)⟩ : Pair Rational parameter)
  have wholeLower := whole.start_eq.trans wholeUnit.1
  have wholeUpper := whole.stop_eq.trans wholeUnit.2
  have pieceLower (index : Fin count) := (comparisons index).start_eq.trans (pieceUnit index).1
  have pieceUpper (index : Fin count) := (comparisons index).stop_eq.trans (pieceUnit index).2
  have wholeInitial : value wholeEdge parameter whole.interval.lower = position 0 :=
    (wholeValues _).trans (congrArg position wholeLower)
  have wholeTerminal : value wholeEdge parameter whole.interval.upper = position 1 :=
    (wholeValues _).trans (congrArg position wholeUpper)
  have zeroScalar (first last : Rational) : first + 0 * (last - first) = first := by ring1
  have oneScalar (first last : Rational) : first + 1 * (last - first) = last := by ring1
  have pieceInitial (index : Fin count) : value (edges index) parameter (comparisons index).interval.lower =
      position (intervals index).start :=
    (pieceValues index _).trans (congrArg position
      ((congrArg (fun time : Rational => (intervals index).start +
        time * ((intervals index).finish - (intervals index).start)) (pieceLower index)).trans (zeroScalar _ _)))
  have pieceTerminal (index : Fin count) : value (edges index) parameter (comparisons index).interval.upper =
      position (intervals index).finish :=
    (pieceValues index _).trans (congrArg position
      ((congrArg (fun time : Rational => (intervals index).start +
        time * ((intervals index).finish - (intervals index).start)) (pieceUpper index)).trans (oneScalar _ _)))
  have wholeProper : whole.interval.lower < whole.interval.upper := by
    rewrite [wholeLower, wholeUpper]
    decide
  have pieceProper (index : Fin count) : (comparisons index).interval.lower < (comparisons index).interval.upper := by
    rewrite [pieceLower index, pieceUpper index]
    decide
  have baseValue : value wholeEdge parameter whole.interval.lower = first :=
    wholeInitial.trans (Pair.ext (zeroScalar _ _) (zeroScalar _ _))
  have wholeSector : SectorSteps wholeEdge whole.interval whole.traversal.initial.direction := by
    apply SectorSteps.of_segment (edge := wholeEdge) (interval := whole.interval)
      whole.traversal.initial first last baseValue oriented id (fun time _ => wholeValues time)
    · intro time inside
      exact wholeLower ▸ inside.1
    · intro before after _ _ ordered
      exact ordered
  cases reversedPieces with
  | false =>
    have pieceSector (index : Fin count) :
        SectorSteps (edges index) (comparisons index).interval whole.traversal.initial.direction := by
      let coordinate := fun time : Rational =>
        (intervals index).start + time * ((intervals index).finish - (intervals index).start)
      apply SectorSteps.of_segment (edge := edges index) (interval := (comparisons index).interval)
        whole.traversal.initial first last baseValue oriented coordinate (fun time _ => pieceValues index time)
      · intro time inside
        have timeNonnegative : 0 ≤ time := pieceLower index ▸ inside.1
        have product := Arithmetic.mul_nonneg_direct timeNonnegative (Arithmetic.sub_pos_direct (proper index)).le
        exact (show (0 : Rational) = 0 + 0 by decide).trans_le
          (Arithmetic.add_le_add_direct (nonnegative index) product)
      · intro before after _ _ ordered
        exact Arithmetic.add_lt_add_left_direct
          (Arithmetic.mul_lt_mul_of_pos_right_direct ordered (Arithmetic.sub_pos_direct (proper index)))
          (intervals index).start
    exact sum_turns_eq_of_sector_chain positive whole edges comparisons intervals 0 1 chain position
      wholeInitial wholeTerminal pieceInitial pieceTerminal whole.traversal.initial.direction wholeProper pieceProper
      (.inl wholeSector) (fun index => .inl (pieceSector index))
  | true =>
    have pieceSector (index : Fin count) :
        ReverseSectorSteps (edges index) (comparisons index).interval whole.traversal.initial.direction := by
      let coordinate := fun time : Rational =>
        (intervals index).start + time * ((intervals index).finish - (intervals index).start)
      apply ReverseSectorSteps.of_segment (edge := edges index) (interval := (comparisons index).interval)
        whole.traversal.initial first last baseValue oriented coordinate (fun time _ => pieceValues index time)
      · intro time inside
        have timeUpper : time ≤ 1 := pieceUpper index ▸ inside.2
        have product := Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct timeUpper)
          (Arithmetic.sub_pos_direct (proper index)).le
        have paid := (show (0 : Rational) = 0 + 0 by decide).trans_le
          (Arithmetic.add_le_add_direct (nonnegative index) product)
        exact paid.trans_eq (show (intervals index).finish +
          (1 - time) * ((intervals index).start - (intervals index).finish) = coordinate time by
            dsimp only [coordinate]; ring1)
      · intro before after _ _ ordered
        have paid := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered)
          (Arithmetic.sub_pos_direct (proper index))
        have difference : coordinate before - coordinate after =
            (after - before) * ((intervals index).start - (intervals index).finish) := by
          dsimp only [coordinate]
          ring1
        exact Arithmetic.lt_of_sub_pos_direct (paid.trans_eq difference.symm)
    exact sum_turns_eq_inverse_of_sector_chain positive whole edges comparisons intervals 1 0 chain position
      wholeTerminal wholeInitial pieceInitial pieceTerminal whole.traversal.initial.direction wholeProper pieceProper
      (.inl wholeSector) (fun index => .inr (pieceSector index))

/-- Independently retained scans of an oriented affine segment agree with its actual ordered subinterval word.

The actual path values and unit domains identify the same affine image.
Each original subinterval is proper and starts nonnegatively; the genuine
endpoint determinant derives all sector inequalities. The retained covers
then telescope their cut phases and full lifted turns, including axes.
-/
theorem sum_turns_eq_of_affine_chain {count : Nat} {wholeEdge : PolynomialEdge}
    (positive : 0 < parameter) (whole : Comparison wholeEdge parameter)
    (edges : Fin count → PolynomialEdge) (comparisons : ∀ index, Comparison (edges index) parameter)
    (intervals : Fin count → EndpointInterval)
    (chain : EndpointInterval.Chain 0 1 (List.ofFn intervals))
    (first last : Pair Rational parameter)
    (oriented : 0 < first.re * last.im - first.im * last.re)
    (wholeUnit : wholeEdge.start = 0 ∧ wholeEdge.stop = 1)
    (pieceUnit : ∀ index, (edges index).start = 0 ∧ (edges index).stop = 1)
    (wholeValues : ∀ time, value wholeEdge parameter time =
      ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩)
    (pieceValues : ∀ index time, value (edges index) parameter time =
      ⟨first.re + ((intervals index).start + time * ((intervals index).finish - (intervals index).start)) *
          (last.re - first.re),
        first.im + ((intervals index).start + time * ((intervals index).finish - (intervals index).start)) *
          (last.im - first.im)⟩)
    (nonnegative : ∀ index, 0 ≤ (intervals index).start)
    (proper : ∀ index, (intervals index).start < (intervals index).finish) :
    Lifted.sum positive (fun index => (comparisons index).traversal.turn)
      (List.ofFn (fun index : Fin count => index)) = whole.traversal.turn :=
  affine_chain positive false whole edges comparisons intervals chain first last oriented
    wholeUnit pieceUnit wholeValues pieceValues nonnegative proper

/-- An actual decreasing affine interval word has the inverse of the independently retained whole segment turn.

The original whole path stays oriented from zero to one. The genuine
piece parameters run from one to zero with positive reversed widths;
all actual scans and endpoint normalization data remain supplied.
-/
theorem sum_turns_eq_inverse_of_affine_chain {count : Nat} {wholeEdge : PolynomialEdge}
    (positive : 0 < parameter) (whole : Comparison wholeEdge parameter)
    (edges : Fin count → PolynomialEdge) (comparisons : ∀ index, Comparison (edges index) parameter)
    (intervals : Fin count → EndpointInterval)
    (chain : EndpointInterval.Chain 1 0 (List.ofFn intervals))
    (first last : Pair Rational parameter)
    (oriented : 0 < first.re * last.im - first.im * last.re)
    (wholeUnit : wholeEdge.start = 0 ∧ wholeEdge.stop = 1)
    (pieceUnit : ∀ index, (edges index).start = 0 ∧ (edges index).stop = 1)
    (wholeValues : ∀ time, value wholeEdge parameter time =
      ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩)
    (pieceValues : ∀ index time, value (edges index) parameter time =
      ⟨first.re + ((intervals index).start + time * ((intervals index).finish - (intervals index).start)) *
          (last.re - first.re),
        first.im + ((intervals index).start + time * ((intervals index).finish - (intervals index).start)) *
          (last.im - first.im)⟩)
    (nonnegative : ∀ index, 0 ≤ (intervals index).finish)
    (proper : ∀ index, (intervals index).finish < (intervals index).start) :
    Lifted.sum positive (fun index => (comparisons index).traversal.turn)
      (List.ofFn (fun index : Fin count => index)) = whole.traversal.turn.inverse :=
  affine_chain positive true whole edges comparisons intervals chain first last oriented
    wholeUnit pieceUnit wholeValues pieceValues nonnegative proper

/-- A zero complete displacement preserves the included endpoint phase and has zero original raw index. -/
private theorem raw_zero_of_turn_zero {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (zero : comparison.traversal.turn = Lifted.zero comparison.traversal.positive) :
    edge.doubledWinding = 0 := by
  have direction := congrArg Lifted.direction comparison.traversal.initial_compose_turn
  rewrite [zero, Lifted.compose_zero] at direction
  change comparison.traversal.initial.direction =
    Direction.multiply comparison.traversal.positive comparison.traversal.terminal.direction Direction.one at direction
  rewrite [Direction.multiply_one] at direction
  have phase := comparison.traversal.terminal.quarterPhase_eq_of_direction_eq
    comparison.traversal.initial direction.symm
  rewrite [comparison.start_eq, comparison.stop_eq] at phase
  have raw := comparison.raw_eq_final_winding
  rewrite [zero, Lifted.compose_zero] at raw
  change edge.doubledWinding = quarterPhase edge edge.stop - quarterPhase edge edge.start + 4 * 0 at raw
  rewrite [phase] at raw
  omega0

/-- Positive endpoint rescaling preserves both independent affine scans, including collinear and stationary paths.

Each retained cover keeps its actual zero exclusion, endpoint samples and
raw normalization. Genuine coordinate products discharge the zero
determinant case; the existing signed affine law supplies both nonzero
orientations. No turn, crossing or raw-index comparison is supplied.
-/
theorem readings_eq_of_affine_endpoint_scale_of_products {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (start finish targetStart targetFinish : Canonical)
    (real : ∀ time, firstEdge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, firstEdge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (targetReal : ∀ time, secondEdge.realPart.eval time = targetStart.re + time * (targetFinish.re - targetStart.re))
    (targetImaginary : ∀ time, secondEdge.imagPart.eval time =
      targetStart.im + time * (targetFinish.im - targetStart.im))
    (firstStart : firstEdge.start = 0) (firstStop : firstEdge.stop = 1)
    (secondStart : secondEdge.start = 0) (secondStop : secondEdge.stop = 1)
    (initialFactor terminalFactor : Rational) (initialPositive : 0 < initialFactor)
    (terminalPositive : 0 < terminalFactor)
    (initial : (⟨targetStart.re, targetStart.im⟩ : Pair Rational parameter) =
      Pair.scale initialFactor ⟨start.re, start.im⟩)
    (terminal : (⟨targetFinish.re, targetFinish.im⟩ : Pair Rational parameter) =
      Pair.scale terminalFactor ⟨finish.re, finish.im⟩)
    (firstAxis secondAxis : Bool) (firstProducts : CoordinateProducts first firstAxis)
    (secondProducts : CoordinateProducts second secondAxis) :
    second.traversal.turn = first.traversal.turn ∧ secondEdge.doubledWinding = firstEdge.doubledWinding := by
  by_cases collinear : start.re * finish.im - start.im * finish.re = 0
  · have firstReal := congrArg (fun value : Pair Rational parameter => value.re) initial
    have firstImaginary := congrArg (fun value : Pair Rational parameter => value.im) initial
    have lastReal := congrArg (fun value : Pair Rational parameter => value.re) terminal
    have lastImaginary := congrArg (fun value : Pair Rational parameter => value.im) terminal
    change targetStart.re = initialFactor * start.re at firstReal
    change targetStart.im = initialFactor * start.im at firstImaginary
    change targetFinish.re = terminalFactor * finish.re at lastReal
    change targetFinish.im = terminalFactor * finish.im at lastImaginary
    have targetCollinear : targetStart.re * targetFinish.im - targetStart.im * targetFinish.re = 0 := by
      rewrite [firstReal, firstImaginary, lastReal, lastImaginary]
      have scaled : initialFactor * start.re * (terminalFactor * finish.im) -
          initialFactor * start.im * (terminalFactor * finish.re) =
          (initialFactor * terminalFactor) * (start.re * finish.im - start.im * finish.re) := by ring1
      rewrite [scaled, collinear, Fraction.Field.mul_zero_direct]
      rfl
    have sourceZero := affine_collinear_turn_zero firstEdge start finish real imaginary firstStart firstStop
      first firstAxis firstProducts collinear
    have targetZero := affine_collinear_turn_zero secondEdge targetStart targetFinish targetReal targetImaginary
      secondStart secondStop second secondAxis secondProducts targetCollinear
    exact ⟨targetZero.trans sourceZero.symm,
      (raw_zero_of_turn_zero second targetZero).trans (raw_zero_of_turn_zero first sourceZero).symm⟩
  · exact readings_eq_of_affine_endpoint_scale first second start finish targetStart targetFinish
      real imaginary targetReal targetImaginary firstStart firstStop secondStart secondStop
      initialFactor terminalFactor initialPositive terminalPositive initial terminal collinear

end

public section

/-- Scan the same actual affine coordinate edge from a genuine selected-coordinate squared floor.

Actual whole-coordinate readbacks identify the affine path without requiring
literal normalized coefficient lists. The retained endpoint floor and
same-sign product prove clearance, including signed, collinear and stationary
paths; the original scanner computes its own complete comparison.
-/
def ofAffinePivot (edge : PolynomialEdge) (positive : 0 < parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (start_eq : edge.start = 0) (stop_eq : edge.stop = 1)
    (axis : Bool) (floor : Rational) (floorPositive : 0 < floor)
    (initial : floor ≤ (if axis then start.im else start.re) ^ 2)
    (terminal : floor ≤ (if axis then finish.im else finish.re) ^ 2)
    (sameSign : 0 ≤ (if axis then start.im else start.re) * (if axis then finish.im else finish.re)) :
    Comparison edge parameter :=
  have proper : edge.start < edge.stop := by rewrite [start_eq, stop_eq]; decide
  let clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart
      ⟨edge.start, edge.stop, proper.le⟩ := by
    refine ⟨floor, floorPositive, ?_⟩
    intro time inside
    have contained : (⟨0, 1, by decide⟩ : Interval.Bounds).Contains time := by
      change edge.start ≤ time ∧ time ≤ edge.stop at inside
      rewrite [start_eq, stop_eq] at inside
      exact inside
    have actual := (Gaussian.Path.Segment.coordinate_pivot_clearance start finish axis floor
      floorPositive initial terminal sameSign).lower time contained
    have coordinate :
        (Gaussian.Path.Segment.segment coordinatePolynomial start finish).realPart.eval time ^ 2 +
          (Gaussian.Path.Segment.segment coordinatePolynomial start finish).imagPart.eval time ^ 2 =
        edge.realPart.eval time ^ 2 + edge.imagPart.eval time ^ 2 := by
      rewrite [Gaussian.Path.Segment.coordinate_real, Gaussian.Path.Segment.coordinate_imaginary,
        real time, imaginary time]
      rfl
    exact actual.trans_eq coordinate
  scan edge positive proper clearance

/-- The same actual affine-pivot comparison retains its genuine original unit interval. -/
theorem ofAffinePivot_interval (edge : PolynomialEdge) (positive : 0 < parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (start_eq : edge.start = 0) (stop_eq : edge.stop = 1)
    (axis : Bool) (floor : Rational) (floorPositive : 0 < floor)
    (initial : floor ≤ (if axis then start.im else start.re) ^ 2)
    (terminal : floor ≤ (if axis then finish.im else finish.re) ^ 2)
    (sameSign : 0 ≤ (if axis then start.im else start.re) * (if axis then finish.im else finish.re)) :
    (ofAffinePivot edge positive start finish real imaginary start_eq stop_eq axis floor floorPositive
      initial terminal sameSign).interval = ⟨0, 1, by decide⟩ := by
  change (⟨edge.start, edge.stop, _⟩ : Interval.Bounds) = _
  exact (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr ⟨start_eq, stop_eq⟩

end

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
