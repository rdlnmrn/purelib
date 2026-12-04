module

public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.RationalFunctions.Ascending.Rational.Substitution
public import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Derivative
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Tactic.Ring

/-!
# Actual polynomial substitutions of original turning pullbacks

The same original rational coefficient table determines both the Gaussian
curve parameter map and the rational differential substitution. The existing
coefficient embedding and reversal construct the actual map. Original source
and target preparations retain their own derivative and path caches.

Mapped domain containment is explicit. The actual composed curve tangent is
derived by the original formal chain rule, and the original rational pullback
expression reads that same tangent. An independently supplied target path
comparison can then be adopted without rescanning or replacing its caches.
No winding-invariance or analytic integral interpretation is asserted here.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning

open Purelib.Data
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial.Dense.Rational.Extensionality (rational_normalized_eq_of_eval_eq)

variable {curve : RationalCurve} {start stop newStart newStop parameter : Rational}

section Polynomial

variable (polynomial : Rational.Basic.CoefficientPolynomial)
variable (source : Prepared curve start stop)
variable (target : Prepared
  (curve.precompose (Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational polynomial))) newStart newStop)

namespace Prepared

/-- The actual prepared polynomial substitution reads the original position at its original scalar polynomial value. -/
theorem position_precomposePolynomial (time : Rational) :
    target.position parameter time = source.position parameter (Rational.Evaluation.scalarEval time polynomial) := by
  have mapped := RationalEmbedding.Evaluation.toDense_eval_scalar polynomial time
  have actual := curve.point_precompose _ time (Rational.Evaluation.scalarEval time polynomial) mapped
  exact Pair.ext (congrArg Gaussian.Basic.re actual) (congrArg Gaussian.Basic.im actual)

/-- The actual target preparation's cached tangent is the original mapped tangent times the same scalar map derivative.
-/
theorem tangent_precomposePolynomial (time : Rational)
    (defined : curve.denominatorAt (Rational.Evaluation.scalarEval time polynomial) ≠ 0) :
    target.tangent parameter time =
      Pair.scale (Rational.Evaluation.scalarEval time (Rational.Derivative.derivative polynomial))
        (source.tangent parameter (Rational.Evaluation.scalarEval time polynomial)) := by
  have mapped := RationalEmbedding.Evaluation.toDense_eval_scalar polynomial time
  have actual := source.differential.tangent_precompose _ target.differential time
    (Rational.Evaluation.scalarEval time polynomial) mapped defined
  have slope := RationalEmbedding.Derivative.toDense_derivative_scalar polynomial time
  change (Purelib.Polynomial.Dense.Gaussian.Derivative.derivative
    (Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational polynomial))).eval
      (Gaussian.Cast.Path.ofCoordinate time) =
    Gaussian.Cast.Path.ofCoordinate
      (Rational.Evaluation.scalarEval time (Rational.Derivative.derivative polynomial)) at slope
  rewrite [slope] at actual
  apply Pair.ext
  · have real := congrArg Gaussian.Basic.re actual
    change (target.tangent parameter time).re =
      (source.tangent parameter (Rational.Evaluation.scalarEval time polynomial)).re *
        Rational.Evaluation.scalarEval time (Rational.Derivative.derivative polynomial) -
      (source.tangent parameter (Rational.Evaluation.scalarEval time polynomial)).im * 0 at real
    exact real.trans (by dsimp only [Pair.scale]; ring1)
  · have imaginary := congrArg Gaussian.Basic.im actual
    change (target.tangent parameter time).im =
      (source.tangent parameter (Rational.Evaluation.scalarEval time polynomial)).re * 0 +
      (source.tangent parameter (Rational.Evaluation.scalarEval time polynomial)).im *
        Rational.Evaluation.scalarEval time (Rational.Derivative.derivative polynomial) at imaginary
    exact imaginary.trans (by dsimp only [Pair.scale]; ring1)

end Prepared

namespace Pullback

variable {expression : RationalPolynomial} {interval : Interval.Bounds}

/-- Construct the original differential pullback along the actual polynomial-composed curve on its mapped domain.

The same original coefficient table constructs the Gaussian curve map and
the rational substitution. Both original preparations and their actual
derivative caches are consumed. Containment supplies the original source
curve and integrand domains; the target tangent is derived rather than
assumed, including zero or negative map derivatives.
-/
theorem precomposePolynomial (pullback : Pullback source expression parameter interval)
    (bounds : Interval.Bounds)
    (mappedInside : ∀ time, bounds.Contains time →
      interval.Contains (Rational.Evaluation.scalarEval time polynomial)) :
    Pullback target (RationalPolynomial.pullback expression
      (RationalPolynomial.ofPolynomial polynomial)) parameter bounds := by
  refine ⟨pullback.positive, ?_, ?_, ?_, ?_⟩
  · intro time inside
    exact curve.denominatorAt_precompose_ne _ time (Rational.Evaluation.scalarEval time polynomial)
      (RationalEmbedding.Evaluation.toDense_eval_scalar polynomial time)
      (pullback.curveDefined _ (mappedInside time inside))
  · intro time inside
    rewrite [source.position_precomposePolynomial polynomial target time]
    exact pullback.pointNonzero _ (mappedInside time inside)
  · intro time inside
    have valueMap : (RationalPolynomial.ofPolynomial polynomial).eval (Gaussian.Cast.Path.ofCoordinate time) =
        Gaussian.Cast.Path.ofCoordinate (Rational.Evaluation.scalarEval time polynomial) :=
      (RationalPolynomial.ofPolynomial_eval polynomial _).trans
        (Rational.GaussianEvaluation.eval_scalar time polynomial)
    apply RationalPolynomial.pullback_defined _ _ _ (RationalPolynomial.ofPolynomial_defined polynomial _)
    rewrite [valueMap]
    exact pullback.expressionDefined _ (mappedInside time inside)
  · intro time inside
    have valueMap : (RationalPolynomial.ofPolynomial polynomial).eval (Gaussian.Cast.Path.ofCoordinate time) =
        Gaussian.Cast.Path.ofCoordinate (Rational.Evaluation.scalarEval time polynomial) :=
      (RationalPolynomial.ofPolynomial_eval polynomial _).trans
        (Rational.GaussianEvaluation.eval_scalar time polynomial)
    have slopeMap : (RationalPolynomial.ofPolynomial polynomial).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
        Gaussian.Cast.Path.ofCoordinate
          (Rational.Evaluation.scalarEval time (Rational.Derivative.derivative polynomial)) :=
      (RationalPolynomial.ofPolynomial_derivativeEval polynomial _).trans
        (Rational.GaussianEvaluation.eval_scalar time (Rational.Derivative.derivative polynomial))
    have expressionDomain : expression.Defined ((RationalPolynomial.ofPolynomial polynomial).eval
        (Gaussian.Cast.Path.ofCoordinate time)) := by
      rewrite [valueMap]
      exact pullback.expressionDefined _ (mappedInside time inside)
    rewrite [RationalPolynomial.pullback_eval expression _ _
      (RationalPolynomial.ofPolynomial_defined polynomial _) expressionDomain,
      valueMap, slopeMap, pullback.identity _ (mappedInside time inside),
      source.position_precomposePolynomial polynomial target time,
      source.tangent_precomposePolynomial polynomial target time
        (pullback.curveDefined _ (mappedInside time inside)), Turn.Differential.tangent_scale]
    exact (Gaussian.RationalEmbedding.coordinate_mul _ _).symm

end Pullback

namespace Reduction

variable {expression : RationalPolynomial} {interval : Interval.Bounds}

/-- Adopt an independently retained target comparison and an actual cached original polynomial pullback expression.

The retained expression equality identifies the original rational
substitution. Both its denominator domain and the original composed curve
differential identity are derived from the same scalar coefficient table and
mapped source domain. The supplied target comparison is used unchanged.
-/
@[expose] def ofPolynomialSubstitution (pullback : Pullback source expression parameter interval)
    (targetExpression : RationalPolynomial)
    (expression_eq : targetExpression = RationalPolynomial.pullback expression
      (RationalPolynomial.ofPolynomial polynomial))
    (comparison : Turn.Path.Winding.Comparison target.edge parameter)
    (mappedInside : ∀ time, comparison.interval.Contains time →
      interval.Contains (Rational.Evaluation.scalarEval time polynomial)) :
    Reduction target targetExpression parameter :=
  ofComparison comparison (by
    rewrite [expression_eq]
    exact Pullback.precomposePolynomial (polynomial := polynomial) (source := source) (target := target)
      pullback comparison.interval mappedInside)

/-- Polynomial substitution adopts the exact supplied original target comparison and all of its retained caches. -/
theorem ofPolynomialSubstitution_comparison (pullback : Pullback source expression parameter interval)
    (targetExpression : RationalPolynomial)
    (expression_eq : targetExpression = RationalPolynomial.pullback expression
      (RationalPolynomial.ofPolynomial polynomial))
    (comparison : Turn.Path.Winding.Comparison target.edge parameter)
    (mappedInside : ∀ time, comparison.interval.Contains time →
      interval.Contains (Rational.Evaluation.scalarEval time polynomial)) :
    (ofPolynomialSubstitution (polynomial := polynomial) (source := source) (target := target)
      pullback targetExpression expression_eq comparison mappedInside).1 = comparison := rfl

end Reduction

end Polynomial

section Affine

variable {origin slope : Rational}
variable (source : Prepared curve start stop)
variable (target : Prepared (curve.precompose (Dense.Evaluation.toDense
  (RationalEmbedding.Basic.ofRational (Rational.Basic.linear origin slope)))) newStart newStop)

namespace Prepared

/-- The actual prepared affine-composed curve retains precisely the original edge's affine-substituted coordinate
tables.

Both original curve polynomials and the same two-entry rational parameter
table construct the target. The bounded rational evaluation grid identifies
the two normalized coordinate tables. No denominator or zero-exclusion
premise is needed for this polynomial identity, including a zero slope.
-/
theorem edge_precomposeAffine : target.edge = source.edge.affine origin slope newStart newStop := by
  have mapped (time : Rational) :
      (Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational
        (Rational.Basic.linear origin slope))).eval (Gaussian.Cast.Path.ofCoordinate time) =
        Gaussian.Cast.Path.ofCoordinate (origin + slope * time) := by
    exact (RationalEmbedding.Evaluation.toDense_eval_scalar (Rational.Basic.linear origin slope) time).trans
      (congrArg Gaussian.Cast.Path.ofCoordinate (Rational.Evaluation.scalarEval_linear time origin slope))
  have coordinate (time : Rational) :
      Purelib.Geometry.Rational.Affine.line 0 1 time = Gaussian.Cast.Path.ofCoordinate time := by
    dsimp only [Purelib.Geometry.Rational.Affine.line]
    rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.zero_add]
    rfl
  have real : target.edge.realPart = (source.edge.affine origin slope newStart newStop).realPart := by
    apply rational_normalized_eq_of_eval_eq
    · rewrite [target.edge_eq]
      exact Path.Polynomial.quotientPathReal_normalized _ _ _ _
    · exact Purelib.Polynomial.Dense.Rational.Substitution.Affine.subst_normalized _ _ _
    · intro time
      rewrite [source.edge.affine_real, target.edge_eq, source.edge_eq]
      change (Path.Polynomial.quotientPathReal _ _ 0 1).eval time =
        (Path.Polynomial.quotientPathReal _ _ 0 1).eval (origin + slope * time)
      rewrite [Path.Polynomial.eval_quotientPathReal, Path.Polynomial.eval_quotientPathReal,
        coordinate, coordinate]
      change ((curve.precompose _).numeratorAt time).re * ((curve.precompose _).denominatorAt time).re +
        ((curve.precompose _).numeratorAt time).im * ((curve.precompose _).denominatorAt time).im = _
      rewrite [curve.numeratorAt_precompose _ time _ (mapped time),
        curve.denominatorAt_precompose _ time _ (mapped time)]
      rfl
  have imaginary : target.edge.imagPart = (source.edge.affine origin slope newStart newStop).imagPart := by
    apply rational_normalized_eq_of_eval_eq
    · rewrite [target.edge_eq]
      exact Path.Polynomial.quotientPathImag_normalized _ _ _ _
    · exact Purelib.Polynomial.Dense.Rational.Substitution.Affine.subst_normalized _ _ _
    · intro time
      rewrite [source.edge.affine_imaginary, target.edge_eq, source.edge_eq]
      change (Path.Polynomial.quotientPathImag _ _ 0 1).eval time =
        (Path.Polynomial.quotientPathImag _ _ 0 1).eval (origin + slope * time)
      rewrite [Path.Polynomial.eval_quotientPathImag, Path.Polynomial.eval_quotientPathImag,
        coordinate, coordinate]
      change ((curve.precompose _).numeratorAt time).im * ((curve.precompose _).denominatorAt time).re -
        ((curve.precompose _).numeratorAt time).re * ((curve.precompose _).denominatorAt time).im = _
      rewrite [curve.numeratorAt_precompose _ time _ (mapped time),
        curve.denominatorAt_precompose _ time _ (mapped time)]
      rfl
  have initial : target.edge.start = (source.edge.affine origin slope newStart newStop).start := by
    rewrite [target.edge_eq]
    rfl
  have terminal : target.edge.stop = (source.edge.affine origin slope newStart newStop).stop := by
    rewrite [target.edge_eq]
    rfl
  change (⟨target.edge.realPart, target.edge.imagPart, target.edge.start, target.edge.stop⟩ :
    Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge) =
    ⟨(source.edge.affine origin slope newStart newStop).realPart,
      (source.edge.affine origin slope newStart newStop).imagPart,
      (source.edge.affine origin slope newStart newStop).start,
      (source.edge.affine origin slope newStart newStop).stop⟩
  exact (Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge.mk.injEq _ _ _ _ _ _ _ _).mpr
    ⟨real, imaginary, initial, terminal⟩

end Prepared

namespace Reduction

variable {sourceExpression targetExpression : RationalPolynomial}

/-- Independent comparisons of the actual original curve and its forward affine substitution have equal cut
crossings. -/
theorem affine_crossings (original : Reduction source sourceExpression parameter)
    (mapped : Reduction target targetExpression parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * newStart = start) (terminal : origin + slope * newStop = stop) :
    mapped.1.traversal.crossings = original.1.traversal.crossings := by
  let adopted := mapped.1.cast (source.edge_precomposeAffine target)
  have same := original.1.affine_crossings adopted nonzero
    (by rewrite [source.edge_eq]; exact initial) (by rewrite [source.edge_eq]; exact terminal)
  exact (mapped.1.cast_crossings _).symm.trans same

/-- The actual original forward affine curve substitution preserves the independently computed signed lifted turn. -/
theorem affine_turn_eq (original : Reduction source sourceExpression parameter)
    (mapped : Reduction target targetExpression parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * newStart = start) (terminal : origin + slope * newStop = stop) :
    mapped.turn = original.turn := by
  let adopted := mapped.1.cast (source.edge_precomposeAffine target)
  have same := original.1.affine_turn_eq adopted nonzero
    (by rewrite [source.edge_eq]; exact initial) (by rewrite [source.edge_eq]; exact terminal)
  exact (mapped.1.cast_turn _).symm.trans same

/-- The two actual original forward affine curve paths retain the same raw reading, original cut phases and
factor four. -/
theorem affine_raw_eq (original : Reduction source sourceExpression parameter)
    (mapped : Reduction target targetExpression parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * newStart = start) (terminal : origin + slope * newStop = stop) :
    target.edge.doubledWinding = source.edge.doubledWinding := by
  let adopted := mapped.1.cast (source.edge_precomposeAffine target)
  have same := original.1.affine_raw_eq adopted nonzero
    (by rewrite [source.edge_eq]; exact initial) (by rewrite [source.edge_eq]; exact terminal)
  rewrite [source.edge_precomposeAffine target]
  exact same

/-- An actual affine curve with reversed source endpoint images negates the independently retained original
crossings. -/
theorem affine_reversed_crossings (original : Reduction source sourceExpression parameter)
    (mapped : Reduction target targetExpression parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * newStart = stop) (terminal : origin + slope * newStop = start) :
    mapped.1.traversal.crossings = -original.1.traversal.crossings := by
  let reversal := Turn.Path.Winding.Reversal.ofComparison original.1
  have edge_eq : target.edge = source.edge.reverse.affine origin slope newStart newStop :=
    source.edge_precomposeAffine target
  let adopted := mapped.1.cast edge_eq
  have same := reversal.affine_crossings adopted nonzero
    (by rewrite [source.edge_eq]; exact initial) (by rewrite [source.edge_eq]; exact terminal)
  exact (mapped.1.cast_crossings _).symm.trans same

/-- Reversed endpoint images of the actual affine-composed curve give the inverse of the original retained lifted
turn. -/
theorem affine_reversed_turn_eq (original : Reduction source sourceExpression parameter)
    (mapped : Reduction target targetExpression parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * newStart = stop) (terminal : origin + slope * newStop = start) :
    mapped.turn = original.turn.inverse := by
  let reversal := Turn.Path.Winding.Reversal.ofComparison original.1
  have edge_eq : target.edge = source.edge.reverse.affine origin slope newStart newStop :=
    source.edge_precomposeAffine target
  let adopted := mapped.1.cast edge_eq
  have same := reversal.affine_turn_eq adopted nonzero
    (by rewrite [source.edge_eq]; exact initial) (by rewrite [source.edge_eq]; exact terminal)
  exact (mapped.1.cast_turn _).symm.trans same

/-- Reversed affine endpoint images negate the actual original raw reading while preserving its signed endpoint
convention. -/
theorem affine_reversed_raw_eq (original : Reduction source sourceExpression parameter)
    (mapped : Reduction target targetExpression parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * newStart = stop) (terminal : origin + slope * newStop = start) :
    target.edge.doubledWinding = -source.edge.doubledWinding := by
  let reversal := Turn.Path.Winding.Reversal.ofComparison original.1
  have edge_eq : target.edge = source.edge.reverse.affine origin slope newStart newStop :=
    source.edge_precomposeAffine target
  let adopted := mapped.1.cast edge_eq
  have same := reversal.affine_raw_eq adopted nonzero
    (by rewrite [source.edge_eq]; exact initial) (by rewrite [source.edge_eq]; exact terminal)
  rewrite [edge_eq]
  exact same.trans source.edge.doubledWinding_reverse

end Reduction

end Affine

end Purelib.RationalFunctions.Curve.RationalCurve.Turning
