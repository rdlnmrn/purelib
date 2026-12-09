module
import Purelib.Polynomial.Dense.Power

public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.RationalFunctions.Multivariate.Restriction
public import Purelib.RationalFunctions.Curve.Differential
public import Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
public import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Derivative
import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.Gaussian.Field
import Purelib.Algebra.Field.ExplicitField
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.RationalFunctions.Multivariate.Composition.Realization

/-!
# Original rational map restrictions as quotient curves

The original map and fixed ordinate remain indices. The bank retains both
original horizontal rational restrictions, their converted coefficient
tables and the actual combined quotient curve. It refines those original
owners with the common-denominator construction, rather than introducing
another curve type. Supplied actual curve derivatives remain downstream
inputs; no curve-map inverse or derivative of a pointwise identity is used.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Algebra.Field (ExplicitField)

namespace Horizontal

/-- Convert an original ascending rational table through its original Gaussian embedding and coefficient reversal. -/
@[expose] def dense (polynomial : Ascending.Rational.Basic.CoefficientPolynomial) : DensePolynomial Canonical :=
  Ascending.Gaussian.Dense.Evaluation.toDense (Ascending.Gaussian.RationalEmbedding.Basic.ofRational polynomial)

set_option genInjectivity false in
/-- One retained horizontal coordinate restriction with its converted dense numerator and denominator tables. -/
structure Coordinate (expression : Purelib.RationalFunctions.Multivariate.RationalFunction 2)
    (ordinate : Rational) where
  /-- The retained original horizontal rational restriction. -/
  restriction : RationalPolynomial
  /-- The restriction comes from that same original coordinate expression and ordinate. -/
  restriction_eq : restriction = expression.horizontal ordinate
  /-- The converted original numerator table. -/
  numerator : DensePolynomial Canonical
  /-- The conversion consumes the same retained numerator. -/
  numerator_eq : numerator = dense restriction.numerator
  /-- The converted original denominator table. -/
  denominator : DensePolynomial Canonical
  /-- The conversion consumes the same retained denominator. -/
  denominator_eq : denominator = dense restriction.denominator

constructive_injectivity Coordinate

end Horizontal

set_option genInjectivity false in
/-- Original coordinate restrictions and the cached quotient curve of an actual horizontal map restriction.

The original rational map and ordinate are indices. Each retained coordinate
restriction and dense conversion has its source identity; the actual curve
combines the two coordinate quotients over their product denominator. The
bank adds this construction provenance to the original curve owner, with no
new point, parameter domain or derivative owner.
-/
structure Horizontal (map : RationalMap) (ordinate : Rational) where
  /-- The retained original first-coordinate horizontal restriction and converted dense tables. -/
  firstCoord : Horizontal.Coordinate map.x ordinate
  /-- The retained original second-coordinate horizontal restriction and converted dense tables. -/
  secondCoord : Horizontal.Coordinate map.y ordinate
  /-- The actual original Gaussian quotient curve, with both polynomial products cached once. -/
  curve : RationalCurve
  /-- The curve uses these same converted coordinate tables and their actual common denominator. -/
  curve_eq : curve =
    ⟨firstCoord.numerator * secondCoord.denominator +
      DensePolynomial.scale (⟨0, 1⟩ : Canonical) (secondCoord.numerator * firstCoord.denominator),
      firstCoord.denominator * secondCoord.denominator⟩

constructive_injectivity Horizontal

namespace Horizontal

variable {map : RationalMap} {ordinate : Rational}

/-- The retained original first-coordinate horizontal restriction. -/
abbrev first (value : Horizontal map ordinate) : RationalPolynomial := value.firstCoord.restriction

/-- The first coordinate is restricted from that same original map and ordinate. -/
theorem first_eq (value : Horizontal map ordinate) : value.first = map.x.horizontal ordinate :=
  value.firstCoord.restriction_eq

/-- The retained original second-coordinate horizontal restriction. -/
abbrev second (value : Horizontal map ordinate) : RationalPolynomial := value.secondCoord.restriction

/-- The second coordinate is restricted from that same original map and ordinate. -/
theorem second_eq (value : Horizontal map ordinate) : value.second = map.y.horizontal ordinate :=
  value.secondCoord.restriction_eq

/-- The converted original first-coordinate numerator. -/
abbrev firstNumerator (value : Horizontal map ordinate) : DensePolynomial Canonical := value.firstCoord.numerator

/-- The conversion consumes the same retained first-coordinate numerator. -/
theorem firstNumerator_eq (value : Horizontal map ordinate) :
    value.firstNumerator = Horizontal.dense value.first.numerator :=
  value.firstCoord.numerator_eq

/-- The converted original first-coordinate denominator. -/
abbrev firstDenominator (value : Horizontal map ordinate) : DensePolynomial Canonical := value.firstCoord.denominator

/-- The conversion consumes the same retained first-coordinate denominator. -/
theorem firstDenominator_eq (value : Horizontal map ordinate) :
    value.firstDenominator = Horizontal.dense value.first.denominator :=
  value.firstCoord.denominator_eq

/-- The converted original second-coordinate numerator. -/
abbrev secondNumerator (value : Horizontal map ordinate) : DensePolynomial Canonical := value.secondCoord.numerator

/-- The conversion consumes the same retained second-coordinate numerator. -/
theorem secondNumerator_eq (value : Horizontal map ordinate) :
    value.secondNumerator = Horizontal.dense value.second.numerator :=
  value.secondCoord.numerator_eq

/-- The converted original second-coordinate denominator. -/
abbrev secondDenominator (value : Horizontal map ordinate) : DensePolynomial Canonical := value.secondCoord.denominator

/-- The conversion consumes the same retained second-coordinate denominator. -/
theorem secondDenominator_eq (value : Horizontal map ordinate) :
    value.secondDenominator = Horizontal.dense value.second.denominator :=
  value.secondCoord.denominator_eq

/-- Adopt supplied original coordinate restrictions and cache their conversions and combined quotient curve once. -/
@[expose] def ofRestrictions (map : RationalMap) (ordinate : Rational)
    (first second : RationalPolynomial) (first_eq : first = map.x.horizontal ordinate)
    (second_eq : second = map.y.horizontal ordinate) : Horizontal map ordinate :=
  let firstNumerator := dense first.numerator
  let firstDenominator := dense first.denominator
  let secondNumerator := dense second.numerator
  let secondDenominator := dense second.denominator
  let numerator := firstNumerator * secondDenominator +
    DensePolynomial.scale (⟨0, 1⟩ : Canonical) (secondNumerator * firstDenominator)
  let denominator := firstDenominator * secondDenominator
  ⟨⟨first, first_eq, firstNumerator, rfl, firstDenominator, rfl⟩,
    ⟨second, second_eq, secondNumerator, rfl, secondDenominator, rfl⟩,
    ⟨numerator, denominator⟩, rfl⟩

/-- Restrict both actual original map coordinates once, then construct their cached original Gaussian curve. -/
@[expose] def ofMap (map : RationalMap) (ordinate : Rational) : Horizontal map ordinate :=
  let first := map.x.horizontal ordinate
  let second := map.y.horizontal ordinate
  ofRestrictions map ordinate first second rfl rfl

/-- Restriction adoption retains the exact supplied original first-coordinate expression. -/
theorem ofRestrictions_first (map : RationalMap) (ordinate : Rational) (first second : RationalPolynomial)
    (first_eq : first = map.x.horizontal ordinate) (second_eq : second = map.y.horizontal ordinate) :
    (ofRestrictions map ordinate first second first_eq second_eq).first = first := rfl

/-- Restriction adoption retains the exact supplied original second-coordinate expression. -/
theorem ofRestrictions_second (map : RationalMap) (ordinate : Rational) (first second : RationalPolynomial)
    (first_eq : first = map.x.horizontal ordinate) (second_eq : second = map.y.horizontal ordinate) :
    (ofRestrictions map ordinate first second first_eq second_eq).second = second := rfl

/-- The actual curve numerator reads its retained original converted tables without constructing a replacement curve. -/
theorem curve_numerator (value : Horizontal map ordinate) :
    value.curve.numerator = value.firstNumerator * value.secondDenominator +
      DensePolynomial.scale (⟨0, 1⟩ : Canonical) (value.secondNumerator * value.firstDenominator) :=
  congrArg RationalCurve.numerator value.curve_eq

/-- The actual curve denominator is the product of its same retained original converted denominators. -/
theorem curve_denominator (value : Horizontal map ordinate) :
    value.curve.denominator = value.firstDenominator * value.secondDenominator :=
  congrArg RationalCurve.denominator value.curve_eq

/-- The original coefficient embedding and reversal preserve evaluation at every supplied Gaussian point. -/
private theorem dense_eval (polynomial : Ascending.Rational.Basic.CoefficientPolynomial) (point : Canonical) :
    (dense polynomial).eval point = GaussianEvaluation.eval polynomial point := by
  dsimp only [dense]
  rewrite [Ascending.Gaussian.Dense.Evaluation.toDense_eval,
    Ascending.Gaussian.RationalEmbedding.Evaluation.eval_ofRational]
  rfl

/-- The original converted formal derivative reads its original rational degree-weighted coefficient derivative. -/
private theorem dense_derivative (polynomial : Ascending.Rational.Basic.CoefficientPolynomial) (point : Canonical) :
    (Derivative.derivative (dense polynomial)).eval point =
      GaussianEvaluation.eval (Ascending.Rational.Derivative.derivative polynomial) point := by
  change (Dense.Gaussian.GCD.derivative (Ascending.Gaussian.Dense.Evaluation.toDense
    (Ascending.Gaussian.RationalEmbedding.Basic.ofRational polynomial))).eval point = _
  rewrite [Ascending.Gaussian.Dense.Evaluation.toDense_derivative,
    Ascending.Gaussian.RationalEmbedding.Derivative.derivative_ofRational,
    Ascending.Gaussian.RationalEmbedding.Evaluation.eval_ofRational]
  rfl

/-- The retained original product denominator reads both original restricted denominator tables at the actual time. -/
theorem denominator_readback (value : Horizontal map ordinate) (time : Rational) :
    value.curve.denominatorAt time =
      GaussianEvaluation.eval value.first.denominator (Gaussian.Cast.Path.ofCoordinate time) *
        GaussianEvaluation.eval value.second.denominator (Gaussian.Cast.Path.ofCoordinate time) := by
  dsimp only [RationalCurve.denominatorAt]
  rewrite [value.curve_denominator, DensePolynomial.eval_mul, value.firstDenominator_eq,
    value.secondDenominator_eq, dense_eval, dense_eval]
  rfl

/-- The actual combined curve denominator reads the product of both original real map-coordinate denominators. -/
theorem denominator_coordinates (value : Horizontal map ordinate) (time : Rational) :
    value.curve.denominatorAt time =
      (⟨map.x.denominator.eval (Point.environment (⟨time, ordinate⟩ : Point Rational)) *
        map.y.denominator.eval (Point.environment (⟨time, ordinate⟩ : Point Rational)), 0⟩ : Canonical) := by
  rewrite [value.denominator_readback, value.first_eq, value.second_eq]
  change GaussianEvaluation.eval (Multivariate.Sparse.horizontal ordinate map.x.denominator)
      (Gaussian.Cast.Path.ofCoordinate time) *
    GaussianEvaluation.eval (Multivariate.Sparse.horizontal ordinate map.y.denominator)
      (Gaussian.Cast.Path.ofCoordinate time) = _
  dsimp only [Gaussian.Cast.Path.ofCoordinate]
  rewrite [Multivariate.Sparse.horizontal_eval, Multivariate.Sparse.horizontal_eval]
  change (⟨map.x.denominator.eval (Point.environment (⟨time, ordinate⟩ : Point Rational)), 0⟩ : Canonical) *
    ⟨map.y.denominator.eval (Point.environment (⟨time, ordinate⟩ : Point Rational)), 0⟩ = _
  apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- Both original horizontal expression domains follow from the actual original map domain at the same line point. -/
theorem restrictions_defined (value : Horizontal map ordinate) (time : Rational)
    (defined : map.Defined (⟨time, ordinate⟩ : Point Rational)) :
    value.first.Defined (Gaussian.Cast.Path.ofCoordinate time) ∧
      value.second.Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  rewrite [value.first_eq, value.second_eq]
  exact ⟨(map.x.horizontal_defined ordinate time).mpr defined.1,
    (map.y.horizontal_defined ordinate time).mpr defined.2⟩

/-- The actual combined quotient denominator is nonzero on the same original map restriction domain. -/
theorem defined (value : Horizontal map ordinate) (time : Rational)
    (admitted : map.Defined (⟨time, ordinate⟩ : Point Rational)) : value.curve.denominatorAt time ≠ 0 := by
  have domains := value.restrictions_defined time admitted
  rewrite [value.denominator_readback]
  exact Gaussian.Field.mul_ne_zero_direct domains.1 domains.2

/-- The same product denominator has exactly the original two-coordinate domain, including singular restrictions. -/
theorem defined_iff (value : Horizontal map ordinate) (time : Rational) :
    value.curve.denominatorAt time ≠ 0 ↔ map.Defined (⟨time, ordinate⟩ : Point Rational) := by
  constructor
  · intro nonzero
    have first : value.first.Defined (Gaussian.Cast.Path.ofCoordinate time) := by
      intro zero
      apply nonzero
      rewrite [value.denominator_readback, zero, Gaussian.Basic.zero_mul]
      rfl
    have second : value.second.Defined (Gaussian.Cast.Path.ofCoordinate time) := by
      intro zero
      apply nonzero
      rewrite [value.denominator_readback, zero, Gaussian.Basic.mul_zero]
      rfl
    rewrite [value.first_eq] at first
    rewrite [value.second_eq] at second
    exact ⟨(map.x.horizontal_defined ordinate time).mp first, (map.y.horizontal_defined ordinate time).mp second⟩
  · exact value.defined time

/-- Combining two original scalar quotients over their product denominator reads their actual Gaussian pair. -/
private theorem pair_quotients (a b c d : Canonical) (bNonzero : b ≠ 0) (dNonzero : d ≠ 0) :
    (a * d + (⟨0, 1⟩ : Canonical) * (c * b)) / (b * d) =
      a / b + (⟨0, 1⟩ : Canonical) * (c / d) := by
  apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.mul_ne_zero_direct bNonzero dNonzero)
  calc
    _ = a * d + (⟨0, 1⟩ : Canonical) * (c * b) :=
      ExplicitField.div_mul_cancel _ (Gaussian.Field.mul_ne_zero_direct bNonzero dNonzero)
    _ = (a / b * b) * d + (⟨0, 1⟩ : Canonical) * ((c / d * d) * b) := by
      rewrite [ExplicitField.div_mul_cancel _ bNonzero, ExplicitField.div_mul_cancel _ dNonzero]
      rfl
    _ = _ := by ring1

/-- The retained original curve reads the two same supplied original rational restrictions. -/
theorem point_restrictions (value : Horizontal map ordinate) (time : Rational)
    (admitted : map.Defined (⟨time, ordinate⟩ : Point Rational)) :
    value.curve.point time = value.first.eval (Gaussian.Cast.Path.ofCoordinate time) +
      (⟨0, 1⟩ : Canonical) * value.second.eval (Gaussian.Cast.Path.ofCoordinate time) := by
  have domains := value.restrictions_defined time admitted
  dsimp only [RationalCurve.point, RationalCurve.numeratorAt]
  rewrite [value.curve_numerator, DensePolynomial.eval_add, DensePolynomial.eval_mul,
    DensePolynomial.eval_scale, DensePolynomial.eval_mul, value.denominator_readback,
    value.firstNumerator_eq, value.firstDenominator_eq, value.secondNumerator_eq,
    value.secondDenominator_eq, dense_eval, dense_eval, dense_eval, dense_eval]
  exact pair_quotients _ _ _ _ domains.1 domains.2

/-- The actual original quotient curve reads the original map at the same horizontal line point. -/
theorem point (value : Horizontal map ordinate) (time : Rational)
    (admitted : map.Defined (⟨time, ordinate⟩ : Point Rational)) :
    value.curve.point time = ⟨(map.eval (⟨time, ordinate⟩ : Point Rational)).x,
      (map.eval (⟨time, ordinate⟩ : Point Rational)).y⟩ := by
  rewrite [value.point_restrictions time admitted, value.first_eq, value.second_eq]
  dsimp only [Gaussian.Cast.Path.ofCoordinate]
  rewrite [map.x.horizontal_eval ordinate time admitted.1, map.y.horizontal_eval ordinate time admitted.2]
  change (⟨(map.eval (⟨time, ordinate⟩ : Point Rational)).x, 0⟩ : Canonical) +
    (⟨0, 1⟩ : Canonical) * ⟨(map.eval (⟨time, ordinate⟩ : Point Rational)).y, 0⟩ = _
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The actual common-denominator quotient derivative is the pair of its original scalar quotient derivatives. -/
private theorem pair_quotient_derivatives (a b c d da db dc dd : Canonical)
    (bNonzero : b ≠ 0) (dNonzero : d ≠ 0) :
    ((da * d + a * dd + (⟨0, 1⟩ : Canonical) * (dc * b + c * db)) * (b * d) -
      (a * d + (⟨0, 1⟩ : Canonical) * (c * b)) * (db * d + b * dd)) / ((b * d) * (b * d)) =
      (da * b - a * db) / (b * b) + (⟨0, 1⟩ : Canonical) * ((dc * d - c * dd) / (d * d)) := by
  have productNonzero := Gaussian.Field.mul_ne_zero_direct bNonzero dNonzero
  have firstNonzero := Gaussian.Field.mul_ne_zero_direct bNonzero bNonzero
  have secondNonzero := Gaussian.Field.mul_ne_zero_direct dNonzero dNonzero
  apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.mul_ne_zero_direct productNonzero productNonzero)
  calc
    _ = (da * d + a * dd + (⟨0, 1⟩ : Canonical) * (dc * b + c * db)) * (b * d) -
        (a * d + (⟨0, 1⟩ : Canonical) * (c * b)) * (db * d + b * dd) :=
      ExplicitField.div_mul_cancel _ (Gaussian.Field.mul_ne_zero_direct productNonzero productNonzero)
    _ = (da * b - a * db) * (d * d) + (⟨0, 1⟩ : Canonical) * ((dc * d - c * dd) * (b * b)) := by ring1
    _ = ((da * b - a * db) / (b * b) * (b * b)) * (d * d) +
        (⟨0, 1⟩ : Canonical) * (((dc * d - c * dd) / (d * d) * (d * d)) * (b * b)) := by
      rewrite [ExplicitField.div_mul_cancel _ firstNonzero, ExplicitField.div_mul_cancel _ secondNonzero]
      rfl
    _ = _ := by ring1

/-- Differentiating the same original cached curve numerator consumes its four original converted tables. -/
private theorem numerator_derivative (value : Horizontal map ordinate) (point : Canonical) :
    (Derivative.derivative value.curve.numerator).eval point =
      (Derivative.derivative value.firstNumerator).eval point * value.secondDenominator.eval point +
        value.firstNumerator.eval point * (Derivative.derivative value.secondDenominator).eval point +
        (⟨0, 1⟩ : Canonical) *
          ((Derivative.derivative value.secondNumerator).eval point * value.firstDenominator.eval point +
            value.secondNumerator.eval point *
              (Derivative.derivative value.firstDenominator).eval point) := by
  rewrite [value.curve_numerator]
  dsimp only [Dense.Gaussian.Derivative.derivative]
  rewrite [Dense.Derivative.eval_derivative_add, Dense.Derivative.eval_derivative_mul,
    Dense.Derivative.eval_derivative_scale, Dense.Derivative.eval_derivative_mul]
  rfl

/-- Differentiating the same original cached product denominator uses the actual two original converted tables. -/
private theorem denominator_derivative (value : Horizontal map ordinate) (point : Canonical) :
    (Derivative.derivative value.curve.denominator).eval point =
      (Derivative.derivative value.firstDenominator).eval point * value.secondDenominator.eval point +
        value.firstDenominator.eval point *
          (Derivative.derivative value.secondDenominator).eval point := by
  rewrite [value.curve_denominator]
  exact Dense.Derivative.eval_derivative_mul _ _ _

/-- Every supplied actual curve differential reads the original pair of horizontal quotient derivatives.

The original differential's retained formal numerator and denominator
identities give the actual quotient rule. Original coefficient conversion
and product differentiation identify both scalar coordinate derivatives;
no derivative equality is inferred merely from pointwise agreement.
-/
theorem tangent_restrictions (value : Horizontal map ordinate) (differential : value.curve.Differential)
    (time : Rational) (admitted : map.Defined (⟨time, ordinate⟩ : Point Rational)) :
    differential.tangent time = value.first.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) +
      (⟨0, 1⟩ : Canonical) * value.second.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) := by
  have domains := value.restrictions_defined time admitted
  rewrite [differential.tangent_readback, numerator_derivative, denominator_derivative]
  dsimp only [RationalCurve.numeratorAt]
  rewrite [value.curve_numerator, DensePolynomial.eval_add, DensePolynomial.eval_mul,
    DensePolynomial.eval_scale, DensePolynomial.eval_mul, value.denominator_readback,
    value.firstNumerator_eq, value.firstDenominator_eq, value.secondNumerator_eq, value.secondDenominator_eq]
  simp only [dense_eval, dense_derivative]
  exact pair_quotient_derivatives _ _ _ _ _ _ _ _ domains.1 domains.2

/-- The actual supplied curve derivative reads the original map's genuine first-coordinate partials.

The source point is the same original horizontal line point. The supplied
first-partial bank and original quotient differential remain inputs; its
Jacobian need not be invertible, including constant or rank-one maps.
-/
theorem tangent_of_partials (value : Horizontal map ordinate) (differential : value.curve.Differential)
    (partials : FirstDerivatives) (equations : FirstDerivatives.Equations map partials) (time : Rational)
    (admitted : map.Defined (⟨time, ordinate⟩ : Point Rational)) :
    differential.tangent time =
      ⟨((partials.get 0).get 0).eval (Point.environment (⟨time, ordinate⟩ : Point Rational)),
        ((partials.get 0).get 1).eval (Point.environment (⟨time, ordinate⟩ : Point Rational))⟩ := by
  rewrite [value.tangent_restrictions differential time admitted, value.first_eq, value.second_eq]
  dsimp only [Gaussian.Cast.Path.ofCoordinate]
  rewrite [map.x.horizontal_derivative_eval ordinate time admitted.1,
    map.y.horizontal_derivative_eval ordinate time admitted.2,
    equations 0 0, equations 0 1]
  change (⟨(map.x.derivative 0).eval (Point.environment (⟨time, ordinate⟩ : Point Rational)), 0⟩ : Canonical) +
      (⟨0, 1⟩ : Canonical) * ⟨(map.y.derivative 0).eval (Point.environment (⟨time, ordinate⟩ : Point Rational)), 0⟩ =
    ⟨(map.x.derivative 0).eval (Point.environment (⟨time, ordinate⟩ : Point Rational)),
      (map.y.derivative 0).eval (Point.environment (⟨time, ordinate⟩ : Point Rational))⟩
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- A supplied original full expression bank contributes its exact stored first projection to the quotient tangent. -/
theorem tangent (value : Horizontal map ordinate) (differential : value.curve.Differential)
    (expressions : Expressions map) (time : Rational)
    (admitted : map.Defined (⟨time, ordinate⟩ : Point Rational)) :
    differential.tangent time =
      ⟨((expressions.first.get 0).get 0).eval (Point.environment (⟨time, ordinate⟩ : Point Rational)),
        ((expressions.first.get 0).get 1).eval (Point.environment (⟨time, ordinate⟩ : Point Rational))⟩ :=
  value.tangent_of_partials differential expressions.first expressions.first_eq time admitted

/-- Composition transports the same supplied quotient tangent through the actual outer Jacobian.

Both horizontal restrictions retain their original rational maps and
independently supplied curve differentials. The original composite-map
identity and genuine denominator domains derive the chain rule from the
three retained first-partial banks; no replacement curve is constructed.
-/
theorem tangent_compose {outer inner composite : RationalMap}
    (original : composite = outer.compose inner)
    (source : Horizontal inner ordinate) (target : Horizontal composite ordinate)
    (sourceDifferential : source.curve.Differential) (targetDifferential : target.curve.Differential)
    (outerExpressions : Expressions outer) (innerExpressions : Expressions inner)
    (compositeExpressions : Expressions composite) (time : Rational)
    (innerDefined : inner.Defined (⟨time, ordinate⟩ : Point Rational))
    (outerDefined : outer.Defined (inner.eval (⟨time, ordinate⟩ : Point Rational))) :
    (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational) =
      Point.Vector.transform
        (Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions.eval
          (Point.environment (inner.eval (⟨time, ordinate⟩ : Point Rational))) outerExpressions.jacobian)
        ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩ := by
  cases original
  rewrite [target.tangent targetDifferential compositeExpressions time
    (compose_defined outer inner _ innerDefined outerDefined),
    source.tangent sourceDifferential innerExpressions time innerDefined, outerExpressions.jacobian_eq]
  apply Point.ext
  · exact outerExpressions.first_compose innerExpressions compositeExpressions _ innerDefined outerDefined 0 0
  · exact outerExpressions.first_compose innerExpressions compositeExpressions _ innerDefined outerDefined 0 1

end Horizontal

end Purelib.Geometry.Plane.Point.RationalMap

namespace Purelib.Geometry.Plane.Point.RationalMap.Horizontal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- An actual retained rational composition transports both original quotient tangents through supplied first jets.

The original horizontal restrictions, their independently saved quotient
Differentials and all three first-bank equations remain operands. The
construction witness and actual denominator domains derive the chain rule;
no literal composite-table equality or unused second/inverse bank is
required. Signed and zero parameter speeds remain in the original tangents.
-/
theorem tangent_of_realization {outer inner composite : RationalMap} {ordinate : Rational}
    {clearing : Source (Point.environment inner)}
    (actual : Composition.Realization outer inner clearing composite)
    (source : Horizontal inner ordinate) (target : Horizontal composite ordinate)
    (sourceDifferential : source.curve.Differential) (targetDifferential : target.curve.Differential)
    (outerFirst : FirstDerivatives) (outerEquations : FirstDerivatives.Equations outer outerFirst)
    (innerFirst : FirstDerivatives) (innerEquations : FirstDerivatives.Equations inner innerFirst)
    (compositeFirst : FirstDerivatives) (compositeEquations : FirstDerivatives.Equations composite compositeFirst)
    (time : Rational) (innerDefined : inner.Defined (⟨time, ordinate⟩ : Point Rational))
    (outerDefined : outer.Defined (inner.eval (⟨time, ordinate⟩ : Point Rational))) :
    (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational) =
      Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment (inner.eval (⟨time, ordinate⟩ : Point Rational)))
          (⟨(outerFirst.get 0).get 0, (outerFirst.get 1).get 0,
            (outerFirst.get 0).get 1, (outerFirst.get 1).get 1⟩ :
              Matrix (RationalFunction 2)))
        (⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩ : Point Rational) := by
  rewrite [target.tangent_of_partials targetDifferential compositeFirst compositeEquations time
    (actual.defined _ innerDefined outerDefined),
    source.tangent_of_partials sourceDifferential innerFirst innerEquations time innerDefined]
  apply Point.ext
  · exact actual.first_compose_of_partials outerFirst outerEquations innerFirst innerEquations
      compositeFirst compositeEquations _ innerDefined outerDefined 0 0
  · exact actual.first_compose_of_partials outerFirst outerEquations innerFirst innerEquations
      compositeFirst compositeEquations _ innerDefined outerDefined 0 1

section DenominatorBounds

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Floors for the two original coordinate denominators bound the retained horizontal quotient's quadrance.

The actual cached product-denominator reading supplies the estimate.
Nonnegative floors preserve zero cases; a subsequent positive-floor
consumer must provide positivity rather than infer it from cancellation.
-/
theorem denominator_lower {map : RationalMap} {ordinate : Rational}
    (value : Horizontal map ordinate) (time firstFloor lastFloor : Rational)
    (firstNonnegative : 0 ≤ firstFloor) (lastNonnegative : 0 ≤ lastFloor)
    (firstBound : firstFloor ≤ map.x.denominator.eval (Point.environment (⟨time, ordinate⟩ : Point Rational)))
    (lastBound : lastFloor ≤ map.y.denominator.eval (Point.environment (⟨time, ordinate⟩ : Point Rational))) :
    (firstFloor * lastFloor) ^ 2 ≤ (value.curve.denominatorAt time).normSq := by
  have product := Arithmetic.mul_le_mul_direct firstBound lastBound lastNonnegative
    (firstNonnegative.trans firstBound)
  have squared := Arithmetic.pow_le_pow_direct
    (Arithmetic.mul_nonneg_direct firstNonnegative lastNonnegative) product 2
  rewrite [value.denominator_coordinates]
  exact squared.trans_eq (by dsimp only [Canonical.normSq]; ring1)

/-- Squared floors for both original coordinate denominators bound the same retained quotient's quadrance.

Both supplied floors are nonnegative and concern the actual coordinate
denominator tables at the same original horizontal point. The cached
product-denominator identity retains their signs without requiring the
individual denominator readings to be positive or at least one.
-/
theorem denominator_sq_lower {map : RationalMap} {ordinate : Rational}
    (value : Horizontal map ordinate) (time firstFloor lastFloor : Rational)
    (firstNonnegative : 0 ≤ firstFloor) (lastNonnegative : 0 ≤ lastFloor)
    (firstBound : firstFloor ≤ map.x.denominator.eval
      (Point.environment (⟨time, ordinate⟩ : Point Rational)) ^ 2)
    (lastBound : lastFloor ≤ map.y.denominator.eval
      (Point.environment (⟨time, ordinate⟩ : Point Rational)) ^ 2) :
    firstFloor * lastFloor ≤ (value.curve.denominatorAt time).normSq := by
  have product := Arithmetic.mul_le_mul_direct firstBound lastBound lastNonnegative
    (firstNonnegative.trans firstBound)
  rewrite [value.denominator_coordinates]
  exact product.trans_eq (by dsimp only [Canonical.normSq]; ring1)

end DenominatorBounds

section BoundaryJets

open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)

/-- A constant scalar restriction has zero formal quotient jet on its original denominator domain.

The auxiliary quotient uses exactly the retained converted scalar tables.
The existing finite interval identity theorem supplies coefficient equality;
all auxiliary reference curves and differentials are erased proof data.
-/
private theorem scalar_constant_jet (expression : RationalPolynomial)
    (numerator denominator : DensePolynomial Canonical)
    (numeratorOriginal : numerator = dense expression.numerator)
    (denominatorOriginal : denominator = dense expression.denominator)
    (first last constant : Rational) (proper : first < last)
    (samples : ∀ input, first ≤ input → input ≤ last →
      expression.Defined ⟨input, 0⟩ ∧ expression.eval ⟨input, 0⟩ = ⟨constant, 0⟩)
    (time : Rational) (defined : expression.Defined ⟨time, 0⟩) :
    expression.derivativeEval ⟨time, 0⟩ = 0 := by
  let scalar : RationalCurve := ⟨numerator, denominator⟩
  let original := RationalCurve.Differential.ofCurve scalar
  let point : Canonical := ⟨constant, 0⟩
  let reference : RationalCurve := ⟨DensePolynomial.constant point, DensePolynomial.constant 1⟩
  let referenceDifferential := RationalCurve.Differential.ofCurve reference
  have scalarDefined (input : Rational) (domain : expression.Defined ⟨input, 0⟩) :
      scalar.denominatorAt input ≠ 0 := by
    change denominator.eval ⟨input, 0⟩ ≠ 0
    rewrite [denominatorOriginal, dense_eval]
    exact domain
  have scalarPoint (input : Rational) : scalar.point input = expression.eval ⟨input, 0⟩ := by
    change numerator.eval ⟨input, 0⟩ * (denominator.eval ⟨input, 0⟩)⁻¹ = _
    rewrite [numeratorOriginal, denominatorOriginal, dense_eval, dense_eval]
    rfl
  have referenceDefined (input : Rational) : reference.denominatorAt input ≠ 0 := by
    change (DensePolynomial.constant (1 : Canonical)).eval ⟨input, 0⟩ ≠ 0
    rewrite [DensePolynomial.eval_constant]
    decide
  have referencePoint (input : Rational) : reference.point input = point := by
    change (DensePolynomial.constant point).eval ⟨input, 0⟩ *
      ((DensePolynomial.constant (1 : Canonical)).eval ⟨input, 0⟩)⁻¹ = point
    rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant,
      (by decide : (1 : Canonical)⁻¹ = 1), Gaussian.Basic.mul_one]
    rfl
  have referenceJet : referenceDifferential.tangent time = 0 := by
    rewrite [referenceDifferential.tangent_readback]
    have zero (scalar : Canonical) :
        (Derivative.derivative (DensePolynomial.constant scalar)).eval ⟨time, 0⟩ = 0 :=
      Dense.Power.eval_derivative_constant scalar _
    change ((Derivative.derivative (DensePolynomial.constant point)).eval ⟨time, 0⟩ *
        (DensePolynomial.constant (1 : Canonical)).eval ⟨time, 0⟩ -
      (DensePolynomial.constant point).eval ⟨time, 0⟩ *
        (Derivative.derivative (DensePolynomial.constant (1 : Canonical))).eval ⟨time, 0⟩) /
      ((DensePolynomial.constant (1 : Canonical)).eval ⟨time, 0⟩ *
        (DensePolynomial.constant (1 : Canonical)).eval ⟨time, 0⟩) = 0
    rewrite [zero, zero, DensePolynomial.eval_constant, DensePolynomial.eval_constant]
    change ((0 : Canonical) * 1 - point * 0) * (1 * 1)⁻¹ = 0
    ring1
  have same := RationalCurve.Differential.tangent_eq_of_interval referenceDifferential original first last proper
    (fun input lower upper => ⟨referenceDefined input, scalarDefined input (samples input lower upper).1,
      (scalarPoint input).trans ((samples input lower upper).2.trans (referencePoint input).symm)⟩)
    time (referenceDefined time) (scalarDefined time defined)
  have actual : original.tangent time = expression.derivativeEval ⟨time, 0⟩ := by
    rewrite [original.tangent_readback]
    change ((Derivative.derivative numerator).eval ⟨time, 0⟩ * denominator.eval ⟨time, 0⟩ -
      numerator.eval ⟨time, 0⟩ * (Derivative.derivative denominator).eval ⟨time, 0⟩) /
        (denominator.eval ⟨time, 0⟩ * denominator.eval ⟨time, 0⟩) = _
    rewrite [numeratorOriginal, denominatorOriginal, dense_derivative, dense_derivative, dense_eval, dense_eval]
    rfl
  exact actual.symm.trans (same.trans referenceJet)

/-- Constancy of one original map coordinate on a proper interval annihilates that retained quotient tangent component.

Both endpoint parameters are covered by the same closed-interval premise.
The original map, horizontal conversion caches, supplied Differential and
first bank remain operands; true denominator domains are not inferred from
constancy, and the other coordinate may vary freely.
-/
theorem coordinate_tangent_of_constant_interval {map : RationalMap} {ordinate : Rational}
    (value : Horizontal map ordinate) (differential : value.curve.Differential)
    (firsts : FirstDerivatives) (equations : FirstDerivatives.Equations map firsts)
    (component : Fin 2) (first last constant : Rational) (proper : first < last)
    (domains : ∀ input, first ≤ input → input ≤ last → map.Defined (⟨input, ordinate⟩ : Point Rational))
    (constantOn : ∀ input, first ≤ input → input ≤ last →
      Point.environment (map.eval (⟨input, ordinate⟩ : Point Rational)) component = constant)
    (time : Rational) (defined : map.Defined (⟨time, ordinate⟩ : Point Rational)) :
    Point.environment (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Point Rational)
      component = 0 := by
  have components : component = 0 ∨ component = 1 := (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) component
  rcases components with rfl | rfl
  · have scalar := scalar_constant_jet value.first value.firstNumerator value.firstDenominator
      value.firstNumerator_eq value.firstDenominator_eq first last constant proper
      (fun input lower upper => ⟨(value.restrictions_defined input (domains input lower upper)).1, by
        rewrite [value.first_eq]
        apply (map.x.horizontal_eval ordinate input (domains input lower upper).1).trans
        exact congrArg (fun scalar : Rational => (⟨scalar, 0⟩ : Canonical)) (constantOn input lower upper)⟩)
      time (value.restrictions_defined time defined).1
    rewrite [value.first_eq, RationalFunction.horizontal_derivative_eval _ _ _ defined.1] at scalar
    rewrite [value.tangent_of_partials differential firsts equations time defined]
    change ((firsts.get 0).get 0).eval (Point.environment (⟨time, ordinate⟩ : Point Rational)) = 0
    rewrite [equations 0 0]
    exact congrArg Canonical.re scalar
  · have scalar := scalar_constant_jet value.second value.secondNumerator value.secondDenominator
      value.secondNumerator_eq value.secondDenominator_eq first last constant proper
      (fun input lower upper => ⟨(value.restrictions_defined input (domains input lower upper)).2, by
        rewrite [value.second_eq]
        apply (map.y.horizontal_eval ordinate input (domains input lower upper).2).trans
        exact congrArg (fun scalar : Rational => (⟨scalar, 0⟩ : Canonical)) (constantOn input lower upper)⟩)
      time (value.restrictions_defined time defined).2
    rewrite [value.second_eq, RationalFunction.horizontal_derivative_eval _ _ _ defined.2] at scalar
    rewrite [value.tangent_of_partials differential firsts equations time defined]
    change ((firsts.get 0).get 1).eval (Point.environment (⟨time, ordinate⟩ : Point Rational)) = 0
    rewrite [equations 0 1]
    exact congrArg Canonical.re scalar

/-- A genuinely constant composed boundary gate annihilates the same retained source-curve tangent.

The actual map realization, both horizontal curve caches and independently
retained Differentials remain operands. All three genuine first banks and
true source/outer domains supply the chain rule. Constancy concerns one
actual outer coordinate along the whole proper closed interval; the other
coordinate may vary, and signed or zero source speeds are preserved.
-/
theorem gate_annihilates_of_interval {outer inner composite : RationalMap} {ordinate : Rational}
    {clearing : Source (Point.environment inner)}
    (actual : Composition.Realization outer inner clearing composite)
    (source : Horizontal inner ordinate) (target : Horizontal composite ordinate)
    (sourceDifferential : source.curve.Differential) (targetDifferential : target.curve.Differential)
    (outerFirst : FirstDerivatives) (outerEquations : FirstDerivatives.Equations outer outerFirst)
    (innerFirst : FirstDerivatives) (innerEquations : FirstDerivatives.Equations inner innerFirst)
    (compositeFirst : FirstDerivatives) (compositeEquations : FirstDerivatives.Equations composite compositeFirst)
    (component : Fin 2) (first last constant : Rational) (proper : first < last)
    (domains : ∀ input, first ≤ input → input ≤ last →
      inner.Defined (⟨input, ordinate⟩ : Point Rational) ∧
        outer.Defined (inner.eval (⟨input, ordinate⟩ : Point Rational)))
    (constantOn : ∀ input, first ≤ input → input ≤ last →
      Point.environment (outer.eval (inner.eval (⟨input, ordinate⟩ : Point Rational))) component = constant)
    (time : Rational) (innerDefined : inner.Defined (⟨time, ordinate⟩ : Point Rational))
    (outerDefined : outer.Defined (inner.eval (⟨time, ordinate⟩ : Point Rational))) :
    ((outerFirst.get 0).get component).eval
        (Point.environment (inner.eval (⟨time, ordinate⟩ : Point Rational))) * (sourceDifferential.tangent time).re +
      ((outerFirst.get 1).get component).eval
        (Point.environment (inner.eval (⟨time, ordinate⟩ : Point Rational))) *
          (sourceDifferential.tangent time).im = 0 := by
  have constantComposite (input : Rational) (lower : first ≤ input) (upper : input ≤ last) :
      Point.environment (composite.eval (⟨input, ordinate⟩ : Point Rational)) component = constant :=
    (congrArg (fun point : Point Rational => Point.environment point component)
      (actual.eval _ (domains input lower upper).1 (domains input lower upper).2)).trans
        (constantOn input lower upper)
  have zero := target.coordinate_tangent_of_constant_interval targetDifferential compositeFirst compositeEquations
    component first last constant proper
    (fun input lower upper => actual.defined _ (domains input lower upper).1 (domains input lower upper).2)
    constantComposite time (actual.defined _ innerDefined outerDefined)
  have chain := tangent_of_realization actual source target sourceDifferential targetDifferential
    outerFirst outerEquations innerFirst innerEquations compositeFirst compositeEquations time innerDefined outerDefined
  have components : component = 0 ∨ component = 1 := (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) component
  rcases components with rfl | rfl
  · exact (congrArg Point.x chain).symm.trans zero
  · exact (congrArg Point.y chain).symm.trans zero

end BoundaryJets

end Purelib.Geometry.Plane.Point.RationalMap.Horizontal

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Horizontal

section

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Original map second partials read the actual acceleration of its same retained horizontal curve.

The supplied curve Differential and its original tangent-curve Differential
remain the velocity and acceleration owners. Actual first/second tables and
a proper interval of genuine map domains derive the formal second jet,
including either endpoint. The finite quotient identity engine compares
the original velocity curves; no derivative follows from sampled points or
a replacement preparation, map, metric or observer.
-/
theorem acceleration_of_partials {map : RationalMap} {ordinate : Rational}
    (horizontal : Horizontal map ordinate) (source : horizontal.curve.Differential)
    {velocityCurve : RationalCurve} (velocity : velocityCurve.Differential)
    (velocityOriginal : velocityCurve = source.tangentCurve)
    (firsts : FirstDerivatives) (firstEquations : FirstDerivatives.Equations map firsts)
    (seconds : SecondDerivatives)
    (secondEquations : ∀ direction previous component,
      ((seconds.get direction).get previous).get component = ((firsts.get previous).get component).derivative direction)
    (first last : Rational) (proper : first < last)
    (domains : ∀ time, first ≤ time → time ≤ last → map.Defined (⟨time, ordinate⟩ : Point Rational))
    (time : Rational) (defined : map.Defined (⟨time, ordinate⟩ : Point Rational)) :
    (⟨(((seconds.get 0).get 0).get 0).eval (Point.environment (⟨time, ordinate⟩ : Point Rational)),
      (((seconds.get 0).get 0).get 1).eval (Point.environment (⟨time, ordinate⟩ : Point Rational))⟩ : Point Rational) =
      ⟨(velocity.tangent time).re, (velocity.tangent time).im⟩ := by
  let partialMap : RationalMap := ⟨(firsts.get 0).get 0, (firsts.get 0).get 1⟩
  let partialHorizontal := Horizontal.ofMap partialMap ordinate
  let reference := RationalCurve.Differential.ofCurve partialHorizontal.curve
  have component (index : Fin 2) : Point.environment partialMap index = (firsts.get 0).get index := by
    rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) index with rfl | rfl <;> rfl
  have partialDefined (input : Rational) (domain : map.Defined (⟨input, ordinate⟩ : Point Rational)) :
      partialMap.Defined (⟨input, ordinate⟩ : Point Rational) := by
    constructor
    · change ((firsts.get 0).get 0).Defined _
      rewrite [firstEquations 0 0]
      exact RationalFunction.defined_derivative 0 _ _ domain.1
    · change ((firsts.get 0).get 1).Defined _
      rewrite [firstEquations 0 1]
      exact RationalFunction.defined_derivative 0 _ _ domain.2
  have velocityDefined (input : Rational) (domain : map.Defined (⟨input, ordinate⟩ : Point Rational)) :
      velocityCurve.denominatorAt input ≠ 0 :=
    (congrArg (fun curve : RationalCurve => curve.denominatorAt input) velocityOriginal).trans_ne
      (source.tangentCurve_defined input (horizontal.defined input domain))
  have samples (input : Rational) (lower : first ≤ input) (upper : input ≤ last) :
      velocityCurve.denominatorAt input ≠ 0 ∧ partialHorizontal.curve.denominatorAt input ≠ 0 ∧
        partialHorizontal.curve.point input = velocityCurve.point input := by
    have domain := domains input lower upper
    have tangent := horizontal.tangent_of_partials source firsts firstEquations input domain
    have point := (congrArg (fun curve : RationalCurve => curve.point input) velocityOriginal).trans
      (source.tangentCurve_point input)
    exact ⟨velocityDefined input domain, partialHorizontal.defined input (partialDefined input domain),
      (partialHorizontal.point input (partialDefined input domain)).trans (tangent.symm.trans point.symm)⟩
  have same := RationalCurve.Differential.tangent_eq_of_interval velocity reference first last proper samples time
    (velocityDefined time defined) (partialHorizontal.defined time (partialDefined time defined))
  let partials : FirstDerivatives := vectorOfFn fun direction => (seconds.get direction).get 0
  have equations : FirstDerivatives.Equations partialMap partials := by
    intro direction index
    change ((vectorOfFn fun direction => (seconds.get direction).get 0).get direction).get index = _
    rewrite [vectorOfFn_apply]
    exact (secondEquations direction 0 index).trans
      (congrArg (fun expression : RationalFunction 2 => expression.derivative direction) (component index).symm)
  have jet := partialHorizontal.tangent_of_partials reference partials equations time (partialDefined time defined)
  have row := congrArg (fun values : VectorData (RationalFunction 2) 2 =>
    (⟨(values.get 0).eval (Point.environment (⟨time, ordinate⟩ : Point Rational)),
      (values.get 1).eval (Point.environment (⟨time, ordinate⟩ : Point Rational))⟩ : Point Rational))
      (vectorOfFn_apply (fun direction => (seconds.get direction).get 0) 0)
  exact row.symm.trans ((congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) jet).symm.trans
    (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) same))

end

section

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Point.Vector (transform)

/-- An actual retained map composition transports both original curve accelerations by the full second chain rule.

The supplied input/result Horizontals, first Differential caches and their
source-owned tangent Differentials retain every velocity and acceleration.
The same guarded realization and original outer first/second tables supply
the Jacobian and Hessian terms on genuine domains. A proper finite interval
identifies the formal second jets; no map, derivative bank, source or
observer is constructed by this proof-only reader.
-/
theorem second_tangent_of_realization {outer inner result : RationalMap} {ordinate : Rational}
    {clearing : Source (Point.environment inner)} (realization : Composition.Realization outer inner clearing result)
    (input : Horizontal inner ordinate) (output : Horizontal result ordinate)
    (inputDifferential : input.curve.Differential) (outputDifferential : output.curve.Differential)
    {inputVelocityCurve outputVelocityCurve : RationalCurve}
    (inputAcceleration : inputVelocityCurve.Differential) (outputAcceleration : outputVelocityCurve.Differential)
    (inputOriginal : inputVelocityCurve = inputDifferential.tangentCurve)
    (outputOriginal : outputVelocityCurve = outputDifferential.tangentCurve)
    (expressions : Expressions outer)
    (inputFirst : FirstDerivatives) (inputEquations : FirstDerivatives.Equations inner inputFirst)
    (outputFirst : FirstDerivatives) (outputEquations : FirstDerivatives.Equations result outputFirst)
    (first last : Rational) (proper : first < last)
    (domains : ∀ time, first ≤ time → time ≤ last →
      inner.Defined (⟨time, ordinate⟩ : Point Rational) ∧
        outer.Defined (inner.eval (⟨time, ordinate⟩ : Point Rational)))
    (time : Rational) (defined : inner.Defined (⟨time, ordinate⟩ : Point Rational))
    (outerDefined : outer.Defined (inner.eval (⟨time, ordinate⟩ : Point Rational))) :
    let point := inner.eval (⟨time, ordinate⟩ : Point Rational)
    let velocity : Point Rational := ⟨(inputDifferential.tangent time).re, (inputDifferential.tangent time).im⟩
    let acceleration : Point Rational :=
      ⟨(inputAcceleration.tangent time).re, (inputAcceleration.tangent time).im⟩
    let jacobian := Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian
    let variation := Matrix.add
      (Matrix.scalarScale velocity.x
        (Matrix.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 0)))
      (Matrix.scalarScale velocity.y
        (Matrix.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 1)))
    let firstTerm := transform variation velocity
    let lastTerm := transform jacobian acceleration
    (⟨(outputAcceleration.tangent time).re, (outputAcceleration.tangent time).im⟩ : Point Rational) =
      ⟨firstTerm.x + lastTerm.x, firstTerm.y + lastTerm.y⟩ := by
  let parameter : Point Rational := ⟨time, ordinate⟩
  let environment := Point.environment parameter
  let mapped := Point.environment (inner.eval parameter)
  let velocity : Point Rational := ⟨(inputDifferential.tangent time).re, (inputDifferential.tangent time).im⟩
  let acceleration : Point Rational :=
    ⟨(inputAcceleration.tangent time).re, (inputAcceleration.tangent time).im⟩
  have second {map : RationalMap} (horizontal : Horizontal map ordinate) (source : horizontal.curve.Differential)
      {curve : RationalCurve} (tangent : curve.Differential) (original : curve = source.tangentCurve)
      (firsts : FirstDerivatives) (equations : FirstDerivatives.Equations map firsts)
      (domain : ∀ value, first ≤ value → value ≤ last → map.Defined (⟨value, ordinate⟩ : Point Rational))
      (actualDomain : map.Defined parameter) :
      (⟨(((map.x.derivative 0).derivative 0).eval environment),
        (((map.y.derivative 0).derivative 0).eval environment)⟩ : Point Rational) =
        ⟨(tangent.tangent time).re, (tangent.tangent time).im⟩ := by
    let seconds : SecondDerivatives := vectorOfFn fun direction => vectorOfFn fun previous =>
      vectorOfFn fun component => (((firsts.get previous).get component).derivative direction)
    have retained (direction previous component : Fin 2) :
        ((seconds.get direction).get previous).get component =
          (((firsts.get previous).get component).derivative direction) := by
      dsimp only [seconds]
      rewrite [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
      rfl
    have actual := horizontal.acceleration_of_partials source tangent original firsts equations seconds retained
      first last proper domain time actualDomain
    rewrite [retained 0 0 0, retained 0 0 1, equations 0 0, equations 0 1] at actual
    exact actual
  have inputSecond := second input inputDifferential inputAcceleration inputOriginal inputFirst inputEquations
    (fun value lower upper => (domains value lower upper).1) defined
  have outputSecond := second output outputDifferential outputAcceleration outputOriginal outputFirst outputEquations
    (fun value lower upper => realization.defined _ (domains value lower upper).1 (domains value lower upper).2)
    (realization.defined _ defined outerDefined)
  have inputTangent := input.tangent_of_partials inputDifferential inputFirst inputEquations time defined
  rewrite [inputEquations 0 0, inputEquations 0 1] at inputTangent
  have jets (component : Fin 2) :
      ((Point.environment inner component).derivative 0).eval environment = Point.environment velocity component ∧
      (((Point.environment inner component).derivative 0).derivative 0).eval environment =
        Point.environment acceleration component := by
    rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) component with rfl | rfl
    · exact ⟨(congrArg Canonical.re inputTangent).symm, congrArg Point.x inputSecond⟩
    · exact ⟨(congrArg Canonical.im inputTangent).symm, congrArg Point.y inputSecond⟩
  have component (index : Fin 2) :
      (((Point.environment result index).derivative 0).derivative 0).eval environment =
        (((expressions.second.get 0).get 0).get index).eval mapped * velocity.x * velocity.x +
        (((expressions.second.get 1).get 0).get index).eval mapped * velocity.y * velocity.x +
        ((((expressions.second.get 0).get 1).get index).eval mapped * velocity.x * velocity.y +
          (((expressions.second.get 1).get 1).get index).eval mapped * velocity.y * velocity.y) +
        (((expressions.first.get 0).get index).eval mapped * acceleration.x +
          ((expressions.first.get 1).get index).eval mapped * acceleration.y) := by
    let coordinate := Point.environment outer index
    have original : RationalFunction.Composition.Realization coordinate clearing (Point.environment result index) := by
      let _ : Decidable (index = 0) := inferInstance
      by_cases zero : index = 0
      · cases zero
        exact realization.first
      · have one : index = 1 :=
          ((by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) index).resolve_left zero
        cases one
        exact realization.second
    have agree (axis : Fin 2) : mapped axis = (Point.environment inner axis).eval environment :=
      inner.coordinate_eval parameter axis
    have domain := RationalFunction.defined_congr coordinate mapped
      (fun axis => (Point.environment inner axis).eval environment) agree
      (outer.coordinate_defined _ outerDefined index)
    have actual := original.second_derivative_eval environment (Composition.source_defined inner clearing _ defined)
      domain 0 0
    have reading (coefficient : RationalFunction 2) :
        coefficient.eval (fun axis => (Point.environment inner axis).eval environment) = coefficient.eval mapped :=
      RationalFunction.eval_congr coefficient _ _ (fun axis => (agree axis).symm)
    have outerSecond (direction previous : Fin 2) :
        (((expressions.second.get direction).get previous).get index).eval mapped =
          ((coordinate.derivative previous).derivative direction).eval mapped :=
      congrArg (fun coefficient : RationalFunction 2 => coefficient.eval mapped)
        (expressions.second_original direction previous index)
    have outerFirst (direction : Fin 2) : ((expressions.first.get direction).get index).eval mapped =
        (coordinate.derivative direction).eval mapped :=
      congrArg (fun coefficient : RationalFunction 2 => coefficient.eval mapped) (expressions.first_eq direction index)
    repeat rewrite [reading] at actual
    rewrite [← outerSecond 0 0, ← outerSecond 1 0, ← outerSecond 0 1, ← outerSecond 1 1,
      ← outerFirst 0, ← outerFirst 1, (jets 0).1, (jets 1).1, (jets 0).2, (jets 1).2] at actual
    exact actual
  apply outputSecond.symm.trans
  dsimp only
  rewrite [expressions.jacobian_eq, expressions.jacobianDerivatives_eq 0, expressions.jacobianDerivatives_eq 1]
  apply Point.ext
  · exact (component 0).trans (by
      dsimp only [transform, Matrix.RationalFunctions.eval, Matrix.map, Matrix.add, Matrix.scalarScale]
      ring1)
  · exact (component 1).trans (by
      dsimp only [transform, Matrix.RationalFunctions.eval, Matrix.map, Matrix.add, Matrix.scalarScale]
      ring1)

end

end Purelib.Geometry.Plane.Point.RationalMap.Horizontal

end

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Horizontal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point.Vector (scale transform)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)

/-- Original signed ray readings follow the retained composition through its same admitted outer Jacobian.

Both horizontal curves, their actual Differentials, the composition clearing
and all three first banks remain operands. The source point identifies the
original outer Differential; no nonzero position or invertible inner map is
required. Signed or zero speeds remain valid, while positive ray factors are
separate geometric evidence for a subsequent sector comparison.
-/
theorem ray_of_realization {outer inner composite : RationalMap} {ordinate : Rational}
    {clearing : Source (Point.environment inner)}
    (actual : Composition.Realization outer inner clearing composite)
    (source : Horizontal inner ordinate) (target : Horizontal composite ordinate)
    (sourceDifferential : source.curve.Differential) (targetDifferential : target.curve.Differential)
    (expressions : Expressions outer) {point : Point Rational} {admitted : expressions.Admitted point}
    (data : Differential expressions point admitted)
    (innerFirst : FirstDerivatives) (innerEquations : FirstDerivatives.Equations inner innerFirst)
    (compositeFirst : FirstDerivatives) (compositeEquations : FirstDerivatives.Equations composite compositeFirst)
    (time : Rational) (innerDefined : inner.Defined (⟨time, ordinate⟩ : Point Rational))
    (pointOriginal : inner.eval (⟨time, ordinate⟩ : Point Rational) = point)
    (sourceRay targetRay : Point Rational) (sourceSpeed targetSpeed factor : Rational)
    (sourceOriginal : sourceRay = scale sourceSpeed
      (⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩ : Point Rational))
    (targetOriginal : targetRay = scale targetSpeed
      (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational))
    (speeds : targetSpeed = factor * sourceSpeed) :
    targetRay = scale factor (transform data.jacobian sourceRay) := by
  have chain := tangent_of_realization actual source target sourceDifferential targetDifferential
    expressions.first expressions.first_eq innerFirst innerEquations compositeFirst compositeEquations
    time innerDefined (Eq.mpr (congrArg outer.Defined pointOriginal) admitted.1)
  rewrite [pointOriginal, ← expressions.jacobian_eq, ← data.jacobian_eq] at chain
  calc
    targetRay = scale targetSpeed
        (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational) :=
      targetOriginal
    _ = scale (factor * sourceSpeed) (transform data.jacobian
        (⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩ : Point Rational)) := by
      rewrite [speeds, chain]
      rfl
    _ = scale factor (transform data.jacobian (scale sourceSpeed
        (⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩ : Point Rational))) := by
      apply Point.ext <;> dsimp only [scale, transform] <;> ring1
    _ = scale factor (transform data.jacobian sourceRay) :=
      congrArg (fun ray => scale factor (transform data.jacobian ray)) sourceOriginal.symm

end Purelib.Geometry.Plane.Point.RationalMap.Horizontal

end

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Horizontal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Genuine finite-interval agreement identifies the signed tangents of retained rational reparameterizations.

All four original Horizontal and Differential owners remain supplied.
The actual parameter realization and its value and first-jet readbacks
supply the chain rule. A proper finite interval identifies the two original
quotient jets through finite coefficient comparison; no pointwise equality
is differentiated. Negative and zero speeds are allowed, and no source
position, tangent or whole path is assumed nonzero.
-/
theorem tangent_eq_of_reparameterization
    {firstMap lastMap parameterMap resultMap : RationalMap} {firstOrdinate lastOrdinate : Rational}
    {clearing : RationalFunction.Composition.Source (Point.environment parameterMap)}
    (actual : Composition.Realization lastMap parameterMap clearing resultMap)
    (first : Horizontal firstMap firstOrdinate) (last : Horizontal lastMap lastOrdinate)
    (parameter : Horizontal parameterMap firstOrdinate) (result : Horizontal resultMap firstOrdinate)
    (firstDifferential : first.curve.Differential) (lastDifferential : last.curve.Differential)
    (parameterDifferential : parameter.curve.Differential) (resultDifferential : result.curve.Differential)
    (lastFirst : FirstDerivatives) (lastEquations : FirstDerivatives.Equations lastMap lastFirst)
    (parameterFirst : FirstDerivatives) (parameterEquations : FirstDerivatives.Equations parameterMap parameterFirst)
    (resultFirst : FirstDerivatives) (resultEquations : FirstDerivatives.Equations resultMap resultFirst)
    (mappedTime : Rational → Rational) (lower upper : Rational) (proper : lower < upper)
    (parameters : ∀ time, lower ≤ time → time ≤ upper →
      parameterMap.Defined (⟨time, firstOrdinate⟩ : Point Rational) ∧
        parameterMap.eval (⟨time, firstOrdinate⟩ : Point Rational) =
          (⟨mappedTime time, lastOrdinate⟩ : Point Rational))
    (domains : ∀ time, lower ≤ time → time ≤ upper →
      firstMap.Defined (⟨time, firstOrdinate⟩ : Point Rational) ∧
        lastMap.Defined (⟨mappedTime time, lastOrdinate⟩ : Point Rational))
    (agreement : ∀ time, lower ≤ time → time ≤ upper →
      firstMap.eval (⟨time, firstOrdinate⟩ : Point Rational) =
        lastMap.eval (⟨mappedTime time, lastOrdinate⟩ : Point Rational))
    (time : Rational) (above : lower ≤ time) (below : time ≤ upper) (speed : Rational)
    (parameterJet : parameterDifferential.tangent time = (⟨speed, 0⟩ : Canonical)) :
    firstDifferential.tangent time = lastDifferential.tangent (mappedTime time) * (⟨speed, 0⟩ : Canonical) := by
  have readings (input : Rational) (initial : lower ≤ input) (terminal : input ≤ upper) :
      first.curve.denominatorAt input ≠ 0 ∧ result.curve.denominatorAt input ≠ 0 ∧
        result.curve.point input = first.curve.point input := by
    have source := domains input initial terminal
    have parameterDomain := parameters input initial terminal
    have outerDomain : lastMap.Defined (parameterMap.eval (⟨input, firstOrdinate⟩ : Point Rational)) :=
      Eq.mpr (congrArg lastMap.Defined parameterDomain.2) source.2
    have resultDomain := actual.defined _ parameterDomain.1 outerDomain
    have image := (actual.eval _ parameterDomain.1 outerDomain).trans
      ((congrArg lastMap.eval parameterDomain.2).trans (agreement input initial terminal).symm)
    have firstPoint := first.point input source.1
    have resultPoint := result.point input resultDomain
    rewrite [image] at resultPoint
    exact ⟨first.defined input source.1, result.defined input resultDomain, resultPoint.trans firstPoint.symm⟩
  have source := domains time above below
  have defined := readings time above below
  have equal := RationalCurve.Differential.tangent_eq_of_interval firstDifferential resultDifferential
    lower upper proper readings time defined.1 defined.2.1
  have parameterDomain := parameters time above below
  have outerDomain : lastMap.Defined (parameterMap.eval (⟨time, firstOrdinate⟩ : Point Rational)) :=
    Eq.mpr (congrArg lastMap.Defined parameterDomain.2) source.2
  have chain := tangent_of_realization actual parameter result parameterDifferential resultDifferential
    lastFirst lastEquations parameterFirst parameterEquations resultFirst resultEquations
    time parameterDomain.1 outerDomain
  have lastJet := last.tangent_of_partials lastDifferential lastFirst lastEquations (mappedTime time) source.2
  rewrite [equal, parameterDomain.2, parameterJet] at chain
  apply Canonical.ext
  · have firstReading := congrArg Point.x chain
    rewrite [lastJet]
    exact firstReading.trans (by
      dsimp only [Point.Vector.transform, Matrix.RationalFunctions.eval, Matrix.map]
      rewrite [Basic.mul_re]
      dsimp only
      ring1)
  · have lastReading := congrArg Point.y chain
    rewrite [lastJet]
    exact lastReading.trans (by
      dsimp only [Point.Vector.transform, Matrix.RationalFunctions.eval, Matrix.map]
      rewrite [Basic.mul_im]
      dsimp only
      ring1)

end Purelib.Geometry.Plane.Point.RationalMap.Horizontal

end
