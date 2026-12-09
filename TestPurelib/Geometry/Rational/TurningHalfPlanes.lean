module

import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Partition.Chain
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Polynomial.Dense.Rational.Sign.Interval.Prepare
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Geometry.Rational.Plane.Turn.Path.HalfPlane
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Resolution
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.RationalFunctions.Curve.Turning.HalfPlane
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
import Purelib.Data.List.OfFn.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Interval
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Same-bank D1 half-plane source comparisons

The original D1 side is read through a genuine quadratic parameter and its
affine endpoint chord. Actual quotient programs admit the same retained
curve/preparation coefficients. One original D1 kernel primitive pays their
source comparison using the supplied output and geometric observations.
-/

namespace TestPurelib.Geometry.Rational.TurningHalfPlanes

open Purelib
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic (Certificate)
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- The four actual original D1 curves retain their canonical ordered axes. -/
private def curves := vectorOfFn Line.Radial.diamondSide

/-- Each original side retains one actual differential and cleared-edge preparation. -/
private def preparations := DependentVector.ofFn (fun index : Quadrant => Prepared.ofCurve (curves index) 0 1)

/-- The original constructor shares its actual reciprocal/block and adopts those exact geometry banks. -/
private def canonical := Source.ofPrepared 1 (by decide) curves
  (fun index => vectorOfFn_apply _ index) preparations

/-- The actual first retained curve is the original first affine diamond side. -/
private theorem firstCurve : canonical.curves 0 = Line.segment 1 ⟨0, 1⟩ :=
  (canonical.curves_eq 0).trans rfl

/-- The actual nonlinear parameter is cached once before constructing the original composed curve. -/
private def parameter : DensePolynomial Canonical := ⟨[⟨1 / 4, 0⟩, 0, 0]⟩

/-- The same original parameter table reads the actual quadratic physical parameter. -/
private theorem parameter_eval (time : Rational) :
    parameter.eval (Cast.Path.ofCoordinate time) = Cast.Path.ofCoordinate (time ^ 2 / 4) := by
  apply Data.Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, parameter, DensePolynomial.eval,
      DensePolynomial.evalCoeffs, List.foldl_cons, List.foldl_nil, Cast.Path.ofCoordinate,
      Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im, Data.Gaussian.Basic.add_re,
      Data.Gaussian.Basic.add_im, Data.Gaussian.Basic.zero_mul, Data.Gaussian.Basic.zero_re,
      Data.Gaussian.Basic.zero_im, Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The original composed curve is retained as its actual rational-curve owner. -/
private def curved := (canonical.curves 0).precompose parameter

/-- Its genuine formal quotient derivative is computed once. -/
private def curvedDifferential := RationalCurve.Differential.ofCurve curved

/-- The curved source adopts that same derivative and original cleared edge once. -/
private def curvedPreparation := Prepared.ofDifferential curvedDifferential 0 1

/-- The original affine endpoint chord keeps the same canonical differential and true partial interval. -/
private def chordPreparation := Prepared.ofDifferential (canonical.preparations.get 0).differential 0 (1 / 4)

/-- The same original chord expression is cached before constructing its interval program. -/
private def chordExpression := canonical.intervalExpression 0 0 (1 / 4)

/-- The original interval constructor retains the actual endpoint chord and same shared D1 reciprocal/block. -/
private def chordProgram := canonical.intervalProgram 0 0 (1 / 4) ⟨by decide, by decide⟩
  ⟨by decide, by decide⟩ chordPreparation chordExpression rfl

/-- The genuine endpoint-chord source admits its original normalized physical coefficient. -/
private theorem chord_admitted : chordProgram.Admits (chordPreparation.turningCoefficient 1) :=
  canonical.interval_admitted 0 0 (1 / 4) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    chordPreparation chordExpression rfl

/-- The actual curved physical coefficient is represented by this original rational-expression owner. -/
private def curvedExpression : RationalPolynomial := ⟨⟨[0, 8]⟩, ⟨[16, 0, -8, 0, 2]⟩⟩

/-- The original retained numerator reads eight times the actual unit parameter. -/
private theorem numerator_eval (time : Rational) :
    Evaluation.scalarEval time curvedExpression.numerator = 8 * time := by
  change 0 + time * (8 + time * 0) = _
  ring1

/-- The original retained denominator reads the actual scaled physical quadrance. -/
private theorem denominator_eval (time : Rational) :
    Evaluation.scalarEval time curvedExpression.denominator = 16 - 8 * time ^ 2 + 2 * time ^ 4 := by
  change 16 + time * (0 + time * (-8 + time * (0 + time * (2 + time * 0)))) = _
  ring1

/-- Actual unit-parameter powers give genuine whole-cell bounds for the same original rational expression. -/
private theorem curved_bounds : RefinementProgram.RationalBounds curvedExpression 8 18 64 := by
  have boundNonnegative : (0 : Rational) ≤ 64 :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (by decide)
  refine ⟨by decide, boundNonnegative, ?_⟩
  intro time lower upper
  rewrite [numerator_eval, denominator_eval]
  have square := Arithmetic.pow_le_pow_direct lower upper 2
  have fourth := Arithmetic.pow_le_pow_direct lower upper 4
  rewrite [one_pow] at square fourth
  have deficit := Arithmetic.sub_nonneg_direct square
  have first : 8 ≤ 16 - 8 * time ^ 2 + 2 * time ^ 4 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    have nonnegative := Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8) deficit)
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (Arithmetic.pow_nonneg_direct lower 4))
    exact (show (0 : Rational) = 0 + 0 by ring1).trans_le (nonnegative.trans_eq (by ring1))
  have last : 16 - 8 * time ^ 2 + 2 * time ^ 4 ≤ 18 := by
    have original := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.neg_le_neg_direct (Arithmetic.sq_nonneg_direct time)) (by decide : (0 : Rational) ≤ 8))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct fourth (by decide : (0 : Rational) ≤ 2))
    have shifted := Arithmetic.add_le_add_direct (Basic.le_refl (16 : Rational)) original
    exact (show 16 - 8 * time ^ 2 + 2 * time ^ 4 = 16 + (8 * (-time ^ 2) + 2 * time ^ 4) by ring1).trans_le
      (shifted.trans_eq (by ring1))
  refine ⟨first, last, ?_⟩
  exact (show (8 * time) ^ 2 = 64 * time ^ 2 by ring1).trans_le
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct square boundNonnegative).trans_eq (by ring1))

/-- The curved source program is built once from those genuine original expression bounds. -/
private def curvedProgram := RefinementProgram.ofRational curvedExpression 8 18 64 curved_bounds

/-- Every actual D1 side kernel has a positive denominator on the whole rational line. -/
private theorem kernel_positive (time : Rational) : 0 < (1 - time) ^ 2 + time ^ 2 := by
  have lower : (1 / 2 : Rational) ≤ (1 - time) ^ 2 + time ^ 2 := by
    apply (Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.sq_nonneg_direct (1 - 2 * time)).trans_eq (by ring1)
  exact (show (0 : Rational) < 1 / 2 by decide).trans_le lower

/-- The retained actual quadratic map derivative reads the genuine physical velocity. -/
private theorem parameter_derivative (time : Rational) :
    (Dense.Gaussian.Derivative.derivative parameter).eval (Cast.Path.ofCoordinate time) =
      (⟨time / 2, 0⟩ : Canonical) := by
  change (Dense.Derivative.derivative parameter).eval _ = _
  rewrite [Dense.Derivative.eval_derivative]
  apply Data.Gaussian.Basic.ext
  · simp only [-eq_self, -iff_self, parameter, Dense.Derivative.evalDerivativeCoeffs,
      List.foldl_cons, List.foldl_nil, Dense.Derivative.evalDerivativeStep,
      Cast.Path.ofCoordinate, Data.Gaussian.Basic.mul_re,
      Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.zero_mul,
      Data.Gaussian.Basic.zero_add, Data.Gaussian.Basic.add_zero]
    calc
      _ = time * (2 * (1 / 4)) := by ring1
      _ = time * (1 / 2) := congrArg (fun scalar : Rational => time * scalar) (by decide)
      _ = _ := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1
  · simp only [-eq_self, -iff_self, parameter, Dense.Derivative.evalDerivativeCoeffs,
      List.foldl_cons, List.foldl_nil, Dense.Derivative.evalDerivativeStep,
      Cast.Path.ofCoordinate, Data.Gaussian.Basic.mul_im,
      Data.Gaussian.Basic.add_im, Data.Gaussian.Basic.zero_mul,
      Data.Gaussian.Basic.zero_add, Data.Gaussian.Basic.add_zero]
    ring1

/-- The original nonlinear point is the same retained D1 point at its actual quadratic parameter. -/
private theorem curved_point (time : Rational) :
    curved.point time = (canonical.curves 0).point (time ^ 2 / 4) :=
  (canonical.curves 0).point_precompose parameter time (time ^ 2 / 4) (parameter_eval time)

/-- The actual nonlinear curve and retained affine endpoint chord have the same two physical endpoint readings. -/
private theorem physical_endpoints :
    curved.point 0 = (canonical.curves 0).point 0 ∧
      curved.point 1 = (canonical.curves 0).point (1 / 4) := by
  constructor
  · exact (curved_point 0).trans (congrArg (canonical.curves 0).point (by decide))
  · exact (curved_point 1).trans (congrArg (canonical.curves 0).point (by decide))

/-- The original retained quotient differential obeys the actual same-map chain rule. -/
private theorem curved_tangent (time : Rational) :
    curvedDifferential.tangent time = (canonical.preparations.get 0).differential.tangent (time ^ 2 / 4) *
      (⟨time / 2, 0⟩ : Canonical) := by
  have defined : (canonical.curves 0).denominatorAt (time ^ 2 / 4) ≠ 0 := by
    rewrite [firstCurve]
    exact Line.segment_defined 1 ⟨0, 1⟩ _
  exact ((canonical.preparations.get 0).differential.tangent_precompose parameter curvedDifferential
    time (time ^ 2 / 4) (parameter_eval time) defined).trans
      (congrArg (fun derivative => (canonical.preparations.get 0).differential.tangent (time ^ 2 / 4) * derivative)
        (parameter_derivative time))

/-- The same unit preparation has its physical turning value at the original time. -/
private theorem unit_value {curve : RationalCurve} (prepared : Prepared curve 0 1) (time : Rational) :
    prepared.turningCoefficient 1 time =
      (⟨Differential.eta (prepared.position 1 time) (prepared.tangent 1 time), 0⟩ : Canonical) := by
  dsimp only [Prepared.turningCoefficient]
  rewrite [show (1 : Rational) - 0 = 1 by decide, Fraction.Field.one_mul, Fraction.Field.zero_add,
    Fraction.Field.one_mul]
  rfl

/-- The quadratic source's physical coefficient comes from the same retained D1 position and tangent caches. -/
private theorem curved_physical (time : Rational) :
    curvedPreparation.turningCoefficient 1 time =
      (canonical.preparations.get 0).turningCoefficient 1 (time ^ 2 / 4) * (⟨time / 2, 0⟩ : Canonical) := by
  have position : curvedPreparation.position 1 time =
      (canonical.preparations.get 0).position 1 (time ^ 2 / 4) :=
    congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1)) (curved_point time)
  have tangent : curvedPreparation.tangent 1 time =
      Pair.scale (time / 2) ((canonical.preparations.get 0).tangent 1 (time ^ 2 / 4)) := by
    change (⟨(curvedDifferential.tangent time).re, (curvedDifferential.tangent time).im⟩ : Pair Rational 1) = _
    rewrite [curved_tangent]
    dsimp only [Prepared.tangent, Pair.scale]
    apply Pair.ext
    · change _ * (time / 2) - _ * 0 = (time / 2) * _
      ring1
    · change _ * 0 + _ * (time / 2) = (time / 2) * _
      ring1
  rewrite [unit_value, unit_value, position, tangent, Differential.tangent_scale]
  apply Data.Gaussian.Basic.ext
  · change (time / 2) * _ = _ * (time / 2) - 0 * 0
    ring1
  · change 0 = _ * 0 + 0 * (time / 2)
    ring1

/-- The same curved denominator equals sixteen times the actual original D1 quadrance. -/
private theorem denominator_norm (time : Rational) :
    Evaluation.scalarEval time curvedExpression.denominator =
      16 * ((1 - time ^ 2 / 4) ^ 2 + (time ^ 2 / 4) ^ 2) := by
  have cancel : time ^ 2 / 4 * 4 = time ^ 2 :=
    Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  have expanded : Evaluation.scalarEval time curvedExpression.denominator =
      16 - 8 * time ^ 2 + 2 * (time ^ 2) ^ 2 := (denominator_eval time).trans (by ring1)
  exact expanded.trans ((congrArg (fun square : Rational => 16 - 8 * square + 2 * square ^ 2)
    cancel.symm).trans (by ring1))

/-- The actual curved quotient program reads the genuine same-kernel pullback. -/
private theorem curved_kernel (time : Rational) :
    curvedExpression.eval ⟨time, 0⟩ =
      (⟨1 / ((1 - time ^ 2 / 4) ^ 2 + (time ^ 2 / 4) ^ 2), 0⟩ : Canonical) * ⟨time / 2, 0⟩ := by
  have denominatorNonzero : Evaluation.scalarEval time curvedExpression.denominator ≠ 0 := by
    rewrite [denominator_norm]
    exact Fraction.Field.mul_ne_zero_direct (by decide) (kernel_positive _).ne'
  rewrite [RationalPolynomial.eval_scalar _ time denominatorNonzero, numerator_eval]
  apply Data.Gaussian.Basic.ext
  · change 8 * time / Evaluation.scalarEval time curvedExpression.denominator =
      (1 / ((1 - time ^ 2 / 4) ^ 2 + (time ^ 2 / 4) ^ 2)) * (time / 2) - 0 * 0
    have rearrange : (1 / ((1 - time ^ 2 / 4) ^ 2 + (time ^ 2 / 4) ^ 2)) * (time / 2) - 0 * 0 =
        (time / 2) / ((1 - time ^ 2 / 4) ^ 2 + (time ^ 2 / 4) ^ 2) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rewrite [rearrange]
    apply Fraction.Field.div_eq_div_of_cross_mul denominatorNonzero (kernel_positive _).ne'
    rewrite [denominator_norm]
    have half : time / 2 * 2 = time := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
    calc
      _ = 8 * (time / 2 * 2) * ((1 - time ^ 2 / 4) ^ 2 + (time ^ 2 / 4) ^ 2) :=
        congrArg (fun value : Rational => 8 * value * _) half.symm
      _ = _ := by ring1
  · change 0 = _ * 0 + 0 * _
    ring1

/-- The actual quadratic unit parameter stays inside the original D1 side. -/
private theorem quadratic_inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ time ^ 2 / 4 ∧ time ^ 2 / 4 ≤ 1 := by
  constructor
  · exact Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct time) (by decide)
  · apply (Field.div_le_iff_pos (by decide : (0 : Rational) < 4)).mpr
    have square := Arithmetic.pow_le_pow_direct lower upper 2
    rewrite [one_pow] at square
    exact square.trans (by decide)

/-- The nonlinear same-kernel identity is derived directly from the retained physical differential banks. -/
private theorem curved_chain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    curvedPreparation.turningCoefficient 1 time =
      (⟨1 / ((1 - time ^ 2 / 4) ^ 2 + (time ^ 2 / 4) ^ 2), 0⟩ : Canonical) * ⟨time / 2, 0⟩ := by
  have contained := quadratic_inside time lower upper
  have original : (canonical.preparations.get 0).turningCoefficient 1 (time ^ 2 / 4) =
      (⟨1 / ((1 - time ^ 2 / 4) ^ 2 + (time ^ 2 / 4) ^ 2), 0⟩ : Canonical) :=
    canonical.unit_coefficient 0 (time ^ 2 / 4) contained.1 contained.2
  rewrite [curved_physical, original]
  rfl

/-- The original rational program admits the actual nonlinear prepared curve's coefficient. -/
private theorem curved_admitted : curvedProgram.Admits (curvedPreparation.turningCoefficient 1) := by
  exact RefinementProgram.Admits.congr
    (source := curvedProgram) (first := fun time => curvedExpression.eval ⟨time, 0⟩)
    (second := curvedPreparation.turningCoefficient 1)
    (RefinementProgram.ofRational_admits curvedExpression 8 18 64 curved_bounds)
    (fun time lower upper => (curved_kernel time).trans (curved_chain time lower upper).symm)

/-- The original restricted endpoint chord has its true affine same-kernel coefficient. -/
private theorem chord_kernel (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    chordPreparation.turningCoefficient 1 time =
      (⟨1 / ((1 - time / 4) ^ 2 + (time / 4) ^ 2), 0⟩ : Canonical) * ⟨1 / 4, 0⟩ := by
  have retained := chordPreparation.turningCoefficient_congr
    ((canonical.preparations.get 0).restrict 0 (1 / 4)) rfl rfl rfl 1 time
  have actual := (canonical.preparations.get 0).turningCoefficient_restrict 0 (1 / 4) 1 time
  have coordinate : (0 : Rational) + (1 / 4 - 0) * time = time / 4 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [coordinate] at actual
  have contained : 0 ≤ time / 4 ∧ time / 4 ≤ 1 := by
    refine ⟨Field.div_nonneg_direct lower (by decide), ?_⟩
    apply (Field.div_le_iff_pos (by decide : (0 : Rational) < 4)).mpr
    exact upper.trans (by decide)
  rewrite [canonical.unit_coefficient 0 _ contained.1 contained.2,
    show (1 / 4 : Rational) - 0 = 1 / 4 by decide] at actual
  exact retained.trans actual

/-- Ordered actual program occurrences retain the distinct nonlinear curve and endpoint chord. -/
private def programs (index : Fin 2) : RefinementProgram :=
  if index = 0 then curvedProgram else chordProgram

/-- Each original occurrence reads its own retained prepared physical coefficient. -/
private def coefficients (index : Fin 2) : Rational → Canonical :=
  if index = 0 then curvedPreparation.turningCoefficient 1 else chordPreparation.turningCoefficient 1

/-- The two original parameter maps retain the actual nonlinear and affine geometric readings. -/
private def maps (index : Fin 2) (time : Rational) : Rational :=
  if index = 0 then time ^ 2 / 4 else time / 4

/-- The two genuine parameter derivatives read their actual original velocity. -/
private def tangents (index : Fin 2) (time : Rational) : Rational :=
  if index = 0 then time / 2 else 1 / 4

/-- Each original coefficient admission is constructed from its own genuine quotient bound. -/
private theorem admitted (index : Fin 2) : (programs index).Admits (coefficients index) := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · exact curved_admitted
  · exact chord_admitted

/-- Both actual maps begin and end at the same retained D1 parameters. -/
private theorem map_endpoints : maps 0 0 = maps 1 0 ∧ maps 0 1 = maps 1 1 := by decide

/-- Both actual parameter maps stay in the original D1 kernel's unit domain. -/
private theorem maps_inside (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ maps index time ∧ maps index time ≤ 1 := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · exact quadratic_inside time lower upper
  · change 0 ≤ time / 4 ∧ time / 4 ≤ 1
    refine ⟨Field.div_nonneg_direct lower (by decide), ?_⟩
    exact (Field.div_le_iff_pos (by decide : (0 : Rational) < 4)).mpr (upper.trans (by decide))

/-- The real derivative-square budgets retain the distinct actual map derivatives. -/
private def tangentBounds (index : Fin 2) : Rational := if index = 0 then (1 / 2) ^ 2 else (1 / 4) ^ 2

/-- Actual quadratic and affine secants have these finite squared displacement factors. -/
private def displacementBounds (index : Fin 2) : Rational :=
  if index = 0 then (1 / 4) ^ 2 * 4 else (1 / 4) ^ 2

/-- The quadratic map's exact Taylor remainder and the affine map's zero remainder give these budgets. -/
private def remainderBounds (index : Fin 2) : Rational := if index = 0 then (1 / 4) ^ 2 else 0

/-- Actual parameter derivative squares satisfy the original retained finite budgets. -/
private theorem tangents_le (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    tangents index time ^ 2 ≤ tangentBounds index := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · change (time / 2) ^ 2 ≤ (1 / 2 : Rational) ^ 2
    have square := Arithmetic.pow_le_pow_direct lower upper 2
    rewrite [one_pow] at square
    exact (show (time / 2) ^ 2 = (1 / 2 : Rational) ^ 2 * time ^ 2 by
      simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct square (Arithmetic.sq_nonneg_direct _)).trans_eq (by ring1))
  · exact Basic.le_refl _

/-- Actual original parameter secants obey the finite whole-unit displacement estimates. -/
private theorem displacement_le (index : Fin 2) (x y : Rational)
    (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (maps index x - maps index y) ^ 2 ≤ displacementBounds index * (x - y) ^ 2 := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · change (x ^ 2 / 4 - y ^ 2 / 4) ^ 2 ≤ ((1 / 4 : Rational) ^ 2 * 4) * (x - y) ^ 2
    have sum := Arithmetic.pow_le_pow_direct
      ((show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct xLower yLower))
      (Arithmetic.add_le_add_direct xUpper yUpper) 2
    change (x + y) ^ 2 ≤ (1 + 1 : Rational) ^ 2 at sum
    have bounded : (x + y) ^ 2 ≤ (4 : Rational) := sum.trans_eq (by decide)
    exact (show (x ^ 2 / 4 - y ^ 2 / 4) ^ 2 =
      (1 / 4 : Rational) ^ 2 * (x + y) ^ 2 * (x - y) ^ 2 by
        simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded (Arithmetic.sq_nonneg_direct _))
        (Arithmetic.sq_nonneg_direct _))
  · exact (show (maps 1 x - maps 1 y) ^ 2 = displacementBounds 1 * (x - y) ^ 2 by
      change (x / 4 - y / 4) ^ 2 = (1 / 4 : Rational) ^ 2 * (x - y) ^ 2
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1).le

/-- The same actual maps have their genuine fourth-order Taylor remainder budgets. -/
private theorem remainder_le (index : Fin 2) (x y : Rational)
    (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
    (maps index x - maps index y - tangents index y * (x - y)) ^ 2 ≤
      remainderBounds index * (x - y) ^ 4 := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · change (x ^ 2 / 4 - y ^ 2 / 4 - y / 2 * (x - y)) ^ 2 ≤ (1 / 4 : Rational) ^ 2 * (x - y) ^ 4
    have half : (1 / 2 : Rational) = 2 * (1 / 4) := by decide
    have velocity : y / 2 = 2 * (1 / 4) * y := by
      simp only [Fraction.Field.div_eq_mul_inv_direct] at half ⊢
      rewrite [show (2 : Rational)⁻¹ = 2 * 4⁻¹ by exact half]
      ring1
    rewrite [velocity]
    exact (show (x ^ 2 / 4 - y ^ 2 / 4 - 2 * (1 / 4) * y * (x - y)) ^ 2 =
      (1 / 4 : Rational) ^ 2 * (x - y) ^ 4 by
        simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1).le
  · exact (show (maps 1 x - maps 1 y - tangents 1 y * (x - y)) ^ 2 =
      remainderBounds 1 * (x - y) ^ 4 by
        change (x / 4 - y / 4 - (1 / 4 : Rational) * (x - y)) ^ 2 = 0 * (x - y) ^ 4
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1).le

/-- The physical coefficients retain their actual kernel pullbacks and genuine parameter tangents. -/
private theorem coefficient_chain (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    coefficients index time =
      (⟨1 / ((1 - maps index time) ^ 2 + maps index time ^ 2), 0⟩ : Canonical) * ⟨tangents index time, 0⟩ := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · exact curved_chain time lower upper
  · exact chord_kernel time lower upper

/-- Each actual original program output is constructed once and retained in the ordered head table. -/
private def outputs := vectorOfFn (fun index : Fin 2 => (programs index).output)

/-- Each actual original geometric observation is constructed once alongside those same original heads. -/
private def geometries := vectorOfFn (fun index : Fin 2 => (programs index).geometric)

/-- One same original D1 primitive derives operational agreement of the nonlinear curve and genuine endpoint chord.

Both physical differential/preparation banks and independent rational source
programs remain actual inputs through their admissions. The comparison reads
the same two cached outputs/geometric observations; no source/observation
factory is invoked by this final consumer.
-/
private def source_equivalent :=
  RefinementProgram.Admits.reparameterization_pair_output_equivalent_ofObservations
    (common := canonical.programs 0)
    (first := fun time => (⟨1 / ((1 - time) ^ 2 + time ^ 2), 0⟩ : Canonical))
    programs coefficients admitted maps tangents map_endpoints.1 map_endpoints.2 maps_inside
    tangentBounds displacementBounds remainderBounds
    (by intro index; have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
        rcases cases index with rfl | rfl <;> exact Arithmetic.sq_nonneg_direct _)
    (by intro index; have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
        rcases cases index with rfl | rfl
        · exact Arithmetic.sq_nonneg_direct _
        · exact Basic.le_refl _)
    tangents_le displacement_le remainder_le coefficient_chain (canonical.unit_admitted 0)
    (outputs 0) (outputs 1) (geometries 0) (geometries 1)
    (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _)

/-- The actual original chord parameter cell retains its closed physical interval. -/
private def cell : Interval.Bounds := ⟨0, 1 / 4, by decide⟩

/-- The same original D1 edge has a genuine strict real-coordinate certificate on that cell. -/
private def pivotCertificate : Certificate (canonical.preparations.get 0).edge.realPart cell :=
  ⟨0, ⟨by decide, by decide⟩, by decide⟩

/-- The half-plane view adopts the same original edge and its actual strict-sign evidence. -/
private def halfPlane : Path.HalfPlane (canonical.preparations.get 0).edge cell := .real pivotCertificate

/-- The same original strict margin constructs one retained quantitative pivot floor. -/
private def pivotFloor := pivotCertificate.squaredFloor

/-- The original transverse coordinate retains its actual paired value/difference Horner cache. -/
private def transverseBounds := Lipschitz.denseHornerSqBounds halfPlane.transverse cell

/-- The original pivot coordinate retains its own actual paired value/difference Horner cache. -/
private def pivotBounds := Lipschitz.denseHornerSqBounds halfPlane.pivot cell

/-- The original derivative tables are computed once before their scalar quotient bounds are read. -/
private def coordinateDerivatives := (canonical.preparations.get 0).edge.derivatives

/-- The same original strict cell genuinely bounds its actual coordinate ratio in a finite rational chart. -/
private theorem ratio_inside {time : Rational} (inside : cell.Contains time) :
    -Path.HalfPlane.ratioRadius transverseBounds pivotFloor ≤
        halfPlane.transverse.eval time / halfPlane.pivot.eval time ∧
      halfPlane.transverse.eval time / halfPlane.pivot.eval time ≤
        Path.HalfPlane.ratioRadius transverseBounds pivotFloor :=
  halfPlane.ratio_inside transverseBounds rfl pivotFloor rfl inside

/-- The original retained strict floor gives the true coordinate quotient's finite secant bound. -/
private theorem ratio_difference {x y : Rational} (first : cell.Contains x) (last : cell.Contains y) :
    (halfPlane.transverse.eval x / halfPlane.pivot.eval x -
      halfPlane.transverse.eval y / halfPlane.pivot.eval y) ^ 2 ≤
        Quotient.differenceBound transverseBounds pivotBounds pivotFloor * (x - y) ^ 2 :=
  Quotient.difference_sq_le halfPlane.transverse halfPlane.pivot cell transverseBounds pivotBounds rfl rfl
    pivotFloor pivotCertificate.squaredFloor_pos (fun _ inside => pivotCertificate.squaredFloor_le_eval_sq inside)
    first last

/-- The genuine cleared-edge differential equals the same original half-plane ratio-kernel pullback. -/
private theorem physical_ratio {time : Rational} (inside : cell.Contains time) :
    Path.turning (canonical.preparations.get 0).edge coordinateDerivatives 1 time =
      ((halfPlane.pivot.eval time * (Dense.Derivative.derivative halfPlane.transverse).eval time -
          halfPlane.transverse.eval time * (Dense.Derivative.derivative halfPlane.pivot).eval time) /
        halfPlane.pivot.eval time ^ 2) /
          (1 + (halfPlane.transverse.eval time / halfPlane.pivot.eval time) ^ 2) :=
  halfPlane.turning_ratio coordinateDerivatives rfl _ _ rfl rfl inside

/-- The actual nonlinear curve retains its own complete original unit parameter cell. -/
private def curvedCell : Interval.Bounds := ⟨0, 1, by decide⟩

/-- The original nonlinear cleared edge has an exact genuine whole-cell strict pivot certificate. -/
private def curvedCertificate : Certificate curvedPreparation.edge.realPart curvedCell :=
  ⟨1 / 2, ⟨by decide, by decide⟩, by decide⟩

/-- The same nonlinear edge retains its actual certified half-plane, without a replacement path. -/
private def curvedHalfPlane : Path.HalfPlane curvedPreparation.edge curvedCell := .real curvedCertificate

/-- The actual original nonlinear pivot coordinate is captured once. -/
private def curvedPivot := curvedHalfPlane.pivot

/-- The actual original nonlinear transverse coordinate is captured once. -/
private def curvedTransverse := curvedHalfPlane.transverse

/-- The actual nonlinear cleared-edge derivative bank is computed once. -/
private def curvedPartials := curvedPreparation.edge.derivatives

/-- The same original derivative bank supplies its pivot table without reconstruction. -/
private def curvedPivotDerivative := curvedPartials.get 0

/-- The same original derivative bank supplies its transverse table without reconstruction. -/
private def curvedTransverseDerivative := curvedPartials.get 1

/-- The original pivot derivative table retains its genuine coordinate identity. -/
private theorem curvedPivotDerivative_original :
    curvedPivotDerivative = Dense.Derivative.derivative curvedPivot := by
  dsimp only [curvedPivotDerivative, curvedPartials,
    PolynomialEdge.derivatives, curvedPivot, curvedHalfPlane, Path.HalfPlane.pivot]
  rewrite [vectorOfFn_apply, ite_eq_left (by decide)]
  rfl

/-- The original transverse derivative table retains its genuine coordinate identity. -/
private theorem curvedTransverseDerivative_original :
    curvedTransverseDerivative = Dense.Derivative.derivative curvedTransverse := by
  dsimp only [curvedTransverseDerivative, curvedPartials,
    PolynomialEdge.derivatives, curvedTransverse, curvedHalfPlane,
    Path.HalfPlane.transverse]
  rewrite [vectorOfFn_apply, ite_eq_right (by decide)]
  rfl

/-- The same original nonlinear numerator table supplies one actual retained bound cache. -/
private def curvedTransverseBounds := Lipschitz.denseHornerSqBounds curvedTransverse curvedCell

/-- The same actual strict nonlinear certificate supplies one positive pivot floor. -/
private def curvedFloor := curvedCertificate.squaredFloor

/-- The actual coefficient/floor caches determine a finite rational slope-chart radius once. -/
private def curvedRadius := Path.HalfPlane.ratioRadius curvedTransverseBounds curvedFloor

/-- The retained original coordinate bounds prove the actual selected chart radius positive. -/
private theorem curvedRadius_positive : 0 < curvedRadius :=
  Path.HalfPlane.ratioRadius_pos curvedTransverseBounds curvedFloor
    (Lipschitz.denseHornerSqBounds_nonneg curvedTransverse curvedCell).1 curvedCertificate.squaredFloor_pos

/-- The actual reciprocal normalization is computed once outside every path reader. -/
private def curvedFactor := 1 / (2 * curvedRadius)

/-- The same normalized parameter has a genuine whole-unit range on the original nonlinear curve. -/
private theorem curved_normalized_inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ Quotient.normalize curvedTransverse curvedPivot curvedCell curvedRadius curvedFactor time ∧
      Quotient.normalize curvedTransverse curvedPivot curvedCell curvedRadius curvedFactor time ≤ 1 :=
  Quotient.normalize_inside curvedTransverse curvedPivot curvedCell curvedRadius curvedFactor curvedRadius_positive rfl
    (fun _ inside => curvedHalfPlane.ratio_inside curvedTransverseBounds rfl curvedFloor rfl inside)
    time lower upper

/-- The original nonlinear physical coefficient equals the actual normalized half-circle kernel pullback. -/
private theorem curved_normalized_coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    curvedPreparation.turningCoefficient 1 time =
      (⟨2 * curvedRadius / (1 + (-curvedRadius + 2 * curvedRadius *
        Quotient.normalize curvedTransverse curvedPivot curvedCell curvedRadius curvedFactor time) ^ 2),
        0⟩ : Canonical) *
          ⟨Quotient.normalizeTangent curvedTransverse curvedPivot curvedTransverseDerivative curvedPivotDerivative
            curvedCell curvedFactor time, 0⟩ := by
  have unit : (0 : Rational) + (1 - 0) * time = time := by ring1
  have inside : curvedCell.Contains (curvedCell.lower + (curvedCell.upper - curvedCell.lower) * time) := by
    change 0 ≤ 0 + (1 - 0) * time ∧ 0 + (1 - 0) * time ≤ 1
    rewrite [unit]
    exact ⟨lower, upper⟩
  have defined : curved.denominatorAt (curvedCell.lower + (curvedCell.upper - curvedCell.lower) * time) ≠ 0 := by
    change curved.denominatorAt (0 + (1 - 0) * time) ≠ 0
    rewrite [unit]
    apply (canonical.curves 0).denominatorAt_precompose_ne parameter time (time ^ 2 / 4) (parameter_eval time)
    rewrite [firstCurve]
    exact Line.segment_defined 1 ⟨0, 1⟩ _
  exact Prepared.halfPlane_normalized_coefficient (curve := curved) (interval := curvedCell)
    curvedPreparation curvedHalfPlane curvedPartials rfl
    curvedPivot curvedTransverse curvedPivotDerivative curvedTransverseDerivative rfl rfl
    curvedPivotDerivative_original curvedTransverseDerivative_original
    curvedRadius curvedFactor time curvedRadius_positive rfl inside defined

/-- The two original geometric curves retain their distinct nominal owners. -/
private def normalizedCurves (index : Fin 2) : RationalCurve :=
  if index = 0 then curved else canonical.curves 0

/-- Each original curve keeps its own actual physical parameter interval. -/
private def normalizedIntervals (index : Fin 2) : Interval.Bounds :=
  if index = 0 then curvedCell else cell

/-- The geometric occurrence view adopts the two supplied original preparation caches. -/
private def normalizedPreparations (index : Fin 2) :
    Prepared (normalizedCurves index) (normalizedIntervals index).lower (normalizedIntervals index).upper := by
  by_cases first : index = 0
  · simpa only [normalizedCurves, normalizedIntervals, ite_eq_left first, curvedCell] using curvedPreparation
  · simpa only [normalizedCurves, normalizedIntervals, ite_eq_right first, cell] using chordPreparation

/-- Read the same original retained derivative tables at both actual geometric occurrences. -/
private def normalizedPartials (index : Fin 2) := if index = 0 then curvedPartials else coordinateDerivatives

/-- Read each same original pivot table without reconstructing its cleared edge. -/
private def normalizedPivots (index : Fin 2) := if index = 0 then curvedPivot else halfPlane.pivot

/-- Read each same original transverse table without reconstructing its cleared edge. -/
private def normalizedTransverses (index : Fin 2) := if index = 0 then curvedTransverse else halfPlane.transverse

/-- The retained derivative table supplies the true pivot derivative at each occurrence. -/
private def normalizedPivotDerivatives (index : Fin 2) := (normalizedPartials index).get 0

/-- The retained derivative table supplies the true transverse derivative at each occurrence. -/
private def normalizedTransverseDerivatives (index : Fin 2) := (normalizedPartials index).get 1

/-- The same original partial vectors have exact retained provenance for both preparations. -/
private theorem normalizedPartials_original (index : Fin 2) :
    normalizedPartials index = (normalizedPreparations index).edge.derivatives := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl <;> rfl

/-- Both chosen pivots are the same real coordinate of the original prepared edges. -/
private theorem normalizedPivots_original (index : Fin 2) :
    normalizedPivots index = (normalizedPreparations index).edge.realPart := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl <;> rfl

/-- Both transverse coordinates are the same imaginary coordinate of the original prepared edges. -/
private theorem normalizedTransverses_original (index : Fin 2) :
    normalizedTransverses index = (normalizedPreparations index).edge.imagPart := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl <;> rfl

/-- The original cached derivative slot has its actual pivot polynomial derivative identity. -/
private theorem normalizedPivotDerivatives_original (index : Fin 2) :
    normalizedPivotDerivatives index = Dense.Derivative.derivative (normalizedPivots index) := by
  dsimp only [normalizedPivotDerivatives]
  rewrite [normalizedPartials_original, normalizedPivots_original]
  dsimp only [PolynomialEdge.derivatives]
  rewrite [vectorOfFn_apply, ite_eq_left (by decide)]
  rfl

/-- The other original cached derivative slot has its actual transverse derivative identity. -/
private theorem normalizedTransverseDerivatives_original (index : Fin 2) :
    normalizedTransverseDerivatives index = Dense.Derivative.derivative (normalizedTransverses index) := by
  dsimp only [normalizedTransverseDerivatives]
  rewrite [normalizedPartials_original, normalizedTransverses_original]
  dsimp only [PolynomialEdge.derivatives]
  rewrite [vectorOfFn_apply, ite_eq_right (by decide)]
  rfl

/-- The actual independent strict cells retain their own positive original floor caches. -/
private def normalizedFloors (index : Fin 2) := if index = 0 then curvedFloor else pivotFloor

/-- Every original cell's actual pivot floor is strictly positive. -/
private theorem normalizedFloors_positive (index : Fin 2) : 0 < normalizedFloors index := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · exact curvedCertificate.squaredFloor_pos
  · exact pivotCertificate.squaredFloor_pos

/-- Both actual original strict certificates pay their same retained whole-cell pivot floors. -/
private theorem normalizedFloor_le (index : Fin 2) (time : Rational)
    (inside : (normalizedIntervals index).Contains time) :
    normalizedFloors index ≤ (normalizedPivots index).eval time ^ 2 := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · exact curvedCertificate.squaredFloor_le_eval_sq inside
  · exact pivotCertificate.squaredFloor_le_eval_sq inside

/-- The actual physical domain remains defined on both same retained curve occurrences. -/
private theorem normalizedDefined (index : Fin 2) (time : Rational)
    (_ : (normalizedIntervals index).Contains time) : (normalizedCurves index).denominatorAt time ≠ 0 := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · apply (canonical.curves 0).denominatorAt_precompose_ne parameter time (time ^ 2 / 4) (parameter_eval time)
    rewrite [firstCurve]
    exact Line.segment_defined 1 ⟨0, 1⟩ _
  · change (canonical.curves 0).denominatorAt time ≠ 0
    rewrite [firstCurve]
    exact Line.segment_defined 1 ⟨0, 1⟩ _

/-- Each genuine original positive floor excludes zero at the same actual pivot value. -/
private theorem normalizedPivot_nonzero (index : Fin 2) (time : Rational)
    (inside : (normalizedIntervals index).Contains time) : (normalizedPivots index).eval time ≠ 0 := by
  intro zero
  have floor := normalizedFloor_le index time inside
  rewrite [zero, show (0 : Rational) ^ 2 = 0 by decide] at floor
  exact (normalizedFloors_positive index).2 floor

/-- Both slope-coordinate images are enclosed by one finite actual cached radius. -/
private def normalizedRadius := max curvedRadius (Path.HalfPlane.ratioRadius transverseBounds pivotFloor)

/-- The common actual symmetric chart has positive radius. -/
private theorem normalizedRadius_positive : 0 < normalizedRadius :=
  curvedRadius_positive.trans_le (Basic.le_max_left _ _)

/-- The common reciprocal is computed once before any source or polynomial primitive is constructed. -/
private def normalizedFactor := 1 / (2 * normalizedRadius)

/-- Both original certified quotient ranges lie in the same actual finite symmetric interval. -/
private theorem normalizedRanges (index : Fin 2) (time : Rational)
    (inside : (normalizedIntervals index).Contains time) :
    -normalizedRadius ≤ (normalizedTransverses index).eval time / (normalizedPivots index).eval time ∧
      (normalizedTransverses index).eval time / (normalizedPivots index).eval time ≤ normalizedRadius := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · have actual := curvedHalfPlane.ratio_inside curvedTransverseBounds rfl curvedFloor rfl inside
    exact ⟨(Arithmetic.neg_le_neg_direct (Basic.le_max_left _ _)).trans actual.1,
      actual.2.trans (Basic.le_max_left _ _)⟩
  · have actual := ratio_inside inside
    exact ⟨(Arithmetic.neg_le_neg_direct (Basic.le_max_right _ _)).trans actual.1,
      actual.2.trans (Basic.le_max_right _ _)⟩

/-- The numerator view adopts both actual bound caches already retained by the original half-plane cells. -/
private def normalizedNumeratorBounds := vectorOfFn (fun index : Fin 2 =>
  if index = 0 then curvedTransverseBounds else transverseBounds)

/-- The previously absent nonlinear pivot bound is computed once for its same retained coefficient table. -/
private def curvedPivotBounds := Lipschitz.denseHornerSqBounds curvedPivot curvedCell

/-- The pivot view adopts that new cache and the original already-retained chord bound cache. -/
private def normalizedDenominatorBounds := vectorOfFn (fun index : Fin 2 =>
  if index = 0 then curvedPivotBounds else pivotBounds)

/-- Both adopted numerator caches retain their exact original Horner coefficient-fold provenance. -/
private theorem normalizedNumeratorBounds_original (index : Fin 2) :
    normalizedNumeratorBounds index =
      Lipschitz.denseHornerSqBounds (normalizedTransverses index) (normalizedIntervals index) := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  all_goals rewrite [show normalizedNumeratorBounds _ = _ from vectorOfFn_apply _ _]; rfl

/-- Both adopted pivot caches retain their exact original Horner coefficient-fold provenance. -/
private theorem normalizedDenominatorBounds_original (index : Fin 2) :
    normalizedDenominatorBounds index =
      Lipschitz.denseHornerSqBounds (normalizedPivots index) (normalizedIntervals index) := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  all_goals rewrite [show normalizedDenominatorBounds _ = _ from vectorOfFn_apply _ _]; rfl

/-- The actual transverse derivative bounds read the same previously captured derivative tables. -/
private def normalizedNumeratorDerivativeBounds := vectorOfFn (fun index : Fin 2 =>
  Lipschitz.denseHornerSqBounds (normalizedTransverseDerivatives index) (normalizedIntervals index))

/-- The actual pivot derivative bounds read the same previously captured derivative tables. -/
private def normalizedDenominatorDerivativeBounds := vectorOfFn (fun index : Fin 2 =>
  Lipschitz.denseHornerSqBounds (normalizedPivotDerivatives index) (normalizedIntervals index))

/-- Each genuine polynomial Taylor bound is computed once for its actual original coordinate table. -/
private def normalizedNumeratorTaylor := vectorOfFn (fun index : Fin 2 =>
  Taylor.taylorRemainderBound (normalizedTransverses index) (normalizedIntervals index))

/-- The corresponding actual pivot Taylor bounds are also retained once. -/
private def normalizedDenominatorTaylor := vectorOfFn (fun index : Fin 2 =>
  Taylor.taylorRemainderBound (normalizedPivots index) (normalizedIntervals index))

/-- Genuine quotient-rule bounds provide the actual cached normalized derivative-square budgets. -/
private def normalizedTangentBounds := vectorOfFn (fun index : Fin 2 => max
  (normalizedFactor ^ 2 * ((normalizedIntervals index).upper - (normalizedIntervals index).lower) ^ 2 *
    Quotient.tangentBound (normalizedNumeratorBounds index) (normalizedDenominatorBounds index)
      (normalizedNumeratorDerivativeBounds index) (normalizedDenominatorDerivativeBounds index)
      (normalizedFloors index)) 0)

/-- Genuine quotient secants provide the actual cached normalized displacement budgets. -/
private def normalizedDisplacementBounds := vectorOfFn (fun index : Fin 2 =>
  normalizedFactor ^ 2 * Quotient.differenceBound
    (normalizedNumeratorBounds index) (normalizedDenominatorBounds index) (normalizedFloors index) *
      ((normalizedIntervals index).upper - (normalizedIntervals index).lower) ^ 2)

/-- Genuine fourth-order quotient estimates provide the actual cached normalized remainder budgets. -/
private def normalizedRemainderBounds := vectorOfFn (fun index : Fin 2 => max
  (normalizedFactor ^ 2 * Quotient.remainderBound
    (normalizedNumeratorBounds index) (normalizedDenominatorBounds index)
    (normalizedNumeratorDerivativeBounds index) (normalizedDenominatorDerivativeBounds index)
    (normalizedNumeratorTaylor index) (normalizedDenominatorTaylor index) (normalizedFloors index) *
      ((normalizedIntervals index).upper - (normalizedIntervals index).lower) ^ 4) 0)

/-- One actual symmetric original circle interval source is constructed outside the comparison. -/
private def normalizedSource := Circle.Source.interval (-normalizedRadius) normalizedRadius

/-- The same source's half-scale program retains its own genuine cell and allowance banks. -/
private def normalizedCommon := normalizedSource.program.scale (⟨1 / 2, 0⟩ : Canonical)

/-- The original symmetric circle's actual differential and preparation are captured once. -/
private def normalizedCircle := Prepared.ofCurve (Circle.circle 1) (-normalizedRadius) normalizedRadius

/-- The same retained half-scaled program genuinely admits the common scalar slope kernel. -/
private theorem normalizedCommon_admitted : normalizedCommon.Admits (fun time =>
    (⟨2 * normalizedRadius / (1 + (-normalizedRadius + 2 * normalizedRadius * time) ^ 2), 0⟩ : Canonical)) := by
  apply (Circle.Source.interval_half_admits_ofSource (-normalizedRadius) normalizedRadius _ _ _
    normalizedSource normalizedCommon rfl).congr
  intro time _ _
  rewrite [show normalizedRadius - -normalizedRadius = 2 * normalizedRadius by ring1]
  rfl

/-- The generic original coefficient view adopts both already-constructed physical source admissions. -/
private theorem normalizedAdmitted (index : Fin 2) :
    (programs index).Admits ((normalizedPreparations index).turningCoefficient 1) := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases index with rfl | rfl
  · exact curved_admitted
  · exact chord_admitted

/-- The actual physical first endpoint readings agree across the original nonlinear and chord preparations. -/
private theorem normalizedInitial : (normalizedPreparations 0).position 1 (normalizedIntervals 0).lower =
    (normalizedPreparations 1).position 1 (normalizedIntervals 1).lower :=
  congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1)) physical_endpoints.1

/-- The actual physical final endpoint readings agree across those same retained preparations. -/
private theorem normalizedTerminal : (normalizedPreparations 0).position 1 (normalizedIntervals 0).upper =
    (normalizedPreparations 1).position 1 (normalizedIntervals 1).upper :=
  congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1)) physical_endpoints.2

/-- The reusable normalized half-plane bridge reads both original output and geometric cache pairs directly.

The original bound adopter derives the derivative, range, secant and
remainder bounds from the same actual coefficient and certificate banks.
Both source programs and output/head caches are exactly those used by the
independent D1 primitive comparison through one actual common circle kernel.
-/
private def normalized_source_equivalent :=
  Prepared.normalized_output_equivalent_ofBounds
    ⟨⟨normalizedCurves, normalizedIntervals, normalizedPreparations, false,
        normalizedPartials, normalizedPartials_original⟩,
      ⟨⟨normalizedPivots, normalizedTransverses, normalizedPivotDerivatives, normalizedTransverseDerivatives⟩,
        ⟨normalizedPivots_original, normalizedTransverses_original,
          normalizedPivotDerivatives_original, normalizedTransverseDerivatives_original⟩⟩,
      ⟨normalizedRadius, normalizedFactor, normalizedRadius_positive, rfl,
        normalizedDefined, normalizedRanges, normalizedInitial, normalizedTerminal⟩⟩
    normalizedNumeratorBounds normalizedDenominatorBounds
    normalizedNumeratorDerivativeBounds normalizedDenominatorDerivativeBounds
    normalizedNumeratorBounds_original normalizedDenominatorBounds_original
    (fun index => vectorOfFn_apply _ index) (fun index => vectorOfFn_apply _ index)
    normalizedNumeratorTaylor normalizedDenominatorTaylor normalizedFloors
    (fun index => vectorOfFn_apply _ index) (fun index => vectorOfFn_apply _ index)
    normalizedFloors_positive normalizedFloor_le
    normalizedTangentBounds normalizedDisplacementBounds normalizedRemainderBounds
    (fun index => vectorOfFn_apply _ index) (fun index => vectorOfFn_apply _ index)
    (fun index => vectorOfFn_apply _ index) programs normalizedAdmitted normalizedCommon normalizedCommon_admitted
    (outputs 0) (outputs 1) (geometries 0) (geometries 1)
    (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _)
/-- The actual nonlinear initial physical point is captured once before constructing its endpoint segment. -/
private def physicalFirst := curved.point 0

/-- The actual nonlinear terminal physical point is captured once before constructing its endpoint segment. -/
private def physicalLast := curved.point 1

/-- The same original initial point cache reads the true D1 axis. -/
private theorem physicalFirst_readback : physicalFirst = 1 := by
  change curved.point 0 = 1
  rewrite [physical_endpoints.1, firstCurve]
  exact (Line.segment_endpoints 1 ⟨0, 1⟩).1

/-- The same original terminal point cache reads the true nonlinear endpoint. -/
private theorem physicalLast_readback : physicalLast = (⟨3 / 4, 1 / 4⟩ : Canonical) := by
  change curved.point 1 = _
  rewrite [physical_endpoints.2, firstCurve, Line.segment_point]
  decide

/-- The actual physical endpoint chord is a retained original segment, independent of its source's parameterization. -/
private def physicalChord := Line.segment physicalFirst physicalLast

/-- Its actual original quotient derivative is computed once before the preparation is adopted. -/
private def physicalChordDifferential := RationalCurve.Differential.ofCurve physicalChord

/-- The unit physical endpoint chord adopts that same derivative and its actual original cleared edge once. -/
private def physicalChordPreparation := Prepared.ofDifferential physicalChordDifferential 0 1

/-- The SAME original restricted chord program genuinely admits the actual unit physical endpoint segment. -/
private theorem physicalChord_admitted : chordProgram.Admits (physicalChordPreparation.turningCoefficient 1) :=
  Line.segment_interval_admitted (canonical.curves 0) 1 ⟨0, 1⟩ firstCurve 0 (1 / 4)
    physicalFirst physicalLast physical_endpoints.1 physical_endpoints.2
    chordPreparation physicalChordPreparation 1 chordProgram chord_admitted

namespace PhysicalChord

/-- The original nonlinear curve and its genuine physical endpoint chord retain their two actual nominal owners. -/
private def curves : VectorData RationalCurve 2 := .cons curved (.cons physicalChord .nil)

/-- Both actual physical source occurrences retain the same original closed unit parameter interval. -/
private def spans : VectorData Interval.Bounds 2 := .cons curvedCell (.cons curvedCell .nil)

/-- The paired geometry view adopts both SAME original preparations without rebuilding either curve or derivative. -/
private def prepared : DependentVector (fun index : Fin 2 =>
    Prepared (curves index) (spans index).lower (spans index).upper) :=
  .cons curvedPreparation (.cons physicalChordPreparation .nil)

/-- The physical chord's genuine cleared-coordinate derivative table is computed once. -/
private def chordPartials := physicalChordPreparation.edge.derivatives

/-- The paired partial bank adopts the original curved table and that SAME actual physical chord table. -/
private def partials : VectorData (VectorData (DensePolynomial Rational) 2) 2 :=
  .cons curvedPartials (.cons chordPartials .nil)

/-- The two actual pivot tables remain projections of their original retained preparations. -/
private def pivots : VectorData (DensePolynomial Rational) 2 :=
  .cons curvedPivot (.cons physicalChordPreparation.edge.realPart .nil)

/-- The corresponding transverse tables retain those same two original coefficient owners. -/
private def transverses : VectorData (DensePolynomial Rational) 2 :=
  .cons curvedTransverse (.cons physicalChordPreparation.edge.imagPart .nil)

/-- The actual pivot derivatives are read from the SAME two retained original partial tables. -/
private def pivotDerivatives : VectorData (DensePolynomial Rational) 2 :=
  .cons curvedPivotDerivative (.cons (chordPartials.get 0) .nil)

/-- The actual transverse derivatives likewise read the SAME retained original coordinate tables. -/
private def transverseDerivatives : VectorData (DensePolynomial Rational) 2 :=
  .cons curvedTransverseDerivative (.cons (chordPartials.get 1) .nil)

/-- The finite original paired inventory has exactly its two bounded occurrences. -/
private theorem cases_index : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide

/-- Both adopted partial vectors retain their actual original cleared-edge provenance. -/
private theorem partials_original (index : Fin 2) : partials index = (prepared.get index).edge.derivatives := by
  rcases cases_index index with rfl | rfl <;> rfl

/-- Every retained pivot is the actual real coordinate of its SAME original preparation. -/
private theorem pivots_original (index : Fin 2) : pivots index = (prepared.get index).edge.realPart := by
  rcases cases_index index with rfl | rfl <;> rfl

/-- Each corresponding transverse is the actual imaginary coordinate of that same original edge. -/
private theorem transverses_original (index : Fin 2) : transverses index = (prepared.get index).edge.imagPart := by
  rcases cases_index index with rfl | rfl <;> rfl

/-- The source and physical chord derivative slots retain their genuine original pivot identities. -/
private theorem pivotDerivatives_original (index : Fin 2) :
    pivotDerivatives index = Dense.Derivative.derivative (pivots index) := by
  rcases cases_index index with rfl | rfl
  · exact curvedPivotDerivative_original
  · dsimp only [pivotDerivatives, pivots, Data.Vector.Basic.vectorCoeFun, Data.Vector.get]
    dsimp only [chordPartials, PolynomialEdge.derivatives]
    rewrite [vectorOfFn_apply, ite_eq_left (by decide)]
    rfl

/-- The transverse slots retain their own genuine original derivative tables. -/
private theorem transverseDerivatives_original (index : Fin 2) :
    transverseDerivatives index = Dense.Derivative.derivative (transverses index) := by
  rcases cases_index index with rfl | rfl
  · exact curvedTransverseDerivative_original
  · dsimp only [transverseDerivatives, transverses, Data.Vector.Basic.vectorCoeFun, Data.Vector.get]
    dsimp only [chordPartials, PolynomialEdge.derivatives]
    rewrite [vectorOfFn_apply, ite_eq_right (by decide)]
    rfl

/-- The physical chord floor is computed once from its SAME retained actual endpoint coordinates. -/
private def chordFloor := min (physicalFirst.re ^ 2) (physicalLast.re ^ 2)

/-- The source strict floor and distinct physical chord endpoint floor retain their actual provenance. -/
private def floors : VectorData Rational 2 := .cons curvedFloor (.cons chordFloor .nil)

/-- The physical chord numerator Horner object is computed once from its own actual coefficient table. -/
private def chordNumeratorBounds := Lipschitz.denseHornerSqBounds physicalChordPreparation.edge.imagPart curvedCell

/-- The physical chord pivot has its own retained whole-unit Horner cache. -/
private def chordDenominatorBounds := Lipschitz.denseHornerSqBounds physicalChordPreparation.edge.realPart curvedCell

/-- The target transverse derivative has its actual finite whole-unit Horner cache. -/
private def chordNumeratorDerivativeBounds := Lipschitz.denseHornerSqBounds (chordPartials.get 1) curvedCell

/-- The target pivot derivative retains its separate genuine Horner object. -/
private def chordDenominatorDerivativeBounds := Lipschitz.denseHornerSqBounds (chordPartials.get 0) curvedCell

/-- The target transverse Taylor budget is retained once on the SAME actual physical chord. -/
private def chordNumeratorTaylor := Taylor.taylorRemainderBound physicalChordPreparation.edge.imagPart curvedCell

/-- The target pivot Taylor budget retains that same original curve and whole-unit interval. -/
private def chordDenominatorTaylor := Taylor.taylorRemainderBound physicalChordPreparation.edge.realPart curvedCell

/-- The source numerator object is reused literally alongside the genuinely distinct physical chord bound. -/
private def numeratorBounds : VectorData Bounds.Horner 2 :=
  .cons (normalizedNumeratorBounds 0) (.cons chordNumeratorBounds .nil)

/-- The paired pivot bounds retain the old source object and the new physical chord object. -/
private def denominatorBounds : VectorData Bounds.Horner 2 :=
  .cons (normalizedDenominatorBounds 0) (.cons chordDenominatorBounds .nil)

/-- Both transverse-derivative bounds retain their original actual object pointers. -/
private def numeratorDerivativeBounds : VectorData Bounds.Horner 2 :=
  .cons (normalizedNumeratorDerivativeBounds 0) (.cons chordNumeratorDerivativeBounds .nil)

/-- The pivot-derivative bound bank likewise adopts the same original source and chord objects. -/
private def denominatorDerivativeBounds : VectorData Bounds.Horner 2 :=
  .cons (normalizedDenominatorDerivativeBounds 0) (.cons chordDenominatorDerivativeBounds .nil)

/-- The same actual source Taylor value is retained with the distinct physical chord value. -/
private def numeratorTaylor : VectorData Rational 2 :=
  .cons (normalizedNumeratorTaylor 0) (.cons chordNumeratorTaylor .nil)

/-- The paired pivot Taylor values preserve both original coefficient/interval owners. -/
private def denominatorTaylor : VectorData Rational 2 :=
  .cons (normalizedDenominatorTaylor 0) (.cons chordDenominatorTaylor .nil)

/-- The retained numerator objects have exact original polynomial/interval readbacks at both occurrences. -/
private theorem numeratorBounds_original (index : Fin 2) : numeratorBounds index =
    Lipschitz.denseHornerSqBounds (transverses index) (spans index) := by
  rcases cases_index index with rfl | rfl
  · dsimp only [numeratorBounds, transverses, spans, Data.Vector.Basic.vectorCoeFun, Data.Vector.get]
    rewrite [normalizedNumeratorBounds_original]
    dsimp only [normalizedTransverses, normalizedIntervals]
    rewrite [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    rfl
  · rfl

/-- Both actual pivot Horner objects retain their exact original coefficient-fold identities. -/
private theorem denominatorBounds_original (index : Fin 2) : denominatorBounds index =
    Lipschitz.denseHornerSqBounds (pivots index) (spans index) := by
  rcases cases_index index with rfl | rfl
  · dsimp only [denominatorBounds, pivots, spans, Data.Vector.Basic.vectorCoeFun, Data.Vector.get]
    rewrite [normalizedDenominatorBounds_original]
    dsimp only [normalizedPivots, normalizedIntervals]
    rewrite [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    rfl
  · rfl

/-- The transverse-derivative Horner objects retain their actual original table identities. -/
private theorem numeratorDerivativeBounds_original (index : Fin 2) : numeratorDerivativeBounds index =
    Lipschitz.denseHornerSqBounds (transverseDerivatives index) (spans index) := by
  rcases cases_index index with rfl | rfl
  · dsimp only [numeratorDerivativeBounds, transverseDerivatives, spans,
      Data.Vector.Basic.vectorCoeFun, Data.Vector.get]
    rewrite [show normalizedNumeratorDerivativeBounds 0 = _ from vectorOfFn_apply _ 0]
    dsimp only [normalizedTransverseDerivatives, normalizedPartials, normalizedIntervals]
    rewrite [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    rfl
  · rfl

/-- The pivot-derivative caches retain the same exact original finite coefficient folds. -/
private theorem denominatorDerivativeBounds_original (index : Fin 2) : denominatorDerivativeBounds index =
    Lipschitz.denseHornerSqBounds (pivotDerivatives index) (spans index) := by
  rcases cases_index index with rfl | rfl
  · dsimp only [denominatorDerivativeBounds, pivotDerivatives, spans, Data.Vector.Basic.vectorCoeFun, Data.Vector.get]
    rewrite [show normalizedDenominatorDerivativeBounds 0 = _ from vectorOfFn_apply _ 0]
    dsimp only [normalizedPivotDerivatives, normalizedPartials, normalizedIntervals]
    rewrite [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    rfl
  · rfl

/-- Both numerator Taylor values retain their exact original coefficient and interval provenance. -/
private theorem numeratorTaylor_original (index : Fin 2) : numeratorTaylor index =
    Taylor.taylorRemainderBound (transverses index) (spans index) := by
  rcases cases_index index with rfl | rfl
  · dsimp only [numeratorTaylor, transverses, spans, Data.Vector.Basic.vectorCoeFun, Data.Vector.get]
    rewrite [show normalizedNumeratorTaylor 0 = _ from vectorOfFn_apply _ 0]
    dsimp only [normalizedTransverses, normalizedIntervals]
    rewrite [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    rfl
  · rfl

/-- The denominator Taylor values likewise retain their distinct original coordinate owners. -/
private theorem denominatorTaylor_original (index : Fin 2) : denominatorTaylor index =
    Taylor.taylorRemainderBound (pivots index) (spans index) := by
  rcases cases_index index with rfl | rfl
  · dsimp only [denominatorTaylor, pivots, spans, Data.Vector.Basic.vectorCoeFun, Data.Vector.get]
    rewrite [show normalizedDenominatorTaylor 0 = _ from vectorOfFn_apply _ 0]
    dsimp only [normalizedPivots, normalizedIntervals]
    rewrite [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    rfl
  · rfl

/-- The actual physical chord tangent budget is computed once from its retained caches and endpoint floor. -/
private def chordTangent := max (normalizedFactor ^ 2 * (curvedCell.upper - curvedCell.lower) ^ 2 *
  Quotient.tangentBound chordNumeratorBounds chordDenominatorBounds
    chordNumeratorDerivativeBounds chordDenominatorDerivativeBounds chordFloor) 0

/-- The actual chord secant budget retains those SAME numerator/pivot Horner objects. -/
private def chordDisplacement := normalizedFactor ^ 2 *
  Quotient.differenceBound chordNumeratorBounds chordDenominatorBounds chordFloor *
    (curvedCell.upper - curvedCell.lower) ^ 2

/-- The target fourth-order budget reads its own actual retained derivative, Taylor and endpoint-floor data. -/
private def chordRemainder := max (normalizedFactor ^ 2 *
  Quotient.remainderBound chordNumeratorBounds chordDenominatorBounds
    chordNumeratorDerivativeBounds chordDenominatorDerivativeBounds
    chordNumeratorTaylor chordDenominatorTaylor chordFloor * (curvedCell.upper - curvedCell.lower) ^ 4) 0

/-- The old source tangent budget is reused literally with the actual physical chord budget. -/
private def tangentBounds : VectorData Rational 2 := .cons (normalizedTangentBounds 0) (.cons chordTangent .nil)

/-- Both actual secant budgets retain their own original normalization and coefficient data. -/
private def displacementBounds : VectorData Rational 2 :=
  .cons (normalizedDisplacementBounds 0) (.cons chordDisplacement .nil)

/-- The original source remainder value is retained with the distinct actual physical chord value. -/
private def remainderBounds : VectorData Rational 2 := .cons (normalizedRemainderBounds 0) (.cons chordRemainder .nil)

/-- Each cached tangent budget has the exact original bound formula used by the generic constructor. -/
private theorem tangentBounds_original (index : Fin 2) : tangentBounds index = max
    (normalizedFactor ^ 2 * ((spans index).upper - (spans index).lower) ^ 2 *
      Quotient.tangentBound (numeratorBounds index) (denominatorBounds index)
        (numeratorDerivativeBounds index) (denominatorDerivativeBounds index) (floors index)) 0 := by
  rcases cases_index index with rfl | rfl
  · dsimp only [tangentBounds, spans, numeratorBounds, denominatorBounds, numeratorDerivativeBounds,
      denominatorDerivativeBounds, numeratorTaylor, denominatorTaylor, floors,
      Data.Vector.Basic.vectorCoeFun, Data.Vector.get]
    rewrite [show normalizedTangentBounds 0 = _ from vectorOfFn_apply _ 0]
    dsimp only [normalizedIntervals, normalizedFloors]
    rewrite [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    rfl
  · rfl

/-- The original secant formulas retain the same actual cached scale and paired denominator floor. -/
private theorem displacementBounds_original (index : Fin 2) : displacementBounds index =
    normalizedFactor ^ 2 * Quotient.differenceBound (numeratorBounds index) (denominatorBounds index) (floors index) *
      ((spans index).upper - (spans index).lower) ^ 2 := by
  rcases cases_index index with rfl | rfl
  · dsimp only [displacementBounds, spans, numeratorBounds, denominatorBounds, numeratorDerivativeBounds,
      denominatorDerivativeBounds, numeratorTaylor, denominatorTaylor, floors,
      Data.Vector.Basic.vectorCoeFun, Data.Vector.get]
    rewrite [show normalizedDisplacementBounds 0 = _ from vectorOfFn_apply _ 0]
    dsimp only [normalizedIntervals, normalizedFloors]
    rewrite [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    rfl
  · rfl

/-- The fourth-order budgets retain the original actual Horner/Taylor/floor formula at both occurrences. -/
private theorem remainderBounds_original (index : Fin 2) : remainderBounds index = max
    (normalizedFactor ^ 2 * Quotient.remainderBound (numeratorBounds index) (denominatorBounds index)
      (numeratorDerivativeBounds index) (denominatorDerivativeBounds index)
      (numeratorTaylor index) (denominatorTaylor index) (floors index) *
        ((spans index).upper - (spans index).lower) ^ 4) 0 := by
  rcases cases_index index with rfl | rfl
  · dsimp only [remainderBounds, spans, numeratorBounds, denominatorBounds, numeratorDerivativeBounds,
      denominatorDerivativeBounds, numeratorTaylor, denominatorTaylor, floors,
      Data.Vector.Basic.vectorCoeFun, Data.Vector.get]
    rewrite [show normalizedRemainderBounds 0 = _ from vectorOfFn_apply _ 0]
    dsimp only [normalizedIntervals, normalizedFloors]
    rewrite [ite_eq_left (rfl : (0 : Fin 2) = 0)]
    rfl
  · rfl

/-- The SAME original source programs admit both actual retained nonlinear and physical chord preparations. -/
private theorem admitted (index : Fin 2) :
    (programs index).Admits ((prepared.get index).turningCoefficient 1) := by
  rcases cases_index index with rfl | rfl
  · exact curved_admitted
  · exact physicalChord_admitted

/-- Genuine source geometry and retained finite caches derive the nonlinear-to-physical-chord comparison.

The original common circle kernel, both actual program owners and all four
old whole observations are supplied unchanged. The generic original owner
derives the endpoint floor, domain, slope range and actual primitive
endpoint telescope from the SAME strict source certificate and physical
points. No source/scan/integral/output relation is an input.
-/
private def comparison := Prepared.segment_output_equivalent_ofBounds curves spans (fun index => prepared.get index)
  false partials partials_original pivots transverses pivotDerivatives transverseDerivatives
  pivots_original transverses_original pivotDerivatives_original transverseDerivatives_original
  normalizedRadius normalizedFactor rfl curvedHalfPlane rfl rfl physicalFirst physicalLast rfl rfl
  (fun time inside => normalizedDefined 0 time inside) rfl rfl
  numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds
  numeratorBounds_original denominatorBounds_original
  numeratorDerivativeBounds_original denominatorDerivativeBounds_original
  numeratorTaylor denominatorTaylor floors numeratorTaylor_original denominatorTaylor_original rfl rfl
  (Basic.le_max_left _ _) tangentBounds displacementBounds remainderBounds
  tangentBounds_original displacementBounds_original remainderBounds_original programs admitted
  normalizedCommon normalizedCommon_admitted (outputs 0) (outputs 1) (geometries 0) (geometries 1)
  (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _) (vectorOfFn_apply _ _)

end PhysicalChord

/-- The original nonlinear strict pivot floor supplies actual pair clearance on that same retained whole edge. -/
private def curvedClearance : Clearance.Pair.Basic.Certificate
    curvedPreparation.edge.realPart curvedPreparation.edge.imagPart curvedCell where
  bound := curvedFloor
  positive := curvedCertificate.squaredFloor_pos
  lower := by
    intro time inside
    have original := Arithmetic.add_le_add_direct
      (curvedCertificate.squaredFloor_le_eval_sq inside)
      (Arithmetic.sq_nonneg_direct (curvedPreparation.edge.imagPart.eval time))
    exact (show curvedFloor = curvedFloor + 0 by ring1).trans_le original

/-- The actual curved geometric scan consumes its own retained original edge and genuine clearance once. -/
private def curvedComparison := Path.Winding.Comparison.scan curvedPreparation.edge (by decide : (0 : Rational) < 1)
  (by change (0 : Rational) < 1; decide) curvedClearance

/-- The unit physical chord's own cleared edge has genuine uniform quadrance clearance. -/
private def physicalChordClearance : Clearance.Pair.Basic.Certificate
    physicalChordPreparation.edge.realPart physicalChordPreparation.edge.imagPart curvedCell where
  bound := 1 / 2
  positive := by decide
  lower := by
    intro time inside
    rewrite (config := {transparency := .default})
      [Line.segment_edge_real, Line.segment_edge_imaginary, physicalFirst_readback, physicalLast_readback]
    change (1 / 2 : Rational) ≤ (1 + time * (3 / 4 - 1)) ^ 2 + (0 + time * (1 / 4 - 0)) ^ 2
    have real : (1 : Rational) + time * (3 / 4 - 1) = 1 - time / 4 := by
      rewrite [show (3 / 4 : Rational) - 1 = -(1 / 4) by decide]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    have imaginary : (0 : Rational) + time * (1 / 4 - 0) = time / 4 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rewrite [real, imaginary]
    apply (Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.sq_nonneg_direct (1 - 2 * (time / 4))).trans_eq (by ring1)

/-- The actual physical chord scan keeps its independent original resolution and endpoint normalization caches. -/
private def physicalChordComparison := Path.Winding.Comparison.scan physicalChordPreparation.edge
  (by decide : (0 : Rational) < 1) (by change (0 : Rational) < 1; decide) physicalChordClearance

/-- Actual physical endpoint geometry derives equal crossings, lifted turns and raw readings of the retained scans.

The strict certificate concerns the original nonlinear curve. The genuine
physical chord derives its own semantic products from those endpoints;
no whole-chord checker success or proposed geometric count is supplied.
-/
private theorem physical_scan_readbacks :
    physicalChordComparison.traversal.crossings = curvedComparison.traversal.crossings ∧
      physicalChordComparison.traversal.turn = curvedComparison.traversal.turn ∧
        physicalChordPreparation.edge.doubledWinding = curvedPreparation.edge.doubledWinding :=
  curvedPreparation.segment_scan_readbacks curvedComparison false curvedPreparation.edge.realPart rfl
    (.sampled curvedCertificate) (fun time inside => normalizedDefined 0 time inside)
    physicalFirst physicalLast rfl rfl physicalChordPreparation physicalChordComparison

/-- The genuine physical endpoint segment retains its original deterministic axis partition once. -/
private def physicalPartition := Line.Radial.partition physicalFirst physicalLast

/-- Each bounded original radial cell is captured once in its actual ordered vector. -/
private def physicalCells := vectorOfFn (Line.Radial.cellAt physicalPartition)

/-- Actual bounded cell readbacks preserve the original retained partition inventory. -/
private theorem physicalCells_original (index : Fin physicalPartition.count) :
    physicalCells index = Line.Radial.cellAt physicalPartition index := vectorOfFn_apply _ _

/-- The same actual original cell retains its true lower endpoint in the whole unit interval. -/
private theorem physicalInitial (index : Fin physicalPartition.count) :
    0 ≤ (physicalCells index).lower ∧ (physicalCells index).lower ≤ 1 := by
  have bounded := physicalPartition.interval_bounds (Line.Radial.cellAt_mem physicalPartition index)
  rewrite [← physicalCells_original] at bounded
  exact ⟨bounded.1, (physicalCells index).ordered.le.trans bounded.2⟩

/-- The same original cell retains its true upper endpoint in that whole unit interval. -/
private theorem physicalTerminal (index : Fin physicalPartition.count) :
    0 ≤ (physicalCells index).upper ∧ (physicalCells index).upper ≤ 1 := by
  have bounded := physicalPartition.interval_bounds (Line.Radial.cellAt_mem physicalPartition index)
  rewrite [← physicalCells_original] at bounded
  exact ⟨bounded.1.trans (physicalCells index).ordered.le, bounded.2⟩

/-- Each physical piece adopts the SAME original chord differential through endpoint restriction. -/
private def physicalPieces := DependentVector.ofFn (fun index : Fin physicalPartition.count =>
  physicalChordPreparation.restrict (physicalCells index).lower (physicalCells index).upper)

/-- The original actual chord pivot polynomial is retained before interval sources are constructed. -/
private def physicalPivot := physicalChordPreparation.edge.realPart

/-- The source floor adopts the already-retained actual chord clearance reading. -/
private def physicalMinimum := physicalChordClearance.bound

/-- The source ceiling reads only the same two cached physical endpoint quadrances once. -/
private def physicalCeiling := physicalFirst.normSq + physicalLast.normSq

/-- The original floor has genuine positivity from its already constructed chord clearance. -/
private theorem physicalMinimum_positive : 0 < physicalMinimum := physicalChordClearance.positive

/-- The same floor lies below the actual initial pivot square. -/
private theorem physicalFirstBound : physicalMinimum ≤ physicalFirst.re ^ 2 := by
  rewrite [physicalFirst_readback]
  change (1 / 2 : Rational) ≤ 1 ^ 2
  decide

/-- It also lies below the actual terminal pivot square. -/
private theorem physicalLastBound : physicalMinimum ≤ physicalLast.re ^ 2 := by
  rewrite [physicalLast_readback]
  change (1 / 2 : Rational) ≤ (3 / 4) ^ 2
  decide

/-- The true endpoint pivots have the same sign without requesting a new whole-chord checker certificate. -/
private theorem physicalSign : 0 ≤ physicalFirst.re * physicalLast.re := by
  rewrite [physicalFirst_readback, physicalLast_readback]
  decide

/-- The shared reciprocal is captured once before any actual interval source is materialized. -/
private def physicalReciprocal := physicalCeiling⁻¹

/-- The shared original contraction block is captured once from those same endpoint norm bounds. -/
private def physicalBlock := Data.Rat.Geometric.Contraction.block physicalMinimum physicalCeiling

/-- The actual physical endpoint determinant is captured once for every interval numerator budget. -/
private def physicalDeterminant := physicalFirst.re * physicalLast.im - physicalFirst.im * physicalLast.re

/-- Actual interval expressions are built once from the original endpoint caches and retained cells. -/
private def physicalExpressions := vectorOfFn (fun index : Fin physicalPartition.count =>
  Line.turningExpression physicalFirst physicalLast 1 (physicalCells index).lower (physicalCells index).upper)

/-- Every expression retains its same actual original interval-construction provenance. -/
private theorem physicalExpressions_original (index : Fin physicalPartition.count) :
    physicalExpressions index = Line.turningExpression physicalFirst physicalLast 1
      (physicalCells index).lower (physicalCells index).upper := vectorOfFn_apply _ _

/-- Each scalar numerator budget uses its actual cell width and SAME captured original determinant. -/
private def physicalNumeratorBounds := vectorOfFn (fun index : Fin physicalPartition.count =>
  (((physicalCells index).upper - (physicalCells index).lower) * physicalDeterminant) ^ 2)

/-- These retained budgets read the actual original interval numerator squares. -/
private theorem physicalNumeratorBounds_original (index : Fin physicalPartition.count) :
    physicalNumeratorBounds index = (((physicalCells index).upper - (physicalCells index).lower) *
      (physicalFirst.re * physicalLast.im - physicalFirst.im * physicalLast.re)) ^ 2 := vectorOfFn_apply _ _

/-- Scaled numerators adopt the retained expression table and shared actual reciprocal before source-stage callbacks. -/
private def physicalScaledNumerators := vectorOfFn (fun index : Fin physicalPartition.count =>
  Ascending.Rational.Basic.scale physicalReciprocal (physicalExpressions index).numerator)

/-- Residuals likewise adopt the same expression table and shared reciprocal once per original cell. -/
private def physicalResiduals := vectorOfFn (fun index : Fin physicalPartition.count =>
  Ascending.Rational.Reciprocal.residual (physicalExpressions index).denominator physicalReciprocal)

/-- Every actual physical cell source is constructed from those SAME retained tables and shared bounds.

The actual original endpoint geometry derives each genuine denominator
bound. This vector materializes the source programs before any output,
comparison or stage reading; it does not regenerate geometry or bounds
inside source-stage callbacks.
-/
private def physicalPrograms := vectorOfFn (fun index : Fin physicalPartition.count =>
  Prepared.segment_interval_program
    ⟨⟨physicalChord, physicalFirst, physicalLast, rfl, physicalChordPreparation, false, physicalPivot, rfl⟩,
      ⟨physicalMinimum, physicalCeiling, physicalMinimum_positive, physicalFirstBound, physicalLastBound,
        physicalSign, rfl⟩,
      ⟨(physicalCells index).lower, (physicalCells index).upper, physicalInitial index, physicalTerminal index,
        physicalPieces.get index, physicalExpressions index, physicalExpressions_original index,
        physicalNumeratorBounds index, physicalNumeratorBounds_original index⟩⟩
    ⟨⟨physicalReciprocal, physicalScaledNumerators index, physicalResiduals index, physicalBlock⟩,
      ⟨rfl, vectorOfFn_apply _ _, vectorOfFn_apply _ _, by dsimp only; rfl⟩⟩)

/-- All constructed original radial-cell sources admit their actual retained physical piece coefficients. -/
private theorem physicalPrograms_admitted (index : Fin physicalPartition.count) :
    (physicalPrograms index).Admits ((physicalPieces.get index).turningCoefficient 1) :=
  Prepared.segment_interval_program_admitted
    ⟨⟨physicalChord, physicalFirst, physicalLast, rfl, physicalChordPreparation, false, physicalPivot, rfl⟩,
      ⟨physicalMinimum, physicalCeiling, physicalMinimum_positive, physicalFirstBound, physicalLastBound,
        physicalSign, rfl⟩,
      ⟨(physicalCells index).lower, (physicalCells index).upper, physicalInitial index, physicalTerminal index,
        physicalPieces.get index, physicalExpressions index, physicalExpressions_original index,
        physicalNumeratorBounds index, physicalNumeratorBounds_original index⟩⟩
    ⟨⟨physicalReciprocal, physicalScaledNumerators index, physicalResiduals index, physicalBlock⟩,
      ⟨rfl, vectorOfFn_apply _ _, vectorOfFn_apply _ _, by dsimp only; rfl⟩⟩
    (physicalPrograms index) (vectorOfFn_apply _ _)

/-- The actual original cell-source heads are materialized once from the retained program vector. -/
private def physicalHeadOutputs := vectorOfFn (fun index : Fin physicalPartition.count =>
  (physicalPrograms index).output)

/-- Each actual retained cell head is the original same program's output observation. -/
private theorem physicalHeadOutputs_original (index : Fin physicalPartition.count) :
    physicalHeadOutputs index = (physicalPrograms index).output := vectorOfFn_apply _ _

/-- The actual physical source word enumerates the same bounded original cell programs in order. -/
private def physicalWord := List.ofFn (fun index : Fin physicalPartition.count => physicalPrograms index)

/-- The whole output folds those SAME materialized heads without invoking their program-output factories. -/
private def physicalOutput := Coherent.Additive.Sum.sumList
  (List.ofFn (fun index : Fin physicalPartition.count => physicalHeadOutputs index))

/-- The retained whole output is the original ordered source-program fold. -/
private theorem physicalOutput_original : physicalOutput = RefinementProgram.outputSum physicalWord := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change _ = Coherent.Additive.Sum.sumList
    ((List.ofFn (fun index : Fin physicalPartition.count => physicalPrograms index)).map
      (fun program => program.output))
  rewrite [Data.List.OfFn.Basic.map_ofFn]
  apply congrArg Coherent.Additive.Sum.sumList
  apply Data.List.OfFn.Basic.ofFn_congr
  exact physicalHeadOutputs_original

/-- Its actual geometric observation is built once from that same original ordered program word. -/
private def physicalGeometric := RefinementProgram.geometricSum physicalWord

/-- Whole-cell admissions and the actual original exhaustive partition derive whole-chord reassembly.

The old endpoint-chord output and geometric caches and all new retained
cell-head/whole folds are supplied observations. No output equality or
geometric count is a premise of this finite restriction telescope.
-/
private def physical_partition_equivalent :=
  physicalChordPreparation.partition_output_equivalent_ofObservations 1 physicalPartition physicalCells
    (fun index => physicalCells_original index) physicalPieces chordProgram physicalChord_admitted
    physicalPrograms physicalPrograms_admitted physicalWord rfl physicalHeadOutputs physicalHeadOutputs_original
    (outputs 1) physicalOutput (vectorOfFn_apply _ _) physicalOutput_original
    (geometries 1) physicalGeometric (vectorOfFn_apply _ _) rfl

/-- The one original physical edge retains both nominal endpoint vertices and their actual cached values. -/
private def physicalPoints : VectorData Canonical 2 := .cons physicalFirst (.cons physicalLast .nil)

/-- The original physical edge has its genuine first nominal vertex. -/
private def physicalStarts (_entry : Fin 1) : Fin 2 := 0

/-- The same edge has its genuine second nominal vertex. -/
private def physicalFinishes (_entry : Fin 1) : Fin 2 := 1

/-- The count-one curve bank adopts the original physical chord pointer. -/
private def physicalCurveBank : VectorData RationalCurve 1 := .cons physicalChord .nil

/-- The same original preparation is retained literally in its count-one dependent bank. -/
private def physicalWholeBank : DependentVector (fun entry : Fin 1 => Prepared (physicalCurveBank entry) 0 1) :=
  .cons physicalChordPreparation .nil

/-- Its independent original comparison is adopted without running a second scanner. -/
private def physicalComparisonBank : DependentVector (fun entry : Fin 1 =>
    Path.Winding.Comparison (physicalWholeBank.get entry).edge 1) := .cons physicalChordComparison .nil

/-- The original radial partition is retained as the same nominal edge's sole row. -/
private def physicalPartitionBank : DependentVector (fun entry : Fin 1 =>
    Geometry.Rectangle.AxisPartition 0 1 (Line.Radial.cuts
      (physicalPoints (physicalStarts entry)) (physicalPoints (physicalFinishes entry)))) :=
  .cons physicalPartition .nil

/-- The same original curve is genuinely the affine segment between its retained nominal endpoint values. -/
private theorem physicalCurveBank_original (entry : Fin 1) : physicalCurveBank entry =
    Line.segment (physicalPoints (physicalStarts entry)) (physicalPoints (physicalFinishes entry)) := by
  have all : ∀ entry : Fin 1, entry = 0 := by decide
  have only := all entry
  cases only
  rfl

/-- The original single edge has its actual endpoint incidence path. -/
private theorem physicalPath : Topology.Chain.PathBoundary.PathEndpoints physicalStarts physicalFinishes [0] 0 1 :=
  .cons (.nil _)

/-- Each retained actual radial parameter matrix is materialized once from the same endpoint and cell caches. -/
private def physicalMatrices := vectorOfFn (fun index : Fin physicalPartition.count =>
  Line.Radial.parameterMatrix (Line.Radial.quadrant physicalFirst physicalLast (physicalCells index))
    physicalFirst physicalLast)

/-- Each restricted matrix reads only its previously retained matrix and cell endpoints. -/
private def physicalRestricted := vectorOfFn (fun index : Fin physicalPartition.count =>
  Parameter.restrict (physicalMatrices index)
    (physicalCells index).lower (physicalCells index).upper)

/-- The actual radial projection floors remain distinct from the physical quadrance source floor. -/
private def physicalProjectionFloors := vectorOfFn (fun index : Fin physicalPartition.count =>
  Line.Radial.floor (Line.Radial.quadrant physicalFirst physicalLast (physicalCells index))
    physicalFirst physicalLast (physicalCells index))

/-- The exact original cell readback transports the SAME whole physical piece preparation, not a reconstruction. -/
private def physicalPiecesAt := DependentVector.ofFn (fun index : Fin physicalPartition.count =>
  Eq.ndrec (motive := fun interval : Geometry.Rectangle.Partition.PreparedAxisPartitions.Interval =>
    Prepared physicalChord interval.lower interval.upper) (physicalPieces.get index) (physicalCells_original index))

/-- Each actual projected curve gets its own genuine original quotient differential and preparation once. -/
private def physicalProjected := DependentVector.ofFn (fun index : Fin physicalPartition.count =>
  Prepared.ofCurve (Line.Radial.project physicalChord (physicalMatrices index))
    (Line.Radial.cellAt physicalPartition index).lower (Line.Radial.cellAt physicalPartition index).upper)

/-- The count-one physical rows adopt the original stored piece preparations after proof-only cell-index transport. -/
private def physicalPieceBank : DependentVector (fun entry : Fin 1 => DependentVector
    (fun cell : Fin (physicalPartitionBank.get entry).count => Prepared (physicalCurveBank entry)
      (Line.Radial.cellAt (physicalPartitionBank.get entry) cell).lower
      (Line.Radial.cellAt (physicalPartitionBank.get entry) cell).upper)) := .cons physicalPiecesAt .nil

/-- The original actual cell programs are retained in the same count-one row bank. -/
private def physicalProgramBank : DependentVector (fun entry : Fin 1 =>
    VectorData RefinementProgram (physicalPartitionBank.get entry).count) := .cons physicalPrograms .nil

/-- Every physical cell retains the actual program admission under only its genuine cell-bound equality. -/
private theorem physicalPiecesAt_admitted (index : Fin physicalPartition.count) :
    (physicalPrograms index).Admits ((physicalPiecesAt.get index).turningCoefficient 1) := by
  rewrite [physicalPiecesAt, DependentVector.ofFn_get]
  have transport : ∀ (interval : Geometry.Rectangle.Partition.PreparedAxisPartitions.Interval)
      (same : physicalCells index = interval), (physicalPrograms index).Admits
        ((Eq.ndrec (motive := fun target : Geometry.Rectangle.Partition.PreparedAxisPartitions.Interval =>
          Prepared physicalChord target.lower target.upper) (physicalPieces.get index) same).turningCoefficient 1) := by
    intro interval same
    cases same
    exact physicalPrograms_admitted index
  exact transport _ (physicalCells_original index)

/-- Actual source/endpoint pair banks supply genuine nonzero normalization, independently of observations or scans. -/
private theorem physicalFirst_nonzero : (⟨physicalFirst.re, physicalFirst.im⟩ : Pair Rational 1) ≠ 0 := by
  rewrite [physicalFirst_readback]
  decide

/-- The actual final physical pair is genuinely nonzero. -/
private theorem physicalLast_nonzero : (⟨physicalLast.re, physicalLast.im⟩ : Pair Rational 1) ≠ 0 := by
  rewrite [physicalLast_readback]
  decide

/-- The first normalized endpoint direction reads the same original physical point. -/
private def physicalFirstPhase := Direction.ofPair (⟨physicalFirst.re, physicalFirst.im⟩ : Pair Rational 1)
  physicalFirst_nonzero

/-- The final normalized endpoint direction retains that same original terminal point. -/
private def physicalLastPhase := Direction.ofPair (⟨physicalLast.re, physicalLast.im⟩ : Pair Rational 1)
  physicalLast_nonzero

/-- The same original canonical source constructs its genuine selected initial prefix caches once. -/
private def physicalFirstArc := Source.Endpoint.Prefix.ofDirection canonical physicalFirstPhase

/-- The actual selected terminal prefix retains the same original canonical source and terminal direction. -/
private def physicalLastArc := Source.Endpoint.Prefix.ofDirection canonical physicalLastPhase

/-- The four original quarter-head observations are materialized once for both endpoint and period folds. -/
private def quarterOutputs := vectorOfFn (fun entry : Quadrant => (canonical.programs entry).output)

/-- Each actual quarter head is the same original program output observation. -/
private theorem quarterOutputs_original (entry : Quadrant) :
    quarterOutputs entry = (canonical.programs entry).output := vectorOfFn_apply _ _

/-- Retain the initial actual prefix's output observation once. -/
private def physicalFirstOutput := physicalFirstArc.program.output

/-- Retain the final actual prefix's separate output observation once. -/
private def physicalLastOutput := physicalLastArc.program.output

/-- The actual initial endpoint raw folds consume those same original quarter and prefix heads. -/
private def physicalFirstRaw := Source.Endpoint.folds canonical physicalFirstArc.quadrant physicalFirstArc.program
  quarterOutputs physicalFirstOutput

/-- The actual terminal endpoint raw folds consume that same quarter bank and actual terminal prefix head. -/
private def physicalLastRaw := Source.Endpoint.folds canonical physicalLastArc.quadrant physicalLastArc.program
  quarterOutputs physicalLastOutput

/-- The actual period output folds the SAME four retained original quarter observations in their original order. -/
private def physicalPeriodOutput := Coherent.Additive.Sum.sumList
  [quarterOutputs 0, quarterOutputs 1, quarterOutputs 2, quarterOutputs 3]

/-- The period output has the exact original same-source ordered program provenance. -/
private theorem physicalPeriodOutput_original :
    physicalPeriodOutput = RefinementProgram.outputSum canonical.word := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change Coherent.Additive.Sum.sumList _ = Coherent.Additive.Sum.sumList _
  apply congrArg Coherent.Additive.Sum.sumList
  exact congrArg₂ List.cons (quarterOutputs_original 0)
    (congrArg₂ List.cons (quarterOutputs_original 1)
      (congrArg₂ List.cons (quarterOutputs_original 2)
        (congrArg₂ List.cons (quarterOutputs_original 3) rfl)))

/-- The same original canonical period retains its output and geometric folds together. -/
private def physicalPeriodFold := (physicalPeriodOutput, RefinementProgram.geometricSum canonical.word)

/-- The original period program is captured once outside every source comparison. -/
private def physicalPeriod := canonical.periodProgram

/-- The original initial endpoint operation retains its actual cut convention and same period fold. -/
private def physicalFirstEndpoint := Source.Endpoint.ofFolds physicalFirstArc.quadrant physicalFirstArc.time
  physicalFirstRaw physicalPeriodFold

/-- The terminal endpoint likewise retains its own original branch operation and the same period owner. -/
private def physicalLastEndpoint := Source.Endpoint.ofFolds physicalLastArc.quadrant physicalLastArc.time
  physicalLastRaw physicalPeriodFold

/-- The one original matrix row retains the same previously materialized physical parameter table. -/
private def physicalMatrixBank : DependentVector (fun entry : Fin 1 =>
    VectorData (LinearAlgebra.Coordinates2.Matrix Rational) (physicalPartitionBank.get entry).count) :=
  .cons physicalMatrices .nil

/-- Its original restricted parameter row likewise adopts the same stored table literally. -/
private def physicalRestrictedBank : DependentVector (fun entry : Fin 1 =>
    VectorData (LinearAlgebra.Coordinates2.Matrix Rational) (physicalPartitionBank.get entry).count) :=
  .cons physicalRestricted .nil

/-- The projection lower bounds keep their own original retained radial-floor table. -/
private def physicalProjectionFloorBank : DependentVector (fun entry : Fin 1 =>
    VectorData Rational (physicalPartitionBank.get entry).count) := .cons physicalProjectionFloors .nil

/-- Each projected-preparation occurrence retains its same actual composed curve and quotient differential. -/
private def physicalProjectedBank : DependentVector (fun entry : Fin 1 => DependentVector
    (fun cell : Fin (physicalPartitionBank.get entry).count =>
      Prepared (Line.Radial.project (physicalCurveBank entry) ((physicalMatrixBank.get entry) cell))
        (Line.Radial.cellAt (physicalPartitionBank.get entry) cell).lower
        (Line.Radial.cellAt (physicalPartitionBank.get entry) cell).upper)) := .cons physicalProjected .nil

/-- The original actual parameter matrices have their true retained endpoint and quadrant provenance. -/
private theorem physicalMatrixBank_original (entry : Fin 1) (cell : Fin (physicalPartitionBank.get entry).count) :
    (physicalMatrixBank.get entry) cell = Line.Radial.parameterMatrix
      (Line.Radial.quadrant (physicalPoints (physicalStarts entry)) (physicalPoints (physicalFinishes entry))
        (Line.Radial.cellAt (physicalPartitionBank.get entry) cell))
      (physicalPoints (physicalStarts entry)) (physicalPoints (physicalFinishes entry)) := by
  have all : ∀ entry : Fin 1, entry = 0 := by decide
  cases all entry
  change physicalMatrices cell = _
  rewrite (config := {transparency := .default}) [physicalMatrices, vectorOfFn_apply, physicalCells_original]
  rfl

/-- The actual restricted matrix table uses the same original bounded cell endpoints. -/
private theorem physicalRestrictedBank_original (entry : Fin 1)
    (cell : Fin (physicalPartitionBank.get entry).count) :
    (physicalRestrictedBank.get entry) cell = Parameter.restrict
      ((physicalMatrixBank.get entry) cell) (Line.Radial.cellAt (physicalPartitionBank.get entry) cell).lower
      (Line.Radial.cellAt (physicalPartitionBank.get entry) cell).upper := by
  have all : ∀ entry : Fin 1, entry = 0 := by decide
  cases all entry
  change physicalRestricted cell = Parameter.restrict
    (physicalMatrices cell) (Line.Radial.cellAt physicalPartition cell).lower
      (Line.Radial.cellAt physicalPartition cell).upper
  calc
    _ = Parameter.restrict (physicalMatrices cell)
        (physicalCells cell).lower (physicalCells cell).upper := vectorOfFn_apply _ cell
    _ = _ := congrArg (fun interval => Parameter.restrict
      (physicalMatrices cell) interval.lower interval.upper) (physicalCells_original cell)

/-- The retained projection floors read their actual original quadrant and cell owners. -/
private theorem physicalProjectionFloorBank_original (entry : Fin 1)
    (cell : Fin (physicalPartitionBank.get entry).count) :
    (physicalProjectionFloorBank.get entry) cell = Line.Radial.floor
      (Line.Radial.quadrant (physicalPoints (physicalStarts entry)) (physicalPoints (physicalFinishes entry))
        (Line.Radial.cellAt (physicalPartitionBank.get entry) cell))
      (physicalPoints (physicalStarts entry)) (physicalPoints (physicalFinishes entry))
      (Line.Radial.cellAt (physicalPartitionBank.get entry) cell) := by
  have all : ∀ entry : Fin 1, entry = 0 := by decide
  cases all entry
  change physicalProjectionFloors cell = _
  rewrite (config := {transparency := .default})
    [physicalProjectionFloors, vectorOfFn_apply, physicalCells_original]
  rfl

/-- Every actual source row derives its physical admission from the same retained original source constructor. -/
private theorem physicalProgramBank_admitted (entry : Fin 1)
    (cell : Fin (physicalPartitionBank.get entry).count) :
    ((physicalProgramBank.get entry) cell).Admits (((physicalPieceBank.get entry).get cell).turningCoefficient 1) := by
  have all : ∀ entry : Fin 1, entry = 0 := by decide
  cases all entry
  exact physicalPiecesAt_admitted cell

/-- The actual endpoint path enumerates its original ordered bounded source occurrences once. -/
private def physicalOccurrences := Source.Primitive.wordCells physicalPartitionBank [0]

/-- The nominal original occurrence inventory is the same physical program word already retained by reassembly. -/
private theorem physicalWord_occurrences : physicalWord = physicalOccurrences.map
    (fun occurrence => (physicalProgramBank.get occurrence.1) occurrence.2) := by
  rewrite [physicalOccurrences, Source.Primitive.wordCells_eq]
  change List.ofFn (fun index : Fin physicalPartition.count => physicalPrograms index) =
    (List.ofFn (fun cell : Fin physicalPartition.count =>
      (⟨0, cell⟩ : Source.Primitive.CellOccurrence physicalPartitionBank))).map
        (fun occurrence => (physicalProgramBank.get occurrence.1) occurrence.2)
  rewrite [Data.List.OfFn.Basic.map_ofFn]
  apply Data.List.OfFn.Basic.ofFn_congr
  intro cell
  rfl

/-- The same already materialized physical heads are retained in the nominal row bank. -/
private def physicalHeadBank : DependentVector (fun entry : Fin 1 =>
    VectorData CoherentNamed (physicalPartitionBank.get entry).count) := .cons physicalHeadOutputs .nil

/-- Each original ordered occurrence reads its genuine retained same-program output observation. -/
private theorem physicalHeadBank_original (occurrence : Source.Primitive.CellOccurrence physicalPartitionBank) :
    (physicalHeadBank.get occurrence.1) occurrence.2 =
      ((physicalProgramBank.get occurrence.1) occurrence.2).output := by
  rcases occurrence with ⟨entry, cell⟩
  have all : ∀ entry : Fin 1, entry = 0 := by decide
  cases all entry
  exact physicalHeadOutputs_original cell

/-- The retained physical output uses the actual same bounded occurrence inventory. -/
private theorem physicalOutput_occurrences : physicalOutput = RefinementProgram.outputSum
    (physicalOccurrences.map (fun occurrence => (physicalProgramBank.get occurrence.1) occurrence.2)) :=
  physicalOutput_original.trans (congrArg RefinementProgram.outputSum physicalWord_occurrences)

/-- Its actual geometric fold likewise retains those same original occurrences without reconstruction. -/
private theorem physicalGeometric_occurrences : physicalGeometric = RefinementProgram.geometricSum
    (physicalOccurrences.map (fun occurrence => (physicalProgramBank.get occurrence.1) occurrence.2)) :=
  congrArg RefinementProgram.geometricSum physicalWord_occurrences

/-- The same original period primitive derives actual physical source meaning from genuine cell admissions.

The endpoint-prefix operations preserve their original included-cut
conventions. The integer is read from the retained independent comparison,
and all original cell heads, whole folds and period observations are
supplied caches; no desired source or scanner identity enters this call.
-/
private def physical_canonical_equivalent := Source.Primitive.word_output_equivalent_of_prefixes
  canonical physicalPeriod rfl physicalPoints physicalStarts physicalFinishes physicalCurveBank
  physicalCurveBank_original physicalWholeBank physicalComparisonBank physicalPartitionBank
  physicalMatrixBank physicalRestrictedBank physicalProjectionFloorBank physicalMatrixBank_original
  physicalRestrictedBank_original physicalProjectionFloorBank_original physicalPieceBank physicalProjectedBank
  physicalProgramBank physicalProgramBank_admitted physicalPath physicalOccurrences rfl
  physicalGeometric physicalGeometric_occurrences physicalFirstPhase physicalLastPhase
  physicalFirstArc physicalLastArc physicalFirst_nonzero physicalLast_nonzero rfl rfl
  physicalFirstRaw physicalLastRaw physicalPeriodFold physicalFirstEndpoint physicalLastEndpoint
  (Source.Endpoint.folds_geometric canonical physicalFirstArc.quadrant physicalFirstArc.program
    quarterOutputs physicalFirstOutput)
  (Source.Endpoint.folds_geometric canonical physicalLastArc.quadrant physicalLastArc.program
    quarterOutputs physicalLastOutput) rfl rfl rfl
  (fun occurrence => (physicalHeadBank.get occurrence.1) occurrence.2) physicalHeadBank_original
  quarterOutputs quarterOutputs_original physicalFirstOutput physicalLastOutput rfl rfl
  physicalOutput physicalOutput_occurrences
  (Source.Endpoint.folds_output canonical physicalFirstArc.quadrant physicalFirstArc.program
    quarterOutputs physicalFirstOutput quarterOutputs_original rfl)
  (Source.Endpoint.folds_output canonical physicalLastArc.quadrant physicalLastArc.program
    quarterOutputs physicalLastOutput quarterOutputs_original rfl) physicalPeriodOutput_original

/-- Semantic half-plane geometry transports the actual chord scanner count to the original nonlinear curve. -/
private theorem physicalWord_crossings : Source.Primitive.wordCrossings physicalComparisonBank [0] =
    curvedComparison.traversal.crossings := by
  rewrite [Source.Primitive.wordCrossings_eq]
  change physicalChordComparison.traversal.crossings + 0 = curvedComparison.traversal.crossings
  exact (_root_.Int.add_zero _).trans physical_scan_readbacks.1

/-- The original nonlinear source realizes genuine canonical endpoints plus its own independent scanner period.

Both physical curve owners and source banks remain distinct. The same
kernel primitive compares the nonlinear curve to its genuine endpoint
chord; actual partition admissions reassemble that chord's source; the
original period primitive then supplies canonical endpoint meaning.
Whole-edge half-plane geometry transports the independently scanned count.
No output, integral, endpoint-period or winding equality is a premise.
-/
private def curved_canonical_equivalent : Equivalence.NamedEquivalent (outputs 0).name
    (CoherentNamed.add (Coherent.Additive.subtractName physicalLastEndpoint.1 physicalFirstEndpoint.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (curvedComparison.traversal.crossings : Canonical)) physicalPeriodFold.1)).name := by
  have meaning := physical_canonical_equivalent
  rewrite [physicalWord_crossings] at meaning
  exact PhysicalChord.comparison.trans (physical_partition_equivalent.trans meaning)

namespace Quarter

open Purelib.Data.List
open Purelib.Integration.Partition.Interval (Chain)

/-- This original full quarter adopts the already-retained canonical curve and quotient differential. -/
private def prepared := canonical.preparations.get 0

/-- The actual full first-quadrant side has a genuine whole-edge quadrance floor. -/
private def clearance : Clearance.Pair.Basic.Certificate prepared.edge.realPart prepared.edge.imagPart
    (⟨0, 1, by decide⟩ : Interval.Bounds) where
  bound := 1 / 2
  positive := by decide
  lower := by
    intro time _
    have real := Line.segment_edge_real 1 ⟨0, 1⟩ (prepared.cast firstCurve) time
    have imaginary := Line.segment_edge_imaginary 1 ⟨0, 1⟩ (prepared.cast firstCurve) time
    rewrite [Prepared.cast_edge] at real imaginary
    rewrite [real, imaginary]
    change (1 / 2 : Rational) ≤ (1 + time * (0 - 1)) ^ 2 + (0 + time * (1 - 0)) ^ 2
    apply (Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.sq_nonneg_direct (1 - 2 * time)).trans_eq (by ring1)

/-- The actual full-quarter endpoint axes force every genuine strict cover to retain multiple leaves.

The same original imaginary coordinate vanishes initially and its real
coordinate vanishes terminally. Neither original strict-coordinate cell
can cover both endpoints; a genuine cover therefore retains both children
of an actual split.
-/
private theorem multiple_leaves (retained : Path.Cover prepared.edge (⟨0, 1, by decide⟩ : Interval.Bounds)) :
    1 < retained.leaves.length := by
  cases retained with
  | cell halfPlane =>
      cases halfPlane with
      | imaginary certificate | imaginaryBound certificate =>
          have value := Line.segment_edge_imaginary 1 ⟨0, 1⟩ (prepared.cast firstCurve) 0
          rewrite [Prepared.cast_edge] at value
          exact (certificate.eval_ne_zero (by constructor <;> decide) (value.trans (by decide))).elim
      | real certificate | realBound certificate =>
          have value := Line.segment_edge_real 1 ⟨0, 1⟩ (prepared.cast firstCurve) 1
          rewrite [Prepared.cast_edge] at value
          exact (certificate.eval_ne_zero (by constructor <;> decide) (value.trans (by decide))).elim
  | split cut afterStart beforeStop left right =>
      have first := left.leaves_length_pos
      have last := right.leaves_length_pos
      rewrite [Path.Cover.leaves_split, Purelib.Data.List.Append.length_append]
      omega0

/-- The actual original scanner retains all successful strict cells and only refines its unresolved branches. -/
private def resolution : Path.Winding.Resolution prepared.edge (⟨0, 1, by decide⟩ : Interval.Bounds) :=
  Path.Winding.Resolution.scan clearance (by decide : (0 : Rational) < 1)

/-- The original whole-quarter comparison adopts that same retained resolution and its actual covered interval. -/
private def comparison := Path.Winding.Comparison.ofResolution (by decide : (0 : Rational) < 1)
  prepared.edge_start.symm prepared.edge_stop.symm resolution

/-- The same scanner-owned geometric cover is retained before any leaf or source cache is materialized. -/
private def cover : Path.Cover prepared.edge (⟨0, 1, by decide⟩ : Interval.Bounds) := comparison.traversal.cover

/-- Read the actual leaf bounds while adopting every original half-plane success payload. -/
private def leaves : List (Path.Cover.Leaf prepared.edge) := cover.leaves

/-- Read the same ordered endpoints once as original source-restriction intervals. -/
private def intervals : List Integration.Partition.Interval := leaves.map Path.Cover.Leaf.interval

/-- Each original actual source interval has its genuine unit-parameter bounds from the retained cover. -/
private theorem bounds (index : Fin intervals.length) :
    (intervals[index.val]'index.isLt).Within 0 1 := by
  have member : intervals[index.val]'index.isLt ∈ intervals := List.getElem_mem _
  change intervals[index.val]'index.isLt ∈ leaves.map Path.Cover.Leaf.interval at member
  obtain ⟨leaf, retained, same⟩ := Map.mem_map.mp member
  have actual := cover.leaves_bounds leaf retained
  rewrite [← same]
  exact ⟨actual.1, leaf.1.valid, actual.2⟩

/-- Its actual initial endpoint lies in the original whole source's unit domain. -/
private theorem initial (index : Fin intervals.length) :
    0 ≤ (intervals[index.val]'index.isLt).start ∧ (intervals[index.val]'index.isLt).start ≤ 1 :=
  ⟨(bounds index).1, (bounds index).2.1.trans (bounds index).2.2⟩

/-- Its actual terminal endpoint lies in that same original source domain. -/
private theorem terminal (index : Fin intervals.length) :
    0 ≤ (intervals[index.val]'index.isLt).finish ∧ (intervals[index.val]'index.isLt).finish ≤ 1 :=
  ⟨(bounds index).1.trans (bounds index).2.1, (bounds index).2.2⟩

/-- Every actual leaf preparation retains the SAME original whole-quarter quotient differential. -/
private def pieces := DependentVector.ofFn (fun index : Fin intervals.length =>
  prepared.restrict (intervals[index.val]'index.isLt).start (intervals[index.val]'index.isLt).finish)

/-- The actual original restricted rational coefficient tables are captured once before program stages. -/
private def expressions := vectorOfFn (fun index : Fin intervals.length =>
  canonical.intervalExpression 0 (intervals[index.val]'index.isLt).start (intervals[index.val]'index.isLt).finish)

/-- Each actual leaf program adopts that same table and the original source's shared reciprocal and block. -/
private def programs := vectorOfFn (fun index : Fin intervals.length =>
  canonical.intervalProgram 0 (intervals[index.val]'index.isLt).start (intervals[index.val]'index.isLt).finish
    (initial index) (terminal index) (pieces.get index) (expressions index) (vectorOfFn_apply _ _))

/-- Genuine original bounds and curve derivatives derive every constructed whole-cell coefficient admission. -/
private theorem admitted (index : Fin intervals.length) :
    (programs index).Admits ((pieces.get index).turningCoefficient 1) := by
  rewrite [programs, vectorOfFn_apply]
  exact canonical.interval_admitted 0 (intervals[index.val]'index.isLt).start
    (intervals[index.val]'index.isLt).finish (initial index) (terminal index)
    (pieces.get index) (expressions index) (vectorOfFn_apply _ _)

/-- The actual bounded leaf positions are materialized in their original structural order. -/
private def positions := List.ofFn (fun index : Fin intervals.length => index)

/-- The actual ordered source word reads those same previously retained leaf programs. -/
private def word := positions.map (fun index => programs index)

/-- Each same original source head observation is constructed once, outside operational comparison. -/
private def heads := vectorOfFn (fun index : Fin intervals.length => (programs index).output)

/-- The whole output folds those SAME retained head objects in their actual original occurrence order. -/
private def output := Coherent.Additive.Sum.sumList (positions.map (fun index => heads index))

/-- Actual supplied head provenance identifies that same retained whole output with its original program fold. -/
private theorem output_original : output = RefinementProgram.outputSum word := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change Coherent.Additive.Sum.sumList _ =
    Coherent.Additive.Sum.sumList ((positions.map (fun index => programs index)).map (fun program => program.output))
  rewrite [Map.map_map]
  apply congrArg Coherent.Additive.Sum.sumList
  apply Map.map_congr_left
  intro index _
  exact vectorOfFn_apply _ _

/-- The original restricted source word's whole geometric view is captured once alongside its retained output fold. -/
private def geometric := RefinementProgram.geometricSum word

/-- Retain the independent whole-quarter geometric view alongside its existing original quarter output head. -/
private def wholeGeometric := (canonical.programs 0).geometric

/-- Original scanner leaves and genuine same-curve admissions derive the actual finite source reassembly.

The whole output adopts the already retained canonical quarter head. The
same original differential, scanner success payloads, local source tables,
programs, ordered heads and both whole folds remain separate cached owners.
No proposed output, source or winding equality is a premise.
-/
private def equivalent : Equivalence.NamedEquivalent (quarterOutputs 0).name output.name :=
  prepared.cover_output_equivalent_ofObservations 1 cover leaves rfl intervals rfl
  (fun index => pieces.get index) (canonical.programs 0) (canonical.admitted 0)
  (fun index => programs index) admitted positions rfl word rfl (fun index => heads index)
  (fun index => vectorOfFn_apply _ index) (quarterOutputs 0) output (quarterOutputs_original 0) output_original
  wholeGeometric geometric rfl rfl

/-- Each local comparison retains its same original scanner payload and shares the missing cut samples.

The two original whole-quarter endpoint samples remain supplied. Each
retained split materializes its cut sample once and shares it with both
children; no event scanner or source program is reconstructed.
-/
private def comparisons := resolution.comparedLeaves (by decide : (0 : Rational) < 1)
  comparison.traversal.initial comparison.traversal.terminal

/-- The actual local comparisons are aligned to the SAME previously captured original cover leaves. -/
private theorem comparisons_cover :
    comparisons.map (fun entry => entry.1.coverLeaf) = leaves := by
  have actual := resolution.comparedLeaves_cover (by decide : (0 : Rational) < 1)
    comparison.traversal.initial comparison.traversal.terminal
  change _ = cover.leaves
  rewrite [show cover = resolution.cover from comparison.cover_eq]
  exact actual

/-- The actual ordered local traversals retain the same independent whole-quarter scanner crossing count. -/
private theorem comparisons_crossings :
    (comparisons.map (fun entry => entry.2.traversal.crossings)).foldr Int.add 0 =
      comparison.traversal.crossings := by
  have actual := resolution.comparedLeaves_crossings (by decide : (0 : Rational) < 1)
    comparison.traversal.initial comparison.traversal.terminal
  have retained := comparison.traversal.crossings_eq
  rewrite [comparison.cover_eq] at retained
  exact actual.trans retained.symm

/-- Every actual local interval remains genuinely proper, using its SAME original resolved occurrence. -/
private theorem comparisons_proper (index : Fin comparisons.length) :
    (comparisons[index.val]'index.isLt).1.1.lower < (comparisons[index.val]'index.isLt).1.1.upper := by
  have member : (comparisons[index.val]'index.isLt).1 ∈ comparisons.map (fun entry => entry.1) :=
    Map.mem_map.mpr ⟨comparisons[index.val]'index.isLt, List.getElem_mem _, rfl⟩
  rewrite [show comparisons.map (fun entry => entry.1) = resolution.leaves from
    resolution.comparedLeaves_original (by decide : (0 : Rational) < 1)
      comparison.traversal.initial comparison.traversal.terminal] at member
  exact resolution.leaves_proper (by decide : (0 : Rational) < 1) _ member

/-- The compared occurrences have exactly the original retained integration-interval inventory. -/
private theorem comparisons_intervals :
    comparisons.map (fun entry => entry.1.coverLeaf.interval) = intervals := by
  have actual := congrArg (fun values : List (Path.Cover.Leaf prepared.edge) =>
    values.map Path.Cover.Leaf.interval) comparisons_cover
  rewrite [Map.map_map] at actual
  exact actual

/-- The same original source positions have the exact bounded cardinality of the compared leaf inventory. -/
private theorem comparisons_length : intervals.length = comparisons.length := by
  have actual := congrArg List.length comparisons_intervals
  rewrite [Map.length_map] at actual
  exact actual.symm

/-- Adopt each original source index as the same bounded position in the retained comparison list. -/
private def comparisonIndex (index : Fin intervals.length) : Fin comparisons.length :=
  Fin.cast comparisons_length index

/-- Capture the actual compared leaves once in the SAME original source occurrence positions. -/
private def entries := vectorOfFn (fun index : Fin intervals.length =>
  comparisons[(comparisonIndex index).val]'(comparisonIndex index).isLt)

/-- Every captured event/comparison pair has its exact original source-interval endpoints. -/
private theorem entries_interval (index : Fin intervals.length) :
    (entries index).1.coverLeaf.interval = intervals[index.val]'index.isLt := by
  have bound : (comparisonIndex index).val <
      (comparisons.map (fun entry => entry.1.coverLeaf.interval)).length := by
    rewrite [Map.length_map]
    exact (comparisonIndex index).isLt
  have actual := Map.getElem_map (fun entry => entry.1.coverLeaf.interval) comparisons
    (comparisonIndex index).val (comparisonIndex index).isLt bound
  have retained := getElem_congr comparisons_intervals (Eq.refl (comparisonIndex index).val) bound
  exact (congrArg (fun entry : Path.Winding.Resolution.LeafComparison prepared.edge 1 =>
    entry.1.coverLeaf.interval) (vectorOfFn_apply _ index)).trans (actual.symm.trans retained)

/-- The actual local comparison edge is the SAME already-retained restricted preparation's original edge. -/
private theorem entries_edge (index : Fin intervals.length) :
    prepared.edge.restrict (entries index).1.1.lower (entries index).1.1.upper = (pieces.get index).edge := by
  have endpoints := congrArg (fun interval : Integration.Partition.Interval =>
    prepared.edge.restrict interval.start interval.finish) (entries_interval index)
  rewrite [show pieces.get index = prepared.restrict (intervals[index.val]'index.isLt).start
    (intervals[index.val]'index.isLt).finish from DependentVector.ofFn_get _ index]
  exact endpoints

/-- Adopt the actual retained local comparisons at the SAME source preparation indices, without another scan. -/
private def pieceComparisons := DependentVector.ofFn (fun index : Fin intervals.length =>
  (entries index).2.cast (entries_edge index))

/-- Every adopted local comparison retains the same actual original event/traversal cache object. -/
private theorem pieceComparisons_original (index : Fin intervals.length) :
    HEq (pieceComparisons.get index) (entries index).2 := by
  rewrite [show pieceComparisons.get index = (entries index).2.cast (entries_edge index) from
    DependentVector.ofFn_get _ index]
  exact (entries index).2.cast_original (entries_edge index)

/-- Original source positions and exact cache adoption preserve the actual whole-quarter scanner count. -/
private theorem pieceComparisons_crossings :
    (positions.map (fun index => (pieceComparisons.get index).traversal.crossings)).foldr Int.add 0 =
      comparison.traversal.crossings := by
  have actual : positions.map (fun index => (pieceComparisons.get index).traversal.crossings) =
      comparisons.map (fun entry => entry.2.traversal.crossings) := by
    rewrite [positions, Data.List.OfFn.Basic.map_ofFn]
    have retained := Data.List.OfFn.Basic.ofFn_map_cast comparisons comparisons_length
      (fun entry => entry.2.traversal.crossings)
    apply Eq.trans _ retained
    apply Data.List.OfFn.Basic.ofFn_congr
    intro index
    change (pieceComparisons.get index).traversal.crossings = _
    rewrite [show pieceComparisons.get index = (entries index).2.cast (entries_edge index) from
      DependentVector.ofFn_get _ index, Path.Winding.Comparison.cast_crossings]
    exact congrArg (fun entry : Path.Winding.Resolution.LeafComparison prepared.edge 1 =>
      entry.2.traversal.crossings) (vectorOfFn_apply _ index)
  exact (congrArg (fun readings : List Int => readings.foldr Int.add 0) actual).trans comparisons_crossings

/-- The actual strict cells view the original event payloads at the retained source preparation indices. -/
private def cells := DependentVector.ofFn (fun index : Fin intervals.length =>
  (((entries index).1.coverLeaf.2).withEndpoints (entries index).1.1.lower (entries index).1.1.upper).cast
    (entries_edge index))

/-- Original half-plane pivot tables are retained before any local quotient or source-stage construction. -/
private def pivots := vectorOfFn (fun index : Fin intervals.length => (entries index).1.coverLeaf.2.pivot)

/-- The adopted actual source cell reads that SAME original retained pivot polynomial. -/
private theorem cells_pivot (index : Fin intervals.length) : (cells.get index).pivot = pivots index := by
  rewrite [show cells.get index =
    (((entries index).1.coverLeaf.2).withEndpoints (entries index).1.1.lower (entries index).1.1.upper).cast
      (entries_edge index) from DependentVector.ofFn_get _ index]
  exact (Path.HalfPlane.cast_pivot _ _).trans
    ((Path.HalfPlane.withEndpoints_pivot _ _ _).trans
      (show pivots index = (entries index).1.coverLeaf.2.pivot from vectorOfFn_apply _ index).symm)

/-- Both endpoint and edge views retain the original strict cell's actual squared floor. -/
private theorem cells_squaredFloor (index : Fin intervals.length) :
    (cells.get index).pivotCertificate.squaredFloor = (entries index).1.coverLeaf.2.pivotCertificate.squaredFloor := by
  rewrite [show cells.get index =
    (((entries index).1.coverLeaf.2).withEndpoints (entries index).1.1.lower (entries index).1.1.upper).cast
      (entries_edge index) from DependentVector.ofFn_get _ index]
  exact (Path.HalfPlane.cast_squaredFloor _ _).trans (Path.HalfPlane.withEndpoints_squaredFloor _ _ _)

/-- The same original leaf intervals retain their exact endpoint chain before physical points are evaluated. -/
private theorem intervalChain : Chain 0 1 intervals := cover.leaves_chain

/-- Every actual shared scalar cut is captured once from that same interval inventory. -/
private def cutParameters := vectorOfFn (Chain.endpoint intervals 1)

/-- Each actual source occurrence starts at its same retained scalar cut. -/
private theorem cutParameters_start (index : Fin intervals.length) :
    cutParameters index.castSucc = (intervals[index.val]'index.isLt).start :=
  (vectorOfFn_apply _ _).trans (Chain.endpoint_start intervals 1 index)

/-- Actual original adjacency identifies each source occurrence's terminal scalar cut. -/
private theorem cutParameters_finish (index : Fin intervals.length) :
    cutParameters index.succ = (intervals[index.val]'index.isLt).finish :=
  (vectorOfFn_apply _ _).trans (Chain.endpoint_finish intervalChain index)

/-- The retained scalar cut bank begins at the same original whole-quarter initial parameter. -/
private theorem cutParameters_initial : cutParameters ⟨0, Nat.zero_lt_succ _⟩ = 0 :=
  (vectorOfFn_apply _ _).trans (Chain.endpoint_initial intervalChain)

/-- Its final bounded occurrence reads the same original whole-quarter terminal parameter. -/
private theorem cutParameters_terminal : cutParameters (Fin.last intervals.length) = 1 :=
  (vectorOfFn_apply _ _).trans (Chain.endpoint_last intervals 1)

/-- Actual physical cut points are evaluated once, then shared by both incident original source occurrences. -/
private def cutPoints := vectorOfFn (fun index : Fin (intervals.length + 1) =>
  (canonical.curves 0).point (cutParameters index))

/-- The physical start of every original occurrence is its same captured cut-point object. -/
private theorem cutPoints_start (index : Fin intervals.length) :
    cutPoints index.castSucc = (canonical.curves 0).point (intervals[index.val]'index.isLt).start :=
  (vectorOfFn_apply _ _).trans (congrArg (fun time => (canonical.curves 0).point time)
    (cutParameters_start index))

/-- The actual physical terminal cut is shared with the next original occurrence. -/
private theorem cutPoints_finish (index : Fin intervals.length) :
    cutPoints index.succ = (canonical.curves 0).point (intervals[index.val]'index.isLt).finish :=
  (vectorOfFn_apply _ _).trans (congrArg (fun time => (canonical.curves 0).point time)
    (cutParameters_finish index))

/-- Each genuine physical endpoint segment is constructed once from those same two retained cut points. -/
private def chords := vectorOfFn (fun index : Fin intervals.length =>
  Line.segment (cutPoints index.castSucc) (cutPoints index.succ))

/-- Each original chord keeps the exact nominal physical endpoint-point owners. -/
private theorem chords_original (index : Fin intervals.length) :
    chords index = Line.segment (cutPoints index.castSucc) (cutPoints index.succ) := vectorOfFn_apply _ _

/-- Every physical chord's genuine original quotient derivative is retained once before any source comparison. -/
private def chordDifferentials := DependentVector.ofFn (fun index : Fin intervals.length =>
  RationalCurve.Differential.ofCurve (chords index))

/-- Each chord preparation adopts that same retained original differential and its actual cleared edge. -/
private def chordPreparations := DependentVector.ofFn (fun index : Fin intervals.length =>
  Prepared.ofDifferential (chordDifferentials.get index) 0 1)

/-- The SAME old actual leaf program admits its genuine physical endpoint chord by the original affine derivative law.

No program, stage, reciprocal, source head or whole fold is rebuilt.
Both supplied original preparations remain retained under their exact curve
indices; the endpoint transport is an erased proof view.
-/
private theorem chord_admitted (index : Fin intervals.length) :
    (programs index).Admits ((chordPreparations.get index).turningCoefficient 1) := by
  let actual := (chordPreparations.get index).cast (chords_original index)
  have original := Line.segment_interval_admitted (canonical.curves 0) 1 ⟨0, 1⟩ firstCurve
    (intervals[index.val]'index.isLt).start (intervals[index.val]'index.isLt).finish
    (cutPoints index.castSucc) (cutPoints index.succ) (cutPoints_start index) (cutPoints_finish index)
    (pieces.get index) actual 1 (programs index) (admitted index)
  exact original.congr (fun time _ _ => actual.turningCoefficient_congr (chordPreparations.get index)
    (chords_original index).symm rfl rfl 1 time)

/-- Every retained physical cut lies on the same original D1 affine line. -/
private theorem cutPoints_sum (index : Fin (intervals.length + 1)) :
    (cutPoints index).re + (cutPoints index).im = 1 := by
  rewrite [show cutPoints index = (canonical.curves 0).point (cutParameters index) from vectorOfFn_apply _ _,
    firstCurve, Line.segment_point]
  change (1 + cutParameters index * (0 - 1)) + (0 + cutParameters index * (1 - 0)) = 1
  ring1

/-- The actual original chord real polynomial reads its same retained physical endpoints. -/
private theorem chord_real (index : Fin intervals.length) (time : Rational) :
    (chordPreparations.get index).edge.realPart.eval time =
      (cutPoints index.castSucc).re + time * ((cutPoints index.succ).re - (cutPoints index.castSucc).re) := by
  have actual := Line.segment_edge_real (cutPoints index.castSucc) (cutPoints index.succ)
    ((chordPreparations.get index).cast (chords_original index)) time
  rewrite [Prepared.cast_edge] at actual
  exact actual

/-- The actual original chord imaginary polynomial reads those same retained endpoints. -/
private theorem chord_imaginary (index : Fin intervals.length) (time : Rational) :
    (chordPreparations.get index).edge.imagPart.eval time =
      (cutPoints index.castSucc).im + time * ((cutPoints index.succ).im - (cutPoints index.castSucc).im) := by
  have actual := Line.segment_edge_imaginary (cutPoints index.castSucc) (cutPoints index.succ)
    ((chordPreparations.get index).cast (chords_original index)) time
  rewrite [Prepared.cast_edge] at actual
  exact actual

/-- The same original source-piece real table retains the physical D1 coordinate before reparameterization. -/
private theorem piece_real (index : Fin intervals.length) (time : Rational) :
    (pieces.get index).edge.realPart.eval time = 1 + time * (0 - 1) := by
  have actual := Line.segment_edge_real 1 ⟨0, 1⟩ ((pieces.get index).cast firstCurve) time
  rewrite [Prepared.cast_edge] at actual
  exact actual

/-- Its imaginary table retains the same physical D1 coordinate at every original source time. -/
private theorem piece_imaginary (index : Fin intervals.length) (time : Rational) :
    (pieces.get index).edge.imagPart.eval time = 0 + time * (1 - 0) := by
  have actual := Line.segment_edge_imaginary 1 ⟨0, 1⟩ ((pieces.get index).cast firstCurve) time
  rewrite [Prepared.cast_edge] at actual
  exact actual

/-- Actual endpoint coordinates identify the chord's original initial value with its retained source sample value. -/
private theorem chord_value_initial (index : Fin intervals.length) :
    Path.value (chordPreparations.get index).edge 1 0 =
      Path.value (pieces.get index).edge 1 (pieceComparisons.get index).interval.lower := by
  have time := (pieceComparisons.get index).start_eq.trans (pieces.get index).edge_start
  have point := cutPoints_start index
  rewrite [firstCurve, Line.segment_point] at point
  apply Pair.ext
  · change (chordPreparations.get index).edge.realPart.eval 0 =
      (pieces.get index).edge.realPart.eval (pieceComparisons.get index).interval.lower
    rewrite [chord_real, piece_real, time]
    exact (show (cutPoints index.castSucc).re + 0 *
      ((cutPoints index.succ).re - (cutPoints index.castSucc).re) = (cutPoints index.castSucc).re by ring1).trans
      (congrArg Canonical.re point)
  · change (chordPreparations.get index).edge.imagPart.eval 0 =
      (pieces.get index).edge.imagPart.eval (pieceComparisons.get index).interval.lower
    rewrite [chord_imaginary, piece_imaginary, time]
    exact (show (cutPoints index.castSucc).im + 0 *
      ((cutPoints index.succ).im - (cutPoints index.castSucc).im) = (cutPoints index.castSucc).im by ring1).trans
      (congrArg Canonical.im point)

/-- Actual terminal coordinates identify the chord value with the same retained source terminal sample value. -/
private theorem chord_value_terminal (index : Fin intervals.length) :
    Path.value (chordPreparations.get index).edge 1 1 =
      Path.value (pieces.get index).edge 1 (pieceComparisons.get index).interval.upper := by
  have time := (pieceComparisons.get index).stop_eq.trans (pieces.get index).edge_stop
  have point := cutPoints_finish index
  rewrite [firstCurve, Line.segment_point] at point
  apply Pair.ext
  · change (chordPreparations.get index).edge.realPart.eval 1 =
      (pieces.get index).edge.realPart.eval (pieceComparisons.get index).interval.upper
    rewrite [chord_real, piece_real, time]
    exact (show (cutPoints index.castSucc).re + 1 *
      ((cutPoints index.succ).re - (cutPoints index.castSucc).re) = (cutPoints index.succ).re by ring1).trans
      (congrArg Canonical.re point)
  · change (chordPreparations.get index).edge.imagPart.eval 1 =
      (pieces.get index).edge.imagPart.eval (pieceComparisons.get index).interval.upper
    rewrite [chord_imaginary, piece_imaginary, time]
    exact (show (cutPoints index.castSucc).im + 1 *
      ((cutPoints index.succ).im - (cutPoints index.castSucc).im) = (cutPoints index.succ).im by ring1).trans
      (congrArg Canonical.im point)

/-- Every chord retains the same actual affine-line coordinate sum throughout its proper unit parameter interval. -/
private theorem chord_sum (index : Fin intervals.length) (time : Rational) :
    (chordPreparations.get index).edge.realPart.eval time +
      (chordPreparations.get index).edge.imagPart.eval time = 1 := by
  rewrite [chord_real, chord_imaginary]
  calc
    _ = ((cutPoints index.castSucc).re + (cutPoints index.castSucc).im) + time *
        (((cutPoints index.succ).re + (cutPoints index.succ).im) -
          ((cutPoints index.castSucc).re + (cutPoints index.castSucc).im)) := by ring1
    _ = 1 := by rewrite [cutPoints_sum, cutPoints_sum]; ring1

/-- Genuine physical D1 coordinates construct each original chord's positive whole-path quadrance floor. -/
private def chordClearances : DependentVector (fun index : Fin intervals.length =>
    Clearance.Pair.Basic.Certificate (chordPreparations.get index).edge.realPart
      (chordPreparations.get index).edge.imagPart (⟨0, 1, by decide⟩ : Interval.Bounds)) :=
  DependentVector.ofFn (fun index => {
    bound := 1 / 2
    positive := by decide
    lower := by
      intro time _
      have imaginary : (chordPreparations.get index).edge.imagPart.eval time =
          1 - (chordPreparations.get index).edge.realPart.eval time := by
        calc
          _ = ((chordPreparations.get index).edge.realPart.eval time +
              (chordPreparations.get index).edge.imagPart.eval time) -
                (chordPreparations.get index).edge.realPart.eval time := by ring1
          _ = _ := by rewrite [chord_sum]; rfl
      rewrite [imaginary]
      apply (Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
      apply Arithmetic.le_of_sub_nonneg_direct
      exact (Arithmetic.sq_nonneg_direct
        (1 - 2 * (chordPreparations.get index).edge.realPart.eval time)).trans_eq (by ring1) })

/-- Initial chord samples adopt the original source direction caches through their genuine equal physical values. -/
private def chordInitialSamples : DependentVector (fun index : Fin intervals.length =>
    Path.Sample (chordPreparations.get index).edge 1 0) :=
  DependentVector.ofFn (fun index => (pieceComparisons.get index).traversal.initial.ofScale 1
    (by decide : (0 : Rational) < 1)
    ((chord_value_initial index).trans (Pair.scale_one _).symm))

/-- Terminal chord samples adopt those same original source caches without another normalization. -/
private def chordTerminalSamples : DependentVector (fun index : Fin intervals.length =>
    Path.Sample (chordPreparations.get index).edge 1 1) :=
  DependentVector.ofFn (fun index => (pieceComparisons.get index).traversal.terminal.ofScale 1
    (by decide : (0 : Rational) < 1)
    ((chord_value_terminal index).trans (Pair.scale_one _).symm))

/-- Every actual physical endpoint chord is independently scanned once from its derived whole-path clearance. -/
private def chordResolutions : DependentVector (fun index : Fin intervals.length =>
    Path.Winding.Resolution (chordPreparations.get index).edge (⟨0, 1, by decide⟩ : Interval.Bounds)) :=
  DependentVector.ofFn (fun index => Path.Winding.Resolution.scan (chordClearances.get index)
    (by decide : (0 : Rational) < 1))

/-- The physical chord comparisons adopt their independent scans and original endpoint direction caches. -/
private def chordComparisons := DependentVector.ofFn (fun index : Fin intervals.length =>
  Path.Winding.Comparison.ofResolutionAndSamples (by decide : (0 : Rational) < 1)
    (chordPreparations.get index).edge_start.symm (chordPreparations.get index).edge_stop.symm
    (chordResolutions.get index) (chordInitialSamples.get index) (chordTerminalSamples.get index))

/-- Each retained local source comparison has the actual same original resolved-leaf interval. -/
private theorem pieceComparisons_interval (index : Fin intervals.length) :
    (pieceComparisons.get index).interval = (entries index).1.1 := by
  have member : entries index ∈ comparisons := by
    rewrite [show entries index = comparisons[(comparisonIndex index).val]'(comparisonIndex index).isLt
      from vectorOfFn_apply _ _]
    exact List.getElem_mem _
  have original := resolution.comparedLeaves_entry (by decide : (0 : Rational) < 1)
    comparison.traversal.initial comparison.traversal.terminal (entries index) member
  rewrite [show pieceComparisons.get index = (entries index).2.cast (entries_edge index)
    from DependentVector.ofFn_get _ _]
  exact (Path.Winding.Comparison.cast_interval (entries index).2 (entries_edge index)).trans original.1

/-- Proof-only interval adoption retains the SAME original strict cell at its actual source-comparison bounds. -/
private def comparisonCells : DependentVector (fun index : Fin intervals.length =>
    Path.HalfPlane (pieces.get index).edge (pieceComparisons.get index).interval) :=
  DependentVector.ofFn (fun index => (pieceComparisons_interval index).symm ▸ cells.get index)

/-- Original whole-cell certificates and endpoint equations derive each independent chord scan correspondence.

Both actual resolutions, endpoint direction caches and raw normalized path
owners remain retained. The same strict source pivot derives the chord's
own coordinate products; no whole-chord checker success or count is an input.
-/
private theorem chord_scan_readbacks (index : Fin intervals.length) :
    (chordComparisons.get index).traversal.crossings = (pieceComparisons.get index).traversal.crossings ∧
      (chordComparisons.get index).traversal.turn = (pieceComparisons.get index).traversal.turn ∧
        (chordPreparations.get index).edge.doubledWinding = (pieces.get index).edge.doubledWinding := by
  let chord := (chordPreparations.get index).cast (chords_original index)
  have edge := ((chordPreparations.get index).cast_edge (chords_original index)).symm
  let scanned := (chordComparisons.get index).cast edge
  have first : cutPoints index.castSucc =
      (canonical.curves 0).point (pieceComparisons.get index).interval.lower :=
    (cutPoints_start index).trans (congrArg (fun time => (canonical.curves 0).point time)
      ((pieceComparisons.get index).start_eq.trans (pieces.get index).edge_start).symm)
  have last : cutPoints index.succ =
      (canonical.curves 0).point (pieceComparisons.get index).interval.upper :=
    (cutPoints_finish index).trans (congrArg (fun time => (canonical.curves 0).point time)
      ((pieceComparisons.get index).stop_eq.trans (pieces.get index).edge_stop).symm)
  have defined (time : Rational) (_ : (pieceComparisons.get index).interval.Contains time) :
      (canonical.curves 0).denominatorAt time ≠ 0 := by
    rewrite [firstCurve]
    exact Line.segment_defined 1 ⟨0, 1⟩ time
  have actual : scanned.traversal.crossings = (pieceComparisons.get index).traversal.crossings ∧
      scanned.traversal.turn = (pieceComparisons.get index).traversal.turn ∧
        chord.edge.doubledWinding = (pieces.get index).edge.doubledWinding := by
    exact (pieces.get index).segment_scan_readbacks (pieceComparisons.get index)
      (comparisonCells.get index).axis (comparisonCells.get index).pivot
      (comparisonCells.get index).pivot_axis (comparisonCells.get index).pivotCertificate defined
      (cutPoints index.castSucc) (cutPoints index.succ) first last chord scanned
  have raw := actual.2.2
  dsimp only [chord] at raw
  rewrite [Prepared.cast_edge] at raw
  exact ⟨((chordComparisons.get index).cast_crossings edge).symm.trans actual.1,
    (Path.Winding.Comparison.cast_turn edge (chordComparisons.get index)).symm.trans actual.2.1, raw⟩

/-- The actual independently scanned physical chord word has the SAME original complete source-cover crossing sum. -/
private theorem chordComparisons_crossings :
    (positions.map (fun index => (chordComparisons.get index).traversal.crossings)).foldr Int.add 0 =
      comparison.traversal.crossings := by
  have rows : positions.map (fun index => (chordComparisons.get index).traversal.crossings) =
      positions.map (fun index => (pieceComparisons.get index).traversal.crossings) := by
    apply Map.map_congr_left
    intro index _
    exact (chord_scan_readbacks index).1
  exact (congrArg (fun readings : List Int => readings.foldr Int.add 0) rows).trans pieceComparisons_crossings

/-- Consecutive original bounded positions retain their actual first and last nominal cut vertices. -/
private theorem consecutivePath (count : Nat) :
    Topology.Chain.PathBoundary.PathEndpoints (fun index : Fin count => index.castSucc)
      (fun index : Fin count => index.succ) (List.ofFn (fun index : Fin count => index))
        ⟨0, Nat.zero_lt_succ _⟩ (Fin.last count) := by
  cases count with
  | zero => exact .nil _
  | succ count =>
      have actual := Topology.Chain.PathBoundary.pathEndpoints_ofFn
        (fun index : Fin (count + 1) => index.castSucc) (fun index : Fin (count + 1) => index.succ)
        (fun index : Fin (count + 1) => index) (fun _ => Fin.ext rfl)
      exact actual

/-- The actual chord word follows the SAME retained shared cut-point inventory in its original order. -/
private theorem chordPath : Topology.Chain.PathBoundary.PathEndpoints
    (fun index : Fin intervals.length => index.castSucc) (fun index : Fin intervals.length => index.succ)
      positions ⟨0, Nat.zero_lt_succ _⟩ (Fin.last intervals.length) := consecutivePath intervals.length

/-- Each original physical chord retains its own deterministic radial partition once. -/
private def chordPartitions := DependentVector.ofFn (fun index : Fin intervals.length =>
  Line.Radial.partition (cutPoints index.castSucc) (cutPoints index.succ))

/-- Each actual bounded radial cell is captured once in its original chord row. -/
private def chordCells := DependentVector.ofFn (fun index : Fin intervals.length =>
  vectorOfFn (Line.Radial.cellAt (chordPartitions.get index)))

/-- Every stored cell reads the same bounded occurrence of its original radial partition. -/
private theorem chordCells_original (index : Fin intervals.length)
    (cell : Fin (chordPartitions.get index).count) :
    (chordCells.get index) cell = Line.Radial.cellAt (chordPartitions.get index) cell := by
  rewrite [chordCells, DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Original radial partition bounds give each physical cell its genuine whole unit-domain bounds. -/
private theorem chordCell_bounds (index : Fin intervals.length) (cell : Fin (chordPartitions.get index).count) :
    0 ≤ ((chordCells.get index) cell).lower ∧ ((chordCells.get index) cell).upper ≤ 1 := by
  have actual := (chordPartitions.get index).interval_bounds
    (Line.Radial.cellAt_mem (chordPartitions.get index) cell)
  rewrite [← chordCells_original] at actual
  exact actual

/-- Each retained physical radial piece adopts the SAME original chord differential. -/
private def chordPieces := DependentVector.ofFn (fun index : Fin intervals.length =>
  DependentVector.ofFn (fun cell : Fin (chordPartitions.get index).count =>
    (chordPreparations.get index).restrict ((chordCells.get index) cell).lower ((chordCells.get index) cell).upper))

/-- Actual source preimage intervals are materialized once from each old leaf and its retained radial cuts. -/
private def sourceCells := DependentVector.ofFn (fun index : Fin intervals.length =>
  vectorOfFn (fun cell : Fin (chordPartitions.get index).count =>
    (⟨(intervals[index.val]'index.isLt).start +
        ((intervals[index.val]'index.isLt).finish - (intervals[index.val]'index.isLt).start) *
          ((chordCells.get index) cell).lower,
      (intervals[index.val]'index.isLt).start +
        ((intervals[index.val]'index.isLt).finish - (intervals[index.val]'index.isLt).start) *
          ((chordCells.get index) cell).upper⟩ : Integration.Partition.Interval)))

/-- The retained source interval has its exact original signed affine preimage provenance. -/
private theorem sourceCells_original (index : Fin intervals.length)
    (cell : Fin (chordPartitions.get index).count) :
    (sourceCells.get index) cell =
      (⟨(intervals[index.val]'index.isLt).start +
        ((intervals[index.val]'index.isLt).finish - (intervals[index.val]'index.isLt).start) *
          ((chordCells.get index) cell).lower,
      (intervals[index.val]'index.isLt).start +
        ((intervals[index.val]'index.isLt).finish - (intervals[index.val]'index.isLt).start) *
          ((chordCells.get index) cell).upper⟩ : Integration.Partition.Interval) := by
  rewrite [sourceCells, DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Actual affine preimage endpoints lie in the SAME original canonical side's whole unit domain. -/
private theorem sourceCell_bounds (index : Fin intervals.length) (cell : Fin (chordPartitions.get index).count) :
    (0 ≤ ((sourceCells.get index) cell).start ∧ ((sourceCells.get index) cell).start ≤ 1) ∧
      (0 ≤ ((sourceCells.get index) cell).finish ∧ ((sourceCells.get index) cell).finish ≤ 1) := by
  have lower := Geometry.Rational.Box.coordinate_between (initial index) (terminal index)
    (⟨(chordCell_bounds index cell).1,
      ((chordCells.get index) cell).ordered.le.trans (chordCell_bounds index cell).2⟩)
  have upper := Geometry.Rational.Box.coordinate_between (initial index) (terminal index)
    (⟨(chordCell_bounds index cell).1.trans ((chordCells.get index) cell).ordered.le,
      (chordCell_bounds index cell).2⟩)
  rewrite [sourceCells_original]
  change (0 ≤ _ ∧ _ ≤ 1) ∧ (0 ≤ _ ∧ _ ≤ 1)
  have first : (intervals[index.val]'index.isLt).start + ((chordCells.get index) cell).lower *
      ((intervals[index.val]'index.isLt).finish - (intervals[index.val]'index.isLt).start) =
      (intervals[index.val]'index.isLt).start +
        ((intervals[index.val]'index.isLt).finish - (intervals[index.val]'index.isLt).start) *
          ((chordCells.get index) cell).lower := by ring1
  have last : (intervals[index.val]'index.isLt).start + ((chordCells.get index) cell).upper *
      ((intervals[index.val]'index.isLt).finish - (intervals[index.val]'index.isLt).start) =
      (intervals[index.val]'index.isLt).start +
        ((intervals[index.val]'index.isLt).finish - (intervals[index.val]'index.isLt).start) *
          ((chordCells.get index) cell).upper := by ring1
  rewrite [first] at lower
  dsimp only [id] at upper
  rewrite [last] at upper
  exact ⟨lower, upper⟩

/-- Each actual source piece retains the SAME original canonical curve differential. -/
private def sourcePieces := DependentVector.ofFn (fun index : Fin intervals.length =>
  DependentVector.ofFn (fun cell : Fin (chordPartitions.get index).count =>
    prepared.restrict ((sourceCells.get index) cell).start ((sourceCells.get index) cell).finish))

/-- Actual rational coefficient tables are materialized once from those retained source preimage endpoints. -/
private def cellExpressions := DependentVector.ofFn (fun index : Fin intervals.length =>
  vectorOfFn (fun cell : Fin (chordPartitions.get index).count =>
    canonical.intervalExpression 0 ((sourceCells.get index) cell).start ((sourceCells.get index) cell).finish))

/-- Each source table retains its exact original interval expression provenance. -/
private theorem cellExpressions_original (index : Fin intervals.length)
    (cell : Fin (chordPartitions.get index).count) :
    (cellExpressions.get index) cell = canonical.intervalExpression 0
      ((sourceCells.get index) cell).start ((sourceCells.get index) cell).finish := by
  rewrite [cellExpressions, DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Actual radial-cell sources adopt the SAME canonical reciprocal, block, interval and expression caches. -/
private def cellPrograms := DependentVector.ofFn (fun index : Fin intervals.length =>
  vectorOfFn (fun cell : Fin (chordPartitions.get index).count =>
    canonical.intervalProgram 0 ((sourceCells.get index) cell).start ((sourceCells.get index) cell).finish
      (sourceCell_bounds index cell).1 (sourceCell_bounds index cell).2 ((sourcePieces.get index).get cell)
      ((cellExpressions.get index) cell) (cellExpressions_original index cell)))

/-- Genuine source-domain bounds construct each retained radial program's original whole-cell admission. -/
private theorem cellPrograms_source_admitted (index : Fin intervals.length)
    (cell : Fin (chordPartitions.get index).count) :
    ((cellPrograms.get index) cell).Admits (((sourcePieces.get index).get cell).turningCoefficient 1) := by
  rewrite [cellPrograms, DependentVector.ofFn_get, vectorOfFn_apply]
  exact canonical.interval_admitted 0 ((sourceCells.get index) cell).start ((sourceCells.get index) cell).finish
    (sourceCell_bounds index cell).1 (sourceCell_bounds index cell).2 ((sourcePieces.get index).get cell)
    ((cellExpressions.get index) cell) (cellExpressions_original index cell)

/-- The actual original affine derivative transports the SAME source program to its physical chord cell.

The only change is a proof view of the supplied original curve and endpoint
indices. Actual source and target preparations, source tables and programs
remain distinct retained caches; no source-output identity is assumed.
-/
private theorem cellPrograms_admitted (index : Fin intervals.length)
    (cell : Fin (chordPartitions.get index).count) :
    ((cellPrograms.get index) cell).Admits (((chordPieces.get index).get cell).turningCoefficient 1) := by
  let interval := (sourceCells.get index) cell
  let view := Eq.ndrec (motive := fun target : Integration.Partition.Interval =>
    Prepared (canonical.curves 0) target.start target.finish) ((sourcePieces.get index).get cell)
      (sourceCells_original index cell)
  have transported : ((cellPrograms.get index) cell).Admits (view.turningCoefficient 1) := by
    have law : ∀ target (same : interval = target), ((cellPrograms.get index) cell).Admits
        ((Eq.ndrec (motive := fun target : Integration.Partition.Interval =>
          Prepared (canonical.curves 0) target.start target.finish) ((sourcePieces.get index).get cell)
            same).turningCoefficient 1) := by
      intro target same
      cases same
      exact cellPrograms_source_admitted index cell
    exact law _ (sourceCells_original index cell)
  let chord := ((chordPieces.get index).get cell).cast (chords_original index)
  have actual := Line.segment_interval_restrict_admitted (canonical.curves 0) 1 ⟨0, 1⟩ firstCurve
    (intervals[index.val]'index.isLt).start (intervals[index.val]'index.isLt).finish
    (cutPoints index.castSucc) (cutPoints index.succ) (cutPoints_start index) (cutPoints_finish index)
    ((chordCells.get index) cell).lower ((chordCells.get index) cell).upper view chord 1
    ((cellPrograms.get index) cell) transported
  exact actual.congr (fun time _ _ => chord.turningCoefficient_congr ((chordPieces.get index).get cell)
    (chords_original index).symm rfl rfl 1 time)

/-- Retain every actual radial-cell head once before either complete source fold is constructed. -/
private def cellHeads := DependentVector.ofFn (fun index : Fin intervals.length =>
  vectorOfFn (fun cell : Fin (chordPartitions.get index).count => ((cellPrograms.get index) cell).output))

/-- Each supplied cell head is the SAME original program's operational output observation. -/
private theorem cellHeads_original (index : Fin intervals.length) (cell : Fin (chordPartitions.get index).count) :
    (cellHeads.get index) cell = ((cellPrograms.get index) cell).output := by
  rewrite [cellHeads, DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- The original physical chord word contributes all its radial cells in their exact retained occurrence order. -/
private def cellOccurrences := Source.Primitive.wordCells chordPartitions positions

/-- The actual source-program word reads the SAME retained program rows through that original bounded inventory. -/
private def cellWord := cellOccurrences.map (fun occurrence => (cellPrograms.get occurrence.1) occurrence.2)

/-- The complete output folds those SAME retained heads and preserves all original ordered occurrences. -/
private def cellOutput := Coherent.Additive.Sum.sumList
  (cellOccurrences.map (fun occurrence => (cellHeads.get occurrence.1) occurrence.2))

/-- The supplied complete output has its actual retained source-word provenance. -/
private theorem cellOutput_original : cellOutput = RefinementProgram.outputSum cellWord := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change Coherent.Additive.Sum.sumList _ = Coherent.Additive.Sum.sumList
    ((cellOccurrences.map (fun occurrence => (cellPrograms.get occurrence.1) occurrence.2)).map
      (fun program => program.output))
  rewrite [Map.map_map]
  apply congrArg Coherent.Additive.Sum.sumList
  apply Map.map_congr_left
  intro occurrence _
  exact cellHeads_original occurrence.1 occurrence.2

/-- Its actual whole geometric observation is built once from that SAME original program word. -/
private def cellGeometric := RefinementProgram.geometricSum cellWord

/-- Each retained chord's own original radial programs are captured in their actual bounded order. -/
private def cellWords := vectorOfFn (fun index : Fin intervals.length =>
  List.ofFn (fun cell : Fin (chordPartitions.get index).count => (cellPrograms.get index) cell))

/-- Genuine admissions derive chord-word reassembly with the supplied original heads and complete folds. -/
private def chord_partition_equivalent := Prepared.partition_word_compare chords
  (fun index => Line.Radial.cuts (cutPoints index.castSucc) (cutPoints index.succ)) chordPartitions
  (fun index cell => (chordCells.get index) cell) (fun index cell => chordCells_original index cell)
  chordPreparations chordPieces programs cellPrograms 1 chord_admitted cellPrograms_admitted
  cellWords (fun index => vectorOfFn_apply _ index) positions cellOccurrences
  (Source.Primitive.wordCells_eq chordPartitions positions) heads (fun index => vectorOfFn_apply _ index)
  cellHeads cellHeads_original output cellOutput geometric cellGeometric output_original cellOutput_original rfl rfl

/-- Every retained radial parameter matrix is computed once from its SAME chord endpoints and bounded cell. -/
private def chordMatrices := DependentVector.ofFn (fun index : Fin intervals.length =>
  vectorOfFn (fun cell : Fin (chordPartitions.get index).count =>
    Line.Radial.parameterMatrix (Line.Radial.quadrant (cutPoints index.castSucc) (cutPoints index.succ)
      ((chordCells.get index) cell)) (cutPoints index.castSucc) (cutPoints index.succ)))

/-- Each actual radial matrix keeps the original endpoint and quadrant provenance needed by the primitive. -/
private theorem chordMatrices_original (index : Fin intervals.length)
    (cell : Fin (chordPartitions.get index).count) : (chordMatrices.get index) cell =
    Line.Radial.parameterMatrix (Line.Radial.quadrant (cutPoints index.castSucc) (cutPoints index.succ)
      (Line.Radial.cellAt (chordPartitions.get index) cell)) (cutPoints index.castSucc) (cutPoints index.succ) := by
  rewrite [chordMatrices, DependentVector.ofFn_get, vectorOfFn_apply, chordCells_original]
  rfl

/-- The restricted parameter table reads the SAME previously retained matrix and physical cell endpoints. -/
private def chordRestricted := DependentVector.ofFn (fun index : Fin intervals.length =>
  vectorOfFn (fun cell : Fin (chordPartitions.get index).count =>
    Parameter.restrict ((chordMatrices.get index) cell)
      ((chordCells.get index) cell).lower ((chordCells.get index) cell).upper))

/-- Every restricted matrix retains the exact original signed affine cell parameter. -/
private theorem chordRestricted_original (index : Fin intervals.length)
    (cell : Fin (chordPartitions.get index).count) : (chordRestricted.get index) cell =
    Parameter.restrict ((chordMatrices.get index) cell)
      (Line.Radial.cellAt (chordPartitions.get index) cell).lower
      (Line.Radial.cellAt (chordPartitions.get index) cell).upper := by
  rewrite [chordRestricted, DependentVector.ofFn_get, vectorOfFn_apply, chordCells_original]
  rfl

/-- The genuine radial projection floors are retained separately from the physical quadrance clearances. -/
private def chordFloors := DependentVector.ofFn (fun index : Fin intervals.length =>
  vectorOfFn (fun cell : Fin (chordPartitions.get index).count =>
    Line.Radial.floor (Line.Radial.quadrant (cutPoints index.castSucc) (cutPoints index.succ)
      ((chordCells.get index) cell)) (cutPoints index.castSucc) (cutPoints index.succ) ((chordCells.get index) cell)))

/-- The actual projection lower bounds retain the SAME original physical point, quadrant and cell owners. -/
private theorem chordFloors_original (index : Fin intervals.length)
    (cell : Fin (chordPartitions.get index).count) : (chordFloors.get index) cell =
    Line.Radial.floor (Line.Radial.quadrant (cutPoints index.castSucc) (cutPoints index.succ)
      (Line.Radial.cellAt (chordPartitions.get index) cell)) (cutPoints index.castSucc) (cutPoints index.succ)
        (Line.Radial.cellAt (chordPartitions.get index) cell) := by
  rewrite [chordFloors, DependentVector.ofFn_get, vectorOfFn_apply, chordCells_original]
  rfl

/-- Cell-index transport adopts the SAME physical pieces under their original partition occurrences. -/
private def chordPiecesAt := DependentVector.ofFn (fun index : Fin intervals.length =>
  DependentVector.ofFn (fun cell : Fin (chordPartitions.get index).count =>
    Eq.ndrec (motive := fun target : Geometry.Rectangle.Partition.PreparedAxisPartitions.Interval =>
      Prepared (chords index) target.lower target.upper) ((chordPieces.get index).get cell)
        (chordCells_original index cell)))

/-- These actual retained physical preparations preserve the SAME original source-program admissions. -/
private theorem cellPrograms_admittedAt (index : Fin intervals.length)
    (cell : Fin (chordPartitions.get index).count) :
    ((cellPrograms.get index) cell).Admits (((chordPiecesAt.get index).get cell).turningCoefficient 1) := by
  rewrite [chordPiecesAt, DependentVector.ofFn_get, DependentVector.ofFn_get]
  have law : ∀ target (same : (chordCells.get index) cell = target), ((cellPrograms.get index) cell).Admits
      ((Eq.ndrec (motive := fun target : Geometry.Rectangle.Partition.PreparedAxisPartitions.Interval =>
        Prepared (chords index) target.lower target.upper) ((chordPieces.get index).get cell)
          same).turningCoefficient 1) := by
    intro target same
    cases same
    exact cellPrograms_admitted index cell
  exact law _ (chordCells_original index cell)

/-- Actual projected rational curves are constructed once from the retained physical chords and radial matrices. -/
private def projectedCurves := DependentVector.ofFn (fun index : Fin intervals.length =>
  vectorOfFn (fun cell : Fin (chordPartitions.get index).count =>
    Line.Radial.project (chords index) ((chordMatrices.get index) cell)))

/-- Each projected curve keeps its exact original physical-curve and parameter-matrix construction. -/
private theorem projectedCurves_original (index : Fin intervals.length)
    (cell : Fin (chordPartitions.get index).count) : (projectedCurves.get index) cell =
    Line.Radial.project (chords index) ((chordMatrices.get index) cell) := by
  rewrite [projectedCurves, DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Each genuine projected quotient derivative is computed once from its SAME retained original curve. -/
private def projectedDifferentials := DependentVector.ofFn (fun index : Fin intervals.length =>
  DependentVector.ofFn (fun cell : Fin (chordPartitions.get index).count =>
    RationalCurve.Differential.ofCurve ((projectedCurves.get index) cell)))

/-- The projected preparations adopt those SAME derivative caches before any primitive observation. -/
private def projectedPreparations := DependentVector.ofFn (fun index : Fin intervals.length =>
  DependentVector.ofFn (fun cell : Fin (chordPartitions.get index).count =>
    Prepared.ofDifferential ((projectedDifferentials.get index).get cell)
      (Line.Radial.cellAt (chordPartitions.get index) cell).lower
      (Line.Radial.cellAt (chordPartitions.get index) cell).upper))

/-- The original projected curve index is restored by proof-only adoption of each retained preparation. -/
private def projectedPiecesAt := DependentVector.ofFn (fun index : Fin intervals.length =>
  DependentVector.ofFn (fun cell : Fin (chordPartitions.get index).count =>
    ((projectedPreparations.get index).get cell).cast (projectedCurves_original index cell)))

/-- The actual first physical endpoint is nonzero by its genuine affine-line coordinate identity. -/
private theorem firstPoint_nonzero :
    (⟨(cutPoints ⟨0, Nat.zero_lt_succ _⟩).re, (cutPoints ⟨0, Nat.zero_lt_succ _⟩).im⟩ : Pair Rational 1) ≠ 0 := by
  intro zero
  have real := congrArg (fun point : Pair Rational 1 => point.re) zero
  have imaginary := congrArg (fun point : Pair Rational 1 => point.im) zero
  have total := cutPoints_sum ⟨0, Nat.zero_lt_succ _⟩
  change (cutPoints ⟨0, Nat.zero_lt_succ _⟩).re = 0 at real
  change (cutPoints ⟨0, Nat.zero_lt_succ _⟩).im = 0 at imaginary
  rewrite [real, imaginary] at total
  exact (by decide : ¬ ((0 : Rational) + 0 = 1)) total

/-- The actual final endpoint is nonzero by that SAME original physical affine-line identity. -/
private theorem lastPoint_nonzero :
    (⟨(cutPoints (Fin.last intervals.length)).re, (cutPoints (Fin.last intervals.length)).im⟩ :
      Pair Rational 1) ≠ 0 := by
  intro zero
  have real := congrArg (fun point : Pair Rational 1 => point.re) zero
  have imaginary := congrArg (fun point : Pair Rational 1 => point.im) zero
  have total := cutPoints_sum (Fin.last intervals.length)
  change (cutPoints (Fin.last intervals.length)).re = 0 at real
  change (cutPoints (Fin.last intervals.length)).im = 0 at imaginary
  rewrite [real, imaginary] at total
  exact (by decide : ¬ ((0 : Rational) + 0 = 1)) total

/-- The original initial normalized direction is built once from the actual retained physical cut point. -/
private def firstPhase := Direction.ofPair
  (⟨(cutPoints ⟨0, Nat.zero_lt_succ _⟩).re, (cutPoints ⟨0, Nat.zero_lt_succ _⟩).im⟩ : Pair Rational 1)
    firstPoint_nonzero

/-- The original terminal normalized direction retains the actual final physical cut point. -/
private def lastPhase := Direction.ofPair
  (⟨(cutPoints (Fin.last intervals.length)).re, (cutPoints (Fin.last intervals.length)).im⟩ : Pair Rational 1)
    lastPoint_nonzero

/-- The SAME canonical source constructs the genuine selected initial prefix once. -/
private def firstArc := Source.Endpoint.Prefix.ofDirection canonical firstPhase

/-- Its selected terminal prefix retains the SAME canonical period and actual terminal direction. -/
private def lastArc := Source.Endpoint.Prefix.ofDirection canonical lastPhase

/-- Retain the actual initial prefix output once before any endpoint fold or comparison. -/
private def firstArcOutput := firstArc.program.output

/-- Retain the actual terminal prefix output separately before endpoint folding. -/
private def lastArcOutput := lastArc.program.output

/-- The genuine initial raw endpoint folds use the SAME retained quarter observations and prefix head. -/
private def firstRaw := Source.Endpoint.folds canonical firstArc.quadrant firstArc.program quarterOutputs firstArcOutput

/-- The genuine terminal raw endpoint folds retain that SAME quarter-head bank and actual terminal prefix. -/
private def lastRaw := Source.Endpoint.folds canonical lastArc.quadrant lastArc.program quarterOutputs lastArcOutput

/-- The initial endpoint potential retains its derived canonical branch and SAME period fold. -/
private def firstEndpoint := Source.Endpoint.ofFolds firstArc.quadrant firstArc.time firstRaw physicalPeriodFold

/-- The final endpoint potential retains its own actual branch convention with that SAME original period owner. -/
private def lastEndpoint := Source.Endpoint.ofFolds lastArc.quadrant lastArc.time lastRaw physicalPeriodFold

/-- Admitted chord sources telescope through genuine canonical endpoints and their independent scan count.

All original physical curves, derivatives, radial cells, source programs,
head observations, complete source folds and canonical period caches are
supplied actual owners. No output, endpoint-period or winding identity is
an input to the original finite primitive theorem.
-/
private def chord_canonical_equivalent := Source.Primitive.word_output_equivalent_of_prefixes
  canonical physicalPeriod rfl cutPoints (fun index : Fin intervals.length => index.castSucc)
  (fun index : Fin intervals.length => index.succ) chords chords_original chordPreparations chordComparisons
  chordPartitions chordMatrices chordRestricted chordFloors chordMatrices_original chordRestricted_original
  chordFloors_original chordPiecesAt projectedPiecesAt cellPrograms cellPrograms_admittedAt chordPath
  cellOccurrences rfl
  cellGeometric rfl firstPhase lastPhase firstArc lastArc firstPoint_nonzero lastPoint_nonzero rfl rfl
  firstRaw lastRaw physicalPeriodFold firstEndpoint lastEndpoint
  (Source.Endpoint.folds_geometric canonical firstArc.quadrant firstArc.program quarterOutputs firstArcOutput)
  (Source.Endpoint.folds_geometric canonical lastArc.quadrant lastArc.program quarterOutputs lastArcOutput) rfl rfl rfl
  (fun occurrence => (cellHeads.get occurrence.1) occurrence.2)
  (fun occurrence => cellHeads_original occurrence.1 occurrence.2) quarterOutputs quarterOutputs_original
  firstArcOutput lastArcOutput rfl rfl cellOutput cellOutput_original
  (Source.Endpoint.folds_output canonical firstArc.quadrant firstArc.program quarterOutputs firstArcOutput
    quarterOutputs_original rfl)
  (Source.Endpoint.folds_output canonical lastArc.quadrant lastArc.program quarterOutputs lastArcOutput
    quarterOutputs_original rfl) physicalPeriodOutput_original

/-- Original ordered list recursion identifies the actual cached chord crossing fold without rerunning a scanner. -/
private theorem chordCrossings_readback : ∀ word : List (Fin intervals.length),
    word.foldr (fun index total => (chordComparisons.get index).traversal.crossings + total) 0 =
      (word.map (fun index => (chordComparisons.get index).traversal.crossings)).foldr Int.add 0
  | [] => rfl
  | index :: remaining => congrArg (fun total => (chordComparisons.get index).traversal.crossings + total)
      (chordCrossings_readback remaining)

/-- The canonical primitive's integer is exactly the SAME original whole-cover scanner count. -/
private theorem chordWord_crossings : Source.Primitive.wordCrossings chordComparisons positions =
    comparison.traversal.crossings := by
  rewrite [Source.Primitive.wordCrossings_eq]
  exact (chordCrossings_readback positions).trans chordComparisons_crossings

namespace Charts

/-- Each actual leaf span is materialized once from its retained original integration endpoints. -/
private def sourceSpans := vectorOfFn (fun index : Fin intervals.length =>
  (⟨(intervals[index.val]'index.isLt).start, (intervals[index.val]'index.isLt).finish,
    (bounds index).2.1⟩ : Interval.Bounds))

/-- The same original source preparation is adopted under its exact cached bound indices. -/
private def sourcePreparations (index : Fin intervals.length) :
    Prepared (canonical.curves 0) (sourceSpans index).lower (sourceSpans index).upper := by
  rewrite [show sourceSpans index = _ from vectorOfFn_apply _ index]
  exact pieces.get index

/-- The actual source span is the same original successful scanner leaf's retained interval. -/
private theorem sourceSpans_original (index : Fin intervals.length) :
    sourceSpans index = (entries index).1.1 := by
  rewrite [show sourceSpans index = _ from vectorOfFn_apply _ index]
  have retained := entries_interval index
  have initial := congrArg Integration.Partition.Interval.start retained
  have terminal := congrArg Integration.Partition.Interval.finish retained
  change (entries index).1.1.lower = _ at initial
  change (entries index).1.1.upper = _ at terminal
  cases span : (entries index).1.1
  rename_i lower upper valid
  rewrite [span] at initial terminal
  change lower = _ at initial
  change upper = _ at terminal
  cases initial
  cases terminal
  rfl

/-- The two original physical curve owners are selected directly without reconstructing either curve. -/
private def curves (index : Fin intervals.length) (side : Fin 2) : RationalCurve :=
  if side = 0 then canonical.curves 0 else chords index

/-- Both selected intervals read the cached original leaf span or the fixed physical chord unit span. -/
private def spans (index : Fin intervals.length) (side : Fin 2) : Interval.Bounds :=
  if side = 0 then sourceSpans index else ⟨0, 1, by decide⟩

/-- Both source and chord preparations remain the same original retained objects under exact index views. -/
private def preparations (index : Fin intervals.length) (side : Fin 2) :
    Prepared (curves index side) (spans index side).lower (spans index side).upper := by
  if same : side = 0 then
    cases same
    exact sourcePreparations index
  else
    have nonzero : side.val ≠ 0 := by
      intro zero
      exact same (Fin.ext zero)
    have other : side = 1 := by
      apply Fin.ext
      have bounded : side.val < 2 := side.isLt
      clear same
      omega0
    cases other
    exact chordPreparations.get index

/-- The actual retained successful leaf payload is viewed on that same source preparation. -/
private def cells := DependentVector.ofFn (fun index : Fin intervals.length =>
  prepared.coverLeaf (entries index).1.coverLeaf (preparations index 0) rfl (sourceSpans_original index))

/-- Coordinate choices are read once from those same original scanner success payloads. -/
private def axes := vectorOfFn (fun index : Fin intervals.length => (entries index).1.coverLeaf.2.axis)

/-- Both actual coordinate derivative tables are retained once before quantitative source construction. -/
private def partials := vectorOfFn (fun index : Fin intervals.length =>
  vectorOfFn (fun side : Fin 2 => (preparations index side).edge.derivatives))

/-- The same actual selected source and target pivot tables are materialized once. -/
private def pivots := vectorOfFn (fun index : Fin intervals.length => vectorOfFn (fun side : Fin 2 =>
  if axes index then (preparations index side).edge.imagPart else (preparations index side).edge.realPart))

/-- Each oriented transverse table is formed once from the original selected coordinate. -/
private def transverses := vectorOfFn (fun index : Fin intervals.length => vectorOfFn (fun side : Fin 2 =>
  if axes index then -(preparations index side).edge.realPart else (preparations index side).edge.imagPart))

/-- The genuine selected pivot derivatives are retained once at their actual paired polynomial owners. -/
private def pivotDerivatives := vectorOfFn (fun index : Fin intervals.length => vectorOfFn (fun side : Fin 2 =>
  Dense.Derivative.derivative ((pivots index) side)))

/-- Genuine transverse derivatives are materialized once, including the selected negative-coordinate case. -/
private def transverseDerivatives := vectorOfFn (fun index : Fin intervals.length => vectorOfFn (fun side : Fin 2 =>
  Dense.Derivative.derivative ((transverses index) side)))

/-- The actual derivative-cache table retains its original paired preparation provenance. -/
private theorem partials_original (index : Fin intervals.length) (side : Fin 2) :
    (partials index) side = (preparations index side).edge.derivatives := by
  rewrite [partials, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Each cached selected pivot is the same actual source or chord coordinate polynomial. -/
private theorem pivots_original (index : Fin intervals.length) (side : Fin 2) :
    (pivots index) side = if axes index then (preparations index side).edge.imagPart else
      (preparations index side).edge.realPart := by
  rewrite [pivots, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Each actual transverse retains the original oriented coordinate selected by that same leaf. -/
private theorem transverses_original (index : Fin intervals.length) (side : Fin 2) :
    (transverses index) side = if axes index then -(preparations index side).edge.realPart else
      (preparations index side).edge.imagPart := by
  rewrite [transverses, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- One exact original local bank owns the genuine quotient bounds, floors and common circle sources. -/
private def slopeSources := Prepared.SlopeSources.ofCaches curves spans preparations
  (fun index => cells.get index) (fun index => cutPoints index.castSucc) (fun index => cutPoints index.succ)
  axes pivots transverses pivotDerivatives transverseDerivatives (fun index => by
    have retained := DependentVector.ofFn_get (fun index : Fin intervals.length =>
      prepared.coverLeaf (entries index).1.coverLeaf (preparations index 0) rfl (sourceSpans_original index)) index
    exact (vectorOfFn_apply _ index).trans
      ((congrArg (fun cell => cell.axis) retained).trans
        (prepared.coverLeaf_axis (entries index).1.coverLeaf
          (preparations index 0) rfl (sourceSpans_original index))).symm)
  pivots_original transverses_original
  (fun index side => by rewrite [pivotDerivatives, vectorOfFn_apply, vectorOfFn_apply]; rfl)
  (fun index side => by rewrite [transverseDerivatives, vectorOfFn_apply, vectorOfFn_apply]; rfl)
  (fun index => (entries index).1.coverLeaf.2.pivotCertificate.squaredFloor)
  (fun index => min ((if axes index then (cutPoints index.castSucc).im else (cutPoints index.castSucc).re) ^ 2)
    ((if axes index then (cutPoints index.succ).im else (cutPoints index.succ).re) ^ 2))
  (fun index => by
    have retained := DependentVector.ofFn_get (fun index : Fin intervals.length =>
      prepared.coverLeaf (entries index).1.coverLeaf (preparations index 0) rfl (sourceSpans_original index)) index
    exact ((congrArg (fun cell => cell.pivotCertificate.squaredFloor) retained).trans
      (prepared.coverLeaf_squaredFloor (entries index).1.coverLeaf
        (preparations index 0) rfl (sourceSpans_original index))).symm)
  (fun _ => rfl)

/-- Read the same original polynomial-indexed four-Horner/two-Taylor bank. -/
private def values := slopeSources.values

/-- Read both actual physical floor caches from their retained bank. -/
private def floors := slopeSources.floors

/-- Read the original source-derived radius without repeating its finite arithmetic. -/
private def radii := slopeSources.radii

/-- Read each normalization reciprocal cached before all comparison requests. -/
private def factors := slopeSources.factors

/-- Reuse the one retained genuine common symmetric circle-source bank. -/
private def circleSources := slopeSources.sources

/-- Each original common circle preparation is captured once at its genuine signed endpoints. -/
private def circlePreparations := DependentVector.ofFn (fun index : Fin intervals.length =>
  normalizedCircle.restrict (-radii index) (radii index))

/-- The retained half-scaled common programs keep their own actual model cells and allowance payments. -/
private def common := vectorOfFn (fun index : Fin intervals.length =>
  (circleSources.get index).program.scale (⟨1 / 2, 0⟩ : Canonical))

/-- The same genuine interval admission constructs each actual common scalar-kernel source meaning. -/
private theorem common_admitted (index : Fin intervals.length) : (common index).Admits (fun time =>
    (⟨2 * radii index / (1 + (-radii index + 2 * radii index * time) ^ 2), 0⟩ : Canonical)) := by
  apply (Circle.Source.interval_half_admits_ofSource (-radii index) (radii index) _ _ _
    (circleSources.get index) (common index) (vectorOfFn_apply _ index)).congr
  intro time _ _
  rewrite [show radii index - -radii index = 2 * radii index by ring1]
  rfl

/-- Each actual leaf geometric observation is retained once and shared by its source and physical chord views. -/
private def geometries := vectorOfFn (fun index : Fin intervals.length => (programs index).geometric)

/-- The source and chord programs are the same old original owners with genuine admissions on both physical views. -/
private theorem admitted (index : Fin intervals.length) (side : Fin 2) :
    (programs index).Admits ((preparations index side).turningCoefficient 1) := by
  rcases PhysicalChord.cases_index side with rfl | rfl
  · apply (Quarter.admitted index).congr
    intro time _ _
    apply (pieces.get index).turningCoefficient_congr (preparations index 0) rfl
    · exact (congrArg Interval.Bounds.lower (vectorOfFn_apply
        (fun index : Fin intervals.length => (⟨(intervals[index.val]'index.isLt).start,
          (intervals[index.val]'index.isLt).finish, (bounds index).2.1⟩ : Interval.Bounds)) index)).symm
    · exact (congrArg Interval.Bounds.upper (vectorOfFn_apply
        (fun index : Fin intervals.length => (⟨(intervals[index.val]'index.isLt).start,
          (intervals[index.val]'index.isLt).finish, (bounds index).2.1⟩ : Interval.Bounds)) index)).symm
  · exact chord_admitted index

/-- The bounded chart leaf table is the SAME actual ordered original cover enumeration. -/
private theorem leafAt_original :
    List.ofFn (fun index : Fin intervals.length => (entries index).1.coverLeaf) = leaves := by
  have actual := Data.List.OfFn.Basic.ofFn_map_cast comparisons comparisons_length
    (fun entry => entry.1.coverLeaf)
  apply Eq.trans _ (actual.trans comparisons_cover)
  apply Data.List.OfFn.Basic.ofFn_congr
  intro index
  exact congrArg (fun entry : Path.Winding.Resolution.LeafComparison prepared.edge 1 => entry.1.coverLeaf)
    (vectorOfFn_apply _ index)

/-- The full original quarter source is compared with its actual physical chord word through derived leaf primitives.

Every original leaf, shared physical cut point, strict success payload,
preparation and independent scan stays retained. The generic constructor
builds all local quantitative comparisons from the true caches and
admissions, then reassembles the original whole source using its genuine
cover chain. Both original word folds and the whole-quarter observations
are adopted rather than reconstructed.
-/
private def equivalent : Equivalence.NamedEquivalent (quarterOutputs 0).name output.name :=
  Prepared.cover_segment_output_equivalent_ofObservations
    (fun index =>
      ⟨⟨curves index, spans index, preparations index, axes index,
          fun side => (partials index) side, partials_original index,
          fun side => (pivots index) side, fun side => (transverses index) side,
          fun side => (pivotDerivatives index) side, fun side => (transverseDerivatives index) side⟩,
        ⟨⟨radii index, factors index, fun side => (values.get index).get side, fun side => (floors index) side⟩,
          ⟨pivots_original index, transverses_original index,
            fun side => by dsimp only; rewrite [pivotDerivatives, vectorOfFn_apply, vectorOfFn_apply]; rfl,
            fun side => by dsimp only; rewrite [transverseDerivatives, vectorOfFn_apply, vectorOfFn_apply]; rfl,
            slopeSources.factor_original index,
            by rewrite [show radii index = _ from slopeSources.radius_original index]; exact Basic.le_refl _⟩⟩,
        ⟨⟨cells.get index, cutPoints index.castSucc, cutPoints index.succ⟩,
          ⟨by
              change cutPoints index.castSucc = (canonical.curves 0).point (sourceSpans index).lower
              rewrite [sourceSpans, vectorOfFn_apply]
              exact cutPoints_start index,
            by
              change cutPoints index.succ = (canonical.curves 0).point (sourceSpans index).upper
              rewrite [sourceSpans, vectorOfFn_apply]
              exact cutPoints_finish index,
            fun time _ => by
              change (canonical.curves 0).denominatorAt time ≠ 0
              rewrite [firstCurve]
              exact Line.segment_defined 1 ⟨0, 1⟩ time,
            chords_original index, rfl, slopeSources.targetFloor_original index⟩⟩,
        ⟨fun _ => programs index, common index, heads index, heads index,
          vectorOfFn_apply _ index, vectorOfFn_apply _ index⟩⟩)
    (fun index => ⟨admitted index, common_admitted index⟩)
    (fun index => ⟨geometries index, geometries index, vectorOfFn_apply _ index, vectorOfFn_apply _ index⟩)
    prepared cover leaves rfl (fun index => (entries index).1.coverLeaf) leafAt_original intervals rfl rfl
    (fun _ => rfl) sourceSpans_original (fun index => DependentVector.ofFn_get _ index)
    (fun index => vectorOfFn_apply _ index)
    (fun index => (slopeSources.sourceFloor_original index).trans
      (by
        have original := DependentVector.ofFn_get (fun index : Fin intervals.length =>
          prepared.coverLeaf (entries index).1.coverLeaf (preparations index 0) rfl (sourceSpans_original index)) index
        exact (congrArg (fun cell => cell.pivotCertificate.squaredFloor) original).trans
          (prepared.coverLeaf_squaredFloor (entries index).1.coverLeaf
            (preparations index 0) rfl (sourceSpans_original index))))
    (canonical.programs 0) (canonical.admitted 0) positions rfl word rfl
    (quarterOutputs 0) output output (quarterOutputs_original 0) output_original output_original
    wholeGeometric geometric rfl rfl

end Charts

/-- The original full-quarter source has canonical endpoint meaning with its independently scanned SAME-cover period.

The genuine finite cover admits its old leaf programs. Actual affine
transport admits those SAME programs on physical endpoint chords; their
radial restrictions and the finite canonical primitive derive the source
comparison. Every local count is transported from the original strict
cell geometry, and the ordered fold is the original whole scanner count.
No proposed source balance, endpoint lift or integer equality is assumed.
-/
private def canonical_equivalent : Equivalence.NamedEquivalent (quarterOutputs 0).name
    (CoherentNamed.add (Coherent.Additive.subtractName lastEndpoint.1 firstEndpoint.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (comparison.traversal.crossings : Canonical)) physicalPeriodFold.1)).name := by
  have primitive := chord_canonical_equivalent
  rewrite [chordWord_crossings] at primitive
  have reassembly := chord_partition_equivalent.equivalent
  have retained := Prepared.partition_word_compare_original chords
    (fun index => Line.Radial.cuts (cutPoints index.castSucc) (cutPoints index.succ)) chordPartitions
    (fun index cell => (chordCells.get index) cell) (fun index cell => chordCells_original index cell)
    chordPreparations chordPieces programs cellPrograms 1 chord_admitted cellPrograms_admitted
    cellWords (fun index => vectorOfFn_apply _ index) positions cellOccurrences
    (Source.Primitive.wordCells_eq chordPartitions positions) heads (fun index => vectorOfFn_apply _ index)
    cellHeads cellHeads_original output cellOutput geometric cellGeometric output_original cellOutput_original rfl rfl
  change chord_partition_equivalent.first = output ∧ chord_partition_equivalent.last = cellOutput at retained
  have adopted : Equivalence.NamedEquivalent output.name cellOutput.name :=
    Eq.ndrec (motive := fun first : CoherentNamed => Equivalence.NamedEquivalent first.name cellOutput.name)
      (Eq.ndrec (motive := fun last : CoherentNamed =>
        Equivalence.NamedEquivalent chord_partition_equivalent.first.name last.name) reassembly retained.2) retained.1
  exact Charts.equivalent.trans (adopted.trans primitive)

end Quarter

namespace ObservedWord

/-- The two actual original source owners occur in their displayed nonlinear/chord order. -/
private def source (index : Bool) : RefinementProgram := if index then programs 1 else programs 0

/-- The corresponding target occurrences retain those same two original source owners in opposite order. -/
private def target (index : Bool) : RefinementProgram := if index then programs 0 else programs 1

/-- Read the already-retained head of each original source occurrence, without an output factory. -/
private def sourceHeads (index : Bool) : CoherentNamed := if index then outputs 1 else outputs 0

/-- Read the same existing target heads with the original occurrence order preserved. -/
private def targetHeads (index : Bool) : CoherentNamed := if index then outputs 0 else outputs 1

/-- Every displayed source head adopts its same original program output. -/
private theorem sourceHeads_original (index : Bool) : sourceHeads index = (source index).output := by
  cases index <;> exact vectorOfFn_apply _ _

/-- Every target head likewise retains its same original program output. -/
private theorem targetHeads_original (index : Bool) : targetHeads index = (target index).output := by
  cases index <;> exact vectorOfFn_apply _ _

/-- The actual common-kernel primitive comparison derives both signed local occurrence relations. -/
private def localComparison (index : Bool) :
    Equivalence.NamedEquivalent (sourceHeads index).name (targetHeads index).name := by
  cases index with
  | false => exact normalized_source_equivalent
  | true => exact normalized_source_equivalent.symm

/-- Repeated actual source positions remain repeated ordered occurrences. -/
private def word : List Bool := [false, true, false]

/-- The new source fold is constructed once from those same existing original head observations. -/
private def first := Coherent.Additive.Sum.sumList (word.map sourceHeads)

/-- The target fold is likewise constructed once outside the operational comparison. -/
private def last := Coherent.Additive.Sum.sumList (word.map targetHeads)

/-- The source fold has its exact original ordered program-bank provenance. -/
private theorem first_original : first = RefinementProgram.outputSum (word.map source) := by
  rewrite [RefinementProgram.outputSum_eq_sumList, Purelib.Data.List.Map.map_map]
  apply congrArg Coherent.Additive.Sum.sumList
  exact Purelib.Data.List.Map.map_congr_left (fun index _ => sourceHeads_original index)

/-- The target fold adopts the same literal occurrence word and its original programs. -/
private theorem last_original : last = RefinementProgram.outputSum (word.map target) := by
  rewrite [RefinementProgram.outputSum_eq_sumList, Purelib.Data.List.Map.map_map]
  apply congrArg Coherent.Additive.Sum.sumList
  exact Purelib.Data.List.Map.map_congr_left (fun index _ => targetHeads_original index)

/-- Derived local primitive relations compare three ordered occurrences using retained heads and whole folds. -/
private def comparison := RefinementProgram.outputSum_map_compare_ofObservations source target
  sourceHeads targetHeads sourceHeads_original targetHeads_original localComparison word first last
  first_original last_original

/-- The same observed-bank constructor retains both previously captured whole objects exactly. -/
private theorem comparison_original : comparison.first = first ∧ comparison.last = last :=
  RefinementProgram.outputSum_map_compare_ofObservations_original source target
    sourceHeads targetHeads sourceHeads_original targetHeads_original localComparison word first last
    first_original last_original

/-- Read the actual retained comparison at those same whole objects without a canonical output-fold constructor. -/
private def equivalent : Equivalence.NamedEquivalent first.name last.name := by
  let actual := comparison.equivalent
  let firstReading := Eq.ndrec
    (motive := fun name => Equivalence.NamedEquivalent name comparison.last.name) actual
    (congrArg (fun value : CoherentNamed => value.name) comparison_original.1)
  exact Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent first.name name) firstReading
    (congrArg (fun value : CoherentNamed => value.name) comparison_original.2)

end ObservedWord

end TestPurelib.Geometry.Rational.TurningHalfPlanes

/-! The independent nonlinear/chord scans retain their own original finite attempts and cut partitions. -/

namespace TestPurelib.Geometry.Rational.TurningHalfPlanes.Scans

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat (Interval)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison Resolution)

/-- The original nonlinear path keeps its two actual finite polynomial tables. -/
private def nonlinear : PolynomialEdge := ⟨⟨[5, 0, 1]⟩, ⟨[-2, 1]⟩, 0, 1⟩

/-- The actual endpoint chord keeps its distinct original affine table. -/
private def chord : PolynomialEdge := ⟨⟨[5, 1]⟩, ⟨[-2, 1]⟩, 0, 1⟩

/-- Both original paths retain their same physical unit-parameter domain. -/
private def unit : Interval.Bounds := ⟨0, 1, by decide⟩

/-- Retain eight actual original quadratic scanner intervals in their complete order. -/
private def cells : VectorData Interval.Bounds 8 :=
  .cons ⟨0, 1 / 8, by decide⟩ (.cons ⟨1 / 8, 1 / 4, by decide⟩
    (.cons ⟨1 / 4, 3 / 8, by decide⟩ (.cons ⟨3 / 8, 1 / 2, by decide⟩
      (.cons ⟨1 / 2, 5 / 8, by decide⟩ (.cons ⟨5 / 8, 3 / 4, by decide⟩
        (.cons ⟨3 / 4, 7 / 8, by decide⟩ (.cons ⟨7 / 8, 1, by decide⟩ .nil)))))))

/-- Materialize every actual original quadratic scanner outcome once in its existing dependent-vector owner. -/
private def attempts := DependentVector.ofFn fun index : Fin 8 =>
  Prepare.cauchyEventResolution? nonlinear.realPart nonlinear.imagPart (cells.get index)

/-- Every retained small quadratic scanner cell is genuinely successful. -/
private theorem success : ∀ index : Fin 8, (attempts.get index).isSome = true := by decide

/-- Read the actual stored quadratic cell certificate without another scanner call. -/
private def leaf (index : Fin 8) : Resolution nonlinear (cells.get index) :=
  .cell ((attempts.get index).get (success index))

/-- Join the eight retained original successful cells with their actual rational cut positions. -/
private def nonlinearResolution : Resolution nonlinear unit :=
  .split (1 / 2) (by decide) (by decide)
    (.split (1 / 4) (by decide) (by decide)
      (.split (1 / 8) (by decide) (by decide) (leaf 0) (leaf 1))
      (.split (3 / 8) (by decide) (by decide) (leaf 2) (leaf 3)))
    (.split (3 / 4) (by decide) (by decide)
      (.split (5 / 8) (by decide) (by decide) (leaf 4) (leaf 5))
      (.split (7 / 8) (by decide) (by decide) (leaf 6) (leaf 7)))

/-- The independent original chord retains two scanner outcomes at its different actual cut one third. -/
private def chordAttempts :=
  (Prepare.cauchyEventResolution? chord.realPart chord.imagPart (⟨0, 1 / 3, by decide⟩ : Interval.Bounds),
    Prepare.cauchyEventResolution? chord.realPart chord.imagPart (⟨1 / 3, 1, by decide⟩ : Interval.Bounds))

/-- Both actual first chord attempts are inconclusive and remain retained alongside their successful refinements. -/
private theorem chord_attempts_unresolved : chordAttempts.1.isSome = false ∧ chordAttempts.2.isSome = false := by
  constructor <;> decide

/-- The four actual child intervals refine only the two inconclusive original chord cells. -/
private def chordCells : VectorData Interval.Bounds 4 :=
  .cons ⟨0, 1 / 6, by decide⟩ (.cons ⟨1 / 6, 1 / 3, by decide⟩
    (.cons ⟨1 / 3, 2 / 3, by decide⟩ (.cons ⟨2 / 3, 1, by decide⟩ .nil)))

/-- Retain all four original successful child scanner outcomes once. -/
private def chordRefinements := DependentVector.ofFn fun index : Fin 4 =>
  Prepare.cauchyEventResolution? chord.realPart chord.imagPart (chordCells.get index)

/-- Three original chord children succeed and keep their exact original certificates. -/
private theorem chord_successful_children : (chordRefinements.get 0).isSome = true ∧
    (chordRefinements.get 1).isSome = true ∧ (chordRefinements.get 3).isSome = true := by
  constructor
  · decide
  · constructor <;> decide

/-- The remaining original chord child stays a genuine inconclusive finite attempt. -/
private theorem chord_unresolved_child : (chordRefinements.get 2).isSome = false := by decide

/-- Read a supplied successful original chord child without another scanner call. -/
private def chordLeaf (index : Fin 4) (accepted : (chordRefinements.get index).isSome = true) :
    Resolution chord (chordCells.get index) := .cell ((chordRefinements.get index).get accepted)

/-- Only the unresolved original chord child adopts these two smaller actual intervals. -/
private def smallCells : VectorData Interval.Bounds 2 :=
  .cons ⟨1 / 3, 1 / 2, by decide⟩ (.cons ⟨1 / 2, 2 / 3, by decide⟩ .nil)

/-- Retain the last two actual original scanner outcomes beside all earlier completed and unresolved work. -/
private def smallAttempts := DependentVector.ofFn fun index : Fin 2 =>
  Prepare.cauchyEventResolution? chord.realPart chord.imagPart (smallCells.get index)

/-- Every last retained chord child has a genuine complete scanner certificate. -/
private theorem small_success : ∀ index : Fin 2, (smallAttempts.get index).isSome = true := by decide

/-- Read the same original final child certificate from its retained dependent-vector cache. -/
private def smallLeaf (index : Fin 2) : Resolution chord (smallCells.get index) :=
  .cell ((smallAttempts.get index).get (small_success index))

/-- Preserve the original conservative whole-chord strict-real attempt separately from the true geometric products. -/
private def wholeChordAttempt :=
  Purelib.Polynomial.Dense.Rational.Sign.Interval.Prepare.certificate? chord.realPart unit

/-- Failure of the original finite whole-chord margin test is inconclusive despite the actual chord's positivity. -/
private theorem whole_chord_inconclusive : wholeChordAttempt.isSome = false := by decide

/-- Adopt the same quadratic resolution and its independent endpoint normalization caches once. -/
private def nonlinearComparison := Comparison.ofResolution (interval := unit) (by decide : (0 : Rational) < 1)
  rfl rfl nonlinearResolution

/-- Adopt the same separate chord outcomes and its independently retained endpoint caches once. -/
private def chordComparison := Comparison.ofResolution (interval := unit) (by decide : (0 : Rational) < 1)
  rfl rfl (.split (1 / 3) (by decide) (by decide)
    (.split (1 / 6) (by decide) (by decide)
      (chordLeaf 0 chord_successful_children.1)
      (chordLeaf 1 chord_successful_children.2.1))
    (.split (2 / 3) (by decide) (by decide)
      (.split (1 / 2) (by decide) (by decide) (smallLeaf 0) (smallLeaf 1))
      (chordLeaf 3 chord_successful_children.2.2)))

/-- The original quadratic coordinate has its exact physical polynomial reading. -/
private theorem nonlinear_real (time : Rational) : nonlinear.realPart.eval time = 1 + 5 * time ^ 2 := by
  change ((0 * time + 5) * time + 0) * time + 1 = 1 + 5 * time ^ 2
  ring1

/-- The actual quadratic real coordinate is strictly positive on every rational parameter. -/
private theorem nonlinear_positive (time : Rational) : 0 < nonlinear.realPart.eval time := by
  rewrite [nonlinear_real]
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 5)
    (Arithmetic.sq_nonneg_direct time)
  have bound := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) nonnegative
  change 1 ≤ 1 + 5 * time ^ 2 at bound
  exact (by decide : (0 : Rational) < 1).trans_le bound

/-- The actual original chord coordinate is strictly positive on its complete retained interval. -/
private theorem chord_positive (time : Rational) (inside : unit.Contains time) : 0 < chord.realPart.eval time := by
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 5) inside.1
  have bound := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) nonnegative
  change 1 ≤ 1 + 5 * time at bound
  have value : chord.realPart.eval time = 1 + 5 * time := by
    change (0 * time + 5) * time + 1 = 1 + 5 * time
    ring1
  exact value.symm ▸ (by decide : (0 : Rational) < 1).trans_le bound

/-- Genuine whole-interval products concern the same original quadratic tables and retained comparison. -/
private theorem nonlinear_products : Comparison.CoordinateProducts nonlinearComparison false := by
  intro time inside
  change 0 < nonlinear.realPart.eval 0 * nonlinear.realPart.eval time
  change 0 < 1 * nonlinear.realPart.eval time
  rewrite [Purelib.Data.Rat.Fraction.one_mul]
  exact nonlinear_positive time

/-- Genuine whole-interval products concern the independently retained actual chord tables. -/
private theorem chord_products : Comparison.CoordinateProducts chordComparison false := by
  intro time inside
  change 0 < chord.realPart.eval 0 * chord.realPart.eval time
  change 0 < 1 * chord.realPart.eval time
  rewrite [Purelib.Data.Rat.Fraction.one_mul]
  exact chord_positive time inside

/-- The two actual original paths have the same physical endpoints, read through their independent samples. -/
private theorem endpoint_directions :
    chordComparison.traversal.initial.direction = nonlinearComparison.traversal.initial.direction ∧
      chordComparison.traversal.terminal.direction = nonlinearComparison.traversal.terminal.direction := by
  constructor
  · apply Path.Sample.direction_eq_of_source_eq
    change Path.value chord (1 : Rational) 0 = Path.value nonlinear 1 0
    decide
  · apply Path.Sample.direction_eq_of_source_eq
    change Path.value chord (1 : Rational) 1 = Path.value nonlinear 1 1
    decide

/-- Independent scans of the nonlinear curve and its actual chord have the same complete signed turn. -/
private theorem original_turn : chordComparison.traversal.turn = nonlinearComparison.traversal.turn :=
  nonlinearComparison.turn_eq_of_coordinate_products chordComparison false nonlinear_products chord_products
    endpoint_directions.1 endpoint_directions.2

/-- The actual raw open programs agree with their original factor-four and endpoint-cut conventions. -/
private theorem original_raw : chord.doubledWinding = nonlinear.doubledWinding :=
  nonlinearComparison.raw_eq_of_coordinate_products chordComparison false nonlinear_products chord_products
    endpoint_directions.1 endpoint_directions.2

/-- Actual whole-coordinate positivity derives the nonlinear scan's clockwise positive-cut crossing. -/
private theorem nonlinear_crossings : nonlinearComparison.traversal.crossings = -1 := by
  have reading := nonlinearComparison.traversal.cover.crossings_eq_of_real_sign .positive
    (fun time _ => Purelib.Data.Sign.ofCoordinate_of_pos (nonlinear_positive time))
  change nonlinearComparison.traversal.cover.crossings = -1 at reading
  exact nonlinearComparison.traversal.crossings_eq.trans reading

/-- Both actual independent scanner caches retain the same derived nonzero cut count. -/
private theorem chord_crossings : chordComparison.traversal.crossings = -1 :=
  (nonlinearComparison.crossings_eq_of_coordinate_products chordComparison false nonlinear_products chord_products
    endpoint_directions.1 endpoint_directions.2).trans nonlinear_crossings

/-- The actual open nonlinear raw reading retains its two endpoint phases and factor-four cut contribution. -/
private theorem nonlinear_raw : nonlinear.doubledWinding = -2 := by
  have reading := nonlinearComparison.raw_eq
  change nonlinear.doubledWinding = 2 + 4 * nonlinearComparison.traversal.crossings at reading
  exact reading.trans ((congrArg (fun count : Int => 2 + 4 * count) nonlinear_crossings).trans (by decide))

/-- The two independently retained cut trees have genuinely different actual root cut parameters. -/
private theorem original_partitions :
    (match nonlinearComparison.traversal.cover with | .split cut _ _ _ _ => cut = 1 / 2 | _ => False) ∧
      (match chordComparison.traversal.cover with | .split cut _ _ _ _ => cut = 1 / 3 | _ => False) := by
  constructor <;> rfl

end TestPurelib.Geometry.Rational.TurningHalfPlanes.Scans
