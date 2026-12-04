module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
public import Purelib.Data.Rat.Interval.Bounds
public import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.RationalFunctions.Multivariate.Bounds
import Purelib.Tactic.Ring

/-! # Uniform rational period variation from an original implicit polynomial jet -/

namespace Purelib.Geometry.Surfaces.Implicit.PolynomialJet

open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds.Abs (abs_sq_direct)
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Data renaming Vector → Entries
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {equation : Sparse Rational 3} {box : Space.Box} {first : DerivativeRanges equation box}

/-- Read the original period slice directly from one saved polynomial jet. -/
public def periodValue (jet : PolynomialJet first) (normal : Fin 3) (point : Fin 3 → Rational)
    (time : Rational) : Rational :=
  periodDensity (gradient first normal point) (jet.hessian normal point) time

/-- The period slice is the original signed density evaluated at the original ambient derivatives. -/
public theorem periodValue_eq (jet : PolynomialJet first) (normal : Fin 3)
    (point : Fin 3 → Rational) (time : Rational) :
    jet.periodValue normal point time = periodDensity (gradient first normal point) (jet.hessian normal point) time :=
  (rfl)

/-- The expression inputs follow the original quarter time, gradient, and row-ordered Hessian. -/
private def derivativeSources (jet : PolynomialJet first) (normal : Fin 3) :
    Entries (Sparse Rational 3) 12 :=
  let axes := graphAxes normal
  let derivative := first.polynomials.get
  let second := fun row column => (jet.seconds.get row).get column
  .cons (derivative axes.t) (.cons (derivative axes.r) (.cons (derivative normal)
    (.cons (second axes.t axes.t) (.cons (second axes.t axes.r) (.cons (second axes.t normal)
    (.cons (second axes.r axes.t) (.cons (second axes.r axes.r) (.cons (second axes.r normal)
    (.cons (second normal axes.t) (.cons (second normal axes.r) (.cons (second normal normal) .nil)))))))))))

/-- Evaluate the twelve retained derivative polynomials and the original quarter time. -/
private def environment (jet : PolynomialJet first) (normal : Fin 3) (point : Fin 3 → Rational)
    (time : Rational) : Fin 13 → Rational :=
  Fin.cases time (fun index => ((jet.derivativeSources normal).get index).eval point)

/-- The first three derivative slots form the original graph-ordered gradient. -/
private def slotGradient {K : Type} (input : Fin 13 → K) : Vector3 K := ⟨input 1, input 2, input 3⟩

/-- The nine remaining derivative slots form the original graph-ordered Hessian. -/
private def slotHessian {K : Type} (input : Fin 13 → K) : Matrix3 K :=
  ⟨input 4, input 5, input 6, input 7, input 8, input 9, input 10, input 11, input 12⟩

/-- The expression's gradient slots read the original cached derivative values. -/
private theorem slotGradient_eq (jet : PolynomialJet first) (normal : Fin 3) (point : Fin 3 → Rational)
    (time : Rational) : slotGradient (jet.environment normal point time) = gradient first normal point := by
  rw [gradient_original]
  apply Vector3.ext
  · change (first.polynomials.get (graphAxes normal).t).eval point = _
    rw [first.polynomials_eq]
  · change (first.polynomials.get (graphAxes normal).r).eval point = _
    rw [first.polynomials_eq]
  · change (first.polynomials.get normal).eval point = _
    rw [first.polynomials_eq]

/-- The expression's Hessian slots read all original ordered second partials. -/
private theorem slotHessian_eq (jet : PolynomialJet first) (normal : Fin 3) (point : Fin 3 → Rational)
    (time : Rational) : slotHessian (jet.environment normal point time) = jet.hessian normal point := by
  rw [jet.hessian_original]
  dsimp only [slotHessian]
  change (⟨((jet.seconds.get (graphAxes normal).t).get (graphAxes normal).t).eval point,
    ((jet.seconds.get (graphAxes normal).t).get (graphAxes normal).r).eval point,
    ((jet.seconds.get (graphAxes normal).t).get normal).eval point,
    ((jet.seconds.get (graphAxes normal).r).get (graphAxes normal).t).eval point,
    ((jet.seconds.get (graphAxes normal).r).get (graphAxes normal).r).eval point,
    ((jet.seconds.get (graphAxes normal).r).get normal).eval point,
    ((jet.seconds.get normal).get (graphAxes normal).t).eval point,
    ((jet.seconds.get normal).get (graphAxes normal).r).eval point,
    ((jet.seconds.get normal).get normal).eval point⟩ : Matrix3 Rational) = _
  rw [jet.second_original, jet.second_original, jet.second_original, jet.second_original, jet.second_original,
    jet.second_original, jet.second_original, jet.second_original, jet.second_original]

/-- The fixed coefficient table takes derivative readings as inputs, independently of their polynomial degrees. -/
private abbrev Expression := Sparse Rational 13

/-- Compute the coefficient table of one signed two-by-two minor. -/
private def minor {arity : Nat} (a b c d : Sparse Rational arity) : Sparse Rational arity :=
  (a.mul b).sub (c.mul d)

/-- The polynomial table of the original signed Hessian cofactor contraction. -/
public def cofactorExpression {arity : Nat} (gradient : Vector3 (Sparse Rational arity))
    (h : Matrix3 (Sparse Rational arity)) : Sparse Rational arity :=
  let row (a b c : Sparse Rational arity) := ((gradient.t.mul a).add (gradient.r.mul b)).add (gradient.s.mul c)
  let rowT := row (minor h.rr h.ss h.rs h.sr) (minor h.rs h.st h.rt h.ss) (minor h.rt h.sr h.rr h.st)
  let rowR := row (minor h.ts h.sr h.tr h.ss) (minor h.tt h.ss h.ts h.st) (minor h.tr h.st h.tt h.sr)
  let rowS := row (minor h.tr h.rs h.ts h.rr) (minor h.ts h.rt h.tt h.rs) (minor h.tt h.rr h.tr h.rt)
  ((rowT.mul gradient.t).add (rowR.mul gradient.r)).add (rowS.mul gradient.s)

/-- The same cofactor polynomial reads the original adjugate pairing under any supplied evaluation. -/
public theorem cofactorExpression_eval {arity : Nat} (gradient : Vector3 (Sparse Rational arity))
    (h : Matrix3 (Sparse Rational arity)) (environment : Fin arity → Rational) :
    let evaluate := fun polynomial : Sparse Rational arity => polynomial.eval environment
    let normal : Vector3 Rational := ⟨evaluate gradient.t, evaluate gradient.r, evaluate gradient.s⟩
    let hessian : Matrix3 Rational := ⟨evaluate h.tt, evaluate h.tr, evaluate h.ts,
      evaluate h.rt, evaluate h.rr, evaluate h.rs, evaluate h.st, evaluate h.sr, evaluate h.ss⟩
    (cofactorExpression gradient h).eval environment = Graph.pairing hessian.adjugate normal normal := by
  simp only [-eq_self, -iff_self, cofactorExpression, minor, Sparse.eval_mul, Sparse.eval_add, Sparse.eval_sub,
    Graph.pairing, Matrix3.adjugate, Matrix3.rowMul, Vector3.dot]
  rfl

/-- The one fixed rational expression for every jet's actual cofactor and cleared denominator. -/
private def kernel : RationalFunction 13 :=
  let g := slotGradient (fun index => Sparse.atom index)
  let h := slotHessian (fun index => Sparse.atom index)
  let time : Expression := Sparse.atom 0
  let reverse := (Sparse.constant 1).sub time
  let norm := ((g.t.mul g.t).add (g.r.mul g.r)).add (g.s.mul g.s)
  let weighted := ((g.s.mul g.s).mul (reverse.mul reverse)).add (norm.mul (time.mul time))
  ⟨cofactorExpression g h, norm.mul weighted⟩

/-- The fixed numerator reads the original signed cofactor exactly. -/
private theorem numerator_eq (values : Fin 13 → Rational) :
    kernel.numerator.eval values =
      Graph.pairing (slotHessian values).adjugate (slotGradient values) (slotGradient values) := by
  simp only [-eq_self, -iff_self, kernel, slotGradient, slotHessian, cofactorExpression, minor,
    Sparse.eval_mul, Sparse.eval_add, Sparse.eval_sub, Sparse.eval_atom,
    Graph.pairing, Matrix3.adjugate, Matrix3.rowMul, Vector3.dot]
  rfl

/-- The fixed denominator reads the original cleared norm exactly. -/
private theorem denominator_eq (values : Fin 13 → Rational) :
    kernel.denominator.eval values = periodDenominator (slotGradient values) (values 0) := by
  rw [periodDenominator_def]
  simp only [-eq_self, -iff_self, kernel, slotGradient, Sparse.eval_mul, Sparse.eval_add,
    Sparse.eval_sub, Sparse.eval_atom, Sparse.eval_constant, Vector3.quadrance, Vector3.dot, pow_two]
  rfl

/-- Nonzero original normal derivatives identify the compact program with the original signed period slice. -/
private theorem kernel_eq (jet : PolynomialJet first) (normal : Fin 3) (point : Fin 3 → Rational)
    (time : Rational) (nonzero : (gradient first normal point).s ≠ 0) :
    kernel.eval (jet.environment normal point time) = jet.periodValue normal point time := by
  rw [RationalFunction.eval, numerator_eq, denominator_eq, jet.slotGradient_eq, jet.slotHessian_eq,
    jet.periodValue_eq, periodDensity_eq_quotient _ _ _ nonzero]
  rfl

set_option genInjectivity false in
/-- The fixed coefficients and finite original derivative bounds pay one uniform squared residual.

The spatial and auxiliary rates retain the same original jet, axis and
signed normal margin. They compare genuine readings on the original
ambient box and the original unit quarter-time interval.
-/
public structure PeriodVariation (jet : PolynomialJet first) (normal : Fin 3) where
  /-- The original rational slope allowance per squared ambient displacement. -/
  spatial : Rational
  /-- The original rational slope allowance per squared quarter-time displacement. -/
  auxiliary : Rational
  /-- The spatial allowance is nonnegative. -/
  spatial_nonnegative : 0 ≤ spatial
  /-- The auxiliary allowance is nonnegative. -/
  auxiliary_nonnegative : 0 ≤ auxiliary
  /-- The same actual signed values satisfy the combined squared bound. -/
  paid : ∀ (left right : Fin 3 → Rational) (leftTime rightTime distanceSq : Rational),
    box.Contains left → box.Contains right → 0 ≤ leftTime → leftTime ≤ 1 →
    0 ≤ rightTime → rightTime ≤ 1 → 0 ≤ distanceSq →
    (∀ coordinate, (left coordinate - right coordinate) ^ 2 ≤ distanceSq) →
    (jet.periodValue normal left leftTime - jet.periodValue normal right rightTime) ^ 2 ≤
      spatial * distanceSq + auxiliary * (leftTime - rightTime) ^ 2

/-- Construct the uniform variation from the original polynomials and an admitted signed derivative floor.

The twelve original derivative Horner pairs are materialized once. Their
value and displacement bounds feed a fixed thirteen-variable quotient
table; its coefficient size is independent of the original polynomial's degree.
-/
public def periodVariation (jet : PolynomialJet first) (normal : Fin 3) (margin : Rational)
    (positive : 0 < margin)
    (lower : ∀ point, box.Contains point → margin ≤ Fraction.abs (gradient first normal point).s) :
    PeriodVariation jet normal := by
  let radius := maximum (fun index => (box.axis index).squareBound)
  have radiusNonnegative := maximum_nonnegative (fun index => (box.axis index).squareBound)
  let sources := jet.derivativeSources normal
  let models := vectorOfFn fun index => Sparse.Bounds.bounds (sources.get index) radius
  let slopes := fun index => (models.get index).slope
  let values := fun index => (models.get index).value
  let slope := maximum slopes
  let jetRadius := max 1 (maximum values)
  let numerator := Sparse.Bounds.bounds kernel.numerator jetRadius
  let denominator := Sparse.Bounds.bounds kernel.denominator jetRadius
  let floor := ((margin ^ 2) ^ 2 / 2) ^ 2
  let factor := Quotient.differenceBound numerator denominator floor
  have slopeNonnegative := maximum_nonnegative slopes
  have jetRadiusNonnegative : 0 ≤ jetRadius := (by decide +kernel : (0 : Rational) ≤ 1).trans
    (Basic.le_max_left _ _)
  have marginSquarePositive := Arithmetic.pow_pos_direct positive 2
  have denominatorPositive : 0 < (margin ^ 2) ^ 2 / 2 :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct marginSquarePositive 2) (by decide +kernel)
  have floorPositive : 0 < floor := Arithmetic.pow_pos_direct denominatorPositive 2
  have factorNonnegative : 0 ≤ factor := by
    have num := Sparse.Bounds.nonnegative kernel.numerator jetRadius jetRadiusNonnegative
    have den := Sparse.Bounds.nonnegative kernel.denominator jetRadius jetRadiusNonnegative
    exact Quotient.differenceBound_nonnegative numerator denominator floor floorPositive num.1 num.2 den.1 den.2
  refine ⟨factor * slope, factor, Arithmetic.mul_nonneg_direct factorNonnegative slopeNonnegative,
    factorNonnegative, ?_⟩
  intro left right leftTime rightTime distanceSq leftInside rightInside leftLower leftUpper
    rightLower rightUpper distanceNonnegative difference
  let leftValues := jet.environment normal left leftTime
  let rightValues := jet.environment normal right rightTime
  let distance := max (slope * distanceSq) ((leftTime - rightTime) ^ 2)
  have distancePositive := Arithmetic.mul_nonneg_direct slopeNonnegative distanceNonnegative
  have radiusPaid (point : Fin 3 → Rational) (inside : box.Contains point) (coordinate : Fin 3) :
      point coordinate ^ 2 ≤ radius := (Bounds.sq_le_squareBound (inside coordinate)).trans
    (le_maximum _ coordinate)
  have valuesPaid (point : Fin 3 → Rational) (inside : box.Contains point) (time : Rational)
      (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) (index : Fin 13) :
      jet.environment normal point time index ^ 2 ≤ jetRadius := by
    refine Fin.cases ?_ (fun entry => ?_) index
    · change time ^ 2 ≤ jetRadius
      have unit := Arithmetic.pow_le_pow_direct timeLower timeUpper 2
      rw [one_pow] at unit
      exact unit.trans (Basic.le_max_left _ _)
    · change ((sources.get entry).eval point) ^ 2 ≤ jetRadius
      have bounded := Sparse.Bounds.value_sq_le (sources.get entry) radius radiusNonnegative point
        (radiusPaid point inside)
      have original : values entry = (Sparse.Bounds.bounds (sources.get entry) radius).value := by
        dsimp only [values, models]
        rw [vectorOfFn_apply]
      exact bounded.trans ((original ▸ le_maximum values entry).trans (Basic.le_max_right _ _))
  have differencePaid (index : Fin 13) : (leftValues index - rightValues index) ^ 2 ≤ distance := by
    refine Fin.cases ?_ (fun entry => ?_) index
    · exact Basic.le_max_right _ _
    · change (((sources.get entry).eval left) - ((sources.get entry).eval right)) ^ 2 ≤ distance
      have bounded := Sparse.Bounds.difference_sq_le (sources.get entry) radius distanceSq radiusNonnegative
        distanceNonnegative left right (radiusPaid left leftInside) (radiusPaid right rightInside) difference
      have original : slopes entry = (Sparse.Bounds.bounds (sources.get entry) radius).slope := by
        dsimp only [slopes, models]
        rw [vectorOfFn_apply]
      exact bounded.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct
        (original ▸ le_maximum slopes entry) distanceNonnegative).trans (Basic.le_max_left _ _))
  have marginPaid (point : Fin 3 → Rational) (inside : box.Contains point) :
      margin ^ 2 ≤ (gradient first normal point).s ^ 2 := by
    have squared := Arithmetic.pow_le_pow_direct positive.le (lower point inside) 2
    rw [abs_sq_direct] at squared
    exact squared
  have nonzero (point : Fin 3 → Rational) (inside : box.Contains point) : (gradient first normal point).s ≠ 0 := by
    intro zero
    have impossible := marginSquarePositive.trans_le (marginPaid point inside)
    rw [zero, show (0 : Rational) ^ 2 = 0 by decide +kernel] at impossible
    exact impossible.2 impossible.1
  have floors (point : Fin 3 → Rational) (inside : box.Contains point) (time : Rational) :
      floor ≤ kernel.denominator.eval (jet.environment normal point time) ^ 2 := by
    rw [denominator_eq, jet.slotGradient_eq]
    change floor ≤ periodDenominator (gradient first normal point) time ^ 2
    exact Arithmetic.pow_le_pow_direct denominatorPositive.le
      (periodDenominator_floor _ _ _ marginSquarePositive (marginPaid point inside)) 2
  have paid := kernel.difference_sq_le jetRadius distance jetRadiusNonnegative
    (distancePositive.trans (Basic.le_max_left _ _)) numerator denominator rfl rfl floor floorPositive
    leftValues rightValues (floors left leftInside leftTime) (floors right rightInside rightTime)
    (valuesPaid left leftInside leftTime leftLower leftUpper)
    (valuesPaid right rightInside rightTime rightLower rightUpper) differencePaid
  rw [jet.kernel_eq normal left leftTime (nonzero left leftInside),
    jet.kernel_eq normal right rightTime (nonzero right rightInside)] at paid
  have maxLe : distance ≤ slope * distanceSq + (leftTime - rightTime) ^ 2 := by
    apply Basic.max_le
    · exact (show slope * distanceSq = slope * distanceSq + 0 by ring1).le.trans
        (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))
    · exact (show (leftTime - rightTime) ^ 2 = 0 + (leftTime - rightTime) ^ 2 by ring1).le.trans
        (Arithmetic.add_le_add_direct distancePositive le_rfl)
  exact (paid.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct maxLe factorNonnegative)).trans_eq (by ring1)

/-- A smaller ambient window and auxiliary interval pay the same signed period readings by their actual widths. -/
public theorem PeriodVariation.paid_on_boxes {jet : PolynomialJet first} {normal : Fin 3}
    (saved : PeriodVariation jet normal) {window : Space.Box} (refines : window.Refines box)
    {left right : Fin 3 → Rational} (leftInside : window.Contains left) (rightInside : window.Contains right)
    {time : Bounds} {leftTime rightTime : Rational}
    (leftTimeInside : time.Contains leftTime) (rightTimeInside : time.Contains rightTime)
    (timeLower : 0 ≤ time.lower) (timeUpper : time.upper ≤ 1) :
    let widthSq := maximum (fun coordinate => (window.axis coordinate).width ^ 2)
    (jet.periodValue normal left leftTime - jet.periodValue normal right rightTime) ^ 2 ≤
      saved.spatial * widthSq + saved.auxiliary * time.width ^ 2 := by
  let widthSq := maximum (fun coordinate => (window.axis coordinate).width ^ 2)
  have spacePaid (coordinate : Fin 3) : (left coordinate - right coordinate) ^ 2 ≤ widthSq :=
    (Interval.parameter_sub_sq_le_width_sq (window.axis coordinate) (leftInside coordinate) (rightInside coordinate))
      |>.trans (le_maximum _ coordinate)
  have timePaid := Interval.parameter_sub_sq_le_width_sq time leftTimeInside rightTimeInside
  have paid := saved.paid left right leftTime rightTime widthSq
    (refines.contains leftInside) (refines.contains rightInside) (timeLower.trans leftTimeInside.1)
    (leftTimeInside.2.trans timeUpper) (timeLower.trans rightTimeInside.1) (rightTimeInside.2.trans timeUpper)
    (maximum_nonnegative _) spacePaid
  exact paid.trans (Arithmetic.add_le_add_direct le_rfl
    (Arithmetic.mul_le_mul_of_nonneg_left_direct timePaid saved.auxiliary_nonnegative))

end Purelib.Geometry.Surfaces.Implicit.PolynomialJet
