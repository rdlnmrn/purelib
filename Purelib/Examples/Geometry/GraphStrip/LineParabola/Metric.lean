module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Boundary
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic
public import Purelib.Geometry.Plane.Metric.Curvature.Values
public import Purelib.Geometry.Plane.Metric.Field.Conformal.AffineSquare
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Conformal.Square
import Purelib.Geometry.Plane.Metric.Connection.Conformal
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Original varying rational metric observations on the line–parabola region -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric
open Field.Conformal.AffineSquare
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (ordinate)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The same actual rational field is used at every original physical point and on both original arcs. -/
@[expose] public def metric : Field := Field.Conformal.AffineSquare.metric 1 1

/-- Retain the original first and second coefficient expressions. -/
@[expose] public def partials : Field.Expressions metric := .ofMetric metric

/-- Retain the original Levi–Civita coefficient and derivative expressions. -/
@[expose] public def connection : Connection.Expressions metric partials := .ofPartials partials

/-- Retain the original volume factor of the square-conformal metric. -/
@[expose] public def volume : RationalFunction 2 := coefficient 1 1

/-- The original determinant is the exact square of the original positive volume coefficient. -/
public theorem volumeFactor : Field.DeterminantFactor metric 1 volume :=
  .ofIdentity (by decide +kernel) (fun point _ => coefficient_defined 1 1 point)
    (fun point admitted => Field.Conformal.coefficient_positive volume point admitted) (by decide +kernel)

/-- The original rational metric is admissible throughout the physical unit square. -/
public theorem admitted (point : Point Rational) (positive : 0 < 1 + point.x) : metric.Admitted point :=
  Field.Conformal.AffineSquare.admitted 1 1 point ((by ring1 : 1 + point.x = 1 + 1 * point.x) ▸ positive)

/-- The original complete numeric metric and curvature bank at this same admitted point. -/
public def curvatureValues (point : Point Rational) (positive : 0 < 1 + point.x) :
    Curvature.Values connection point (admitted point positive) :=
  .ofExpressions connection point (admitted point positive)

/-- The physical positive affine factor used in all numeric observations. -/
private theorem positive_factor {value : Rational} (inside : 0 ≤ value) : 0 < 1 + value :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) inside

/-- The positive affine form has zero actual ordered coordinate second partials. -/
private theorem factor_second (point : Point Rational) (outer inner : Fin 2) :
    (((factor 1 1).derivative inner).derivative outer).eval (environment point) = 0 := by
  open Purelib.Polynomial.Multivariate in
  have zero : ∀ outer inner : Fin 2,
      (((factor 1 1).derivative inner).derivative outer).numerator.terms =
        (Sparse.constant 0 : Sparse Rational 2).terms := by decide +kernel
  open Purelib.Polynomial.Multivariate in
  change _ / _ = (0 : Rational)
  rw [Sparse.eval_eq_of_terms_eq (environment point) (zero outer inner), Sparse.eval_constant,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.zero_mul_direct]

/-- The original squared coefficient reads its two exact repeated coordinate derivatives. -/
private theorem volume_second (point : Point Rational) (index : Fin 2) :
    ((volume.derivative index).derivative index).eval (environment point) =
      2 * (if (0 : Fin 2) = index then (1 : Rational) else 0) ^ 2 := by
  change ((((RationalFunction.mul (factor 1 1) (factor 1 1)).derivative index).derivative index)).eval _ = _
  rw [RationalFunction.derivative_eval_second_mul _ _ _ _ _ (factor_defined 1 1 point)
    (factor_defined 1 1 point), factor_second, factor_derivative]
  ring1

/-- The original curvature density uses the actual original curvature bank and same original volume form. -/
public def density (tag : Canonical) : Rational :=
  let point : Point Rational := ⟨tag.re, tag.im⟩
  if positive : 0 < 1 + point.x then
    (curvatureValues point positive).curvature.gaussian * volume.eval (environment point)
  else 0

/-- The same varying metric observations read the exact nonconstant original physical density. -/
public theorem density_read (tag : Canonical) (inside : Box.unit.Contains tag) :
    density tag = ((1 + tag.re) ^ 2)⁻¹ := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  have positive := positive_factor inside.1
  let values := curvatureValues point positive
  have actual := Connection.Conformal.gaussian_mul_cube values.curvature
  change values.curvature.gaussian * (volume.eval (environment point) *
      volume.eval (environment point) * volume.eval (environment point)) =
    (((volume.derivative 0).eval (environment point) * (volume.derivative 0).eval (environment point) +
      (volume.derivative 1).eval (environment point) * (volume.derivative 1).eval (environment point)) -
      volume.eval (environment point) *
        (((volume.derivative 0).derivative 0).eval (environment point) +
          ((volume.derivative 1).derivative 1).eval (environment point))) / 2 at actual
  rw [volume_second, volume_second] at actual
  unfold volume at actual
  rw [coefficient_eval, coefficient_derivative, coefficient_derivative, ite_eq_left rfl,
    ite_eq_right (by decide +kernel : (0 : Fin 2) ≠ 1), Fraction.Field.div_eq_mul_inv_direct] at actual
  let scale := 1 + point.x
  have rhs : ((2 * 1 * (1 + 1 * point.x) * 1) * (2 * 1 * (1 + 1 * point.x) * 1) +
      (2 * 1 * (1 + 1 * point.x) * 0) * (2 * 1 * (1 + 1 * point.x) * 0) -
      ((1 + 1 * point.x) * (1 + 1 * point.x)) * (2 * (1 : Rational) ^ 2 + 2 * (0 : Rational) ^ 2)) *
      (2 : Rational)⁻¹ = scale ^ 2 := by
    calc
      _ = (2 * (2 : Rational)⁻¹) * scale ^ 2 := by dsimp only [scale]; ring1
      _ = _ := by rw [show 2 * (2 : Rational)⁻¹ = 1 by decide +kernel, Fraction.Field.one_mul]
  have expansion : values.curvature.gaussian * (scale ^ 2 * scale ^ 2 * scale ^ 2) = scale ^ 2 := by
    refine (show _ = values.curvature.gaussian *
      ((1 + 1 * point.x) * (1 + 1 * point.x) * ((1 + 1 * point.x) * (1 + 1 * point.x)) *
        ((1 + 1 * point.x) * (1 + 1 * point.x))) by dsimp only [scale]; ring1).trans (actual.trans rhs)
  have scaleSquared := (Arithmetic.pow_pos_direct positive 2).ne'
  have cancel : values.curvature.gaussian * scale ^ 2 * scale ^ 2 = 1 := by
    apply Fraction.Field.mul_right_cancel_of_ne scaleSquared
    exact (show _ = values.curvature.gaussian * (scale ^ 2 * scale ^ 2 * scale ^ 2) by ring1).trans
      (expansion.trans (by ring1))
  have quotient : values.curvature.gaussian * scale ^ 2 = (scale ^ 2)⁻¹ :=
    Fraction.Field.mul_right_cancel_of_ne scaleSquared
      (cancel.trans ((Fraction.Field.inv_mul_cancel _ scaleSquared).symm))
  unfold density
  rw [dite_eq_left positive]
  change values.curvature.gaussian * (coefficient 1 1).eval (environment point) = _
  rw [coefficient_eval]
  exact (show _ = values.curvature.gaussian * scale ^ 2 by dsimp only [scale]; ring1).trans quotient

/-- The original variable signed density has magnitude at most one throughout the physical unit square. -/
public theorem density_bounded (tag : Canonical) (inside : Box.unit.Contains tag) :
    Fraction.abs (density tag) ≤ 1 := by
  rw [density_read tag inside]
  have floor : (1 : Rational) ≤ 1 + tag.re := (by decide +kernel : (1 : Rational) = 1 + 0).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl _) inside.1)
  have square : (1 : Rational) ≤ (1 + tag.re) ^ 2 :=
    (by decide +kernel : (1 : Rational) = 1 ^ 2).trans_le
      (Arithmetic.pow_le_pow_direct (by decide +kernel) floor 2)
  have one : (0 : Rational) < 1 := by decide +kernel
  rw [abs_of_nonnegative (Field.inv_pos_direct (one.trans_le square)).le]
  exact (Field.inv_le_inv_of_pos_direct one square).trans_eq (by decide +kernel)

/-- The same original curvature expression bank used by the positive-volume connection forms. -/
private def curvatureExpressions := Curvature.Expressions.ofConnection connection

/-- The original scaled connection forms retain the original metric and its original positive volume factor. -/
private def scaled := Connection.Scaled.ofCurvature curvatureExpressions volumeFactor.factorization

/-- Read the original signed geodesic coefficient at decreasing unit horizontal speed.

The position, velocity and acceleration come from the actual graph and its
two ordered quotient derivatives. The same varying metric supplies the
original Levi–Civita connection used by the intrinsic geodesic quotient.
-/
public def geodesic (graph : RationalFunction 2) : Rational → Rational :=
  let first := graph.derivative 0
  let second := first.derivative 0
  fun x =>
    let p : Point Rational := ⟨x, ordinate graph x⟩
    let axis := environment ⟨x, 0⟩
    let direction : Point Rational := ⟨-1, -first.eval axis⟩
    let acceleration : Point Rational := ⟨0, second.eval axis⟩
    Connection.Geodesic.expressionValue volumeFactor.factorization connection p direction direction acceleration

/-- The original intrinsic smooth coefficient resolves to the actual slope and varying metric correction. -/
public theorem geodesic_read (graph : RationalFunction 2) (x : Rational) (nonnegative : 0 ≤ x) :
    geodesic graph x =
      -((graph.derivative 0).derivative 0).eval (environment ⟨x, 0⟩) / (1 + slope graph x ^ 2) -
        slope graph x / (1 + x) := by
  let p : Point Rational := ⟨x, ordinate graph x⟩
  let direction : Point Rational := ⟨-1, -slope graph x⟩
  let jet : Point Rational := ⟨0, ((graph.derivative 0).derivative 0).eval (environment ⟨x, 0⟩)⟩
  let values := curvatureValues p (positive_factor nonnegative)
  have nonzero : (⟨direction.x, direction.y⟩ : Pair Rational 1) ≠ 0 := fun equal =>
    (by decide +kernel : (-1 : Rational) ≠ 0) (congrArg Pair.re equal)
  have positive : 0 < (factor 1 1).eval (environment p) := by
    rw [factor_eval]
    exact ((by ring1 : 1 + x = 1 + 1 * p.x) ▸ positive_factor nonnegative)
  have original := Connection.Geodesic.expressionValue_eq volumeFactor.factorization connection values.retained
    values.connection direction direction jet
  have read := Connection.Geodesic.decomposition (factor := volumeFactor) values.differential scaled direction
    direction jet nonzero
  have correction := Connection.Scaled.Conformal.Square.value values.differential scaled direction
    (factor_defined 1 1 p) positive.ne'
  change geodesic graph x = _
  refine original.trans (read.trans ((congrArg (fun rate : Rational =>
    Turn.Differential.eta (⟨direction.x, direction.y⟩ : Pair Rational 1) ⟨jet.x, jet.y⟩ + rate)
      correction).trans ?_))
  change Turn.Differential.eta (⟨-1, -slope graph x⟩ : Pair Rational 1) ⟨0, jet.y⟩ +
    Connection.Conformal.Square.angular (factor 1 1) p direction = _
  have turn :
      Turn.Differential.eta (⟨-1, -slope graph x⟩ : Pair Rational 1) ⟨0, jet.y⟩ =
        -jet.y / (1 + slope graph x ^ 2) := by
    dsimp only [Turn.Differential.eta, Pair.norm]
    exact congrArg₂ (fun n d : Rational => n / d) (by ring1) (by ring1)
  have metricRead : Connection.Conformal.Square.angular (factor 1 1) p direction =
      -(slope graph x / (1 + x)) := by
    unfold Connection.Conformal.Square.angular
    rw [factor_derivative, factor_derivative, factor_eval, ite_eq_left rfl,
      ite_eq_right (by decide +kernel : (0 : Fin 2) ≠ 1)]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    change (1 * 1 * -slope graph x - 1 * 0 * -1) * (1 + 1 * x)⁻¹ = _
    rw [show 1 + 1 * x = 1 + x by ring1]
    ring1
  rw [turn, metricRead]
  dsimp only [jet]
  ring1

/-- Observe the actual corner-ray connector at the supplied fixed point of the original varying metric. -/
public def metricCorner (point : Point Rational) (x : Rational) : Rational → Rational :=
  let prepared := corner line parabola x
  fun time =>
    let ray := prepared.position 1 time
    let direction := prepared.tangent 1 time
    Connection.Geodesic.expressionValue volumeFactor.factorization connection point ⟨0, 0⟩
      ⟨ray.re, ray.im⟩ ⟨direction.re, direction.im⟩

/-- The actual varying metric corner agrees with the original ray angle at every admissible enclosed point.

The position is stationary while the original oriented tangent ray turns.
The positive conformal metric has the identical angle coefficient and no
stationary-position connection contribution.
-/
public theorem metricCorner_read (point : Point Rational) (x time : Rational)
    (positive : 0 < 1 + point.x) :
    metricCorner point x time = cornerCoefficient line parabola x time := by
  let prepared := corner line parabola x
  let original := prepared.position 1 time
  let change := prepared.tangent 1 time
  let ray : Point Rational := ⟨original.re, original.im⟩
  let derivative : Point Rational := ⟨change.re, change.im⟩
  let stopped : Point Rational := ⟨0, 0⟩
  let values := curvatureValues point positive
  have nonzero : (⟨ray.x, ray.y⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    have horizontal := congrArg Pair.re zero
    change original.re = 0 at horizontal
    exact (by decide +kernel : (-1 : Rational) ≠ 0)
      ((corner_horizontal line parabola x time).symm.trans horizontal)
  have exactConnection := Connection.Geodesic.expressionValue_eq volumeFactor.factorization connection
    values.retained values.connection stopped ray derivative
  have decomposed := Connection.Geodesic.decomposition (factor := volumeFactor) values.differential
    scaled stopped ray derivative nonzero
  have stationary : RationalForm.value scaled.forms point stopped = 0 := by
    dsimp only [RationalForm.value, stopped]
    ring1
  change Connection.Geodesic.expressionValue volumeFactor.factorization connection point stopped ray derivative = _
  refine exactConnection.trans (decomposed.trans ((congrArg (fun rate : Rational =>
    Turn.Differential.eta (⟨ray.x, ray.y⟩ : Pair Rational 1) ⟨derivative.x, derivative.y⟩ + rate)
      stationary).trans ?_))
  exact (show _ = Turn.Differential.eta original change by ring1).trans
    (cornerCoefficient_eta line parabola x time).symm

/-- The original smooth line coefficient stays between zero and one. -/
public theorem geodesic_line_bounds (x : Rational) (inside : extent.Contains x) :
    -1 ≤ geodesic line x ∧ geodesic line x ≤ 1 := by
  rw [geodesic_read line x inside.1, line_second, line_slope]
  have low : 0 < 1 + x := positive_factor inside.1
  have floor : (1 : Rational) ≤ 1 + x :=
    (by decide +kernel : (1 : Rational) = 1 + 0).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) inside.1)
  have reciprocal := (Field.inv_le_inv_of_pos_direct (by decide +kernel : (0 : Rational) < 1) floor).trans_eq
    (by decide +kernel : (1 : Rational)⁻¹ = 1)
  have identity : -(0 : Rational) / (1 + (-(1 / 2)) ^ 2) - -(1 / 2) / (1 + x) =
      (1 / 2) * (1 + x)⁻¹ := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [identity]
  have half : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  refine ⟨(by decide +kernel : (-1 : Rational) ≤ 0).trans (Arithmetic.mul_nonneg_direct half
    (Field.inv_pos_direct low).le), ?_⟩
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct reciprocal half).trans
    (by decide +kernel : (1 / 2 : Rational) * 1 ≤ 1)

/-- The original smooth parabolic coefficient stays between minus two and zero. -/
public theorem geodesic_parabola_bounds (x : Rational) (inside : extent.Contains x) :
    -2 ≤ geodesic parabola x ∧ geodesic parabola x ≤ 2 := by
  rw [geodesic_read parabola x inside.1, parabola_second, parabola_slope]
  have positive : (0 : Rational) < 1 := by decide +kernel
  have square : (1 : Rational) ≤ 1 + x ^ 2 :=
    (by decide +kernel : (1 : Rational) = 1 + 0).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct x))
  have linear : (1 : Rational) ≤ 1 + x :=
    (by decide +kernel : (1 : Rational) = 1 + 0).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) inside.1)
  have root : (1 : Rational)⁻¹ = 1 := by decide +kernel
  have first := (Field.inv_le_inv_of_pos_direct positive square).trans_eq root
  have last := (Field.inv_le_inv_of_pos_direct positive linear).trans_eq root
  have part := (Arithmetic.mul_le_mul_direct inside.2 last (Field.inv_pos_direct (positive.trans_le linear)).le
    positive.le).trans_eq (by decide +kernel : (1 : Rational) * 1 = 1)
  have mass := (Arithmetic.add_le_add_direct first part).trans_eq (by decide +kernel : (1 : Rational) + 1 = 2)
  have firstNN := (Field.inv_pos_direct (positive.trans_le square)).le
  have lastNN := Arithmetic.mul_nonneg_direct inside.1 (Field.inv_pos_direct (positive.trans_le linear)).le
  have nonnegative : 0 ≤ (1 + x ^ 2)⁻¹ + x * (1 + x)⁻¹ :=
    (by decide +kernel : (0 : Rational) = 0 + 0).trans_le (Arithmetic.add_le_add_direct firstNN lastNN)
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  rw [show (-1 : Rational) * (1 + x ^ 2)⁻¹ - x * (1 + x)⁻¹ =
    -((1 + x ^ 2)⁻¹ + x * (1 + x)⁻¹) by ring1]
  exact ⟨Arithmetic.neg_le_neg_direct mass,
    ((Arithmetic.neg_le_neg_direct nonnegative).trans_eq (by decide +kernel : -(0 : Rational) = 0)).trans
      (by decide +kernel)⟩

end Purelib.Examples.Geometry.GraphStrip.LineParabola
