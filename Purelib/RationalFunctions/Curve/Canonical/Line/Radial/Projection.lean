module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
public import Purelib.RationalFunctions.Curve.Scale
import Purelib.Data.Gaussian.Scale
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reparameterization
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Tactic.Ring

/-!
# Retained rational radial projections

The original numerator remains shared, while an actual real affine radial
polynomial multiplies the original denominator once. Supplied original
Differential and Prepared banks read the genuine quotient point and tangent;
the same positive cell floor supplies the entire new denominator domain.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Algebra.Quadratic (Pair)

/-- Construct the original dense real affine polynomial from the same retained parameter matrix denominator. -/
@[expose] def divisor (matrix : Matrix2 Rational) : DensePolynomial Canonical :=
  ⟨[⟨matrix.c, 0⟩, ⟨matrix.d, 0⟩]⟩

/-- The actual divisor reads the same original affine scalar denominator on the real parameter axis. -/
theorem divisor_eval (matrix : Matrix2 Rational) (time : Rational) :
    (divisor matrix).eval (Gaussian.Cast.Path.ofCoordinate time) =
      ⟨Parameter.denominator matrix time, 0⟩ := by
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, divisor, DensePolynomial.eval, DensePolynomial.evalCoeffs,
      List.foldl_cons, List.foldl_nil, Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Cast.Path.ofCoordinate, Parameter.denominator] <;> ring1

/-- The actual divisor's formal derivative reads the same retained original matrix slope. -/
theorem divisor_derivative (matrix : Matrix2 Rational) (time : Rational) :
    (Gaussian.Derivative.derivative (divisor matrix)).eval (Gaussian.Cast.Path.ofCoordinate time) =
      ⟨matrix.c, 0⟩ := by
  change (Derivative.derivative (divisor matrix)).eval _ = _
  rewrite [Derivative.eval_derivative]
  simp only [-eq_self, -iff_self, divisor, Derivative.evalDerivativeCoeffs, List.foldl_cons, List.foldl_nil,
    Derivative.evalDerivativeStep, Gaussian.Basic.zero_mul, Gaussian.Basic.zero_add, Gaussian.Basic.add_zero]
  rfl

/-- Divide the same original curve by the actual retained radial polynomial, sharing its original numerator. -/
@[expose] def project (source : RationalCurve) (matrix : Matrix2 Rational) : RationalCurve :=
  source.dividePolynomial (divisor matrix)

/-- The projected curve retains the literal same original numerator cache. -/
theorem project_numerator (source : RationalCurve) (matrix : Matrix2 Rational) :
    (project source matrix).numerator = source.numerator := rfl

/-- Both actual original denominator factors remain visible in the projected quotient. -/
theorem project_denominator (source : RationalCurve) (matrix : Matrix2 Rational) (time : Rational) :
    (project source matrix).denominatorAt time =
      source.denominatorAt time * (⟨Parameter.denominator matrix time, 0⟩ : Canonical) := by
  rewrite [project, RationalCurve.dividePolynomial_denominator, divisor_eval]
  rfl

/-- Actual original source and scalar denominator domains certify the projected denominator. -/
theorem project_defined (source : RationalCurve) (matrix : Matrix2 Rational) (time : Rational)
    (defined : source.denominatorAt time ≠ 0) (nonzero : Parameter.denominator matrix time ≠ 0) :
    (project source matrix).denominatorAt time ≠ 0 := by
  apply source.dividePolynomial_defined (divisor matrix) time defined
  rewrite [divisor_eval]
  intro zero
  exact nonzero (congrArg Gaussian.Basic.re zero)

/-- The same nonzero real-axis reciprocal reads the reciprocal of its actual scalar coordinate. -/
private theorem inverse_real (value : Rational) (nonzero : value ≠ 0) :
    (⟨value, 0⟩ : Canonical)⁻¹ = ⟨value⁻¹, 0⟩ := by
  have gaussianNonzero : (⟨value, 0⟩ : Canonical) ≠ 0 := by
    intro zero
    exact nonzero (congrArg Gaussian.Basic.re zero)
  apply Gaussian.Field.mul_right_cancel_of_ne gaussianNonzero
  rewrite [Gaussian.Basic.Canonical.inv_mul_cancel _ gaussianNonzero]
  apply Gaussian.Basic.ext
  · change 1 = value⁻¹ * value - 0 * 0
    rewrite [Fraction.Field.inv_mul_cancel _ nonzero]
    ring1
  · change 0 = value⁻¹ * 0 + 0 * value
    ring1

/-- The genuine projected point is the original quotient point scaled by the same actual radial reciprocal. -/
theorem project_point (source : RationalCurve) (matrix : Matrix2 Rational) (time : Rational)
    (defined : source.denominatorAt time ≠ 0) (nonzero : Parameter.denominator matrix time ≠ 0) :
    (project source matrix).point time =
      Gaussian.Scale.scale (Parameter.denominator matrix time)⁻¹ (source.point time) := by
  have divisorNonzero : (divisor matrix).eval (Gaussian.Cast.Path.ofCoordinate time) ≠ 0 := by
    rewrite [divisor_eval]
    intro zero
    exact nonzero (congrArg Gaussian.Basic.re zero)
  rewrite [project, RationalCurve.dividePolynomial_point source _ time defined divisorNonzero,
    divisor_eval, inverse_real _ nonzero]
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Scale.scale] <;> ring1

/-- Both supplied original derivative banks read the true radial quotient tangent.

The second summand is the genuine derivative of the variable radial
reciprocal. The original formal divisor and product derivative laws,
not a pointwise differentiation premise, establish this identity.
-/
theorem project_tangent (source : RationalCurve) (original : RationalCurve.Differential source)
    (matrix : Matrix2 Rational) (target : RationalCurve.Differential (project source matrix)) (time : Rational)
    (defined : source.denominatorAt time ≠ 0) (nonzero : Parameter.denominator matrix time ≠ 0) :
    target.tangent time =
      Gaussian.Scale.scale (Parameter.denominator matrix time)⁻¹ (original.tangent time) +
        Gaussian.Scale.scale (-matrix.c * ((Parameter.denominator matrix time)⁻¹ *
          (Parameter.denominator matrix time)⁻¹)) (source.point time) := by
  have divisorNonzero : (divisor matrix).eval (Gaussian.Cast.Path.ofCoordinate time) ≠ 0 := by
    rewrite [divisor_eval]
    intro zero
    exact nonzero (congrArg Gaussian.Basic.re zero)
  have actual := original.tangent_dividePolynomial (divisor matrix) target time defined divisorNonzero
  rewrite [divisor_eval, divisor_derivative, inverse_real _ nonzero] at actual
  exact actual.trans (by apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Scale.scale] <;> ring1)

/-- The projected original curve preserves the actual turning form in every retained positive quadratic parameter. -/
theorem project_eta (source : RationalCurve) (matrix : Matrix2 Rational) {start stop : Rational}
    (original : RationalCurve.Turning.Prepared source start stop)
    (target : RationalCurve.Turning.Prepared (project source matrix) start stop)
    (parameter time : Rational) (positive : 0 < parameter)
    (defined : source.denominatorAt time ≠ 0) (nonzero : Parameter.denominator matrix time ≠ 0)
    (positionNonzero : original.position parameter time ≠ 0) :
    Differential.eta (target.position parameter time) (target.tangent parameter time) =
      Differential.eta (original.position parameter time) (original.tangent parameter time) := by
  have position : target.position parameter time =
      Pair.scale (Parameter.denominator matrix time)⁻¹ (original.position parameter time) := by
    change (⟨((project source matrix).point time).re, ((project source matrix).point time).im⟩ :
      Pair Rational parameter) = _
    rewrite [project_point source matrix time defined nonzero]
    rfl
  have tangent : target.tangent parameter time =
      Pair.scale (Parameter.denominator matrix time)⁻¹ (original.tangent parameter time) +
        Pair.scale (-matrix.c * ((Parameter.denominator matrix time)⁻¹ *
          (Parameter.denominator matrix time)⁻¹)) (original.position parameter time) := by
    change (⟨(target.differential.tangent time).re, (target.differential.tangent time).im⟩ :
      Pair Rational parameter) = _
    rewrite [project_tangent source original.differential matrix target.differential time defined nonzero]
    rfl
  rewrite [position, tangent]
  exact Differential.scale_radial positive _ _ positionNonzero _ _ (Fraction.Field.inv_ne_zero_direct nonzero)

/-- The actual cleared projected edge is the same original cleared edge times its original scalar denominator. -/
theorem project_value (source : RationalCurve) (matrix : Matrix2 Rational) {start stop : Rational}
    (original : RationalCurve.Turning.Prepared source start stop)
    (target : RationalCurve.Turning.Prepared (project source matrix) start stop) (parameter time : Rational)
    (defined : source.denominatorAt time ≠ 0) (nonzero : Parameter.denominator matrix time ≠ 0) :
    Path.value target.edge parameter time =
      Pair.scale (Parameter.denominator matrix time) (Path.value original.edge parameter time) := by
  have position : target.position parameter time =
      Pair.scale (Parameter.denominator matrix time)⁻¹ (original.position parameter time) := by
    change (⟨((project source matrix).point time).re, ((project source matrix).point time).im⟩ :
      Pair Rational parameter) = _
    rewrite [project_point source matrix time defined nonzero]
    rfl
  have norm : ((project source matrix).denominatorAt time).normSq =
      (source.denominatorAt time).normSq * (Parameter.denominator matrix time) ^ 2 := by
    rewrite [project_denominator, Gaussian.Basic.Canonical.normSq_mul]
    apply congrArg (fun value : Rational => (source.denominatorAt time).normSq * value)
    change Parameter.denominator matrix time * Parameter.denominator matrix time + 0 * 0 = _
    ring1
  have scalar : ((source.denominatorAt time).normSq * (Parameter.denominator matrix time) ^ 2) *
      (Parameter.denominator matrix time)⁻¹ =
      Parameter.denominator matrix time * (source.denominatorAt time).normSq := by
    calc
      _ = (Parameter.denominator matrix time * (source.denominatorAt time).normSq) *
        (Parameter.denominator matrix time * (Parameter.denominator matrix time)⁻¹) := by ring1
      _ = _ := by rewrite [Fraction.Field.mul_inv_cancel _ nonzero]; ring1
  rewrite [target.value_eq parameter time (project_defined source matrix time defined nonzero),
    original.value_eq parameter time defined, position, norm, Pair.scale_scale, Pair.scale_scale, scalar]
  rfl

/-- Genuine original clearance and a uniform positive radial floor construct the new cleared-edge clearance.

The two coordinate identities come from the same original curves and
Prepared caches. The retained bound is the squared actual denominator
floor times the original sum-of-squares bound, including both endpoints.
-/
@[expose] def projectClearance (source : RationalCurve) (matrix : Matrix2 Rational) {start stop : Rational}
    (original : RationalCurve.Turning.Prepared source start stop)
    (target : RationalCurve.Turning.Prepared (project source matrix) start stop) (interval : Interval.Bounds)
    (clearance : Purelib.Polynomial.Clearance.Pair.Basic.Certificate
      original.edge.realPart original.edge.imagPart interval)
    (floor : Rational) (positive : 0 < floor)
    (defined : ∀ time, interval.Contains time → source.denominatorAt time ≠ 0)
    (lower : ∀ time, interval.Contains time → floor ≤ Parameter.denominator matrix time) :
    Purelib.Polynomial.Clearance.Pair.Basic.Certificate target.edge.realPart target.edge.imagPart interval where
  bound := floor ^ 2 * clearance.bound
  positive := Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct positive 2) clearance.positive
  lower := by
    intro time inside
    have radiusPositive := positive.trans_le (lower time inside)
    have actual := project_value source matrix original target 1 time (defined time inside) radiusPositive.ne'
    have real := congrArg Pair.re actual
    have imaginary := congrArg Pair.im actual
    change target.edge.realPart.eval time =
      Parameter.denominator matrix time * original.edge.realPart.eval time at real
    change target.edge.imagPart.eval time =
      Parameter.denominator matrix time * original.edge.imagPart.eval time at imaginary
    rewrite [real, imaginary]
    calc
      _ ≤ (Parameter.denominator matrix time) ^ 2 *
          (original.edge.realPart.eval time ^ 2 + original.edge.imagPart.eval time ^ 2) :=
        Arithmetic.mul_le_mul_direct (Arithmetic.pow_le_pow_direct positive.le (lower time inside) 2)
          (clearance.lower time inside) clearance.positive.le (Arithmetic.sq_nonneg_direct _)
      _ = _ := by ring1

/-- Independently scan the actual projected edge using its derived whole-interval clearance and original caches. -/
@[expose] def projectComparison (source : RationalCurve) (matrix : Matrix2 Rational) {start stop : Rational}
    (original : RationalCurve.Turning.Prepared source start stop)
    (target : RationalCurve.Turning.Prepared (project source matrix) start stop)
    (parameter : Rational) (positive : 0 < parameter) (proper : target.edge.start < target.edge.stop)
    (clearance : Purelib.Polynomial.Clearance.Pair.Basic.Certificate original.edge.realPart original.edge.imagPart
      ⟨target.edge.start, target.edge.stop, proper.le⟩)
    (floor : Rational) (floorPositive : 0 < floor)
    (defined : ∀ time, (⟨target.edge.start, target.edge.stop, proper.le⟩ : Interval.Bounds).Contains time →
      source.denominatorAt time ≠ 0)
    (lower : ∀ time, (⟨target.edge.start, target.edge.stop, proper.le⟩ : Interval.Bounds).Contains time →
      floor ≤ Parameter.denominator matrix time) : Path.Winding.Comparison target.edge parameter :=
  let clearance := projectClearance source matrix original target _ clearance floor floorPositive defined lower
  Path.Winding.Comparison.scan target.edge positive proper clearance

/-- Both original independently retained scans have the same actual signed lift under the proved radial projection. -/
theorem project_turn (source : RationalCurve) (matrix : Matrix2 Rational) {start stop parameter : Rational}
    (original : RationalCurve.Turning.Prepared source start stop)
    (target : RationalCurve.Turning.Prepared (project source matrix) start stop)
    (first : Path.Winding.Comparison original.edge parameter) (last : Path.Winding.Comparison target.edge parameter)
    (same : first.interval = last.interval)
    (defined : ∀ time, first.interval.Contains time → source.denominatorAt time ≠ 0)
    (positive : ∀ time, first.interval.Contains time → 0 < Parameter.denominator matrix time) :
    last.traversal.turn = first.traversal.turn :=
  first.turn_eq_of_positive_scale last same (Parameter.denominator matrix) positive
    (fun time inside => project_value source matrix original target parameter time
      (defined time inside) (positive time inside).ne')

/-- Construct the actual canonical diamond side from its two original adjacent quadrant axes. -/
@[expose] def diamondSide (index : Quadrant) : RationalCurve :=
  let first := Quadrant.axis index
  let last := Quadrant.axis (Quadrant.next index)
  segment (⟨first.x, first.y⟩ : Canonical) ⟨last.x, last.y⟩

/-- The same original canonical side has its genuine affine coordinates in its original quadrant. -/
theorem diamondSide_local (index : Quadrant) (time : Rational) :
    Quadrant.unrotate index ⟨((diamondSide index).point time).re, ((diamondSide index).point time).im⟩ =
      ⟨1 - time, time⟩ := by
  rewrite [diamondSide, segment_point]
  change Quadrant.unrotate index
    ⟨(Quadrant.axis index).x + time * ((Quadrant.axis (Quadrant.next index)).x - (Quadrant.axis index).x),
      (Quadrant.axis index).y + time * ((Quadrant.axis (Quadrant.next index)).y - (Quadrant.axis index).y)⟩ = _
  rewrite [Quadrant.unrotate_affine, Quadrant.next_axis]
  dsimp only [Quadrant.axis]
  rewrite [Quadrant.unrotate_rotate, Quadrant.unrotate_rotate]
  apply Point.ext <;> ring1

/-- The actual original canonical side meets either original coordinate axis exactly at its two original endpoints. -/
theorem diamondSide_axes (index : Quadrant) (time : Rational) :
    ((diamondSide index).point time).re = 0 ∨ ((diamondSide index).point time).im = 0 ↔ time = 0 ∨ time = 1 := by
  have actual := Quadrant.unrotate_axes index
    ⟨((diamondSide index).point time).re, ((diamondSide index).point time).im⟩
  rewrite [diamondSide_local] at actual
  constructor
  · intro member
    rcases actual.mpr member with first | last
    · right
      change 1 - time = 0 at first
      calc
        time = 1 - (1 - time) := by ring1
        _ = 1 := by rewrite [first]; ring1
    · exact Or.inl last
  · intro endpoint
    apply actual.mp
    rcases endpoint with first | last
    · exact Or.inr first
    · left
      rewrite [last]
      ring1

/-- Any supplied original canonical-side derivative has the genuine local displacement of its adjacent axes. -/
theorem diamondSide_tangent_local (index : Quadrant) (differential : RationalCurve.Differential (diamondSide index))
    (time : Rational) :
    Quadrant.unrotate index ⟨(differential.tangent time).re, (differential.tangent time).im⟩ = ⟨-1, 1⟩ := by
  have actual := segment_tangent
    (⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩ : Canonical)
    ⟨(Quadrant.axis (Quadrant.next index)).x, (Quadrant.axis (Quadrant.next index)).y⟩ differential time
  have coordinates := congrArg
    (fun value : Canonical => Quadrant.unrotate index (⟨value.re, value.im⟩ : Point Rational)) actual
  apply coordinates.trans
  change Quadrant.unrotate index
    ⟨(Quadrant.axis (Quadrant.next index)).x - (Quadrant.axis index).x,
      (Quadrant.axis (Quadrant.next index)).y - (Quadrant.axis index).y⟩ = _
  rewrite [Quadrant.unrotate_sub, Quadrant.next_axis]
  dsimp only [Quadrant.axis]
  rewrite [Quadrant.unrotate_rotate, Quadrant.unrotate_rotate]
  apply Point.ext <;> ring1

/-- The actual radial quotient reads its original rational diamond-side parameter in the same quadrant coordinates. -/
theorem project_local (source : RationalCurve) (matrix : Matrix2 Rational) (index : Quadrant)
    (start finish : Canonical) (source_eq : source = segment start finish)
    (matrix_eq : matrix = parameterMatrix index start finish) (time : Rational)
    (nonzero : Parameter.denominator matrix time ≠ 0) :
    Quadrant.unrotate index ⟨((project source matrix).point time).re, ((project source matrix).point time).im⟩ =
      ⟨1 - Parameter.value matrix time, Parameter.value matrix time⟩ := by
  have defined : source.denominatorAt time ≠ 0 := by
    rewrite [source_eq]
    exact segment_defined start finish time
  have physical : (⟨(source.point time).re, (source.point time).im⟩ : Point Rational) =
      coordinates start finish time := by
    rewrite [source_eq, coordinates_point]
    rfl
  have numerator : Parameter.numerator matrix time = (localCoordinates index start finish time).y := by
    rewrite [matrix_eq, parameterMatrix_numerator]
    rfl
  have total : Parameter.denominator matrix time =
      (localCoordinates index start finish time).x + (localCoordinates index start finish time).y := by
    rewrite [matrix_eq, parameterMatrix_denominator]
    rfl
  rewrite [project_point source matrix time defined nonzero]
  change Quadrant.unrotate index (Point.Vector.scale (Parameter.denominator matrix time)⁻¹
    ⟨(source.point time).re, (source.point time).im⟩) = _
  rewrite [physical, Quadrant.unrotate_scale]
  have inverse := Fraction.Field.mul_inv_cancel _ nonzero
  apply Point.ext
  · change (Parameter.denominator matrix time)⁻¹ * (localCoordinates index start finish time).x =
      1 - Parameter.value matrix time
    rewrite [Parameter.value, Fraction.Field.div_eq_mul_inv_direct, numerator]
    calc
      _ = Parameter.denominator matrix time * (Parameter.denominator matrix time)⁻¹ -
        (localCoordinates index start finish time).y * (Parameter.denominator matrix time)⁻¹ := by
          rewrite [total]
          ring1
      _ = _ := by rewrite [inverse]; rfl
  · change (Parameter.denominator matrix time)⁻¹ * (localCoordinates index start finish time).y =
      Parameter.value matrix time
    rewrite [Parameter.value, Fraction.Field.div_eq_mul_inv_direct, numerator]
    ring1

/-- The original projected quotient and actual canonical diamond curve share their actual mapped point. -/
theorem project_diamondSide_point (source canonical : RationalCurve) (matrix : Matrix2 Rational) (index : Quadrant)
    (start finish : Canonical) (source_eq : source = segment start finish)
    (matrix_eq : matrix = parameterMatrix index start finish) (canonical_eq : canonical = diamondSide index)
    (time : Rational) (nonzero : Parameter.denominator matrix time ≠ 0) :
    (project source matrix).point time = canonical.point (Parameter.value matrix time) := by
  have localSame := (project_local source matrix index start finish source_eq matrix_eq time nonzero).trans
    (diamondSide_local index (Parameter.value matrix time)).symm
  rewrite [← canonical_eq] at localSame
  have original := congrArg (Quadrant.rotate index) localSame
  rewrite [Quadrant.rotate_unrotate, Quadrant.rotate_unrotate] at original
  exact Gaussian.Basic.ext (congrArg Point.x original) (congrArg Point.y original)

/-- The supplied projected derivative reads the true local canonical tangent times the rational parameter derivative. -/
theorem project_tangent_local (source : RationalCurve) (original : RationalCurve.Differential source)
    (matrix : Matrix2 Rational) (index : Quadrant) (start finish : Canonical)
    (source_eq : source = segment start finish) (matrix_eq : matrix = parameterMatrix index start finish)
    (target : RationalCurve.Differential (project source matrix)) (time : Rational)
    (nonzero : Parameter.denominator matrix time ≠ 0) :
    Quadrant.unrotate index ⟨(target.tangent time).re, (target.tangent time).im⟩ =
      ⟨-Parameter.derivative matrix time, Parameter.derivative matrix time⟩ := by
  let first := Quadrant.unrotate index ⟨start.re, start.im⟩
  let last := Quadrant.unrotate index ⟨finish.re, finish.im⟩
  let point := localCoordinates index start finish time
  let inverse := (Parameter.denominator matrix time)⁻¹
  have sourceDomain : source.denominatorAt time ≠ 0 := by
    rewrite [source_eq]
    exact segment_defined start finish time
  have physical : Quadrant.unrotate index ⟨(source.point time).re, (source.point time).im⟩ = point := by
    rewrite [source_eq, ← coordinates_point]
    rfl
  have originalTangent :
      Quadrant.unrotate index ⟨(original.tangent time).re, (original.tangent time).im⟩ =
        ⟨last.x - first.x, last.y - first.y⟩ := by
    have actual := segment_tangent start finish (original.cast source_eq) time
    rewrite [RationalCurve.Differential.cast_tangent] at actual
    exact (congrArg (fun value : Canonical =>
      Quadrant.unrotate index (⟨value.re, value.im⟩ : Point Rational)) actual).trans
        (Quadrant.unrotate_sub index ⟨finish.re, finish.im⟩ ⟨start.re, start.im⟩)
  have numerator : Parameter.numerator matrix time = point.y := by
    rewrite [matrix_eq, parameterMatrix_numerator]
    rfl
  have total : Parameter.denominator matrix time = point.x + point.y := by
    rewrite [matrix_eq, parameterMatrix_denominator]
    rfl
  have slope : matrix.a = last.y - first.y := by
    rewrite [matrix_eq]
    rfl
  have sum : matrix.c = (last.x - first.x) + (last.y - first.y) := by
    rewrite [matrix_eq]
    change (last.x + last.y) - (first.x + first.y) = _
    ring1
  have reciprocal : Parameter.denominator matrix time * (inverse * inverse) = inverse := by
    calc
      _ = (Parameter.denominator matrix time * inverse) * inverse := by ring1
      _ = inverse := by rewrite [Fraction.Field.mul_inv_cancel _ nonzero]; ring1
  rewrite [project_tangent source original matrix target time sourceDomain nonzero]
  change Quadrant.unrotate index
    ⟨(Point.Vector.scale inverse (⟨(original.tangent time).re, (original.tangent time).im⟩ : Point Rational)).x +
        (Point.Vector.scale (-matrix.c * (inverse * inverse))
          (⟨(source.point time).re, (source.point time).im⟩ : Point Rational)).x,
      (Point.Vector.scale inverse (⟨(original.tangent time).re, (original.tangent time).im⟩ : Point Rational)).y +
        (Point.Vector.scale (-matrix.c * (inverse * inverse))
          (⟨(source.point time).re, (source.point time).im⟩ : Point Rational)).y⟩ = _
  rewrite [Quadrant.unrotate_add, Quadrant.unrotate_scale, Quadrant.unrotate_scale, physical, originalTangent]
  apply Point.ext
  · change inverse * (last.x - first.x) + (-matrix.c * (inverse * inverse)) * point.x =
      -Parameter.derivative matrix time
    rewrite [Parameter.derivative_eq_rule matrix time nonzero, numerator, slope]
    calc
      _ = -((last.y - first.y) * inverse - matrix.c * point.y * (inverse * inverse)) +
          matrix.c * inverse - matrix.c * (Parameter.denominator matrix time * (inverse * inverse)) := by
        rewrite [total, sum]
        ring1
      _ = _ := by rewrite [reciprocal]; ring1
  · change inverse * (last.y - first.y) + (-matrix.c * (inverse * inverse)) * point.y =
      Parameter.derivative matrix time
    rewrite [Parameter.derivative_eq_rule matrix time nonzero, numerator, slope]
    ring1

/-- Both original curve derivative caches satisfy the genuine fractional-linear canonical-side chain rule. -/
theorem project_diamondSide_tangent (source canonical : RationalCurve)
    (original : RationalCurve.Differential source) (canonicalDifferential : RationalCurve.Differential canonical)
    (matrix : Matrix2 Rational) (index : Quadrant) (start finish : Canonical)
    (source_eq : source = segment start finish) (matrix_eq : matrix = parameterMatrix index start finish)
    (canonical_eq : canonical = diamondSide index)
    (target : RationalCurve.Differential (project source matrix)) (time : Rational)
    (nonzero : Parameter.denominator matrix time ≠ 0) :
    target.tangent time = Gaussian.Scale.scale (Parameter.derivative matrix time)
      (canonicalDifferential.tangent (Parameter.value matrix time)) := by
  have originalLocal := project_tangent_local source original matrix index start finish source_eq matrix_eq
    target time nonzero
  have canonicalLocal := diamondSide_tangent_local index (canonicalDifferential.cast canonical_eq)
    (Parameter.value matrix time)
  rewrite [RationalCurve.Differential.cast_tangent] at canonicalLocal
  have targetLocal : Quadrant.unrotate index
      ⟨(Gaussian.Scale.scale (Parameter.derivative matrix time)
        (canonicalDifferential.tangent (Parameter.value matrix time))).re,
        (Gaussian.Scale.scale (Parameter.derivative matrix time)
          (canonicalDifferential.tangent (Parameter.value matrix time))).im⟩ =
      ⟨-Parameter.derivative matrix time, Parameter.derivative matrix time⟩ := by
    change Quadrant.unrotate index (Point.Vector.scale (Parameter.derivative matrix time)
      ⟨(canonicalDifferential.tangent (Parameter.value matrix time)).re,
        (canonicalDifferential.tangent (Parameter.value matrix time)).im⟩) = _
    rewrite [Quadrant.unrotate_scale, canonicalLocal]
    apply Point.ext <;> dsimp only [Point.Vector.scale] <;> ring1
  have same := congrArg (Quadrant.rotate index) (originalLocal.trans targetLocal.symm)
  rewrite [Quadrant.rotate_unrotate, Quadrant.rotate_unrotate] at same
  exact Gaussian.Basic.ext (congrArg Point.x same) (congrArg Point.y same)

/-- The true original canonical-side tangent law gives its actual determinant-parameter turning coefficient. -/
theorem project_diamondSide_eta (source canonical : RationalCurve) (matrix : Matrix2 Rational) (index : Quadrant)
    (start finish : Canonical) (source_eq : source = segment start finish)
    (matrix_eq : matrix = parameterMatrix index start finish) (canonical_eq : canonical = diamondSide index)
    {first last canonicalFirst canonicalLast : Rational}
    (original : RationalCurve.Turning.Prepared source first last)
    (target : RationalCurve.Turning.Prepared (project source matrix) first last)
    (canonicalPrepared : RationalCurve.Turning.Prepared canonical canonicalFirst canonicalLast)
    (parameter time : Rational) (nonzero : Parameter.denominator matrix time ≠ 0) :
    Differential.eta (target.position parameter time) (target.tangent parameter time) =
      Parameter.derivative matrix time *
        Differential.eta (canonicalPrepared.position parameter (Parameter.value matrix time))
          (canonicalPrepared.tangent parameter (Parameter.value matrix time)) := by
  have point := project_diamondSide_point source canonical matrix index start finish source_eq matrix_eq
    canonical_eq time nonzero
  have tangent := project_diamondSide_tangent source canonical original.differential canonicalPrepared.differential
    matrix index start finish source_eq matrix_eq canonical_eq target.differential time nonzero
  have position : target.position parameter time =
      canonicalPrepared.position parameter (Parameter.value matrix time) :=
    Pair.ext (congrArg Gaussian.Basic.re point) (congrArg Gaussian.Basic.im point)
  have velocity : target.tangent parameter time = Pair.scale (Parameter.derivative matrix time)
      (canonicalPrepared.tangent parameter (Parameter.value matrix time)) :=
    Pair.ext (congrArg Gaussian.Basic.re tangent) (congrArg Gaussian.Basic.im tangent)
  rewrite [position, velocity]
  exact Differential.tangent_scale _ _ _

/-- The actual two cleared paths share the computed mapped value with the genuine squared radial scale. -/
theorem project_diamondSide_value (source canonical : RationalCurve) (matrix : Matrix2 Rational) (index : Quadrant)
    (start finish : Canonical) (source_eq : source = segment start finish)
    (matrix_eq : matrix = parameterMatrix index start finish) (canonical_eq : canonical = diamondSide index)
    {first last canonicalFirst canonicalLast : Rational}
    (target : RationalCurve.Turning.Prepared (project source matrix) first last)
    (canonicalPrepared : RationalCurve.Turning.Prepared canonical canonicalFirst canonicalLast)
    (parameter time : Rational) (nonzero : Parameter.denominator matrix time ≠ 0) :
    Path.value target.edge parameter time = Pair.scale ((Parameter.denominator matrix time) ^ 2)
      (Path.value canonicalPrepared.edge parameter (Parameter.value matrix time)) := by
  have sourceDomain : source.denominatorAt time ≠ 0 := by
    rewrite [source_eq]
    exact segment_defined start finish time
  have canonicalDenominator : canonical.denominatorAt (Parameter.value matrix time) = 1 := by
    rewrite [canonical_eq, diamondSide]
    exact segment_denominator _ _ _
  have canonicalDomain : canonical.denominatorAt (Parameter.value matrix time) ≠ 0 := by
    rewrite [canonicalDenominator]
    exact Gaussian.BoundaryCanonical.one_ne_zero
  have targetDenominator : (project source matrix).denominatorAt time =
      (⟨Parameter.denominator matrix time, 0⟩ : Canonical) := by
    rewrite [project_denominator, source_eq, segment_denominator, Gaussian.Basic.one_mul]
    rfl
  have norm : (⟨Parameter.denominator matrix time, 0⟩ : Canonical).normSq =
      (Parameter.denominator matrix time) ^ 2 := by
    change Parameter.denominator matrix time * Parameter.denominator matrix time + 0 * 0 = _
    ring1
  have point := project_diamondSide_point source canonical matrix index start finish source_eq matrix_eq
    canonical_eq time nonzero
  have position : target.position parameter time =
      canonicalPrepared.position parameter (Parameter.value matrix time) :=
    Pair.ext (congrArg Gaussian.Basic.re point) (congrArg Gaussian.Basic.im point)
  rewrite [target.value_eq parameter time (project_defined source matrix time sourceDomain nonzero),
    canonicalPrepared.value_eq parameter (Parameter.value matrix time) canonicalDomain,
    targetDenominator, canonicalDenominator, norm, show (1 : Canonical).normSq = 1 by decide,
    position, Pair.scale_one]
  rfl

/-- Independent original canonical and projected scans have the same lift under the actual rational cut preimages. -/
theorem project_diamondSide_turn (source canonical : RationalCurve) (matrix : Matrix2 Rational) (index : Quadrant)
    (start finish : Canonical) (source_eq : source = segment start finish)
    (matrix_eq : matrix = parameterMatrix index start finish) (canonical_eq : canonical = diamondSide index)
    {first last canonicalFirst canonicalLast parameter : Rational}
    (target : RationalCurve.Turning.Prepared (project source matrix) first last)
    (canonicalPrepared : RationalCurve.Turning.Prepared canonical canonicalFirst canonicalLast)
    (initial_eq : Parameter.value matrix first = canonicalFirst)
    (terminal_eq : Parameter.value matrix last = canonicalLast)
    (canonicalComparison : Path.Winding.Comparison canonicalPrepared.edge parameter)
    (targetComparison : Path.Winding.Comparison target.edge parameter) (oriented : 0 < matrix.determinant)
    (positive : ∀ time, targetComparison.interval.Contains time → 0 < Parameter.denominator matrix time) :
    targetComparison.traversal.turn = canonicalComparison.traversal.turn := by
  have initial : Parameter.value matrix targetComparison.interval.lower = canonicalComparison.interval.lower :=
    (congrArg (Parameter.value matrix) (targetComparison.start_eq.trans target.edge_start)).trans
      (initial_eq.trans (canonicalComparison.start_eq.trans canonicalPrepared.edge_start).symm)
  have terminal : Parameter.value matrix targetComparison.interval.upper = canonicalComparison.interval.upper :=
    (congrArg (Parameter.value matrix) (targetComparison.stop_eq.trans target.edge_stop)).trans
      (terminal_eq.trans (canonicalComparison.stop_eq.trans canonicalPrepared.edge_stop).symm)
  have monotone (first last : Rational) (firstInside : targetComparison.interval.Contains first)
      (lastInside : targetComparison.interval.Contains last) (ordered : first ≤ last) :
      Parameter.value matrix first ≤ Parameter.value matrix last := by
    by_cases same : first = last
    · cases same
      exact Basic.le_refl _
    · have strict : first < last :=
        ⟨ordered, fun reverse => same (Basic.le_antisymm _ _ ordered reverse)⟩
      exact (Parameter.value_increasing matrix first last oriented (positive first firstInside)
        (positive last lastInside) strict).le
  exact canonicalComparison.turn_eq_of_reparameterization targetComparison (Parameter.value matrix)
    (fun time => (Parameter.denominator matrix time) ^ 2) initial terminal monotone
    (fun time inside => Arithmetic.pow_pos_direct (positive time inside) 2)
    (fun time inside => project_diamondSide_value source canonical matrix index start finish source_eq matrix_eq
      canonical_eq target canonicalPrepared parameter time (positive time inside).ne')
    (Path.Cover.CutLift.ofParameter canonicalComparison.traversal.cover matrix oriented
      targetComparison.interval initial terminal positive)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial
