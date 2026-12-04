module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area
public import Purelib.Geometry.Plane.RationalForm.Green.Tagged
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Tactic.Ring

/-! # The first-axis period connection on original implicit graph slope coordinates -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_of_nonnegative)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment environment_zero environment_one)
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.Geometry.Plane.RationalForm.Green (curlAt)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature)

/-- The first coordinate tangent's squared length as a polynomial in slope coordinates. -/
@[expose] public def firstGram : Sparse Rational 2 :=
  (Sparse.constant 1).add ((Sparse.atom 0).mul (Sparse.atom 0))

/-- The original auxiliary norm times the first coordinate tangent's squared length. -/
@[expose] public def denominator (time : Rational) : Sparse Rational 2 :=
  firstGram.mul ((Sparse.constant ((1 - time) ^ 2)).add ((Sparse.constant (time ^ 2)).mul
    (firstGram.add ((Sparse.atom 1).mul (Sparse.atom 1)))))

/-- The first-axis period one-form on the slope plane.

Its first coefficient is the second slope over the first tangent's
squared length times the quarter norm. The second coefficient is zero.
-/
@[expose] public def slice (time : Rational) : VectorData (RationalFunction 2) 2 :=
  vectorOfFn fun component => if component = 0 then
    RationalFunction.div (RationalFunction.coordinate 1) (.ofPolynomial (denominator time))
  else RationalFunction.constant 0

/-- The first coefficient is the original quotient and the second is zero. -/
private theorem slice_get (time : Rational) :
    (slice time).get 0 = RationalFunction.div (RationalFunction.coordinate 1) (.ofPolynomial (denominator time)) ∧
      (slice time).get 1 = RationalFunction.constant 0 := by
  unfold slice
  rw [vectorOfFn_apply, vectorOfFn_apply, ite_eq_left (rfl : (0 : Fin 2) = 0),
    ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
  exact ⟨rfl, rfl⟩

/-- The first chart tangent has its horizontal unit contribution. -/
private theorem one_le_firstGram (point : Point Rational) : 1 ≤ 1 + point.x ^ 2 :=
  (show (1 : Rational) = 1 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))

/-- The first chart tangent always has positive squared length. -/
private theorem firstGram_pos (point : Point Rational) : 0 < 1 + point.x ^ 2 :=
  (by decide +kernel : (0 : Rational) < 1).trans_le (one_le_firstGram point)

/-- The sparse denominator reads the first-axis weight and original quarter norm. -/
private theorem denominator_eval (time : Rational) (point : Point Rational) :
    (denominator time).eval point.environment =
      (1 + point.x ^ 2) * QuarterPeriod.norm (gram point).determinant time := by
  unfold denominator firstGram
  rw [gram_determinant]
  simp only [-eq_self, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom,
    environment_zero, environment_one, QuarterPeriod.norm]
  ring1

/-- The two positive factors give a defined coefficient everywhere on the slope plane. -/
private theorem denominator_nonzero (time : Rational) (point : Point Rational) :
    (RationalFunction.ofPolynomial (denominator time)).eval point.environment ≠ 0 := by
  rw [RationalFunction.eval_ofPolynomial, denominator_eval]
  have determinant := (by decide +kernel : (0 : Rational) < 1).trans_le (gram_determinant_floor point)
  exact (Arithmetic.mul_pos_direct (firstGram_pos point) (QuarterPeriod.norm_pos determinant time)).ne'

/-- The actual displayed slope coefficient denominators have the uniform positive floor one half. -/
public theorem slice_denominator_floor (time : Rational) (point : Point Rational) (component : Fin 2) :
    (1 / 2 : Rational) ≤ ((slice time).get component).denominator.eval point.environment := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
  rcases positions component with rfl | rfl
  · rw [(slice_get time).1]
    change (1 / 2 : Rational) ≤ ((Sparse.constant 1).mul (denominator time)).eval point.environment
    rw [Sparse.eval_mul, Sparse.eval_constant, Fraction.Field.one_mul, denominator_eval]
    have floor := QuarterPeriod.floor_le_norm (lower := 1) (by decide +kernel) le_rfl
      (gram_determinant_floor point) time
    have nonnegative := (by decide +kernel : (0 : Rational) ≤ 1 / 2).trans floor
    exact floor.trans ((Fraction.Field.one_mul _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (one_le_firstGram point) nonnegative))
  · rw [(slice_get time).2]
    change (1 / 2 : Rational) ≤ (Sparse.constant (arity := 2) 1).eval point.environment
    rw [Sparse.eval_constant]
    decide +kernel

/-- Both coefficients of the form are defined at every pair of rational slopes. -/
public theorem slice_defined (time : Rational) (point : Point Rational) (component : Fin 2) :
    ((slice time).get component).Defined point.environment := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
  rcases positions component with rfl | rfl
  · rw [(slice_get time).1]
    exact RationalFunction.defined_div _ _ _ (RationalFunction.defined_ofPolynomial _ _)
      (denominator_nonzero time point)
  · rw [(slice_get time).2]
    exact RationalFunction.defined_constant _ _

/-- Contract the original first slope rate with the original auxiliary metric weight. -/
public theorem slice_value (time : Rational) (point velocity : Point Rational) :
    value (slice time) point velocity =
      point.y * velocity.x / ((gram point).determinant * (1 + point.x ^ 2)) *
        QuarterPeriod.densityKernel (gram point).determinant time := by
  let determinant := (gram point).determinant
  let weight := 1 + point.x ^ 2
  let norm := QuarterPeriod.norm determinant time
  have regular : determinant ≠ 0 :=
    ((by decide +kernel : (0 : Rational) < 1).trans_le (gram_determinant_floor point)).ne'
  unfold value
  rw [(slice_get time).1, (slice_get time).2, RationalFunction.eval_constant,
    RationalFunction.eval_div _ _ _ (RationalFunction.defined_ofPolynomial _ _) (denominator_nonzero time point),
    RationalFunction.eval_coordinate, environment_one, RationalFunction.eval_ofPolynomial, denominator_eval]
  change velocity.x * (point.y / (weight * norm)) + velocity.y * 0 =
    point.y * velocity.x / (determinant * weight) * (determinant * norm⁻¹)
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  calc
    _ = point.y * weight⁻¹ * norm⁻¹ * velocity.x * (determinant * determinant⁻¹) := by
      rw [Fraction.Field.mul_inv_cancel _ regular]
      ring1
    _ = _ := by ring1

/-- The original slope coordinate polynomials have their actual unit or zero derivatives. -/
private theorem coordinate_derivative (point : Point Rational) :
    ((Sparse.atom 0 : Sparse Rational 2).derivative 1).eval point.environment = 0 ∧
      ((Sparse.atom 1 : Sparse Rational 2).derivative 1).eval point.environment = 1 := by
  have first := RationalFunction.derivative_eval_coordinate point.environment 0 1
  have last := RationalFunction.derivative_eval_coordinate point.environment 1 1
  rw [ite_eq_right (by decide +kernel : (0 : Fin 2) ≠ 1)] at first
  rw [ite_eq_left (rfl : (1 : Fin 2) = 1)] at last
  change ((RationalFunction.ofPolynomial (Sparse.atom 0)).derivative 1).eval point.environment = 0 at first
  change ((RationalFunction.ofPolynomial (Sparse.atom 1)).derivative 1).eval point.environment = 1 at last
  rw [RationalFunction.derivative_eval_ofPolynomial] at first last
  exact ⟨first, last⟩

/-- The second slope partial of the denominator keeps its first-axis weight fixed. -/
private theorem denominator_derivative (time : Rational) (point : Point Rational) :
    ((denominator time).derivative 1).eval point.environment = (1 + point.x ^ 2) * (2 * point.y * time ^ 2) := by
  have coordinate := coordinate_derivative point
  unfold denominator firstGram
  simp only [-eq_self, Sparse.eval_partial_mul, Sparse.eval_partial_add, Sparse.eval_partial_constant,
    Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom, coordinate.1, coordinate.2,
    environment_zero, environment_one]
  ring1

/-- Read the actual signed slope curl without rebuilding sparse derivative tables. -/
@[expose] public def sliceCurl (point : Point Rational) (time : Rational) : Rational :=
  let determinant := (gram point).determinant
  let numerator := QuarterPeriod.kernel determinant time + 2 * point.y ^ 2 *
    QuarterPeriod.parameterDerivative determinant time
  (-numerator) / (1 + point.x ^ 2)

/-- The scalar reading is the exterior of the displayed rational form on the same slope point. -/
public theorem sliceCurl_eq (point : Point Rational) (time : Rational) :
    curlAt (slice time) ⟨point.x, point.y⟩ = sliceCurl point time := by
  let weight := 1 + point.x ^ 2
  let determinant := (gram point).determinant
  let norm := QuarterPeriod.norm determinant time
  have regular := (firstGram_pos point).ne'
  have positive := (by decide +kernel : (0 : Rational) < 1).trans_le (gram_determinant_floor point)
  have normNonzero := (QuarterPeriod.norm_pos positive time).ne'
  have derivative := RationalFunction.derivative_eval_coordinate point.environment 1 1
  rw [ite_eq_left (rfl : (1 : Fin 2) = 1)] at derivative
  change (((slice time).get 1).derivative 0).eval point.environment -
    (((slice time).get 0).derivative 1).eval point.environment = _
  rw [(slice_get time).1, (slice_get time).2, RationalFunction.derivative_eval_constant,
    RationalFunction.derivative_eval_div 1 point.environment (RationalFunction.coordinate 1)
      (RationalFunction.ofPolynomial (denominator time)) (RationalFunction.defined_ofPolynomial _ _)
      (RationalFunction.defined_ofPolynomial _ _) (denominator_nonzero time point),
    derivative, RationalFunction.eval_coordinate, environment_one, RationalFunction.eval_ofPolynomial,
    RationalFunction.derivative_eval_ofPolynomial, denominator_derivative, denominator_eval]
  change 0 - (1 * (weight * norm) - point.y * (weight * (2 * point.y * time ^ 2))) /
      ((weight * norm) * (weight * norm)) = -(norm⁻¹ + 2 * point.y ^ 2 * (-(time ^ 2) * norm⁻¹ ^ 2)) / weight
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  calc
    _ = -(weight * weight⁻¹) * weight⁻¹ *
        ((norm * norm⁻¹) * norm⁻¹ - 2 * point.y ^ 2 * time ^ 2 * norm⁻¹ ^ 2) := by ring1
    _ = _ := by rw [Fraction.Field.mul_inv_cancel _ regular, Fraction.Field.mul_inv_cancel _ normNonzero]; ring1

/-- Contract the slope exterior with the original graph's differentiated tangent columns. -/
@[expose] public def pulledExterior (gradient : Vector3 Rational)
    (ambient : Matrix3 Rational) (time : Rational) : Rational :=
  let point := slope gradient
  sliceCurl point time * (hessian gradient.s ambient point).determinant

/-- The auxiliary defect keeps the signed graph Hessian determinant and the original frame weight. -/
public def exteriorDefect (gradient : Vector3 Rational) (ambient : Matrix3 Rational) : Rational :=
  let point := slope gradient
  let weighted := (hessian gradient.s ambient point).determinant * point.y ^ 2 /
    ((1 + point.x ^ 2) * (gram point).determinant)
  (-weighted)

/-- The pulled slope curl plus the original Gaussian slice equals a zero-endpoint auxiliary derivative. -/
public theorem pulledExterior_add_density (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (regular : gradient.s ≠ 0) (time : Rational) :
    pulledExterior gradient ambient time + Implicit.periodDensity gradient ambient time =
      exteriorDefect gradient ambient * QuarterPeriod.primitiveDerivative (gram (slope gradient)).determinant time := by
  let point := slope gradient
  let weight := 1 + point.x ^ 2
  let determinant := (gram point).determinant
  let signed := (hessian gradient.s ambient point).determinant
  let kernel := QuarterPeriod.kernel determinant time
  let slopePartial := QuarterPeriod.parameterDerivative determinant time
  have positive := (by decide +kernel : (0 : Rational) < 1).trans_le (gram_determinant_floor point)
  have dUnit : determinant * determinant⁻¹ = 1 := Fraction.Field.mul_inv_cancel _ positive.ne'
  have wUnit : weight * weight⁻¹ = 1 := Fraction.Field.mul_inv_cancel _ (firstGram_pos point).ne'
  have inverse : determinant⁻¹ - weight⁻¹ = -point.y ^ 2 * (weight⁻¹ * determinant⁻¹) := by
    calc
      _ = (weight * weight⁻¹) * determinant⁻¹ - (determinant * determinant⁻¹) * weight⁻¹ := by
        rw [wUnit, dUnit]; ring1
      _ = (weight - determinant) * (weight⁻¹ * determinant⁻¹) := by ring1
      _ = _ := by
        rw [show weight - determinant = -point.y ^ 2 by unfold weight determinant; rw [gram_determinant]; ring1]
  rw [Implicit.periodDensity_eq, Implicit.gaussian_eq_graph gradient ambient regular,
    ← QuarterPeriod.kernel_derivative_identity _ _ (QuarterPeriod.norm_pos positive time).ne']
  change -(kernel + 2 * point.y ^ 2 * slopePartial) / weight * signed +
      (signed / determinant ^ 2) * (determinant * kernel) =
    -(signed * point.y ^ 2 / (weight * determinant)) * (2 * determinant * slopePartial + kernel)
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct,
    Fraction.Field.inv_pow_direct]
  calc
    _ = signed * kernel * (determinant⁻¹ - weight⁻¹) - 2 * signed * point.y ^ 2 * slopePartial * weight⁻¹ := by
      calc
        _ = signed * kernel * (determinant * determinant⁻¹) * determinant⁻¹ -
            signed * kernel * weight⁻¹ - 2 * signed * point.y ^ 2 * slopePartial * weight⁻¹ := by ring1
        _ = _ := by rw [dUnit]; ring1
    _ = _ := by
      rw [inverse]
      calc
        _ = -(signed * point.y ^ 2 * (weight⁻¹ * determinant⁻¹) * kernel) -
            2 * signed * point.y ^ 2 * slopePartial * weight⁻¹ * (determinant * determinant⁻¹) := by rw [dUnit]; ring1
        _ = _ := by ring1

/-- Scale a finite auxiliary reading without changing its actual cells or tags. -/
private theorem tagged_scale (cells : List ClockCell) (scale : Rational) (read : Rational → Rational) :
    ClockCell.taggedReading cells (fun time => scale * read time) = scale * ClockCell.taggedReading cells read := by
  unfold ClockCell.taggedReading
  calc
    _ = (cells.map fun cell => (cell.signedLength * read cell.start) * scale).sum :=
      sum_congr _ _ cells (fun _ _ => by ring1)
    _ = _ := (sum_mul_right _ _ _).trans (Fraction.Field.mul_comm _ _)

/-- The original graph exterior uses the unchanged auxiliary tags and full-turn denominator. -/
@[expose] public def periodExterior (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (grid : Quadrature) : Rational :=
  ClockCell.taggedReading grid.cells (pulledExterior gradient ambient) / grid.fullTurnDenominator

/-- The computable pointwise defect allowance for the original normalized finite period. -/
public def periodExteriorAllowance (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (grid : Quadrature) : Rational :=
  let determinant := (gram (slope gradient)).determinant
  Fraction.abs (exteriorDefect gradient ambient) *
    ((1 / 2 : Rational) ^ grid.depth * ((1 / 2 : Rational)⁻¹ ^ 2 * (5 + 3 * determinant))) /
    grid.fullTurnDenominator

/-- The unchanged normalized area and exterior tags differ by the finite auxiliary primitive payment. -/
public theorem periodExterior_add_gaussian_le (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (regular : gradient.s ≠ 0) (grid : Quadrature) :
    let determinant := (gram (slope gradient)).determinant
    Fraction.abs (periodExterior gradient ambient grid +
      Implicit.gaussian gradient ambient * grid.density determinant / grid.fullTurnDenominator) ≤
        periodExteriorAllowance gradient ambient grid := by
  let determinant := (gram (slope gradient)).determinant
  let exterior := pulledExterior gradient ambient
  let area := Implicit.periodDensity gradient ambient
  let signed := Implicit.gaussian gradient ambient
  let defect := exteriorDefect gradient ambient
  let primitive := QuarterPeriod.primitiveDerivative determinant
  let divisor := grid.fullTurnDenominator
  have typedArea : ClockCell.taggedReading grid.cells area = signed * grid.density determinant := by
    rw [grid.density_eq_tagged]
    exact (ClockCell.taggedReading_congr _ (fun cell _ =>
      Implicit.periodDensity_eq gradient ambient cell.start)).trans (tagged_scale _ _ _)
  have together : ClockCell.taggedReading grid.cells exterior + ClockCell.taggedReading grid.cells area =
      defect * ClockCell.taggedReading grid.cells primitive := by
    calc
      _ = ClockCell.taggedReading grid.cells (fun time => (1 : Rational) * exterior time + area time) := by
        rw [ClockCell.taggedReading_linear, Fraction.Field.one_mul]
      _ = ClockCell.taggedReading grid.cells (fun time => defect * primitive time) := by
        apply ClockCell.taggedReading_congr
        intro cell _
        rw [Fraction.Field.one_mul]
        exact pulledExterior_add_density gradient ambient regular cell.start
      _ = _ := tagged_scale _ _ _
  have divided : periodExterior gradient ambient grid + signed * grid.density determinant / divisor =
      defect * ClockCell.taggedReading grid.cells primitive / divisor := by
    unfold periodExterior
    rw [← typedArea, ← together]
    simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have raw := grid.primitive_derivative_error (by decide +kernel : (0 : Rational) < 1)
    le_rfl (gram_determinant_floor (slope gradient))
  have divisorPositive : 0 < divisor :=
    (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  have inverseNonnegative := (Field.inv_pos_direct divisorPositive).le
  change Fraction.abs (periodExterior gradient ambient grid + signed * grid.density determinant / divisor) ≤ _
  rw [divided, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_mul_direct,
    abs_of_nonnegative inverseNonnegative]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct raw (Arithmetic.abs_nonneg_direct defect)) inverseNonnegative

/-- A retained original graph sample's area uses exactly the exterior's auxiliary period comparison. -/
public theorem periodExterior_add_fullTurn_le {equation : Sparse Rational 3} {box : Space.Box}
    {first : DerivativeRanges equation box} (jet : PolynomialJet first) (normal : Fin 3)
    (grid : Quadrature) (point : Fin 3 → Rational) (regular : (PolynomialJet.gradient first normal point).s ≠ 0) :
    let gradient := PolynomialJet.gradient first normal point
    let ambient := jet.hessian normal point
    Fraction.abs (periodExterior gradient ambient grid + jet.fullTurnValue normal grid point) ≤
      periodExteriorAllowance gradient ambient grid := by
  rw [jet.fullTurnValue_formula]
  exact periodExterior_add_gaussian_le _ _ regular grid

end Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection
