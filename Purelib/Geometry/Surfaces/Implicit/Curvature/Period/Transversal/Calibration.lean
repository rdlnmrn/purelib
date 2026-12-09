module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal
public import Purelib.LinearAlgebra.Coordinates2.Matrix
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation.Scaling
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # A coordinate-independent quarter reference for an original implicit transversal -/

namespace Purelib.Geometry.Surfaces.Implicit.Transversal

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_of_nonnegative abs_sq_direct)
open Interval (Bounds)
open Interval.Arithmetic (constant hull hull_contains_left hull_contains_right)
open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The magnitude of the transversal volume divided by the original derivative. -/
public def frameAreaScale (gradient transversal first second : Vector3 Rational) : Rational :=
  Fraction.abs (Vector3.determinant first second transversal / gradient.dot transversal)

/-- The frame area scale reads the magnitude of the original volume-to-pivot ratio. -/
public theorem frameAreaScale_eq_ratio (gradient transversal first second : Vector3 Rational) :
    frameAreaScale gradient transversal first second =
      Fraction.abs (Vector3.determinant first second transversal / gradient.dot transversal) := (rfl)

/-- An exact normal scale chosen from the gradient quadrance. -/
@[expose] public def normalScale (gradient : Vector3 Rational) : Rational := min 1 gradient.quadrance

/-- The gradient quadrance after dividing by the square of the chosen normal scale. -/
@[expose] public def normalParameter (gradient : Vector3 Rational) : Rational :=
  gradient.quadrance / (normalScale gradient) ^ 2

/-- The signed quarter density computed solely from the ambient gradient and Hessian.

Multiplying this reading by the original frame area scale represents
the same smooth curvature density. The finite source and reference
quarter grids have a paid rational calibration error.
-/
@[expose] public def normalQuarter (grid : QuarterPeriod.Quadrature) (gradient : Vector3 Rational)
    (ambient : Matrix3 Rational) : Rational :=
  gaussian gradient ambient * normalScale gradient * grid.density (normalParameter gradient)

/-- The ambient normal quarter reads its evaluated Gaussian scale and its normalized quadrance. -/
public theorem normalQuarter_eq (grid : QuarterPeriod.Quadrature) (gradient : Vector3 Rational)
    (ambient : Matrix3 Rational) :
    let scale := min 1 gradient.quadrance
    normalQuarter grid gradient ambient =
      (gaussian gradient ambient * scale) * grid.density (gradient.quadrance / scale ^ 2) :=
  (rfl)

/-- The checked transversal derivative supplies a positive normal quadrance. -/
private theorem normalQuadrance_pos (gradient transversal : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) : 0 < gradient.quadrance :=
  Vector3.Rational.quadrance_pos gradient (fun zero =>
    regular (by rw [zero]; exact Vector3.dot_zero_left transversal))

/-- Pulling back the original spatial frame multiplies its area scale by the parameter determinant magnitude. -/
public theorem frameAreaScale_map (gradient transversal first second : Vector3 Rational)
    (matrix : Matrix2 Rational) :
    frameAreaScale gradient transversal ((first.scale matrix.a).add (second.scale matrix.c))
      ((first.scale matrix.b).add (second.scale matrix.d)) =
        Fraction.abs matrix.determinant * frameAreaScale gradient transversal first second := by
  have determinant :
      Vector3.determinant ((first.scale matrix.a).add (second.scale matrix.c))
          ((first.scale matrix.b).add (second.scale matrix.d)) transversal =
        matrix.determinant * Vector3.determinant first second transversal := by
    dsimp only [Vector3.determinant, Vector3.scale, Vector3.add, Matrix2.determinant]
    ring1
  unfold frameAreaScale
  rw [determinant]
  have factor :
      matrix.determinant * Vector3.determinant first second transversal / gradient.dot transversal =
        matrix.determinant * (Vector3.determinant first second transversal / gradient.dot transversal) := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [factor, abs_mul_direct]

/-- The original corrected tangents and gradient determine the exact frame area scale.

The signed cross product is parallel to the original gradient. Pairing
with that gradient removes the need to choose a coordinate projection.
-/
public theorem frameAreaScale_eq_correctedCross (gradient transversal first second : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) :
    let cross := (tangent gradient transversal first).cross (tangent gradient transversal second)
    frameAreaScale gradient transversal first second =
      Fraction.abs (cross.dot gradient) / gradient.quadrance := by
  intro cross
  have positive := normalQuadrance_pos gradient transversal regular
  have signed : cross =
      gradient.scale (Vector3.determinant first second transversal / gradient.dot transversal) := by
    dsimp only [cross]
    rw [cross_tangents _ _ _ _ regular, Vector3.dot_comm transversal, Vector3.scalar_triple_product]
  rw [signed, Vector3.dot_scale_left]
  change frameAreaScale gradient transversal first second =
    Fraction.abs ((Vector3.determinant first second transversal / gradient.dot transversal) * gradient.quadrance) /
        gradient.quadrance
  rw [abs_mul_direct, abs_of_nonnegative positive.le, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.mul_assoc, Fraction.Field.mul_inv_cancel _ positive.ne', _root_.mul_one]
  rfl

/-- The quadrance-selected reference scale is positive whenever the original gradient is nonzero. -/
private theorem normalScale_pos (gradient : Vector3 Rational) (regular : 0 < gradient.quadrance) :
    0 < normalScale gradient :=
  Basic.lt_min (by decide +kernel) regular

/-- The reference quadrance is at least one, as required by the original scaling estimate. -/
private theorem normalParameter_one_le (gradient : Vector3 Rational) (regular : 0 < gradient.quadrance) :
    1 ≤ normalParameter gradient := by
  let m := normalScale gradient
  have positive := normalScale_pos gradient regular
  have upper : m ≤ 1 := Basic.min_le_left _ _
  have quadrance : m ≤ gradient.quadrance := Basic.min_le_right _ _
  unfold normalParameter
  apply (Field.le_div_iff_pos (Arithmetic.pow_pos_direct positive 2)).mpr
  rw [Fraction.Field.one_mul]
  calc
    m ^ 2 = m * m := by ring1
    _ ≤ 1 * m := Arithmetic.mul_le_mul_of_nonneg_right_direct upper positive.le
    _ = m := Fraction.Field.one_mul _
    _ ≤ gradient.quadrance := quadrance

/-- The actual metric determinant is a rational square multiple of the reference quadrance. -/
private theorem gram_eq_scaled_normal (gradient transversal first second : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) :
    (gram gradient transversal first second).determinant =
      (frameAreaScale gradient transversal first second * normalScale gradient) ^ 2 * normalParameter gradient := by
  let ratio := Vector3.determinant first second transversal / gradient.dot transversal
  let m := normalScale gradient
  have nonzero : m ^ 2 ≠ 0 :=
    Fraction.Field.pow_ne_zero_direct _ (normalScale_pos gradient (normalQuadrance_pos _ _ regular)).ne' 2
  rw [gram_determinant _ _ _ _ regular]
  change ratio ^ 2 * gradient.quadrance = (Fraction.abs ratio * m) ^ 2 * (gradient.quadrance / m ^ 2)
  rw [Fraction.Field.mul_pow_direct, abs_sq_direct]
  calc
    _ = ratio ^ 2 * ((gradient.quadrance / m ^ 2) * m ^ 2) := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
    _ = _ := by ring1

/-- The original tagged curvature fold factors through its actual metric determinant. -/
public theorem frameQuarter_eq (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational)
    (frame : Vector3.determinant first second transversal ≠ 0) :
    Cell.taggedReading grid.cells (periodDensity gradient transversal first second ambient) =
      gaussian gradient ambient * grid.density (gram gradient transversal first second).determinant := by
  let d := (gram gradient transversal first second).determinant
  let term := fun cell : Cell => cell.signedLength * QuarterPeriod.densityKernel d cell.start
  let value := gaussian gradient ambient
  calc
    _ = (grid.cells.map (fun cell => term cell * value)).sum := by
      unfold Cell.taggedReading
      exact sum_congr _ _ grid.cells (fun cell _ => by
        rw [periodDensity_chart _ _ _ _ _ _ frame, chart_form]
        dsimp only [term, value, d]
        ring1)
    _ = Cell.taggedReading grid.cells (QuarterPeriod.densityKernel d) * value := sum_mul_right _ _ _
    _ = _ := by rw [← grid.density_eq_tagged]; exact Fraction.Field.mul_comm _ _

/-- Evaluate the scaled auxiliary clock defect at the two original determinants.

The original frame volume and normal share the exact rational scaling
identity. The signed correction multiplies the Gaussian and area factors by the
defect of those two evaluated unweighted clock readings.
-/
public def evaluatedNormalQuarterDefect (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational)
    (regular : gradient.dot transversal ≠ 0) (frame : Vector3.determinant first second transversal ≠ 0) :
    {defect : Rational // Cell.taggedReading grid.cells (periodDensity gradient transversal first second ambient) -
        frameAreaScale gradient transversal first second * normalQuarter grid gradient ambient = defect} := by
  let source := (gram gradient transversal first second).determinant
  let normal := normalParameter gradient
  let area := frameAreaScale gradient transversal first second
  let scale := area * normalScale gradient
  let gaussianScale := gaussian gradient ambient * scale * normal
  let residual := scale * grid.readFast source - grid.readFast normal
  refine ⟨gaussianScale * residual, ?_⟩
  rw [frameQuarter_eq _ _ _ _ _ _ frame]
  have scaling : source = scale ^ 2 * normal := gram_eq_scaled_normal gradient transversal first second regular
  have difference : gaussian gradient ambient * grid.density source -
        area * normalQuarter grid gradient ambient = gaussianScale * residual := by
    change gaussian gradient ambient * (source * grid.read source) -
        area * (gaussian gradient ambient * normalScale gradient * (normal * grid.read normal)) = _
    conv => lhs; lhs; rhs; lhs; rw [scaling]
    dsimp only [gaussianScale, residual, scale]
    rw [grid.readFast_eq source, grid.readFast_eq normal]
    ring1
  exact difference

/-- The absolute evaluated clock defect bounds the original finite frame-to-normal change. -/
public def evaluatedNormalQuarterAllowance (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational)
    (regular : gradient.dot transversal ≠ 0) (frame : Vector3.determinant first second transversal ≠ 0) :
    {fee : Rational // Fraction.abs (Cell.taggedReading grid.cells
      (periodDensity gradient transversal first second ambient) -
        frameAreaScale gradient transversal first second * normalQuarter grid gradient ambient) ≤ fee} :=
  let signed := evaluatedNormalQuarterDefect grid gradient transversal first second ambient regular frame
  ⟨Fraction.abs signed.val, (congrArg Fraction.abs signed.property).le⟩

/-- The exact positive hull payable by the reference and original finite quarter readings. -/
private def comparisonBand (source target : Rational) : Bounds :=
  hull (constant 1) (hull (constant source) (constant target))

/-- Compute the original frame's finite calibration fee without a supplied separation bound. -/
public def normalQuarterAllowance (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational) : Rational :=
  let source := (gram gradient transversal first second).determinant
  let target := normalParameter gradient
  let scale := frameAreaScale gradient transversal first second * normalScale gradient
  let domain := comparisonBand source target
  Fraction.abs (gaussian gradient ambient * scale * target) *
    (4 * ((1 / 2 : Rational) ^ grid.depth * QuarterPeriod.Quadrature.squareScale domain domain.lower))

/-- The retained original metric-grid reading agrees with its ambient reference up to the computed calibration fee.

A nonzero transversal derivative and nonzero original chart volume
supply the positive lower endpoint. The same dyadic period grid is read
at both actual determinant arguments.
-/
public theorem frameQuarter_sub_normalQuarter_le (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational)
    (regular : gradient.dot transversal ≠ 0) (frame : Vector3.determinant first second transversal ≠ 0) :
    Fraction.abs (Cell.taggedReading grid.cells (periodDensity gradient transversal first second ambient) -
      frameAreaScale gradient transversal first second * normalQuarter grid gradient ambient) ≤
      normalQuarterAllowance grid gradient transversal first second ambient := by
  let source := (gram gradient transversal first second).determinant
  let target := normalParameter gradient
  let area := frameAreaScale gradient transversal first second
  let m := normalScale gradient
  let scale := area * m
  let domain := comparisonBand source target
  let value := gaussian gradient ambient
  have unitPositive : (0 : Rational) < 1 := by decide +kernel
  have sourcePositive : 0 < source := (gram_positive gradient transversal first second frame).2
  have targetOne : 1 ≤ target := normalParameter_one_le gradient (normalQuadrance_pos _ _ regular)
  have positive : 0 < domain.lower :=
    Basic.lt_min unitPositive (Basic.lt_min sourcePositive (unitPositive.trans_le targetOne))
  have unit : domain.Contains 1 := hull_contains_left _ _ ⟨le_rfl, le_rfl⟩
  have sourceIn : domain.Contains source := hull_contains_right _ _ (hull_contains_left _ _ ⟨le_rfl, le_rfl⟩)
  have targetIn : domain.Contains target := hull_contains_right _ _ (hull_contains_right _ _ ⟨le_rfl, le_rfl⟩)
  have nonnegative : 0 ≤ scale :=
    Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _)
      (normalScale_pos gradient (normalQuadrance_pos _ _ regular)).le
  have scaling : source = scale ^ 2 * target := gram_eq_scaled_normal gradient transversal first second regular
  rw [frameQuarter_eq _ _ _ _ _ _ frame]
  have split : value * grid.density source - area * normalQuarter grid gradient ambient =
      (value * scale * target) * (scale * grid.read source - grid.read target) := by
    unfold normalQuarter
    change value * (source * grid.read source) - area * (value * m * (target * grid.read target)) = _
    rw [scaling]
    dsimp only [scale]
    ring1
  change Fraction.abs (value * grid.density source - area * normalQuarter grid gradient ambient) ≤ _
  rw [split, abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (grid.scaled_read_error domain positive unit sourceIn targetIn targetOne nonnegative scaling)
    (Arithmetic.abs_nonneg_direct _)

end Purelib.Geometry.Surfaces.Implicit.Transversal
