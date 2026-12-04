module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Rational coordinate form of the original normal area -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_mul_direct abs_sub_comm_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The affine ratios of the original normal in its third-coordinate chart. -/
public def projectiveCoordinates (normal : Vector3 Rational) : Point Rational :=
  ⟨normal.t / normal.s, normal.r / normal.s⟩

/-- Read both exact coordinates of the original projective normal. -/
public theorem projectiveCoordinates_eq (normal : Vector3 Rational) :
    projectiveCoordinates normal = ⟨normal.t / normal.s, normal.r / normal.s⟩ := (rfl)

/-- The original quotient's differential along one supplied variation of its normal. -/
public def projectiveVelocity (normal variation : Vector3 Rational) : Point Rational :=
  let point := projectiveCoordinates normal
  ⟨(variation.t - point.x * variation.s) / normal.s, (variation.r - point.y * variation.s) / normal.s⟩

/-- One original affine quotient secant, cleared by its two actual nonzero pivots. -/
private theorem quotient_secant_mul (first last firstPivot lastPivot : Rational)
    (firstRegular : firstPivot ≠ 0) (lastRegular : lastPivot ≠ 0) :
    (last / lastPivot - first / firstPivot) * lastPivot =
      (((last - first) - (first / firstPivot) * (lastPivot - firstPivot)) / firstPivot) * firstPivot := by
  rw [show (last / lastPivot - first / firstPivot) * lastPivot =
      (last / lastPivot) * lastPivot - (first / firstPivot) * lastPivot by ring1,
    Fraction.Field.div_mul_cancel_of_ne _ _ lastRegular, Fraction.Field.div_mul_cancel_of_ne _ _ firstRegular]
  calc
    _ = (last - (first / firstPivot) * firstPivot) -
        (first / firstPivot) * (lastPivot - firstPivot) := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ firstRegular]

/-- The actual ratio displacement is its derivative step times the original pivot ratio. -/
public theorem projectiveCoordinates_secant_mul (first last : Vector3 Rational)
    (firstRegular : first.s ≠ 0) (lastRegular : last.s ≠ 0) :
    let a := projectiveCoordinates first
    let b := projectiveCoordinates last
    let velocity := projectiveVelocity first (last.sub first)
    (b.x - a.x) * last.s = velocity.x * first.s ∧
      (b.y - a.y) * last.s = velocity.y * first.s :=
  ⟨quotient_secant_mul _ _ _ _ firstRegular lastRegular,
    quotient_secant_mul _ _ _ _ firstRegular lastRegular⟩

/-- Clearing the target pivot pays a quotient derivative error by the original pivot gap. -/
private theorem pivot_paid {actual velocity first last floor : Rational}
    (positive : 0 < floor) (below : floor ≤ Fraction.abs last)
    (step : actual * last = velocity * first) :
    Fraction.abs (actual - velocity) ≤ Fraction.abs (last - first) * Fraction.abs velocity / floor := by
  have identity : (actual - velocity) * last = (first - last) * velocity := by
    calc
      _ = actual * last - velocity * last := by ring1
      _ = _ := by rw [step]; ring1
  have same := congrArg Fraction.abs identity
  rw [abs_mul_direct, abs_mul_direct, abs_sub_comm_direct first last] at same
  apply (Field.le_div_iff_pos positive).mpr
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct below (Arithmetic.abs_nonneg_direct _)).trans_eq same

/-- A retained nonzero target pivot floor bounds each coordinate's linearization error. -/
public theorem projectiveCoordinates_remainder_le (first last : Vector3 Rational)
    (firstRegular : first.s ≠ 0) (lastRegular : last.s ≠ 0) {floor : Rational}
    (positive : 0 < floor) (below : floor ≤ Fraction.abs last.s) :
    let a := projectiveCoordinates first
    let b := projectiveCoordinates last
    let velocity := projectiveVelocity first (last.sub first)
    Fraction.abs (b.x - a.x - velocity.x) ≤
      Fraction.abs (last.s - first.s) * Fraction.abs velocity.x / floor ∧
    Fraction.abs (b.y - a.y - velocity.y) ≤
      Fraction.abs (last.s - first.s) * Fraction.abs velocity.y / floor := by
  have secants := projectiveCoordinates_secant_mul first last firstRegular lastRegular
  exact ⟨pivot_paid positive below secants.1, pivot_paid positive below secants.2⟩

/-- The signed two-dimensional determinant of the two actual quotient variations. -/
public def projectiveDeterminant (normal first second : Vector3 Rational) : Rational :=
  let a := projectiveVelocity normal first
  let b := projectiveVelocity normal second
  (⟨a.x, b.x, a.y, b.y⟩ : Matrix Rational).determinant

/-- Clearing the third-coordinate cube recovers the exact original homogeneous area numerator. -/
public theorem projectiveDeterminant_mul_cube (normal first second : Vector3 Rational) (regular : normal.s ≠ 0) :
    projectiveDeterminant normal first second * normal.s ^ 3 = areaNumerator normal first second := by
  let p := normal.s
  let q := projectiveCoordinates normal
  let a := first.t - q.x * first.s
  let b := second.t - q.x * second.s
  let c := first.r - q.y * first.s
  let d := second.r - q.y * second.s
  have horizontal : q.x * p = normal.t := Fraction.Field.div_mul_cancel_of_ne _ _ regular
  have vertical : q.y * p = normal.r := Fraction.Field.div_mul_cancel_of_ne _ _ regular
  change (a / p * (d / p) - b / p * (c / p)) * p ^ 3 = areaNumerator normal first second
  calc
    _ = (((a / p) * p) * ((d / p) * p) - ((b / p) * p) * ((c / p) * p)) * p := by ring1
    _ = (a * d - b * c) * p := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ regular, Fraction.Field.div_mul_cancel_of_ne _ _ regular,
        Fraction.Field.div_mul_cancel_of_ne _ _ regular, Fraction.Field.div_mul_cancel_of_ne _ _ regular]
    _ = _ := by
      rw [areaNumerator_eq]
      unfold Vector3.determinant
      rw [← horizontal, ← vertical]
      dsimp only [a, b, c, d, p]
      ring1

/-- The original two chart directions differentiate the gradient through its Hessian, then read its normal ratios. -/
public def projectiveJacobian (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) : Rational :=
  projectiveDeterminant gradient (ambient.rowMul (Transversal.tangent gradient transversal first))
    (ambient.rowMul (Transversal.tangent gradient transversal second))

/-- The exact projective Jacobian reads the same original implicit Gauss-map determinant. -/
public theorem projectiveJacobian_mul_cube (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (regular : gradient.s ≠ 0) :
    projectiveJacobian gradient transversal first second ambient * gradient.s ^ 3 =
      transversalNumerator gradient transversal first second ambient := by
  rw [transversalNumerator_def]
  exact projectiveDeterminant_mul_cube _ _ _ regular

/-- The ordinary spatial graph uses the same third-coordinate clock as the projective normal chart. -/
public def projectiveGraphJacobian (gradient : Vector3 Rational) (ambient : Matrix3 Rational) : Rational :=
  projectiveJacobian gradient ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ambient

/-- The fourth power of the dependent derivative converts the quotient Jacobian to the signed Gaussian cofactor. -/
public theorem projectiveGraphJacobian_mul_four (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (regular : gradient.s ≠ 0) :
    projectiveGraphJacobian gradient ambient * gradient.s ^ 4 = Graph.pairing ambient.adjugate gradient gradient := by
  let axis : Vector3 Rational := ⟨0, 0, 1⟩
  let x : Vector3 Rational := ⟨1, 0, 0⟩
  let y : Vector3 Rational := ⟨0, 1, 0⟩
  have pivot : gradient.dot axis = gradient.s := by dsimp only [axis, Vector3.dot]; ring1
  have volume : Vector3.determinant x y axis = 1 := by decide +kernel
  have regularClock : gradient.dot axis ≠ 0 := pivot.trans_ne regular
  have numerator := transversalNumerator_eq gradient axis x y ambient regularClock
  rw [volume, pivot] at numerator
  calc
    _ = (projectiveJacobian gradient axis x y ambient * gradient.s ^ 3) * gradient.s := by
      unfold projectiveGraphJacobian
      ring1
    _ = _ := by
      rw [projectiveJacobian_mul_cube _ _ _ _ _ regular, numerator, mul_assoc,
        Fraction.Field.div_mul_cancel_of_ne _ _ regular, Fraction.Field.mul_one_direct]

/-- The quadrance of the normalized representative `(u,v,1)` of a projective chart direction. -/
public def projectiveQuadrance (point : Point Rational) : Rational := 1 + point.x ^ 2 + point.y ^ 2

/-- The exact projective quadrance is one plus the two original coordinate squares. -/
public theorem projectiveQuadrance_eq (point : Point Rational) :
    projectiveQuadrance point = 1 + point.x ^ 2 + point.y ^ 2 := (rfl)

/-- Every projective chart point has the same positive lower quadrance floor. -/
public theorem one_le_projectiveQuadrance (point : Point Rational) : 1 ≤ projectiveQuadrance point :=
  (show (1 : Rational) = 1 + 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))
      (Arithmetic.sq_nonneg_direct _))

/-- Projective target coordinates have the same quadrance as the original graph's determinant. -/
public theorem graphGram_eq_projectiveQuadrance (gradient : Vector3 Rational) :
    (Graph.gram (Graph.slope gradient)).determinant = projectiveQuadrance (projectiveCoordinates gradient) := by
  rw [Graph.gram_determinant]
  unfold Graph.slope projectiveCoordinates projectiveQuadrance
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Lift a projective coordinate direction to the original unit sphere's tangent plane. -/
public def sphericalVariation (unitNormal : Vector3 Rational) (direction : Point Rational) : Vector3 Rational :=
  let flat : Vector3 Rational := ⟨direction.x, direction.y, 0⟩
  (flat.sub (unitNormal.scale (unitNormal.dot flat))).scale unitNormal.s

/-- The projected coordinate variation is tangent at a unit representative of the original ray. -/
public theorem sphericalVariation_tangent (unitNormal : Vector3 Rational) (direction : Point Rational)
    (unit : unitNormal.quadrance = 1) : unitNormal.dot (sphericalVariation unitNormal direction) = 0 := by
  let flat : Vector3 Rational := ⟨direction.x, direction.y, 0⟩
  change unitNormal.dot ((flat.sub (unitNormal.scale (unitNormal.dot flat))).scale unitNormal.s) = 0
  calc
    _ = unitNormal.s * (unitNormal.dot flat - unitNormal.dot flat * unitNormal.quadrance) := by
      dsimp only [Vector3.dot, Vector3.quadrance, Vector3.scale, Vector3.sub]
      ring1
    _ = _ := by rw [unit]; ring1

/-- The spherical tangent lift has the supplied exact projective coordinate variation. -/
public theorem projectiveVelocity_sphericalVariation (unitNormal : Vector3 Rational) (direction : Point Rational)
    (regular : unitNormal.s ≠ 0) : projectiveVelocity unitNormal (sphericalVariation unitNormal direction) =
      direction := by
  let p := unitNormal.s
  let q := projectiveCoordinates unitNormal
  let flat : Vector3 Rational := ⟨direction.x, direction.y, 0⟩
  let pairing := unitNormal.dot flat
  let lifted := sphericalVariation unitNormal direction
  have scalar (coordinate ratio direction : Rational) (ratioRead : ratio * p = coordinate) :
      ((p * (direction - pairing * coordinate)) - ratio * (p * (0 - pairing * p))) / p = direction := by
    apply Fraction.Field.mul_right_cancel_of_ne regular
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ regular, ← ratioRead]
    ring1
  apply Point.ext
  · change (lifted.t - q.x * lifted.s) / p = direction.x
    exact scalar _ _ _ (Fraction.Field.div_mul_cancel_of_ne _ _ regular)
  · change (lifted.r - q.y * lifted.s) / p = direction.y
    exact scalar _ _ _ (Fraction.Field.div_mul_cancel_of_ne _ _ regular)

/-- The two projected coordinate variations use the exact oriented sphere area numerator. -/
public theorem sphericalAreaNumerator_eq (unitNormal : Vector3 Rational) :
    areaNumerator unitNormal (sphericalVariation unitNormal ⟨1, 0⟩) (sphericalVariation unitNormal ⟨0, 1⟩) =
      unitNormal.s ^ 3 := by
  let x : Vector3 Rational := ⟨unitNormal.s, 0, 0⟩
  let y : Vector3 Rational := ⟨0, unitNormal.s, 0⟩
  have first : sphericalVariation unitNormal ⟨1, 0⟩ =
      x.add (unitNormal.scale (-(unitNormal.s * unitNormal.t))) := by
    apply Vector3.ext <;> dsimp only [sphericalVariation, x, Vector3.dot, Vector3.add, Vector3.scale, Vector3.sub] <;>
      ring1
  have second : sphericalVariation unitNormal ⟨0, 1⟩ =
      y.add (unitNormal.scale (-(unitNormal.s * unitNormal.r))) := by
    apply Vector3.ext <;> dsimp only [sphericalVariation, y, Vector3.dot, Vector3.add, Vector3.scale, Vector3.sub] <;>
      ring1
  rw [first, second, areaNumerator_add_radial, areaNumerator_eq]
  dsimp only [Vector3.determinant, x, y]
  ring1

/-- The squared sphere-area coefficient is the reciprocal of the original projective quadrance cube. -/
public theorem sphericalAreaNumerator_sq_mul_quadrance (unitNormal : Vector3 Rational)
    (unit : unitNormal.quadrance = 1) (regular : unitNormal.s ≠ 0) :
    (areaNumerator unitNormal (sphericalVariation unitNormal ⟨1, 0⟩)
      (sphericalVariation unitNormal ⟨0, 1⟩)) ^ 2 *
      (projectiveQuadrance (projectiveCoordinates unitNormal)) ^ 3 = 1 := by
  have normalized := gradient_quadrance_eq unitNormal regular
  rw [unit, graphGram_eq_projectiveQuadrance] at normalized
  rw [sphericalAreaNumerator_eq]
  calc
    _ = (unitNormal.s ^ 2 * projectiveQuadrance (projectiveCoordinates unitNormal)) ^ 3 := by ring1
    _ = 1 := by rw [← normalized]; decide +kernel

/-- The positive rational target area slice in the same retained quarter-period units.

The denominator retains the projective quadrance and the original
quarter norm for that quadrance at the supplied auxiliary time.
-/
public def projectiveAreaSlice (point : Point Rational) (time : Rational) : Rational :=
  1 / (projectiveQuadrance point * QuarterPeriod.norm (projectiveQuadrance point) time)

/-- Read the rational area slice with its original projective norm denominator. -/
public theorem projectiveAreaSlice_eq_denominator (point : Point Rational) (time : Rational) :
    projectiveAreaSlice point time =
      1 / (projectiveQuadrance point * QuarterPeriod.norm (projectiveQuadrance point) time) := (rfl)

/-- The projective area slice is the original unweighted period kernel divided by the same quadrance. -/
public theorem projectiveAreaSlice_eq_kernel (point : Point Rational) (time : Rational) :
    projectiveAreaSlice point time = QuarterPeriod.kernel (projectiveQuadrance point) time /
      projectiveQuadrance point := by
  let q := projectiveQuadrance point
  let h := QuarterPeriod.norm q time
  change 1 / (q * h) = h⁻¹ / q
  calc
    _ = (1 / h) * (1 / q) := by
      rw [Fraction.Field.div_mul_div_direct, Fraction.Field.mul_one_direct, Fraction.Field.mul_comm h q]
    _ = _ := by
      rw [Fraction.Field.div_eq_mul_inv_direct 1 h, Fraction.Field.div_eq_mul_inv_direct 1 q,
        Fraction.Field.div_eq_mul_inv_direct h⁻¹ q, Fraction.Field.one_mul, Fraction.Field.one_mul]

/-- The coordinate-form area denominator has the uniform rational floor one half. -/
public theorem half_le_projectiveDenominator (point : Point Rational) (time : Rational) :
    1 / 2 ≤ projectiveQuadrance point * QuarterPeriod.norm (projectiveQuadrance point) time := by
  have area := one_le_projectiveQuadrance point
  have positiveOne : (0 : Rational) < 1 := by decide +kernel
  have normal := QuarterPeriod.floor_le_norm positiveOne.le le_rfl area time
  have normPositive := (by decide +kernel : (0 : Rational) < 1 / 2).trans_le normal
  exact normal.trans ((show _ = 1 * QuarterPeriod.norm (projectiveQuadrance point) time from
    (Fraction.Field.one_mul _).symm).trans_le (Arithmetic.mul_le_mul_of_nonneg_right_direct area normPositive.le))

/-- The target projective area is positive and uniformly bounded at every rational auxiliary tag. -/
public theorem projectiveAreaSlice_bounds (point : Point Rational) (time : Rational) :
    0 < projectiveAreaSlice point time ∧ projectiveAreaSlice point time ≤ 2 := by
  have floor := half_le_projectiveDenominator point time
  have positive := (by decide +kernel : (0 : Rational) < 1 / 2).trans_le floor
  refine ⟨Field.div_pos_direct (by decide +kernel) positive, ?_⟩
  apply (Field.div_le_iff_pos positive).mpr
  exact (show (1 : Rational) = 2 * (1 / 2) by decide +kernel).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct floor (by decide +kernel))

/-- The original Gaussian scalar is the projective Jacobian divided by its squared target quadrance. -/
public theorem gaussian_eq_projectiveJacobian (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (regular : gradient.s ≠ 0) :
    gaussian gradient ambient = projectiveGraphJacobian gradient ambient /
      projectiveQuadrance (projectiveCoordinates gradient) ^ 2 := by
  let q := projectiveQuadrance (projectiveCoordinates gradient)
  let p := gradient.s
  let j := projectiveGraphJacobian gradient ambient
  have qPos : 0 < q := (by decide +kernel : (0 : Rational) < 1).trans_le (one_le_projectiveQuadrance _)
  have quadrance : gradient.quadrance = p ^ 2 * q := by
    rw [gradient_quadrance_eq gradient regular, graphGram_eq_projectiveQuadrance]
  rw [gaussian_eq_adjugate, ← projectiveGraphJacobian_mul_four gradient ambient regular, quadrance]
  apply Fraction.Field.div_eq_div_of_cross_mul
    (Fraction.Field.pow_ne_zero_direct _ (Arithmetic.mul_pos_direct
      (Arithmetic.exact_rational_sq_pos regular) qPos).ne' 2)
    (Fraction.Field.pow_ne_zero_direct _ qPos.ne' 2)
  change (j * p ^ 4) * q ^ 2 = j * (p ^ 2 * q) ^ 2
  ring1

/-- The original graph density is the positive projective area slice times the signed quotient Jacobian. -/
public theorem graphPeriodDensity_eq_projective (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (time : Rational) (regular : gradient.s ≠ 0) :
    Implicit.periodDensity gradient ambient time =
      projectiveGraphJacobian gradient ambient * projectiveAreaSlice (projectiveCoordinates gradient) time := by
  let q := projectiveQuadrance (projectiveCoordinates gradient)
  let j := projectiveGraphJacobian gradient ambient
  let kernel := QuarterPeriod.kernel q time
  have pos : 0 < q := (by decide +kernel : (0 : Rational) < 1).trans_le (one_le_projectiveQuadrance _)
  rw [Implicit.periodDensity_eq, gaussian_eq_projectiveJacobian _ _ regular, graphGram_eq_projectiveQuadrance,
    projectiveAreaSlice_eq_kernel]
  change j / q ^ 2 * (q * kernel) = j * (kernel / q)
  have cross : ((j / q ^ 2) * q) * q = j := by
    rw [show ((j / q ^ 2) * q) * q = (j / q ^ 2) * q ^ 2 by ring1,
      Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.pow_ne_zero_direct q pos.ne' 2)]
  have cancel := Fraction.Field.mul_right_cancel_of_ne pos.ne'
    (cross.trans (Fraction.Field.div_mul_cancel_of_ne j q pos.ne').symm)
  rw [show j / q ^ 2 * (q * kernel) = ((j / q ^ 2) * q) * kernel by ring1, cancel,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The retained target area reads its same quarter tags without changing any sampling weights. -/
public theorem projectiveAreaReading_eq (grid : QuarterPeriod.Quadrature) (point : Point Rational) :
    Cell.taggedReading grid.cells (projectiveAreaSlice point) =
      grid.read (projectiveQuadrance point) / projectiveQuadrance point :=
  (Cell.taggedReading_congr _ (fun cell _ => projectiveAreaSlice_eq_kernel point cell.start)).trans
    (Cell.taggedReading_div _ _ _)

/-- Fold the exact coordinate-form identity on the same original auxiliary tags. -/
public theorem graphPeriodReading_eq_projective (grid : QuarterPeriod.Quadrature) (gradient : Vector3 Rational)
    (ambient : Matrix3 Rational) (regular : gradient.s ≠ 0) :
    Cell.taggedReading grid.cells (Implicit.periodDensity gradient ambient) =
      Cell.taggedReading grid.cells (fun time =>
        projectiveGraphJacobian gradient ambient * projectiveAreaSlice (projectiveCoordinates gradient) time) :=
  Cell.taggedReading_congr _ (fun cell _ => graphPeriodDensity_eq_projective gradient ambient cell.start regular)

end Purelib.Geometry.Surfaces.Implicit.GaussMap
