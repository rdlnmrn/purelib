module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Quarter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Finite transverse integration of the projective target area

The original projective kernel reduces to an edge reading by a rational
primitive in the second spatial coordinate. The quarter parameter law pays
the auxiliary endpoint defect on the actual original quarter tags.
-/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative abs_sq_direct abs_sub_comm_direct)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (span Quadrature kernel kernel_pos kernel_le parameterDerivative)

/-- The fixed part of the projective quadrance along a transverse column. -/
private def transverseBase (x : Rational) : Rational := 1 + x ^ 2

/-- The fixed part of the projective quadrance is at least one. -/
private theorem one_le_transverseBase (x : Rational) : 1 ≤ transverseBase x :=
  (show (1 : Rational) = 1 + 0 by decide +kernel).le.trans
    (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))

/-- The first-order transverse primitive sampled on the exact original auxiliary quarter. -/
private def transversePrimitive (grid : Quadrature) (x y : Rational) : Rational :=
  y * grid.read (projectiveQuadrance ⟨x, y⟩) / transverseBase x

/-- The candidate derivative of the actual finite transverse primitive. -/
private def transverseDerivative (grid : Quadrature) (x y : Rational) : Rational :=
  let q := projectiveQuadrance ⟨x, y⟩
  (grid.read q + 2 * y ^ 2 * grid.parameterSlope q) / transverseBase x

/-- The displayed derivative pays the original transverse increment with a squared rational remainder. -/
private theorem transverse_remainder (grid : Quadrature) (x : Rational) {first last : Rational}
    (firstInside : span.Contains first) (lastInside : span.Contains last) :
    Fraction.abs (transversePrimitive grid x last - transversePrimitive grid x first -
      (last - first) * transverseDerivative grid x first) ≤ 44 * (last - first) ^ 2 := by
  let a := transverseBase x
  let q := projectiveQuadrance ⟨x, first⟩
  let r := projectiveQuadrance ⟨x, last⟩
  let h := last - first
  let slope := grid.parameterSlope q
  let remainder := grid.read r - grid.read q - (r - q) * slope
  have qFloor := one_le_projectiveQuadrance ⟨x, first⟩
  have rFloor := one_le_projectiveQuadrance ⟨x, last⟩
  have absSlope := grid.parameterSlope_abs_le qFloor
  have hNonneg := Arithmetic.abs_nonneg_direct h
  have delta : r - q = (last + first) * h := by
    unfold r q
    rw [projectiveQuadrance_eq, projectiveQuadrance_eq]
    dsimp only [h]
    ring1
  have nonneg := add_nonnegative lastInside.1 firstInside.1
  have sumLe : last + first ≤ 2 :=
    (Arithmetic.add_le_add_direct lastInside.2 firstInside.2).trans_eq (by decide +kernel)
  have displacement : Fraction.abs (r - q) ≤ 2 * Fraction.abs h := by
    rw [delta, abs_mul_direct, abs_of_nonnegative nonneg]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct sumLe hNonneg
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) displacement 2
  rw [abs_sq_direct, Fraction.Field.mul_pow_direct, abs_sq_direct,
    show (2 : Rational) ^ 2 = 4 by decide +kernel] at squared
  have paid := grid.read_parameter_remainder_le (lower := 1) (by decide +kernel) le_rfl qFloor rFloor
  rw [show ((1 / 2 : Rational)⁻¹) ^ 3 = 8 by decide +kernel] at paid
  have remainderPaid : Fraction.abs remainder ≤ 32 * h ^ 2 :=
    (paid.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct squared (by decide +kernel))).trans_eq (by ring1)
  have firstPaid : Fraction.abs (last * remainder) ≤ 32 * h ^ 2 := by
    rw [abs_mul_direct, abs_of_nonnegative lastInside.1]
    exact (Arithmetic.mul_le_mul_direct lastInside.2 remainderPaid (Arithmetic.abs_nonneg_direct _)
      (by decide +kernel)).trans_eq (Fraction.Field.one_mul _)
  have capNonnegative := add_nonnegative lastInside.1
    (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) firstInside.1)
  have cap : last + 2 * first ≤ 3 :=
    (Arithmetic.add_le_add_direct lastInside.2 (Arithmetic.mul_le_mul_of_nonneg_left_direct firstInside.2
      (by decide +kernel))).trans_eq (by decide +kernel)
  have secondPaid : Fraction.abs ((last + 2 * first) * h ^ 2 * slope) ≤ 12 * h ^ 2 := by
    rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative capNonnegative,
      abs_of_nonnegative (Arithmetic.sq_nonneg_direct h)]
    have term := Arithmetic.mul_le_mul_of_nonneg_right_direct cap (Arithmetic.sq_nonneg_direct h)
    exact (Arithmetic.mul_le_mul_direct term absSlope (Arithmetic.abs_nonneg_direct _)
      (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct h))).trans_eq (by ring1)
  let exactNumerator := last * remainder + (last + 2 * first) * h ^ 2 * slope
  have split : transversePrimitive grid x last - transversePrimitive grid x first -
      h * transverseDerivative grid x first = exactNumerator / a := by
    unfold transversePrimitive transverseDerivative exactNumerator remainder
    change last * grid.read r / a - first * grid.read q / a -
      h * ((grid.read q + 2 * first ^ 2 * slope) / a) =
        (last * (grid.read r - grid.read q - (r - q) * slope) + (last + 2 * first) * h ^ 2 * slope) / a
    rw [delta]
    simp only [Fraction.Field.div_eq_mul_inv_direct, h]
    ring1
  have aFloor := one_le_transverseBase x
  have aPositive := (by decide +kernel : (0 : Rational) < 1).trans_le aFloor
  have absolute : Fraction.abs (exactNumerator / a) = Fraction.abs exactNumerator / a := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      abs_mul_direct, abs_of_nonnegative (Field.inv_pos_direct aPositive).le]
  rw [split, absolute]
  have firstStep := Field.div_le_div_of_nonneg_left_direct (Arithmetic.abs_nonneg_direct exactNumerator)
    (by decide +kernel : (0 : Rational) < 1) aFloor
  have simplify : Fraction.abs exactNumerator / 1 = Fraction.abs exactNumerator := by
    rw [Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 by decide +kernel,
      Fraction.Field.mul_one_direct]
  exact (firstStep.trans_eq simplify).trans
    (((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstPaid secondPaid)).trans_eq (by ring1))

/-- The transverse derivative is the projective target area plus a rational multiple of the original period law. -/
private theorem transverseDerivative_eq (grid : Quadrature) (x y : Rational) :
    transverseDerivative grid x y = projectiveQuarterArea grid ⟨x, y⟩ +
      (y ^ 2 / (transverseBase x * projectiveQuadrance ⟨x, y⟩)) *
        (2 * projectiveQuadrance ⟨x, y⟩ * grid.parameterSlope (projectiveQuadrance ⟨x, y⟩) +
          grid.read (projectiveQuadrance ⟨x, y⟩)) := by
  let a := transverseBase x
  let q := projectiveQuadrance ⟨x, y⟩
  let p := grid.read q
  let u := grid.parameterSlope q
  let v := 2 * q * u + p
  have apos := (by decide +kernel : (0 : Rational) < 1).trans_le (one_le_transverseBase x)
  have qpos := (by decide +kernel : (0 : Rational) < 1).trans_le (one_le_projectiveQuadrance ⟨x, y⟩)
  have product := Fraction.Field.mul_ne_zero_direct apos.ne' qpos.ne'
  unfold projectiveQuarterArea
  rw [projectiveAreaReading_eq]
  change (p + 2 * y ^ 2 * u) / a = p / q + y ^ 2 / (a * q) * v
  apply Fraction.Field.mul_right_cancel_of_ne product
  have first : (p + 2 * y ^ 2 * u) / a * (a * q) = (p + 2 * y ^ 2 * u) * q := by
    rw [← Fraction.Field.mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _ apos.ne']
  have second : (p / q) * (a * q) = p * a := by
    rw [show p / q * (a * q) = (p / q * q) * a by ring1,
      Fraction.Field.div_mul_cancel_of_ne _ _ qpos.ne']
  have third : y ^ 2 / (a * q) * v * (a * q) = y ^ 2 * v := by
    rw [show y ^ 2 / (a * q) * v * (a * q) = (y ^ 2 / (a * q) * (a * q)) * v by ring1,
      Fraction.Field.div_mul_cancel_of_ne _ _ product]
  rw [show (p / q + y ^ 2 / (a * q) * v) * (a * q) =
    (p / q) * (a * q) + y ^ 2 / (a * q) * v * (a * q) by ring1, first, second, third]
  have quad : q = a + y ^ 2 := projectiveQuadrance_eq _
  unfold v
  rw [quad]
  ring1

/-- In the original positive unit square the finite derivative's period defect is uniform in both coordinates. -/
private theorem transverseDerivative_error (grid : Quadrature) {x y : Rational}
    (xInside : span.Contains x) (yInside : span.Contains y) :
    Fraction.abs (transverseDerivative grid x y - projectiveQuarterArea grid ⟨x, y⟩) ≤
      56 * (1 / 2 : Rational) ^ grid.depth := by
  let a := transverseBase x
  let q := projectiveQuadrance ⟨x, y⟩
  let error := 2 * q * grid.parameterSlope q + grid.read q
  have qFloor := one_le_projectiveQuadrance ⟨x, y⟩
  have aFloor := one_le_transverseBase x
  have xSq := (Arithmetic.pow_le_pow_direct xInside.1 xInside.2 2).trans_eq (by decide +kernel : (1 : Rational)^2 = 1)
  have ySq := (Arithmetic.pow_le_pow_direct yInside.1 yInside.2 2).trans_eq (by decide +kernel : (1 : Rational)^2 = 1)
  have qCap : q ≤ 3 := by
    unfold q
    rw [projectiveQuadrance_eq]
    exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Basic.le_refl _) xSq) ySq).trans_eq
      (by decide +kernel)
  have oneNonneg : (0 : Rational) ≤ 1 := by decide +kernel
  have bothFloor := (show (1 : Rational) = 1 * 1 by decide +kernel).le.trans
    (Arithmetic.mul_le_mul_direct aFloor qFloor oneNonneg (oneNonneg.trans aFloor))
  have bothPositive := (by decide +kernel : (0 : Rational) < 1).trans_le bothFloor
  have factorNonnegative := Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct y) bothPositive.le
  have factorLe : y ^ 2 / (a * q) ≤ 1 :=
    (Field.div_le_iff_pos bothPositive).mpr ((ySq.trans bothFloor).trans_eq (Fraction.Field.one_mul _).symm)
  have paid := grid.parameter_law_error (lower := 1) (by decide +kernel) le_rfl qFloor
  rw [show ((1 / 2 : Rational)⁻¹) ^ 2 = 4 by decide +kernel] at paid
  have scale : (4 : Rational) * (5 + 3 * q) ≤ 56 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.mul_le_mul_of_nonneg_left_direct qCap
        (by decide +kernel))) (by decide +kernel)).trans_eq (by decide +kernel)
  have errorPaid : Fraction.abs error ≤ 56 * (1 / 2 : Rational) ^ grid.depth :=
    (paid.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct scale
      (Arithmetic.pow_nonneg_direct (by decide +kernel) _))).trans_eq (by ring1)
  rw [transverseDerivative_eq]
  change Fraction.abs (projectiveQuarterArea grid ⟨x, y⟩ + y ^ 2 / (a * q) * error -
    projectiveQuarterArea grid ⟨x, y⟩) ≤ _
  rw [show projectiveQuarterArea grid ⟨x, y⟩ + y ^ 2 / (a * q) * error -
    projectiveQuarterArea grid ⟨x, y⟩ = y ^ 2 / (a * q) * error by ring1,
    abs_mul_direct, abs_of_nonnegative factorNonnegative]
  exact (Arithmetic.mul_le_mul_direct factorLe errorPaid (Arithmetic.abs_nonneg_direct _)
    (by decide +kernel)).trans_eq (Fraction.Field.one_mul _)

/-- The original edge read after transversely integrating the projective target square. -/
public def projectiveEdgeArea (quarter : Quadrature) (x : Rational) : Rational :=
  quarter.read (2 + x ^ 2) / (1 + x ^ 2)

/-- Read the original upper-edge kernel at its retained rational quadrance. -/
public theorem projectiveEdgeArea_eq (quarter : Quadrature) (x : Rational) :
    projectiveEdgeArea quarter x = quarter.read (2 + x ^ 2) / (1 + x ^ 2) := by unfold projectiveEdgeArea; rfl

/-- A column of actual projective target samples differs from its rational edge primitive by the two grid widths.

The spatial grid supplies the original positive column tags. At each tag
the original quarter grid supplies its own auxiliary integrand. The
denominator stays positive on both original domains.
-/
public theorem projectiveColumnArea_error (spatial quarter : Quadrature) {x : Rational} (inside : span.Contains x) :
    Fraction.abs (Cell.taggedReading spatial.cells (fun y => projectiveQuarterArea quarter ⟨x, y⟩) -
      projectiveEdgeArea quarter x) ≤
      44 * (1 / 2 : Rational) ^ spatial.depth + 56 * (1 / 2 : Rational) ^ quarter.depth := by
  let primitive := transversePrimitive quarter x
  let derivative := transverseDerivative quarter x
  let read := fun y => projectiveQuarterArea quarter ⟨x, y⟩
  let space := (1 / 2 : Rational) ^ spatial.depth
  let aux := (1 / 2 : Rational) ^ quarter.depth
  have localBound (cell : Cell) (member : cell ∈ spatial.cells) :
      Fraction.abs (primitive cell.finish - primitive cell.start - cell.signedLength * derivative cell.start) ≤
        cell.signedLength * (44 * space) := by
    have ends := spatial.contained member
    have width := spatial.signedLength member
    exact (transverse_remainder quarter x ends.1 ends.2).trans_eq (by
      change 44 * cell.signedLength ^ 2 = cell.signedLength * (44 * space)
      rw [width]
      ring1)
  have walked := spatial.chain.taggedReading_sub_endpoint_le primitive derivative localBound
  have retag := spatial.chain.weightedReading_sub_le spatial.ordered
    (fun cell => derivative cell.start) (fun cell => read cell.start)
    (fun cell member => transverseDerivative_error quarter inside (spatial.contained member).1)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at walked retag
  have start : primitive 0 = 0 := by
    unfold primitive transversePrimitive
    rw [Fraction.Field.zero_mul_direct, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.zero_mul_direct]
  have finish : primitive 1 = projectiveEdgeArea quarter x := by
    unfold primitive transversePrimitive projectiveEdgeArea transverseBase
    rw [projectiveQuadrance_eq, Fraction.Field.one_mul]
    have last : 1 + x ^ 2 + (1 : Rational) ^ 2 = 2 + x ^ 2 := by ring1
    rw [last]
  change Fraction.abs (primitive 1 - primitive 0 - Cell.taggedReading spatial.cells derivative) ≤ _ at walked
  rw [start, finish, show projectiveEdgeArea quarter x - 0 = projectiveEdgeArea quarter x by ring1] at walked
  change Fraction.abs (Cell.taggedReading spatial.cells derivative - Cell.taggedReading spatial.cells read) ≤ _ at retag
  rw [abs_sub_comm_direct] at walked retag
  rw [show Cell.taggedReading spatial.cells read - projectiveEdgeArea quarter x =
    (Cell.taggedReading spatial.cells read - Cell.taggedReading spatial.cells derivative) +
      (Cell.taggedReading spatial.cells derivative - projectiveEdgeArea quarter x) by ring1]
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct retag walked)).trans_eq (by ring1)

/-- Read the original target area of the positive unit square on independent spatial and quarter grids. -/
@[expose] public def projectiveUnitSquareArea (horizontal vertical quarter : Quadrature) : Rational :=
  Cell.taggedReading horizontal.cells (fun x =>
    Cell.taggedReading vertical.cells (fun y => projectiveQuarterArea quarter ⟨x, y⟩))

/-- The full positive target square reduces to the original horizontal edge reading with a uniform allowance. -/
public theorem projectiveUnitSquareArea_edge_error (horizontal vertical quarter : Quadrature) :
    Fraction.abs (projectiveUnitSquareArea horizontal vertical quarter -
      Cell.taggedReading horizontal.cells (projectiveEdgeArea quarter)) ≤
      44 * (1 / 2 : Rational) ^ vertical.depth + 56 * (1 / 2 : Rational) ^ quarter.depth := by
  have paid := horizontal.chain.weightedReading_sub_le horizontal.ordered
    (fun cell => Cell.taggedReading vertical.cells (fun y => projectiveQuarterArea quarter ⟨cell.start, y⟩))
    (fun cell => projectiveEdgeArea quarter cell.start)
    (fun _ member => projectiveColumnArea_error vertical quarter (horizontal.contained member).1)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

end Purelib.Geometry.Surfaces.Implicit.GaussMap
