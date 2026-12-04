module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetOmission
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordQuarterFold
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Tactic.Ring

/-! # Near-fold weight on the same omitted original target atoms -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open FaceLift.CurvatureObservation (ProjectiveImage coordinateMotion cofactorRange)
open GaussMap (projectiveQuarterArea_bounds)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (absoluteAreaSum)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth vertexDepth : Nat}
  {rows : List (ProjectedRow original cornerDepth)} {target : Box} {depth : Nat}
  {samples : AtlasVertices original vertexDepth}

namespace ProjectedRow

/-- Evaluate the near-fold budget using the supplied width of the original cofactor enclosure. -/
public def nearFoldAllowanceAtWidth (row : ProjectedRow original cornerDepth)
    (image : ProjectiveImage (original.faces.get row.face).2 row.row row.column) (width : Rational) : Rational :=
  2 * (4 * (width / image.pivotFloor ^ 4) * coordinateMotion (original.faces.get row.face).1 spatialDepth ^ 2 +
    row.source.allowance image / 2) / quarter.fullTurnDenominator

/-- The actual near-fold budget of this original row's full-turn projected mass. -/
public def nearFoldMassAllowance (row : ProjectedRow original cornerDepth)
    (image : ProjectiveImage (original.faces.get row.face).2 row.row row.column) : Rational :=
  row.nearFoldAllowanceAtWidth image (((original.faces.get row.face).2.cofactorRange row.row row.column).width)

/-- The original near-fold budget reads the width of the same original interval. -/
public theorem nearFoldMassAllowance_eq (row : ProjectedRow original cornerDepth)
    (image : ProjectiveImage (original.faces.get row.face).2 row.row row.column) :
    row.nearFoldMassAllowance image =
      row.nearFoldAllowanceAtWidth image (((original.faces.get row.face).2.cofactorRange row.row row.column).width) :=
  (rfl)

/-- The geometric part of the original near-fold payment has cubic coordinate motion.

The cofactor polynomial's checked width coefficient uses a radius that
contains every original cofactor interval. The original chord error is
retained as its own term, including the residuals at the finite samples.
-/
public theorem nearFoldMassAllowance_le_cubic (row : ProjectedRow original cornerDepth)
    (image : ProjectiveImage (original.faces.get row.face).2 row.row row.column)
    (positive : 0 < image.pivotFloor) {radius : Rational}
    (magnitudes : ∀ axis, ((original.faces.get row.face).2.cofactorMotionInterval
      row.row row.column axis).magnitude ≤ radius) :
    row.nearFoldMassAllowance image ≤
      ((16 * (PolynomialJet.cofactorPolynomial equation).widthCoefficient radius / image.pivotFloor ^ 4) *
        coordinateMotion (original.faces.get row.face).1 spatialDepth ^ 3 + row.source.allowance image) /
      quarter.fullTurnDenominator := by
  let gain := image.pivotFloor ^ 4
  let motion := coordinateMotion (original.faces.get row.face).1 spatialDepth
  let coefficient := (PolynomialJet.cofactorPolynomial equation).widthCoefficient radius
  let error := row.source.allowance image
  let denominator := quarter.fullTurnDenominator
  have nonzero : 0 < gain := Arithmetic.pow_pos_direct positive 4
  have normalized : 0 < denominator :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le quarter.four_le_fullTurnDenominator
  have width := (original.faces.get row.face).2.cofactorRange_width_le row.row row.column magnitudes
  have divided := Field.divide_mono width nonzero
  have multiples := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct divided (by decide +kernel : (0 : Rational) ≤ 4))
    (Arithmetic.sq_nonneg_direct motion)
  have added := Arithmetic.add_le_add_direct multiples (Basic.le_refl (error / 2))
  have paid := Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct added (by decide +kernel : (0 : Rational) ≤ 2)) normalized
  refine paid.trans_eq ?_
  change 2 * (4 * ((coefficient * (2 * motion)) / gain) * motion ^ 2 + error / 2) / denominator =
    ((16 * coefficient / gain) * motion ^ 3 + error) / denominator
  rw [Fraction.Field.div_eq_mul_inv_direct (2 * _) denominator,
    Fraction.Field.div_eq_mul_inv_direct (_ + error) denominator]
  apply congrArg (· * denominator⁻¹)
  calc
    _ = (16 * coefficient / gain) * motion ^ 3 + (error / 2) * 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct (coefficient * _) gain,
        Fraction.Field.div_eq_mul_inv_direct (16 * coefficient) gain]
      ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne error 2 (by decide +kernel)]

end ProjectedRow

namespace AtlasClipping

/-- The actual original row reading restricted to omitted target atoms of its selected chart. -/
public def omittedRowTerm (bank : AtlasClipping rows target depth)
    (inverse : InverseAtlas samples depth target) (i : Fin rows.length) : Rational :=
  let row := rows.get i
  (sumFin (fun j => if inverse.omits row.axis j then bank.weight i j else 0)) *
    row.coefficient / quarter.fullTurnDenominator

/-- Read one original row's signed omitted clips before taking any absolute value. -/
public theorem omittedRowTerm_eq (bank : AtlasClipping rows target depth)
    (inverse : InverseAtlas samples depth target) (i : Fin rows.length) : bank.omittedRowTerm inverse i =
      (sumFin (fun j => if inverse.omits (rows.get i).axis j then bank.weight i j else 0)) *
        (rows.get i).coefficient / quarter.fullTurnDenominator :=
  (rfl)

/-- An original clip's signed area is at most its retained absolute mass before any cancellation. -/
private theorem abs_weight_le_absoluteWeight (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (j : Fin (cells (depth + 1) target).length) :
    ratAbs (bank.weight i j) ≤ bank.absoluteWeight i j := by
  rw [bank.weight_eq_sum_slots, bank.absoluteWeight_eq_sum_slots]
  exact abs_sumFin_le _

/-- The original row's absolute clipped mass is nonnegative at each original target atom. -/
private theorem absoluteWeight_nonneg (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (j : Fin (cells (depth + 1) target).length) : 0 ≤ bank.absoluteWeight i j :=
  (Arithmetic.abs_nonneg_direct _).trans (bank.abs_weight_le_absoluteWeight i j)

/-- Near-fold cofactor widths pay the actual omitted forward mass of the same original row.

The per-triangle forward error is charged before summation. Both signs
are retained across a fold, and selecting any subset of target
rectangles cannot increase the conserved clipped absolute mass.
-/
public theorem abs_omittedRowTerm_le_nearFold (bank : AtlasClipping rows target depth)
    (inverse : InverseAtlas samples depth target) (i : Fin rows.length)
    (image : ProjectiveImage (original.faces.get (rows.get i).face).2 (rows.get i).row (rows.get i).column)
    (sameAxis : image.chart.axis = (rows.get i).axis)
    (positive : 0 < image.pivotFloor) (early : spatialDepth ≤ extraDepth) (late : spatialDepth ≤ cornerDepth)
    (meetsFold : ((original.faces.get (rows.get i).face).2.cofactorRange
      (rows.get i).row (rows.get i).column).Contains 0) :
    ratAbs (bank.omittedRowTerm inverse i) ≤ (rows.get i).nearFoldMassAllowance image := by
  let row := rows.get i
  let selected (j : Fin (cells (depth + 1) target).length) :=
    if inverse.omits row.axis j then bank.weight i j else 0
  have term (j : Fin (cells (depth + 1) target).length) :
      ratAbs (selected j) ≤ bank.absoluteWeight i j := by
    unfold selected
    by_cases omitted : inverse.omits row.axis j = true
    · rw [ite_eq_left omitted]
      exact bank.abs_weight_le_absoluteWeight i j
    · rw [ite_eq_right omitted, show ratAbs (0 : Rational) = 0 by decide +kernel]
      exact bank.absoluteWeight_nonneg i j
  have supported := (abs_sumFin_le selected).trans ((sumFin_le term).trans (bank.row_absoluteWeight_le i))
  have area := row.source.absoluteArea_le_cofactorWidth image sameAxis positive early late meetsFold
  have fan := supported.trans_eq (congrArg absoluteAreaSum row.fan_eq)
  let divisor := quarter.fullTurnDenominator
  have divisorPositive : 0 < divisor := (show (0 : Rational) < 4 by decide +kernel).trans_le
    quarter.four_le_fullTurnDenominator
  have scalar : ratAbs row.coefficient ≤ 2 := by
    rw [row.coefficient_eq, row.source.projectedCoefficient_eq,
      Bounds.Abs.abs_mul_direct, row.source.abs_projectedHemisphere_eq_one, Fraction.Field.one_mul,
      Bounds.Abs.abs_of_nonnegative (projectiveQuarterArea_bounds quarter row.source.projectedTag).1]
    exact (projectiveQuarterArea_bounds quarter row.source.projectedTag).2
  have paid := Arithmetic.mul_le_mul_direct scalar (fan.trans area)
    (Arithmetic.abs_nonneg_direct _) (by decide +kernel : (0 : Rational) ≤ 2)
  have division := Field.divide_mono paid divisorPositive
  rw [← Bounds.Abs.abs_mul_direct] at division
  change ratAbs (sumFin selected * row.coefficient / divisor) ≤ _
  rw [Fraction.Field.div_eq_mul_inv_direct, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (Field.inv_pos_direct divisorPositive).le]
  rw [Fraction.Field.div_eq_mul_inv_direct] at division
  rw [Fraction.Field.mul_comm (sumFin selected) row.coefficient]
  exact division

end AtlasClipping
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
