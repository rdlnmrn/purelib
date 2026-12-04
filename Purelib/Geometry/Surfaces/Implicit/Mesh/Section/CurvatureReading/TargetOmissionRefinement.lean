module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetOmissionRows
import Purelib.Approximation.Rational.Geometric.DyadicCount
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Quantitative refinement of the original admitted fold rows -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping

open FaceLift.CurvatureObservation (coordinateMotion coordinateMotion_eq_coarse_mul coordinateMotion_nonneg
  cofactorMotionInterval)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Fin.Rational (sum_constant)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Approximation.Rational
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth vertexDepth : Nat}
  {target : Box} {depth : Nat} {samples : AtlasVertices original vertexDepth}
  {attempts : ProjectionAttempts original cornerDepth} {inverse : InverseAtlas samples depth target}
  {bank : AtlasClipping attempts.rows target depth} {i : Fin attempts.rows.length}

namespace RowOmission

/-- The original geometric hypotheses apply only to rows classified as near folds. -/
public def FoldBounds (saved : RowOmission bank inverse i) (pivot radius coarse : Rational) : Prop :=
  let row := attempts.rows.get i
  let observation := (original.faces.get row.face).2
  match saved with
  | .nearFold .. => pivot ≤ (attempts.rowImage i).pivotFloor ∧
      coordinateMotion (original.faces.get row.face).1 0 ≤ coarse ∧
      ∀ axis, (observation.cofactorMotionInterval row.row row.column axis).magnitude ≤ radius
  | .direct .. => True

/-- Keep the actual projected chord error for each admitted fold row in quarter units. -/
public def chordError (saved : RowOmission bank inverse i) : Rational :=
  match saved with
  | .nearFold .. => (attempts.rows.get i).source.allowance (attempts.rowImage i)
  | .direct .. => 0

/-- A common pivot floor turns the original signed cofactor width coefficient into a nonnegative cubic rate. -/
public def cubicRate (equation : Sparse Rational 3) (pivot radius : Rational) : Rational :=
  16 * max 0 ((PolynomialJet.cofactorPolynomial equation).widthCoefficient radius) / pivot ^ 4

/-- A positive common pivot gives a nonnegative common cubic rate. -/
private theorem cubicRate_nonneg {pivot radius : Rational} (positive : 0 < pivot) :
    0 ≤ cubicRate equation pivot radius :=
  Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (Basic.le_max_left _ _))
    (Arithmetic.pow_pos_direct positive 4).le

/-- Pay one retained fold allowance by the common cubic width rate and its actual chord error. -/
private theorem foldAllowance_le_common (saved : RowOmission bank inverse i) {pivot radius coarse : Rational}
    (positive : 0 < pivot) (nonnegative : 0 ≤ coarse) (localBounds : saved.FoldBounds pivot radius coarse) :
    saved.foldAllowance ≤
      (cubicRate equation pivot radius * (coarse * (1 / 2 : Rational) ^ spatialDepth) ^ 3 + saved.chordError) /
        quarter.fullTurnDenominator := by
  let row := attempts.rows.get i
  let image := attempts.rowImage i
  let limit := (1 / 2 : Rational) ^ spatialDepth
  let naturalRate := (PolynomialJet.cofactorPolynomial equation).widthCoefficient radius
  let coefficient := cubicRate equation pivot radius
  let coarseMotion := coarse * limit
  have nonnegLimit : 0 ≤ limit := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have nonnegMotion : 0 ≤ coarseMotion := Arithmetic.mul_nonneg_direct nonnegative nonnegLimit
  have nonnegRate : 0 ≤ coefficient := cubicRate_nonneg positive
  have period : 0 < quarter.fullTurnDenominator :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le quarter.four_le_fullTurnDenominator
  cases saved with
  | direct reason signed signed_eq =>
    change (0 : Rational) ≤ (coefficient * coarseMotion ^ 3 + 0) / quarter.fullTurnDenominator
    rw [show coefficient * coarseMotion ^ 3 + 0 = coefficient * coarseMotion ^ 3 by ring1]
    exact Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct nonnegRate (Arithmetic.pow_nonneg_direct nonnegMotion 3)) period.le
  | nearFold range range_eq meetsFold sameAxis pivotPositive allowance allowance_eq paid =>
    have localPivot : pivot ≤ image.pivotFloor := localBounds.1
    have localMotion : coordinateMotion (original.faces.get row.face).1 0 ≤ coarse := localBounds.2.1
    have region := localBounds.2.2
    have cubic := row.nearFoldMassAllowance_le_cubic image pivotPositive region
    have exactCost : allowance = row.nearFoldMassAllowance image := by
      rw [allowance_eq, row.nearFoldMassAllowance_eq, range_eq]
    have power := Arithmetic.pow_le_pow_direct positive.le localPivot 4
    have numerator := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 16)
      (Basic.le_max_left 0 naturalRate)
    have widened := Field.divide_mono (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Basic.le_max_right 0 naturalRate) (by decide +kernel : (0 : Rational) ≤ 16))
      (Arithmetic.pow_pos_direct pivotPositive 4)
    have rate : 16 * naturalRate / image.pivotFloor ^ 4 ≤ coefficient := widened.trans
      (Field.div_le_div_of_nonneg_left_direct numerator (Arithmetic.pow_pos_direct positive 4) power)
    let motion := coordinateMotion (original.faces.get row.face).1 spatialDepth
    have nonnegLocal := coordinateMotion_nonneg (original.faces.get row.face).1 spatialDepth
    have boundMotion : motion ≤ coarseMotion := by
      unfold motion coarseMotion
      rw [coordinateMotion_eq_coarse_mul]
      exact Arithmetic.mul_le_mul_of_nonneg_right_direct localMotion nonnegLimit
    have localPower := Arithmetic.pow_le_pow_direct nonnegLocal boundMotion 3
    have mul := Arithmetic.mul_le_mul_direct rate localPower
      (Arithmetic.pow_nonneg_direct nonnegLocal 3) nonnegRate
    change allowance ≤ (coefficient * coarseMotion ^ 3 + row.source.allowance image) / quarter.fullTurnDenominator
    rw [exactCost]
    exact cubic.trans (Field.divide_mono (Arithmetic.add_le_add_direct mul (Basic.le_refl _)) period)

end RowOmission

namespace OmissionRows

/-- The exact summed finite chord errors of the original rows classified as near folds. -/
public def chordError (saved : OmissionRows bank inverse) : Rational :=
  sumFin fun i => (saved.get i).chordError

/-- The squared dyadic inventory cancels two factors of the actual cubic motion bound. -/
private theorem dyadic_cubic (faces depth : Nat) (rate coarse : Rational) :
    ((faces * ((2 ^ depth) * (2 ^ depth)) : Nat) : Rational) *
      (rate * (coarse * (1 / 2 : Rational) ^ depth) ^ 3) =
      (faces : Rational) * rate * coarse ^ 3 * (1 / 2 : Rational) ^ depth := by
  let half := (1 / 2 : Rational) ^ depth
  let count : Rational := (2 ^ depth : Nat)
  let movement := rate * coarse ^ 3 * half
  have cancel := Geometric.DyadicCount.dyadic_count_cancel movement depth
  rw [quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq] at cancel
  change count * (count * (movement * half ^ 2)) = movement at cancel
  rw [Fraction.Cast.natCast_mul_direct, Fraction.Cast.natCast_mul_direct]
  change (faces : Rational) * (count * count) * (rate * (coarse * half) ^ 3) =
    (faces : Rational) * rate * coarse ^ 3 * half
  calc
    _ = (faces : Rational) * (count * (count * (movement * half ^ 2))) := by unfold movement; ring1
    _ = _ := by rw [cancel]; unfold movement; ring1

/-- The entire retained fold payment is linear in the dyadic cell width, plus its exact chord errors.

At most the square of the original radial count contributes on each
original mesh face. The common coarse motion bounds the original face
motions, and the common positive pivot and cofactor radius apply only
to rows accepted by the fold test. All remaining rows keep their signed
finite contribution in the separate direct part of the comparison.
-/
public theorem foldAllowance_le_refinement (saved : OmissionRows bank inverse) {pivot radius coarse : Rational}
    (positive : 0 < pivot) (nonnegative : 0 ≤ coarse)
    (uniform : ∀ i, (saved.get i).FoldBounds pivot radius coarse) :
    saved.foldAllowance ≤
      (((prepared.flat.faceCount : Rational) * RowOmission.cubicRate equation pivot radius * coarse ^ 3 *
        (1 / 2 : Rational) ^ spatialDepth) + saved.chordError) / quarter.fullTurnDenominator := by
  let rate := RowOmission.cubicRate equation pivot radius
  let cap := rate * (coarse * (1 / 2 : Rational) ^ spatialDepth) ^ 3
  let term (i : Fin attempts.rows.length) : Rational := (saved.get i).chordError
  let period := quarter.fullTurnDenominator
  have pos : 0 < period := (show (0 : Rational) < 4 by decide +kernel).trans_le quarter.four_le_fullTurnDenominator
  have nonnegCap : 0 ≤ cap := Arithmetic.mul_nonneg_direct (RowOmission.cubicRate_nonneg positive)
    (Arithmetic.pow_nonneg_direct (Arithmetic.mul_nonneg_direct nonnegative
      (Arithmetic.pow_nonneg_direct (by decide +kernel) _)) 3)
  have count := Fraction.Cast.Order.natCast_le_direct attempts.rows_length_le
  rw [saved.foldAllowance_eq]
  calc
    _ ≤ sumFin (fun i => (cap + term i) / period) :=
      sumFin_le fun i => (saved.get i).foldAllowance_le_common positive nonnegative (uniform i)
    _ = (((attempts.rows.length : Nat) : Rational) * cap + saved.chordError) / period := by
      unfold chordError
      rw [show sumFin (fun i => (cap + term i) / period) = sumFin (fun i => (cap + term i) * period⁻¹) from
        sumFin_congr (fun i => Fraction.Field.div_eq_mul_inv_direct (cap + term i) period),
        sumFin_mul_right, sumFin_add, sum_constant, Fraction.Field.div_eq_mul_inv_direct]
    _ ≤ (((prepared.flat.faceCount * ((2 ^ spatialDepth) * (2 ^ spatialDepth)) : Nat) : Rational) * cap +
        saved.chordError) / period :=
      Field.divide_mono (Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct count nonnegCap) (Basic.le_refl _)) pos
    _ = _ := by unfold cap; rw [dyadic_cubic]

/-- A common cubic ceiling for the actual chord budgets yields a linear total chord allowance. -/
public theorem chordError_le_refinement (saved : OmissionRows bank inverse) {rate : Rational}
    (nonnegative : 0 ≤ rate)
    (bounded : ∀ i, (saved.get i).chordError ≤ rate * ((1 / 2 : Rational) ^ spatialDepth) ^ 3) :
    saved.chordError ≤ (prepared.flat.faceCount : Rational) * rate * (1 / 2 : Rational) ^ spatialDepth := by
  let half := (1 / 2 : Rational) ^ spatialDepth
  let cap := rate * half ^ 3
  have nonnegCap : 0 ≤ cap := Arithmetic.mul_nonneg_direct nonnegative
    (Arithmetic.pow_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) _) 3)
  have count := Fraction.Cast.Order.natCast_le_direct attempts.rows_length_le
  have exactCount := dyadic_cubic prepared.flat.faceCount spatialDepth rate 1
  rw [Fraction.Field.one_mul, show (1 : Rational) ^ 3 = 1 by decide +kernel,
    Fraction.Field.mul_one_direct] at exactCount
  unfold chordError
  calc
    _ ≤ sumFin (fun _ : Fin attempts.rows.length => cap) := sumFin_le bounded
    _ = (attempts.rows.length : Rational) * cap := sum_constant _ _
    _ ≤ ((prepared.flat.faceCount * ((2 ^ spatialDepth) * (2 ^ spatialDepth)) : Nat) : Rational) * cap :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct count nonnegCap
    _ = _ := exactCount

/-- The quantitative fold bound pays the actual comparison, retaining both signed residuals. -/
public theorem abs_comparison_le_refinement (saved : OmissionRows bank inverse) {pivot radius coarse : Rational}
    (positive : 0 < pivot) (nonnegative : 0 ≤ coarse)
    (uniform : ∀ i, (saved.get i).FoldBounds pivot radius coarse) :
    ratAbs (bank.fullTurnValue - inverse.countSource quarter) ≤
      (((prepared.flat.faceCount : Rational) * RowOmission.cubicRate equation pivot radius * coarse ^ 3 *
        (1 / 2 : Rational) ^ spatialDepth) + saved.chordError) / quarter.fullTurnDenominator +
      ratAbs saved.directValue + ratAbs (bank.retainedDifference inverse) :=
  saved.abs_comparison_le.trans (Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (saved.foldAllowance_le_refinement positive nonnegative uniform) (Basic.le_refl _))
    (Basic.le_refl _))

end OmissionRows
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping
