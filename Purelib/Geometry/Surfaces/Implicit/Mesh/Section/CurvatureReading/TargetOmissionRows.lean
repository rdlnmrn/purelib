module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetOmissionNearFold
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Tactic.Ring

/-! # Pay omitted inverse atoms in the order of their original forward rows -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open FaceLift.CurvatureObservation (ProjectiveImage cofactorRange cofactorRange_eq cofactorMotionInterval)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_add sumFin_congr sumFin_ite_eq sumFin_mul_right sumFin_sub sumFin_swap sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth vertexDepth : Nat}
  {rows : List (ProjectedRow original cornerDepth)} {target : Box} {depth : Nat}
  {samples : AtlasVertices original vertexDepth}
  {attempts : ProjectionAttempts original cornerDepth} {inverse : InverseAtlas samples depth target}

namespace AtlasClipping

/-- The actual signed forward value supported on exactly the omitted inverse rectangles. -/
public def omittedValue (bank : AtlasClipping rows target depth) (inverse : InverseAtlas samples depth target) :
    Rational :=
  sumFin fun axis => sumFin fun j => if inverse.omits axis j then bank.fullTurnAtom axis j else 0

/-- The forward omission sum reads the same clips in original source-row order. -/
public theorem omittedValue_eq_rows (bank : AtlasClipping rows target depth)
    (inverse : InverseAtlas samples depth target) :
    bank.omittedValue inverse = sumFin (bank.omittedRowTerm inverse) := by
  let divide := quarter.fullTurnDenominator⁻¹
  let rowTerm (i : Fin rows.length) (j : Fin (cells (depth + 1) target).length) (axis : Fin 3) : Rational :=
    if axis = (rows.get i).axis then
      if inverse.omits axis j then (bank.weight i j * (rows.get i).coefficient) * divide else 0
    else 0
  have atom (axis : Fin 3) (j : Fin (cells (depth + 1) target).length) :
      (if inverse.omits axis j then bank.fullTurnAtom axis j else 0) = sumFin (fun i => rowTerm i j axis) := by
    by_cases omitted : inverse.omits axis j = true
    · rw [ite_eq_left omitted, bank.fullTurnAtom_eq, bank.atom_eq, Fraction.Field.div_eq_mul_inv_direct,
        ← sumFin_mul_right]
      apply sumFin_congr
      intro i
      unfold rowTerm
      by_cases same : axis = (rows.get i).axis
      · rw [ite_eq_left same, ite_eq_left same, ite_eq_left omitted]
      · rw [ite_eq_right same, ite_eq_right same, Fraction.Field.zero_mul_direct]
    · rw [ite_eq_right omitted]
      symm
      refine (sumFin_congr (fun i => ?_)).trans sumFin_zero
      unfold rowTerm
      by_cases same : axis = (rows.get i).axis
      · rw [ite_eq_left same, ite_eq_right omitted]
      · rw [ite_eq_right same]
  have row (i : Fin rows.length) :
      sumFin (fun axis => sumFin (fun j => rowTerm i j axis)) = bank.omittedRowTerm inverse i := by
    rw [sumFin_swap]
    have axes (j : Fin (cells (depth + 1) target).length) : sumFin (rowTerm i j) =
        (if inverse.omits (rows.get i).axis j then bank.weight i j else 0) * (rows.get i).coefficient * divide := by
      unfold rowTerm
      rw [sumFin_ite_eq]
      by_cases omitted : inverse.omits (rows.get i).axis j = true
      · rw [ite_eq_left omitted, ite_eq_left omitted]
      · rw [ite_eq_right omitted, ite_eq_right omitted, Fraction.Field.zero_mul_direct,
          Fraction.Field.zero_mul_direct]
    rw [sumFin_congr axes, sumFin_mul_right, sumFin_mul_right]
    rw [bank.omittedRowTerm_eq, Fraction.Field.div_eq_mul_inv_direct]
  unfold omittedValue
  calc
    _ = sumFin (fun axis => sumFin (fun j => sumFin (fun i => rowTerm i j axis))) :=
      sumFin_congr (fun axis => sumFin_congr (atom axis))
    _ = sumFin (fun axis => sumFin (fun i => sumFin (fun j => rowTerm i j axis))) :=
      sumFin_congr (fun _ => sumFin_swap _)
    _ = sumFin (fun i => sumFin (fun axis => sumFin (fun j => rowTerm i j axis))) := sumFin_swap _
    _ = _ := sumFin_congr row

/-- The exact signed transport difference over the retained inverse rectangles. -/
public def retainedDifference (bank : AtlasClipping rows target depth) (inverse : InverseAtlas samples depth target) :
    Rational :=
  sumFin fun axis => sumFin fun j => if inverse.omits axis j then 0 else
    bank.fullTurnAtom axis j - sumFin (fun leaf => inverse.leafCountWeight axis j leaf quarter)

/-- The full signed comparison separates the absent inverse atoms and the retained inverse difference. -/
public theorem comparison_eq_omitted_add_retained (bank : AtlasClipping rows target depth)
    (inverse : InverseAtlas samples depth target) :
    bank.fullTurnValue - inverse.countSource quarter = bank.omittedValue inverse + bank.retainedDifference inverse := by
  rw [bank.fullTurnValue_eq_sum, inverse.countSource_eq_sum_leafWeights, ← sumFin_sub]
  unfold omittedValue retainedDifference
  rw [← sumFin_add]
  apply sumFin_congr
  intro axis
  rw [← sumFin_sub, ← sumFin_add]
  apply sumFin_congr
  intro j
  by_cases omitted : inverse.omits axis j = true
  · rw [ite_eq_left omitted, ite_eq_left omitted]
    have zero : sumFin (fun leaf => inverse.leafCountWeight axis j leaf quarter) = 0 := by
      refine (sumFin_congr (fun leaf => ?_)).trans sumFin_zero
      rw [inverse.leafCountWeight_eq, inverse.leafCount_eq_zero_of_omits axis j leaf omitted]
      change 0 * _ = (0 : Rational)
      rw [Fraction.Field.zero_mul_direct]
    rw [zero]
    ring1
  · rw [ite_eq_right omitted, ite_eq_right omitted, Fraction.Field.zero_add]

end AtlasClipping

namespace ProjectionAttempts

/-- Read the original projective image by the retained row's own face and radial indices. -/
public abbrev rowImage (attempts : ProjectionAttempts original cornerDepth) (i : Fin attempts.rows.length) :=
  let row := attempts.rows.get i
  (attempts.get row.face row.row row.column).1

end ProjectionAttempts

namespace AtlasClipping

variable {bank : AtlasClipping attempts.rows target depth} {i : Fin attempts.rows.length}

set_option genInjectivity false in
/-- An original row whose cofactor payment could not be used retains the failed condition. -/
public inductive NearFoldObstruction (attempts : ProjectionAttempts original cornerDepth)
    (i : Fin attempts.rows.length) where
  /-- The retained image and clipped row would use different chart axes. -/
  | chart (different : (attempts.rowImage i).chart.axis ≠ (attempts.rows.get i).axis)
  /-- The original image did not show a uniform positive pivot floor. -/
  | pivot (nonpositive : (attempts.rowImage i).pivotFloor ≤ 0)
  /-- The exact original cofactor interval excludes zero. -/
  | cofactor (range : Bounds)
      (range_eq : let row := attempts.rows.get i
        range = (original.faces.get row.face).2.cofactorRange row.row row.column)
      (separated : ¬ range.Contains 0)

set_option genInjectivity false in
/-- One original row has a checked cofactor payment or its exact retained signed omitted reading.

The same projected attempt supplies the chart image and the clipped
row supplies the exact target mask contribution. The fallback retains
the condition that stopped the cofactor payment.
-/
public inductive RowOmission (bank : AtlasClipping attempts.rows target depth)
    (inverse : InverseAtlas samples depth target) (i : Fin attempts.rows.length) where
  /-- The cached enclosure meets zero and pays this row's actual omitted clips. -/
  | nearFold (range : Bounds)
      (range_eq : let row := attempts.rows.get i
        range = (original.faces.get row.face).2.cofactorRange row.row row.column)
      (meetsFold : range.Contains 0)
      (sameAxis : (attempts.rowImage i).chart.axis = (attempts.rows.get i).axis)
      (positive : 0 < (attempts.rowImage i).pivotFloor)
      (allowance : Rational)
      (allowance_eq : allowance = (attempts.rows.get i).nearFoldAllowanceAtWidth (attempts.rowImage i) range.width)
      (paid : ratAbs (bank.omittedRowTerm inverse i) ≤ allowance)
  /-- The retained actual signed omitted clips account for this row at its original sign. -/
  | direct (reason : NearFoldObstruction attempts i) (signed : Rational)
      (signed_eq : signed = bank.omittedRowTerm inverse i)

namespace RowOmission

/-- The signed contribution paid through the original fold enclosure. -/
public def foldTerm (row : RowOmission bank inverse i) : Rational :=
  match row with
  | .nearFold .. => bank.omittedRowTerm inverse i
  | .direct .. => 0

/-- The fallback term reads the cached signed clips with their original sign. -/
public def directTerm (row : RowOmission bank inverse i) : Rational :=
  match row with
  | .nearFold .. => 0
  | .direct _ signed _ => signed

/-- The finite fold payment reads its stored value and vanishes for a direct row. -/
@[expose] public def foldAllowance (row : RowOmission bank inverse i) : Rational :=
  match row with
  | .nearFold _ _ _ _ _ allowance _ _ => allowance
  | .direct .. => 0

/-- Each original clipped row is read exactly once in the signed split. -/
public theorem term_eq (row : RowOmission bank inverse i) :
    bank.omittedRowTerm inverse i = row.foldTerm + row.directTerm := by
  cases row with
  | nearFold =>
    change bank.omittedRowTerm inverse i = bank.omittedRowTerm inverse i + 0
    ring1
  | direct reason signed signed_eq =>
    change _ = 0 + signed
    rw [Fraction.Field.zero_add, signed_eq]

/-- The retained row certificate pays the magnitude before fold-row contributions are summed. -/
public theorem abs_foldTerm_le (row : RowOmission bank inverse i) :
    ratAbs row.foldTerm ≤ row.foldAllowance := by
  cases row with
  | nearFold range range_eq meetsFold sameAxis positive allowance allowance_eq paid => exact paid
  | direct =>
    change ratAbs (0 : Rational) ≤ 0
    decide +kernel

end RowOmission

/-- Build the retained payments for the exact indexed rows of one original clipping bank. -/
public abbrev OmissionRows (bank : AtlasClipping attempts.rows target depth)
    (inverse : InverseAtlas samples depth target) :=
  DependentVector fun i : Fin attempts.rows.length => RowOmission bank inverse i

/-- Check a cached original row with the shared exact cofactor polynomial. -/
private def inspectOmissionRow (bank : AtlasClipping attempts.rows target depth)
    (inverse : InverseAtlas samples depth target) (early : spatialDepth ≤ extraDepth)
    (late : spatialDepth ≤ cornerDepth)
    (cofactor : Sparse Rational 3) (source : cofactor = PolynomialJet.cofactorPolynomial equation)
    (cached : {list : List (ProjectedRow original cornerDepth) // list = attempts.rows})
    (i : Fin attempts.rows.length) : RowOmission bank inverse i := by
  let cachedBank : AtlasClipping cached.val target depth := cached.property.symm ▸ bank
  let position : Fin cached.val.length := ⟨i.val, cached.property.symm ▸ i.isLt⟩
  let row := cached.val.get position
  have row_eq : row = attempts.rows.get i := by
    obtain ⟨list, exactList⟩ := cached
    cases exactList
    rfl
  let image := (attempts.get row.face row.row row.column).1
  let direct (reason : NearFoldObstruction attempts i) : RowOmission bank inverse i :=
    let signed := cachedBank.omittedRowTerm inverse position
    .direct reason signed (by
      obtain ⟨list, exactList⟩ := cached
      cases exactList
      rfl)
  if same : image.chart.axis.val = row.axis.val then
    if positive : 0 < image.pivotFloor then
      let observation := (original.faces.get row.face).2
      let range := cofactor.enclose (observation.cofactorMotionInterval row.row row.column)
      have range_eq : range = (original.faces.get (attempts.rows.get i).face).2.cofactorRange
          (attempts.rows.get i).row (attempts.rows.get i).column := by
        unfold range observation
        rw [source, row_eq, cofactorRange_eq]
      if meetsFold : range.Contains 0 then
        have sameAxis : (attempts.rowImage i).chart.axis = (attempts.rows.get i).axis := by
          unfold ProjectionAttempts.rowImage
          rw [← row_eq]
          exact Fin.ext same
        have positiveStored : 0 < (attempts.rowImage i).pivotFloor := by
          unfold ProjectionAttempts.rowImage
          rw [← row_eq]
          exact positive
        let allowance := row.nearFoldAllowanceAtWidth image range.width
        have exactAllowance : allowance =
            (attempts.rows.get i).nearFoldAllowanceAtWidth (attempts.rowImage i) range.width := by
          unfold allowance image ProjectionAttempts.rowImage
          rw [row_eq]
        refine .nearFold range range_eq meetsFold sameAxis positiveStored allowance exactAllowance ?_
        have paid := bank.abs_omittedRowTerm_le_nearFold inverse i (attempts.rowImage i) sameAxis
          positiveStored early late (range_eq ▸ meetsFold)
        rw [ProjectedRow.nearFoldMassAllowance_eq, ← range_eq, ← exactAllowance] at paid
        exact paid
      else exact direct (.cofactor range range_eq meetsFold)
    else
      apply direct
      apply NearFoldObstruction.pivot
      unfold ProjectionAttempts.rowImage
      rw [← row_eq]
      exact Arithmetic.le_of_not_gt_direct positive
  else
    apply direct
    apply NearFoldObstruction.chart
    unfold ProjectionAttempts.rowImage
    rw [← row_eq]
    exact fun equal => same (congrArg Fin.val equal)

/-- Inspect all original rows while building and sharing the original flattened rows and cofactor once. -/
public def inspectOmissionRows (bank : AtlasClipping attempts.rows target depth)
    (inverse : InverseAtlas samples depth target) (early : spatialDepth ≤ extraDepth)
    (late : spatialDepth ≤ cornerDepth) : OmissionRows bank inverse :=
  let cofactor := PolynomialJet.cofactorPolynomial equation
  let rows := attempts.rows
  DependentVector.ofFn (size := rows.length) (bank.inspectOmissionRow inverse early late cofactor rfl ⟨rows, rfl⟩)

namespace OmissionRows

/-- Sum the admitted near-fold payments at their original row occurrences. -/
public def foldAllowance (saved : OmissionRows bank inverse) : Rational :=
  sumFin fun i => (saved.get i).foldAllowance

/-- Read the exact indexed fold allowances in their original row order. -/
public theorem foldAllowance_eq (saved : OmissionRows bank inverse) :
    saved.foldAllowance = sumFin (fun i => (saved.get i).foldAllowance) := (rfl)

/-- Read the exact signed contribution of the original rows paid by cofactor width. -/
public def foldValue (saved : OmissionRows bank inverse) : Rational :=
  let rows := attempts.rows
  sumFin (n := rows.length) fun i =>
    match saved.get i with
    | .nearFold .. => AtlasClipping.omittedRowTerm (rows := rows) bank inverse i
    | .direct .. => 0

/-- Read the exact signed contribution of all other original rows. -/
public def directValue (saved : OmissionRows bank inverse) : Rational :=
  sumFin fun i => (saved.get i).directTerm

/-- Both row classes read the actual omitted forward sum at the original target rectangles. -/
public theorem value_eq (saved : OmissionRows bank inverse) :
    bank.omittedValue inverse = saved.foldValue + saved.directValue := by
  rw [bank.omittedValue_eq_rows]
  unfold foldValue directValue
  rw [← sumFin_add]
  exact sumFin_congr fun i => (saved.get i).term_eq

/-- Near-fold payments bound exactly their class's omitted forward mass. -/
public theorem abs_foldValue_le (saved : OmissionRows bank inverse) : ratAbs saved.foldValue ≤ saved.foldAllowance :=
  (abs_sumFin_le _).trans (sumFin_le (fun i => (saved.get i).abs_foldTerm_le))

/-- Pay the fold terms by cofactor width and retain signed cancellation in the other rows. -/
public theorem abs_omittedValue_le (saved : OmissionRows bank inverse) :
    ratAbs (bank.omittedValue inverse) ≤ saved.foldAllowance + ratAbs saved.directValue := by
  rw [saved.value_eq]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct saved.abs_foldValue_le (Basic.le_refl _))

/-- Bound the actual forward/inverse difference using the checked fold rows and the exact signed remainder. -/
public theorem abs_comparison_le (saved : OmissionRows bank inverse) :
    ratAbs (bank.fullTurnValue - inverse.countSource quarter) ≤
      saved.foldAllowance + ratAbs saved.directValue + ratAbs (bank.retainedDifference inverse) := by
  rw [bank.comparison_eq_omitted_add_retained]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct saved.abs_omittedValue_le (Basic.le_refl _))

end OmissionRows
end AtlasClipping
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
