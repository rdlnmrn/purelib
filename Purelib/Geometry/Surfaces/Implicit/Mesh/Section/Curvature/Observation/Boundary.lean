module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Tactic.Ring

/-! # Finite boundary allowances on the original lifted face

An independent rational enclosure selects the closed parameter cells to
edit. The original dyadic order, signed auxiliary observations, radial
weights and full-turn normalization determine the resulting allowance.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (constant sub sub_contains)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (meetsCover separated_of_meetsCover_false)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Space.Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat}
  {quarter : QuarterPeriod.Quadrature}

private theorem cell_ordered (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (position : Fin original.cells.length) :
    (original.cells.get position).start ≤ (original.cells.get position).finish :=
  Cell.dyadic_ordered QuarterPeriod.span spatialDepth _ (original.cells_eq ▸ List.getElem_mem position.isLt)

/-- The closed parameter box has the exact endpoints of the original two dyadic cells. -/
public def parameterBox (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) : Box :=
  ⟨(original.cells.get row).start, (original.cells.get row).finish,
    (original.cells.get column).start, (original.cells.get column).finish,
    cell_ordered original row, cell_ordered original column⟩

/-- Read the exact four endpoints of the retained parameter box in original radial order. -/
public theorem parameterBox_endpoints (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) :
    let region := original.parameterBox row column
    region.xLower = (original.cells.get row).start ∧ region.xUpper = (original.cells.get row).finish ∧
      region.yLower = (original.cells.get column).start ∧ region.yUpper = (original.cells.get column).finish :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Containment in a retained parameter box reads the original two interval endpoints. -/
public theorem parameterBox_contains_iff (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (point : Purelib.Data.Gaussian.Basic.Canonical) :
    (original.parameterBox row column).Contains point ↔
      ((original.cells.get row).start ≤ point.re ∧ point.re ≤ (original.cells.get row).finish) ∧
      ((original.cells.get column).start ≤ point.im ∧ point.im ≤ (original.cells.get column).finish) := by
  constructor
  · exact fun known => ⟨⟨known.1, known.2.1⟩, ⟨known.2.2.1, known.2.2.2⟩⟩
  · exact fun known => ⟨known.1.1, known.1.2, known.2.1, known.2.2⟩

/-- The tested rectangle contains the actual cached radial tag of this grid occurrence. -/
public theorem parameterBox_contains_tag (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) :
    let parameter := ((original.samples.get row).get column).parameter
    (original.parameterBox row column).Contains ⟨parameter.x, parameter.y⟩ := by
  dsimp only
  rw [((original.samples.get row).get column).parameter_eq, tag_eq]
  have first := (original.cells.get row).midpoint_bounds (cell_ordered original row)
  have last := (original.cells.get column).midpoint_bounds (cell_ordered original column)
  unfold parameterBox
  exact ⟨first.1, first.2, last.1, last.2⟩

/-- The actual original spatial weight is the dyadic rectangle content times its radial Jacobian. -/
public def spatialWeight (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) : Rational :=
  (original.cells.get row).signedLength * (original.cells.get column).signedLength *
    ((original.samples.get row).get column).parameter.x

/-- Read the two original lengths and midpoint factor in the exact retained spatial weight. -/
public theorem spatialWeight_eq (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) :
    original.spatialWeight row column =
      (original.cells.get row).signedLength * (original.cells.get column).signedLength *
        ((original.samples.get row).get column).parameter.x := (rfl)

/-- Both original dyadic lengths and the original radial tag give nonnegative factors. -/
public theorem spatialWeight_nonneg (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) : 0 ≤ original.spatialWeight row column := by
  have endpoints := Cell.dyadic_contained QuarterPeriod.span spatialDepth
    (interval := original.cells.get row) (original.cells_eq ▸ List.getElem_mem row.isLt)
  have middle := (original.cells.get row).midpoint_bounds (cell_ordered original row)
  have scale := endpoints.1.1.trans middle.1
  unfold spatialWeight
  rw [((original.samples.get row).get column).parameter_eq, tag_eq]
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct (cell_ordered original row))
      (Arithmetic.sub_nonneg_direct (cell_ordered original column))) scale

/-- The original cached signed term uses exactly its radial weight and retained signed quarter reading. -/
public theorem term_eq_spatialWeight (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) :
    ((original.samples.get row).get column).term =
      original.spatialWeight row column * ((original.samples.get row).get column).quarterRead :=
  ((original.samples.get row).get column).term_factor

variable {original : CurvatureObservation seed spatialDepth extraDepth quarter} {cover : List Box}
  {row column : Fin original.cells.length}

set_option genInjectivity false in
/-- An edit decision on an exact original spatial cell under a supplied external enclosure.

A separated cell preserves the original signed number. A cell that
meets the enclosure retains its replacement and a signed bound on the
original cached quarter reading.
-/
public inductive BoundaryCell (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (cover : List Box) (row column : Fin original.cells.length) where
  /-- Keep the original cached read, with a strict gap from every cover box. -/
  | keep (clear : meetsCover (original.parameterBox row column) cover = false)
  /-- Use a replacement at the original covered cell with an enclosure of its original cached reading. -/
  | replace (covered : meetsCover (original.parameterBox row column) cover = true)
      (value : Rational) (range : Bounds)
      (contains : range.Contains ((original.samples.get row).get column).quarterRead)

namespace BoundaryCell

/-- A retained clear decision proves strict separation from each original enclosure occurrence. -/
public theorem separated (clear : meetsCover (original.parameterBox row column) cover = false)
    (candidate : Box) (member : candidate ∈ cover) :
    (original.parameterBox row column).Separated candidate :=
  separated_of_meetsCover_false (original.parameterBox row column) clear member

/-- Use the original signed quarter reading at a clear cell and its stored replacement at a hit. -/
public def reading : BoundaryCell original cover row column → Rational
  | .keep _ => ((original.samples.get row).get column).quarterRead
  | .replace _ value _ _ => value

/-- A kept cell reads the exact original cached quarter value. -/
public theorem keep_reading (clear : meetsCover (original.parameterBox row column) cover = false) :
    (BoundaryCell.keep clear).reading = ((original.samples.get row).get column).quarterRead := (rfl)

/-- The exact retained local signed allowance, before applying the original spatial weight. -/
public def residual : BoundaryCell original cover row column → Bounds
  | .keep _ => constant 0
  | .replace _ value range _ => sub range (constant value)

/-- The signed local allowance encloses the actual change at the original cached sample. -/
public theorem residual_contains (decision : BoundaryCell original cover row column) :
    decision.residual.Contains (((original.samples.get row).get column).quarterRead - decision.reading) := by
  cases decision with
  | keep clear =>
    let raw := ((original.samples.get row).get column).quarterRead
    change (constant 0).Contains (raw - raw)
    rw [show raw - raw = 0 by ring1]
    exact ⟨le_rfl, le_rfl⟩
  | replace covered value range contains =>
    exact sub_contains contains ⟨le_rfl, le_rfl⟩

/-- The same nonnegative radial weight applies only to the original cells selected by the enclosure. -/
public def selectedWeight : BoundaryCell original cover row column → Rational
  | .keep _ => 0
  | .replace _ _ _ _ => original.spatialWeight row column

end BoundaryCell

/-- Sum a scalar reading in the actual row and column order of the original radial grid. -/
public def sumGrid (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (read : Fin original.cells.length → Fin original.cells.length → Rational) : Rational :=
  sumFin (fun row => sumFin (read row))

/-- The original grid fold reads both original indices without changing their order. -/
public theorem sumGrid_eq (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (read : Fin original.cells.length → Fin original.cells.length → Rational) :
    original.sumGrid read = sumFin (fun row => sumFin (read row)) := (rfl)

private theorem sumGrid_le
    {first last : Fin original.cells.length → Fin original.cells.length → Rational}
    (bounded : ∀ row column, first row column ≤ last row column) :
    original.sumGrid first ≤ original.sumGrid last :=
  sumFin_le (fun row => sumFin_le (bounded row))

private theorem sumGrid_sub (first last : Fin original.cells.length → Fin original.cells.length → Rational) :
    original.sumGrid first - original.sumGrid last =
      original.sumGrid (fun row column => first row column - last row column) := by
  unfold sumGrid
  rw [← sumFin_sub]
  exact sumFin_congr (fun row => (sumFin_sub (first row) (last row)).symm)

/-- The original normalized observation is the exact weighted read of its stored grid. -/
public theorem value_eq_grid (original : CurvatureObservation seed spatialDepth extraDepth quarter) :
    original.value = original.sumGrid (fun row column =>
      original.spatialWeight row column * ((original.samples.get row).get column).quarterRead) /
        quarter.fullTurnDenominator := by
  rw [original.value_eq]
  apply congrArg (fun value : Rational => value / quarter.fullTurnDenominator)
  exact sumFin_congr (fun row => sumFin_congr (original.term_eq_spatialWeight row))

set_option genInjectivity false in
/-- A finite boundary edit of one original lifted face, in the same full-turn units.

Both endpoints of the signed error interval and the edited reading use
the same retained decisions and the same original weights. The data
continues to refer to the original face and its original sample bank.
-/
public structure Boundary (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (cover : List Box) where
  /-- The materialized decisions retain every original index in its original order. -/
  decisions : DependentVector (fun row : Fin original.cells.length =>
    DependentVector (fun column : Fin original.cells.length => BoundaryCell original cover row column))
  /-- The edited reading normalized by the original full-turn denominator. -/
  value : Rational
  /-- The stored edited reading uses the exact retained decisions. -/
  value_eq : value = original.sumGrid (fun row column =>
    original.spatialWeight row column * ((decisions.get row).get column).reading) / quarter.fullTurnDenominator
  /-- The two signed full-turn allowance endpoints. -/
  residual : Bounds
  /-- The lower allowance uses the lower original local residuals. -/
  lower_eq : residual.lower = original.sumGrid (fun row column =>
    original.spatialWeight row column * ((decisions.get row).get column).residual.lower) /
      quarter.fullTurnDenominator
  /-- The upper allowance uses the upper original local residuals. -/
  upper_eq : residual.upper = original.sumGrid (fun row column =>
    original.spatialWeight row column * ((decisions.get row).get column).residual.upper) /
      quarter.fullTurnDenominator

namespace Boundary

private theorem denominator_pos (quarter : QuarterPeriod.Quadrature) : 0 < quarter.fullTurnDenominator :=
  (by decide +kernel : (0 : Rational) < 4).trans_le quarter.four_le_fullTurnDenominator

/-- Compute and retain the finite boundary edit against the original signed observation.

Containment of the original quarter reading is requested only for an
actual hit of the enclosure. The replacement also runs only on a hit.
A collapsed box and an edge contact are included in the closed test.
-/
public def read (original : CurvatureObservation seed spatialDepth extraDepth quarter) (cover : List Box)
    (localRange : ∀ row column : Fin original.cells.length,
      meetsCover (original.parameterBox row column) cover = true →
      {range : Bounds // range.Contains ((original.samples.get row).get column).quarterRead})
    (replacement : Fin original.cells.length → Fin original.cells.length → Rational) : Boundary original cover := by
  let decisions := DependentVector.ofFn (fun row : Fin original.cells.length =>
    DependentVector.ofFn (fun column : Fin original.cells.length =>
      match hit : meetsCover (original.parameterBox row column) cover with
      | false => BoundaryCell.keep hit
      | true =>
        let range := localRange row column hit
        BoundaryCell.replace hit (replacement row column) range.val range.property))
  let weight := original.spatialWeight
  let divisor := quarter.fullTurnDenominator
  let low := original.sumGrid (fun row column =>
    weight row column * ((decisions.get row).get column).residual.lower) / divisor
  let high := original.sumGrid (fun row column =>
    weight row column * ((decisions.get row).get column).residual.upper) / divisor
  have valid : low ≤ high := Field.divide_mono (sumGrid_le fun row column =>
    Arithmetic.mul_le_mul_of_nonneg_left_direct ((decisions.get row).get column).residual.valid
      (original.spatialWeight_nonneg row column)) (denominator_pos quarter)
  exact ⟨decisions, original.sumGrid (fun row column =>
    weight row column * ((decisions.get row).get column).reading) / divisor, rfl, ⟨low, high, valid⟩, rfl, rfl⟩

/-- A hit reads the exact proposed replacement at the same retained radial cell. -/
public theorem read_hit (original : CurvatureObservation seed spatialDepth extraDepth quarter) (cover : List Box)
    (localRange : ∀ row column : Fin original.cells.length,
      meetsCover (original.parameterBox row column) cover = true →
      {range : Bounds // range.Contains ((original.samples.get row).get column).quarterRead})
    (replacement : Fin original.cells.length → Fin original.cells.length → Rational)
    (row column : Fin original.cells.length) (hit : meetsCover (original.parameterBox row column) cover = true) :
    (((read original cover localRange replacement).decisions.get row).get column).reading =
      replacement row column := by
  rw [read, DependentVector.ofFn_get, DependentVector.ofFn_get]
  split
  · rename_i clear
    exact (Bool.false_ne_true (clear.symm.trans hit)).elim
  · rfl

/-- Discard the covered cells through the same indexed edit reader by replacing their reads with zero. -/
public def discard (original : CurvatureObservation seed spatialDepth extraDepth quarter) (cover : List Box)
    (localRange : ∀ row column : Fin original.cells.length,
      meetsCover (original.parameterBox row column) cover = true →
      {range : Bounds // range.Contains ((original.samples.get row).get column).quarterRead}) :
    Boundary original cover :=
  read original cover localRange (fun _ _ => 0)

/-- Discard selected cells using separate magnitude ceilings on their original cached quarter reads. -/
public def discardWithCeilings (original : CurvatureObservation seed spatialDepth extraDepth quarter) (cover : List Box)
    (ceiling : Fin original.cells.length → Fin original.cells.length → Rational)
    (coveredBound : ∀ row column : Fin original.cells.length,
      meetsCover (original.parameterBox row column) cover = true →
      Fraction.abs ((original.samples.get row).get column).quarterRead ≤ ceiling row column) :
    Boundary original cover :=
  discard original cover fun row column covered => by
    let value := ((original.samples.get row).get column).quarterRead
    let cap := ceiling row column
    have bound := coveredBound row column covered
    have upper : value ≤ cap := (Basic.le_max_left value (-value)).trans bound
    have lower := Arithmetic.neg_le_neg_direct ((Basic.le_max_right value (-value)).trans bound)
    rw [show -(-value) = value by ring1] at lower
    exact ⟨⟨-cap, cap, lower.trans upper⟩, ⟨lower, upper⟩⟩

/-- The original omitted occurrence reads exactly zero when its certified magnitude pays the omission. -/
public theorem discardWithCeilings_reading_zero (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (cover : List Box) (ceiling : Fin original.cells.length → Fin original.cells.length → Rational)
    (coveredBound : ∀ row column : Fin original.cells.length,
      meetsCover (original.parameterBox row column) cover = true →
      Fraction.abs ((original.samples.get row).get column).quarterRead ≤ ceiling row column)
    (row column : Fin original.cells.length) (hit : meetsCover (original.parameterBox row column) cover = true) :
    (((discardWithCeilings original cover ceiling coveredBound).decisions.get row).get column).reading = 0 := by
  unfold discardWithCeilings discard
  exact read_hit original cover _ _ row column hit

/-- Discard selected cells using a uniform signed magnitude of their original cached quarter reads. -/
public def discardBounded (original : CurvatureObservation seed spatialDepth extraDepth quarter) (cover : List Box)
    (ceiling : Rational) (coveredBound : ∀ row column : Fin original.cells.length,
      meetsCover (original.parameterBox row column) cover = true →
      Fraction.abs ((original.samples.get row).get column).quarterRead ≤ ceiling) : Boundary original cover :=
  discardWithCeilings original cover (fun _ _ => ceiling) coveredBound

/-- The original reading minus the edited reading is contained in the retained signed full-turn interval. -/
public theorem contains_residual (saved : Boundary original cover) :
    saved.residual.Contains (original.value - saved.value) := by
  let weights := original.spatialWeight
  let actual := fun row column => ((original.samples.get row).get column).quarterRead
  let edited := fun row column => ((saved.decisions.get row).get column).reading
  let divisor := quarter.fullTurnDenominator
  have same : original.value - saved.value =
      original.sumGrid (fun row column => weights row column * (actual row column - edited row column)) /
        divisor := by
    rw [original.value_eq_grid, saved.value_eq]
    let first := original.sumGrid (fun row column => weights row column * actual row column)
    let last := original.sumGrid (fun row column => weights row column * edited row column)
    change first / divisor - last / divisor = _
    calc
      _ = (first - last) / divisor := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := by
        unfold first last
        rw [sumGrid_sub]
        exact congrArg (fun value : Rational => value / divisor)
          (sumFin_congr fun row => sumFin_congr fun column =>
            show weights row column * actual row column - weights row column * edited row column =
              weights row column * (actual row column - edited row column) by ring1)
  constructor
  · rw [saved.lower_eq, same]
    exact Field.divide_mono (sumGrid_le fun row column =>
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        ((saved.decisions.get row).get column).residual_contains.1 (original.spatialWeight_nonneg row column))
      (denominator_pos quarter)
  · rw [saved.upper_eq, same]
    exact Field.divide_mono (sumGrid_le fun row column =>
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        ((saved.decisions.get row).get column).residual_contains.2 (original.spatialWeight_nonneg row column))
      (denominator_pos quarter)

/-- Read the exact sum of original radial weights of the cells selected by the enclosure. -/
public def selectedArea (saved : Boundary original cover) : Rational :=
  original.sumGrid (fun row column => ((saved.decisions.get row).get column).selectedWeight)

/-- The selected area reads the actual retained radial weights in their original cell order. -/
public theorem selectedArea_eq (saved : Boundary original cover) :
    saved.selectedArea = original.sumGrid (fun row column => ((saved.decisions.get row).get column).selectedWeight) :=
  (rfl)

/-- Magnitude of the retained signed allowance bounds the actual normalized finite error. -/
public theorem abs_residual_le (saved : Boundary original cover) :
    Fraction.abs (original.value - saved.value) ≤ saved.residual.magnitude :=
  saved.residual.abs_le_magnitude saved.contains_residual

private theorem mul_selected_bounds (decision : BoundaryCell original cover row column)
    {ceiling : Rational}
    (coveredBound : meetsCover (original.parameterBox row column) cover = true →
      decision.residual.magnitude ≤ ceiling) :
    decision.selectedWeight * (-ceiling) ≤ original.spatialWeight row column * decision.residual.lower ∧
      original.spatialWeight row column * decision.residual.upper ≤ decision.selectedWeight * ceiling := by
  let weight := original.spatialWeight row column
  cases decision with
  | keep clear =>
    change (0 : Rational) * (-ceiling) ≤ weight * 0 ∧ weight * 0 ≤ (0 : Rational) * ceiling
    rw [show weight * 0 = 0 by ring1, show (0 : Rational) * (-ceiling) = 0 by ring1,
      show (0 : Rational) * ceiling = 0 by ring1]
    exact ⟨le_rfl, le_rfl⟩
  | replace covered value range inside =>
    let paid := (BoundaryCell.replace (original := original) (cover := cover) covered value range inside).residual
    have bounded : paid.magnitude ≤ ceiling := coveredBound covered
    have upper := (Basic.le_max_right (-paid.lower) paid.upper).trans bounded
    have lower := Arithmetic.neg_le_neg_direct ((Basic.le_max_left (-paid.lower) paid.upper).trans bounded)
    rw [show -(-paid.lower) = paid.lower by ring1] at lower
    exact ⟨Arithmetic.mul_le_mul_of_nonneg_left_direct lower (original.spatialWeight_nonneg row column),
      Arithmetic.mul_le_mul_of_nonneg_left_direct upper (original.spatialWeight_nonneg row column)⟩

private theorem sumGrid_mul_right (entries : Fin original.cells.length → Fin original.cells.length → Rational)
    (factor : Rational) : original.sumGrid (fun row column => entries row column * factor) =
      original.sumGrid entries * factor := by
  unfold sumGrid
  rw [← sumFin_mul_right]
  exact sumFin_congr (fun row => sumFin_mul_right (entries row) factor)

/-- A uniform local magnitude pays at most the selected radial area times that magnitude.

The original parameter areas retain their radial Jacobian factors. The
product is divided by the same full-turn denominator as the edited
reading. Only actual selected occurrences need local magnitude bounds.
-/
public theorem magnitude_le_selectedArea (saved : Boundary original cover) (ceiling : Rational)
    (coveredBound : ∀ row column : Fin original.cells.length,
      meetsCover (original.parameterBox row column) cover = true →
      ((saved.decisions.get row).get column).residual.magnitude ≤ ceiling) :
    saved.residual.magnitude ≤ saved.selectedArea * ceiling / quarter.fullTurnDenominator := by
  let selected := fun row column => ((saved.decisions.get row).get column).selectedWeight
  let allowance := saved.selectedArea * ceiling / quarter.fullTurnDenominator
  have bounds (row column : Fin original.cells.length) :=
    mul_selected_bounds ((saved.decisions.get row).get column) (coveredBound row column)
  have lower := Field.divide_mono (sumGrid_le (fun row column => (bounds row column).1))
    (denominator_pos quarter)
  have upper := Field.divide_mono (sumGrid_le (fun row column => (bounds row column).2))
    (denominator_pos quarter)
  rw [← saved.lower_eq, sumGrid_mul_right selected (-ceiling)] at lower
  rw [← saved.upper_eq, sumGrid_mul_right selected ceiling] at upper
  have allowance_neg : original.sumGrid selected * (-ceiling) / quarter.fullTurnDenominator = -allowance := by
    change original.sumGrid selected * (-ceiling) / quarter.fullTurnDenominator =
      -(original.sumGrid selected * ceiling / quarter.fullTurnDenominator)
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [allowance_neg] at lower
  have nonnegative := Arithmetic.neg_le_neg_direct lower
  rw [show -(-allowance) = allowance by ring1] at nonnegative
  exact Basic.max_le nonnegative upper

/-- The absolute finite difference is paid by the selected radial area and a uniform local magnitude. -/
public theorem abs_residual_le_selectedArea (saved : Boundary original cover) (ceiling : Rational)
    (coveredBound : ∀ row column : Fin original.cells.length,
      meetsCover (original.parameterBox row column) cover = true →
      ((saved.decisions.get row).get column).residual.magnitude ≤ ceiling) :
    Fraction.abs (original.value - saved.value) ≤
      saved.selectedArea * ceiling / quarter.fullTurnDenominator :=
  saved.abs_residual_le.trans (saved.magnitude_le_selectedArea ceiling coveredBound)

/-- A kept cell contributes zero and each discarded cell uses exactly its supplied symmetric bound. -/
private theorem discardWithCeilings_weighted_bounds
    (ceiling : Fin original.cells.length → Fin original.cells.length → Rational)
    (coveredBound : ∀ row column : Fin original.cells.length,
      meetsCover (original.parameterBox row column) cover = true →
      Fraction.abs ((original.samples.get row).get column).quarterRead ≤ ceiling row column)
    (row column : Fin original.cells.length) :
    let saved := discardWithCeilings original cover ceiling coveredBound
    let decision := (saved.decisions.get row).get column
    let weighted := decision.selectedWeight * ceiling row column
    original.spatialWeight row column * decision.residual.lower = -weighted ∧
      original.spatialWeight row column * decision.residual.upper = weighted := by
  unfold discardWithCeilings discard read
  dsimp only
  rw [DependentVector.ofFn_get, DependentVector.ofFn_get]
  split
  · change original.spatialWeight row column * 0 = -(0 * ceiling row column) ∧
      original.spatialWeight row column * 0 = 0 * ceiling row column
    constructor <;> ring1
  · change original.spatialWeight row column * (-ceiling row column - 0) =
      -(original.spatialWeight row column * ceiling row column) ∧
      original.spatialWeight row column * (ceiling row column - 0) =
        original.spatialWeight row column * ceiling row column
    constructor <;> ring1

/-- The stored magnitude sums each selected cell's radial area times its own ceiling in full-turn units. -/
public theorem discardWithCeilings_magnitude_eq
    (ceiling : Fin original.cells.length → Fin original.cells.length → Rational)
    (coveredBound : ∀ row column : Fin original.cells.length,
      meetsCover (original.parameterBox row column) cover = true →
      Fraction.abs ((original.samples.get row).get column).quarterRead ≤ ceiling row column) :
    let saved := discardWithCeilings original cover ceiling coveredBound
    saved.residual.magnitude = original.sumGrid (fun row column =>
      ((saved.decisions.get row).get column).selectedWeight * ceiling row column) / quarter.fullTurnDenominator := by
  let saved := discardWithCeilings original cover ceiling coveredBound
  let terms := fun row column => ((saved.decisions.get row).get column).selectedWeight * ceiling row column
  let allowance := original.sumGrid terms / quarter.fullTurnDenominator
  have upper : saved.residual.upper = allowance := by
    rw [saved.upper_eq]
    apply congrArg (fun value : Rational => value / quarter.fullTurnDenominator)
    exact sumFin_congr (fun row => sumFin_congr fun column =>
      (discardWithCeilings_weighted_bounds ceiling coveredBound row column).2)
  have sumNeg : original.sumGrid (fun row column => -terms row column) = -original.sumGrid terms := by
    unfold sumGrid
    rw [← sumFin_neg]
    exact sumFin_congr (fun row => sumFin_neg (terms row))
  have lower : saved.residual.lower = -allowance := by
    rw [saved.lower_eq]
    calc
      _ = original.sumGrid (fun row column => -terms row column) / quarter.fullTurnDenominator := by
        apply congrArg (fun value : Rational => value / quarter.fullTurnDenominator)
        exact sumFin_congr (fun row => sumFin_congr fun column =>
          (discardWithCeilings_weighted_bounds ceiling coveredBound row column).1)
      _ = -allowance := by
        unfold allowance
        rw [sumNeg, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
  change max (-saved.residual.lower) saved.residual.upper = allowance
  rw [lower, upper, show -(-allowance) = allowance by ring1]
  exact Basic.max_eq_right (Basic.le_refl allowance)

/-- A paid boundary attempt retains either its requested allowance or the actual budget excess. -/
public inductive Payment (saved : Boundary original cover) (budget : Rational) where
  /-- The exact certified signed enclosure pays the requested finite magnitude. -/
  | paid (within : saved.residual.magnitude ≤ budget)
  /-- The computed allowance exceeds the request, retaining the original edited bank. -/
  | inconclusive (excess : budget < saved.residual.magnitude)

/-- Check the original boundary allowance once against the specified full-turn budget. -/
public def pay (saved : Boundary original cover) (budget : Rational) : Payment saved budget :=
  if within : saved.residual.magnitude ≤ budget then .paid within
  else .inconclusive (Arithmetic.lt_of_not_ge_direct within)

/-- A paid signed allowance certifies the requested absolute error in the original full-turn units. -/
public theorem paid_abs_residual_le (saved : Boundary original cover) {budget : Rational}
    (within : saved.residual.magnitude ≤ budget) : Fraction.abs (original.value - saved.value) ≤ budget :=
  saved.abs_residual_le.trans within

/-- A paid signed allowance also certifies the squared error in the original full-turn units. -/
public theorem paid_sq_residual_le (saved : Boundary original cover) {budget : Rational}
    (within : saved.residual.magnitude ≤ budget) : (original.value - saved.value) ^ 2 ≤ budget ^ 2 := by
  have bounded := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
    (saved.paid_abs_residual_le within) 2
  rw [Purelib.Data.Rat.Bounds.Abs.abs_sq_direct] at bounded
  exact bounded

end Boundary

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
