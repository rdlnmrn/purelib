module

public import Purelib.Examples.Geometry.Paraboloid.Triangle.SourcePartition
import Purelib.Data.List.Attach
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Whole local source bank and omitted physical boundary allowance on the original paraboloid -/

namespace Purelib.Examples.Geometry.Paraboloid.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct)
open Purelib.Data.List
open Purelib.Geometry.Surfaces.Implicit
open GaussMap
open GaussMap.Census (Named)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.CoordinateMap
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {name : NamedPreimage interiorEquations interiorBox}

local notation "sameLeaf" => interiorCensus_leaf name

/-- Read the original graph period on both actual inverse triangles of a retained target rectangle. -/
public def sourceCellReading (continued : Named.Continuation (interiorCensus name))
    (jet : PolynomialJet (continued.sheet sameLeaf).derivatives) (grid : QuarterPeriod.Quadrature)
    (request : Rational) (cell : RayBox) (fits : cell.Refines continued.target) : Rational :=
  let first := Named.TriangleRead.build continued sameLeaf cell fits false request
  let last := Named.TriangleRead.build continued sameLeaf cell fits true request
  (first.sourceQuarter jet grid + last.sourceQuarter jet grid) / 2

/-- Read the two original target half rectangles on the same quarter grid. -/
public def targetCellReading (grid : QuarterPeriod.Quadrature) (cell : RayBox) : Rational :=
  (Named.TriangleRead.targetQuarter cell false grid + Named.TriangleRead.targetQuarter cell true grid) / 2

/-- The original source and target observations agree exactly at each of the actual retained cells. -/
public theorem sourceCellReading_eq (continued : Named.Continuation (interiorCensus name))
    (sameAttempt : name.attempt = interiorAttempt)
    (jet : PolynomialJet (continued.sheet sameLeaf).derivatives) (grid : QuarterPeriod.Quadrature)
    (request : Rational) (cell : RayBox) (fits : cell.Refines continued.target) :
    sourceCellReading continued jet grid request cell fits = targetCellReading grid cell := by
  let first := Named.TriangleRead.build continued sameLeaf cell fits false request
  let last := Named.TriangleRead.build continued sameLeaf cell fits true request
  have lower := InverseTriangle.quarter_eq first sameAttempt jet grid
  have upper := InverseTriangle.quarter_eq last sameAttempt jet grid
  exact (congrArg (fun value : Rational => (value + last.sourceQuarter jet grid) / 2) lower).trans
    (congrArg (fun value : Rational => (Named.TriangleRead.targetQuarter cell false grid + value) / 2) upper)

/-- Read the original inverse halves of the same finite target occurrences with their checked membership. -/
public def sourceCellsReading (continued : Named.Continuation (interiorCensus name))
    (jet : PolynomialJet (continued.sheet sameLeaf).derivatives) (grid : QuarterPeriod.Quadrature)
    (request : Rational) (cells : List RayBox) (fits : ∀ cell ∈ cells, cell.Refines continued.target) : Rational :=
  (cells.attach.map (fun cell => sourceCellReading continued jet grid request cell.val (fits _ cell.property))).sum

private theorem sumCells_eq_map_sum (value : RayBox → Rational) (cells : List RayBox) :
    sumCells value cells = (cells.map value).sum := by
  induction cells with
  | nil => rfl
  | cons first last previous =>
    change value first + sumCells value last = value first + (last.map value).sum
    rw [previous]

/-- The actual source bank folds the same target readings, once per original occurrence. -/
public theorem sourceCellsReading_eq (continued : Named.Continuation (interiorCensus name))
    (sameAttempt : name.attempt = interiorAttempt)
    (jet : PolynomialJet (continued.sheet sameLeaf).derivatives) (grid : QuarterPeriod.Quadrature)
    (request : Rational) (cells : List RayBox) (fits : ∀ cell ∈ cells, cell.Refines continued.target) :
    sourceCellsReading continued jet grid request cells fits = sumCells (targetCellReading grid) cells := by
  unfold sourceCellsReading
  calc
    _ = (cells.attach.map fun cell => targetCellReading grid cell.val).sum := by
      apply Rat.Linear.sum_congr
      intro cell _
      exact sourceCellReading_eq continued sameAttempt jet grid request cell.val (fits _ cell.property)
    _ = ((cells.attach.map Subtype.val).map (targetCellReading grid)).sum := by rw [Map.map_map]; rfl
    _ = (cells.map (targetCellReading grid)).sum := by rw [attach_map_subtype_val cells]
    _ = _ := (sumCells_eq_map_sum _ _).symm

/-- The actual complete source bank covers the entire original source rectangle. -/
public def fullSourceReading (continued : Named.Continuation (interiorCensus name))
    (jet : PolynomialJet (continued.sheet sameLeaf).derivatives) (grid : QuarterPeriod.Quadrature)
    (depth : Nat) (request : Rational) : Rational :=
  sourceCellsReading continued jet grid request (cells depth continued.target)
    (fun _ retained => cells_refine depth continued.target retained)

/-- Keep the original target observations whose corresponding source cells avoid all outside strips. -/
public def interiorTargetReading (continued : Named.Continuation (interiorCensus name))
    (grid : QuarterPeriod.Quadrature) (depth : Nat) : Rational :=
  sumCells (targetCellReading grid) (NegativeScale.interiorCells continued.target depth)

/-- The original density bound eight times the actual omitted source rectangle content. -/
public def sourceBoundaryAllowance (continued : Named.Continuation (interiorCensus name)) (depth : Nat) : Rational :=
  8 * sumCells (fun cell => boxContent (NegativeScale.box cell (1 / 2) (by decide +kernel)))
    (NegativeScale.boundaryCells continued.target depth)

private theorem targetQuarter_bounds (cell : RayBox) (upper : Bool) (grid : QuarterPeriod.Quadrature) :
    0 ≤ Named.TriangleRead.targetQuarter cell upper grid ∧
      Named.TriangleRead.targetQuarter cell upper grid ≤ 2 * boxContent cell := by
  rw [Named.TriangleRead.targetQuarter_eq]
  let point := (Named.cellTriangle cell upper).t
  have atTag (tag : Cell) (_ : tag ∈ grid.cells) :
      0 ≤ boxContent cell * projectiveAreaSlice point tag.start ∧
        boxContent cell * projectiveAreaSlice point tag.start ≤ 2 * boxContent cell := by
    have bound := projectiveAreaSlice_bounds point tag.start
    exact ⟨Arithmetic.mul_nonneg_direct (boxContent_nonneg cell) bound.1.le,
      (Arithmetic.mul_le_mul_of_nonneg_left_direct bound.2 (boxContent_nonneg cell)).trans_eq
        (Fraction.Field.mul_comm _ _)⟩
  have paid := grid.chain.taggedReading_bounds grid.ordered
    (fun t => boxContent cell * projectiveAreaSlice point t) atTag
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at paid
  exact paid

private theorem abs_targetCellReading_le (grid : QuarterPeriod.Quadrature) (cell : RayBox) :
    Fraction.abs (targetCellReading grid cell) ≤ 2 * boxContent cell := by
  unfold targetCellReading
  have first := targetQuarter_bounds cell false grid
  have last := targetQuarter_bounds cell true grid
  have together := (show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct first.1 last.1)
  rw [Bounds.Abs.abs_of_nonnegative (Field.div_nonneg_direct together
    (by decide +kernel : (0 : Rational) ≤ 2))]
  exact (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
    ((Arithmetic.add_le_add_direct first.2 last.2).trans_eq (by ring1))

private theorem abs_targetCellsReading_le (grid : QuarterPeriod.Quadrature) (cells : List RayBox) :
    Fraction.abs (sumCells (targetCellReading grid) cells) ≤ 2 * sumCells boxContent cells := by
  induction cells with
  | nil =>
    change Fraction.abs (0 : Rational) ≤ 2 * 0
    rw [Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0),
      Fraction.Field.mul_zero_direct]
  | cons first last previous =>
    change Fraction.abs (targetCellReading grid first + sumCells (targetCellReading grid) last) ≤
      2 * (boxContent first + sumCells boxContent last)
    exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
      (abs_targetCellReading_le grid first) previous)).trans_eq (by ring1)

/-- The displayed physical boundary allowance uses the actual inverse-scaled contents. -/
public theorem sourceBoundaryAllowance_eq (continued : Named.Continuation (interiorCensus name)) (depth : Nat) :
    sourceBoundaryAllowance continued depth =
      2 * sumCells boxContent (NegativeScale.boundaryCells continued.target depth) := by
  unfold sourceBoundaryAllowance
  rw [sumCells_congr _ (fun cell => (1 / 2 : Rational) ^ 2 * boxContent cell) _
    (fun cell _ => NegativeScale.content_eq cell (1 / 2) (by decide +kernel)),
    sumCells_mul_left]
  let total := sumCells boxContent (NegativeScale.boundaryCells continued.target depth)
  have coefficient : (8 : Rational) * (1 / 2) ^ 2 = 2 := by decide +kernel
  change 8 * ((1 / 2 : Rational) ^ 2 * total) = 2 * total
  calc
    _ = (8 * (1 / 2 : Rational) ^ 2) * total := by ring1
    _ = _ := by rw [coefficient]

/-- The actual whole source bank and retained target bank differ by only the paid physical source strip area. -/
public theorem abs_fullSourceReading_sub_interiorTargetReading_le
    (continued : Named.Continuation (interiorCensus name)) (sameAttempt : name.attempt = interiorAttempt)
    (jet : PolynomialJet (continued.sheet sameLeaf).derivatives) (grid : QuarterPeriod.Quadrature)
    (depth : Nat) (request : Rational) :
    Fraction.abs (fullSourceReading continued jet grid depth request - interiorTargetReading continued grid depth) ≤
      sourceBoundaryAllowance continued depth := by
  unfold fullSourceReading interiorTargetReading
  rw [sourceCellsReading_eq continued sameAttempt, NegativeScale.sumCells_partition, sourceBoundaryAllowance_eq]
  let inside := sumCells (targetCellReading grid) (NegativeScale.interiorCells continued.target depth)
  let boundary := sumCells (targetCellReading grid) (NegativeScale.boundaryCells continued.target depth)
  change Fraction.abs (inside + boundary - inside) ≤ _
  rw [show inside + boundary - inside = boundary by ring1]
  exact abs_targetCellsReading_le grid _

end Purelib.Examples.Geometry.Paraboloid.Triangle
