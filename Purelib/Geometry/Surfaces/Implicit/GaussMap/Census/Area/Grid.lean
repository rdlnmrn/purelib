module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Cell
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Height.Inspection
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Reading
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Signed inverse area with omissions on an actual projective grid -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_right
  sumFin_mul_left sumFin_sub sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
  (cells cells_content cells_refine cells_widthX cells_widthY horizontalSpan verticalSpan
    sumCells_eq_sumFin sumCells_lowerTag_eq_product)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Integration.Partition renaming Interval → Tag
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)

namespace GridCell

set_option genInjectivity false in
/-- Evidence that the original census gives the signed Euler count of the original mesh.

The physical route identifies the original vertex stars and regular links.
The independent route retains the failed physical inspection and a checked
equality of the two counts, which is the equality used by the area fold.
-/
public inductive CountEvidence {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {equation : Sparse Rational 3} {ray : Point Rational} {ambient : Box} {partition : ambient.Partition}
    {system : NormalEquations equation ray} (census : Named system partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational) where
  /-- The original named leaves pay their actual mesh height stars. -/
  | physical (height : HeightReceipt census orders points)
  /-- The checked signed count agrees with the independently counted original mesh. -/
  | independent (inspection : HeightInspection census orders points)
      (failed : ∀ receipt, inspection ≠ .checked receipt)
      (agrees : census.signedCount true + census.signedCount false = owner.eulerCharacteristic)

/-- Recover the exact equality consumed by the inverse area reading. -/
public theorem CountEvidence.euler {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {equation : Sparse Rational 3} {ray : Point Rational} {ambient : Box} {partition : ambient.Partition}
    {system : NormalEquations equation ray} {census : Named system partition}
    {points : Fin vertexCount → Vector3 Rational} {gluing : Gluing owner}
    {orders : VectorData (LinkOrder owner) vertexCount} (saved : CountEvidence census orders points)
    (surface : Manifold gluing orders) :
    census.signedCount true + census.signedCount false = owner.eulerCharacteristic :=
  match saved with
  | .physical height => height.euler surface
  | .independent _ _ agrees => agrees

end GridCell

set_option genInjectivity false in
/-- The original signed inverse census for one rectangle and one fixed physical triangulation.

Local directions may vary across rectangles. Every cell still uses the
same original polynomial partition and uses the signed count of the same
mesh with the same link orders.
-/
public structure GridCell {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    (equation : Sparse Rational 3) {ambient : Box} (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (cell : RayBox) where
  /-- The ray at which the original leaf census was established. -/
  ray : Point Rational
  /-- The census keeps every occurrence of the original ambient partition. -/
  census : Named (NormalEquations.build equation ray) partition
  /-- The continuation carrying the same original names into the target cell. -/
  continued : Continuation census
  /-- The actual tolerance used to read the inverses at the target anchors. -/
  request : Rational
  /-- The retained local inverse request is positive. -/
  positive : 0 < request
  /-- Both actual original inverse triangles on each named leaf. -/
  bank : CellBank continued cell request
  /-- The exact signed Euler count evidence for the same original census. -/
  countEvidence : GridCell.CountEvidence census orders points

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
variable {equation : Sparse Rational 3} {ambient : Box} {partition : ambient.Partition}
variable {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
variable {points : Fin vertexCount → Vector3 Rational} {depth : Nat} {target : RayBox}

/-- A partial bank indexed by all actual dyadic rectangles of the original target box.

A present entry retains its original inverse and signed count evidence.
An omitted entry still refers to its exact rectangle in the original grid.
-/
public abbrev DyadicGrid {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    (equation : Sparse Rational 3) {ambient : Box} (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (depth : Nat) (target : RayBox) :=
  DependentVector fun index : Fin (cells depth target).length =>
    Option (GridCell equation partition orders points ((cells depth target).get index))

namespace DyadicGrid

/-- The retained target tags over every rectangle, including omitted cells. -/
public def targetWeight (depth : Nat) (target : RayBox) (period : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun index : Fin (cells depth target).length => CellBank.targetWeight ((cells depth target).get index) period

/-- The full target weight is the finite sum of the same original rectangle weights. -/
public theorem targetWeight_eq_sumFin (depth : Nat) (target : RayBox) (period : QuarterPeriod.Quadrature) :
    targetWeight depth target period = sumFin (fun index : Fin (cells depth target).length =>
      CellBank.targetWeight ((cells depth target).get index) period) := (rfl)

/-- Read the same dyadic target grid with a supplied tag at each of its original indices. -/
public def retaggedWeight (depth : Nat) (target : RayBox) (period : QuarterPeriod.Quadrature)
    (tag : Fin (cells depth target).length → Point Rational) : Rational :=
  sumFin fun index => (2 * boxContent ((cells depth target).get index)) *
    projectiveQuarterArea period (tag index) / (2 * period.fullTurnDenominator)

/-- Retagging the actual inverse grid incurs a uniform error that decays with its dyadic depth.

The parent content is preserved exactly by the same grid. This bounds
comparison with reference tags before applying the full-turn normalization.
-/
public theorem abs_targetWeight_sub_retaggedWeight_le (depth : Nat) (target : RayBox)
    (period : QuarterPeriod.Quadrature) (tag : Fin (cells depth target).length → Point Rational)
    (inside : ∀ index, ((cells depth target).get index).Contains ⟨(tag index).x, (tag index).y⟩)
    (bounded : ∀ p : Point Rational, target.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1) :
    Fraction.abs (targetWeight depth target period - retaggedWeight depth target period tag) ≤
      (112 * (target.widthX + target.widthY) * (1 / 2 : Rational) ^ depth /
        (2 * period.fullTurnDenominator)) * boxContent target := by
  let rectangle (index : Fin (cells depth target).length) := (cells depth target).get index
  let norm := 2 * period.fullTurnDenominator
  let rate := 112 * (target.widthX + target.widthY) * (1 / 2 : Rational) ^ depth / norm
  have localBound (index : Fin (cells depth target).length) :
      Fraction.abs (CellBank.targetWeight (rectangle index) period -
        (2 * boxContent (rectangle index)) * projectiveQuarterArea period (tag index) / norm) ≤
        rate * boxContent (rectangle index) := by
    let cell := rectangle index
    have member : cell ∈ cells depth target := List.get_mem _ _
    have refines := cells_refine depth target member
    have paid := CellBank.abs_targetWeight_sub_retagged_le cell cell period (tag index)
      (cellTriangle_inside cell false).1 (cellTriangle_inside cell true).1 (inside index) (fun p contained =>
      bounded p (refines.contains contained))
    apply paid.trans_eq
    have widths : 112 * (cell.widthX + cell.widthY) =
        112 * (target.widthX + target.widthY) * (1 / 2 : Rational) ^ depth := by
      rw [cells_widthX depth target member, cells_widthY depth target member]
      ring1
    exact congrArg (fun width => (width / norm) * boxContent cell) widths
  have content : sumFin (fun index => boxContent (rectangle index)) = boxContent target :=
    (sumCells_eq_sumFin _ _).symm.trans (cells_content depth target)
  unfold targetWeight retaggedWeight
  rw [← sumFin_sub]
  exact ((abs_sumFin_le _).trans (sumFin_le localBound)).trans_eq
    ((sumFin_mul_left _ _).trans (congrArg (fun area => rate * area) content))

/-- The exact lower corner of each retained projective grid rectangle. -/
@[expose] public def lowerTag (depth : Nat) (target : RayBox)
    (index : Fin (cells depth target).length) : Point Rational :=
  let cell := (cells depth target).get index
  ⟨cell.xLower, cell.yLower⟩

/-- The retained lower tag belongs to its exact rectangle. -/
public theorem lowerTag_inside (depth : Nat) (target : RayBox) (index : Fin (cells depth target).length) :
    ((cells depth target).get index).Contains ⟨(lowerTag depth target index).x, (lowerTag depth target index).y⟩ :=
  (cellTriangle_inside ((cells depth target).get index) false).1

/-- The lower-tagged target grid is an exact iterated pair of original dyadic interval readings.

This identifies the same normalized weights before estimating the
projective density by a rational primitive.
-/
public theorem retaggedWeight_lower_eq_product (depth : Nat) (target : RayBox) (period : QuarterPeriod.Quadrature) :
    retaggedWeight depth target period (lowerTag depth target) =
      Tag.taggedReading (Tag.dyadic (horizontalSpan target) depth)
        (fun x => Tag.taggedReading (Tag.dyadic (verticalSpan target) depth)
          (fun y => projectiveQuarterArea period ⟨x, y⟩)) / period.fullTurnDenominator := by
  let denominator := period.fullTurnDenominator
  let integrand (x y : Rational) := projectiveQuarterArea period ⟨x, y⟩
  let value (cell : RayBox) := boxContent cell * integrand cell.xLower cell.yLower
  let term (index : Fin (cells depth target).length) := value ((cells depth target).get index)
  change sumFin (fun index : Fin (cells depth target).length =>
    (2 * boxContent ((cells depth target).get index)) * projectiveQuarterArea period (lowerTag depth target index) /
      (2 * denominator)) = _
  calc
    _ = sumFin (fun index => term index * denominator⁻¹) := by
      apply sumFin_congr
      intro index
      have two : (2 : Rational) ≠ 0 := by decide +kernel
      change (2 * boxContent ((cells depth target).get index)) *
        projectiveQuarterArea period (lowerTag depth target index) / (2 * denominator) = _
      rw [mul_assoc, Fraction.Field.mul_div_mul_left_direct _ _ _ two]
      exact Fraction.Field.div_eq_mul_inv_direct (term index) denominator
    _ = sumFin term * denominator⁻¹ := sumFin_mul_right term _
    _ = _ := by
      have sum := (sumCells_eq_sumFin value (cells depth target)).symm
      change sumFin term = _ at sum
      rw [sum, sumCells_lowerTag_eq_product depth target integrand, Fraction.Field.div_eq_mul_inv_direct]

private def cellSource {cell : RayBox} (entry : Option (GridCell equation partition orders points cell))
    (period : QuarterPeriod.Quadrature) : Rational :=
  match entry with
  | none => 0
  | some saved => saved.bank.fullTurns period

private def omissionAllowance (cell : RayBox) (period : QuarterPeriod.Quadrature) : Rational :=
  Fraction.abs (owner.eulerCharacteristic : Rational) * (2 * boxContent cell / period.fullTurnDenominator)

private theorem omitted_abs_sub_le (cell : RayBox) (period : QuarterPeriod.Quadrature) :
    Fraction.abs (0 - (owner.eulerCharacteristic : Rational) * CellBank.targetWeight cell period) ≤
      omissionAllowance (owner := owner) cell period := by
  let mass := CellBank.targetWeight cell period
  let count : Rational := owner.eulerCharacteristic
  have bounded := CellBank.targetWeight_bounds cell period
  change Fraction.abs (0 - count * mass) ≤ Fraction.abs count * (2 * boxContent cell / period.fullTurnDenominator)
  rw [show (0 : Rational) - count * mass = -(count * mass) by ring1, Bounds.Abs.abs_neg_direct,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative bounded.1]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct bounded.2 (Arithmetic.abs_nonneg_direct count)

private def cellAllowance {cell : RayBox} (entry : Option (GridCell equation partition orders points cell))
    (period : QuarterPeriod.Quadrature) : Rational :=
  match entry with
  | none => omissionAllowance (owner := owner) cell period
  | some saved => saved.bank.fullTurnAllowance period

/-- The actual retained signed inverse-area reading for one target rectangle. -/
public def atom (bank : DyadicGrid equation partition orders points depth target)
    (index : Fin (cells depth target).length) (period : QuarterPeriod.Quadrature) : Rational :=
  cellSource (bank.get index) period

/-- The signed inverse reading at one exact rectangle and its original leaf occurrence. -/
public def leafAtom (bank : DyadicGrid equation partition orders points depth target)
    (index : Fin (cells depth target).length) (leaf : Fin partition.leaves.length)
    (period : QuarterPeriod.Quadrature) : Rational :=
  match bank.get index with
  | none => 0
  | some saved => saved.bank.leafFullTurns leaf period

/-- The original signed census count on a retained inverse leaf, or zero at an omitted rectangle. -/
public def leafCount (bank : DyadicGrid equation partition orders points depth target)
    (index : Fin (cells depth target).length) (leaf : Fin partition.leaves.length) : Int :=
  match bank.get index with
  | none => 0
  | some saved => saved.bank.leafCount leaf

/-- An omitted original target rectangle has zero retained signed count on every original leaf. -/
public theorem leafCount_eq_zero_of_none (bank : DyadicGrid equation partition orders points depth target)
    (index : Fin (cells depth target).length) (leaf : Fin partition.leaves.length)
    (omitted : bank.get index = none) : bank.leafCount index leaf = 0 := by
  unfold leafCount
  rw [omitted]

/-- The actual inverse atom is the exact sum over its original leaves. -/
public theorem atom_eq_sum_leaves (bank : DyadicGrid equation partition orders points depth target)
    (index : Fin (cells depth target).length) (period : QuarterPeriod.Quadrature) :
    bank.atom index period = sumFin (fun leaf => bank.leafAtom index leaf period) := by
  unfold atom leafAtom
  cases bank.get index with
  | none => exact sumFin_zero.symm
  | some saved => exact saved.bank.fullTurns_eq_sum_leaves period

/-- Sum the signed original inverse-area readings on the checked target rectangles. -/
public def source (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun index => bank.atom index period

/-- The whole inverse grid retains the original sum of its actual atom readings. -/
public theorem source_eq_sum_atoms (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) :
    bank.source period = sumFin (fun index => bank.atom index period) := (rfl)

/-- Pay each retained inverse error and each omitted target rectangle in full-turn units. -/
public def allowance (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun index => cellAllowance (bank.get index) period

private theorem cell_abs_sub_le {cell : RayBox} (entry : Option (GridCell equation partition orders points cell))
    (surface : Manifold gluing orders) (period : QuarterPeriod.Quadrature) :
    Fraction.abs (cellSource entry period - (owner.eulerCharacteristic : Rational) *
      CellBank.targetWeight cell period) ≤ cellAllowance entry period := by
  cases entry with
  | some saved =>
    have paid := saved.bank.fullTurns_abs_sub_count_le period saved.positive
    rw [saved.countEvidence.euler surface] at paid
    exact paid
  | none => exact omitted_abs_sub_le cell period

/-- The signed inverse grid approximates the independent Euler count times the whole target weight.

Each included rectangle uses its actual inverse readings and original
mesh count evidence. The estimate pays any omissions up to the corresponding
exact rectangle contents, even when the Euler count is negative.
-/
public theorem abs_sub_euler_le (bank : DyadicGrid equation partition orders points depth target)
    (surface : Manifold gluing orders) (period : QuarterPeriod.Quadrature) :
    Fraction.abs (bank.source period - (owner.eulerCharacteristic : Rational) * targetWeight depth target period) ≤
      bank.allowance period := by
  unfold source atom targetWeight allowance
  rw [← sumFin_mul_left, ← sumFin_sub]
  exact (abs_sumFin_le _).trans (sumFin_le fun index => cell_abs_sub_le (bank.get index) surface period)

/-- The exact signed leaf counts weighted by the corresponding retained target rectangle. -/
public def countAtom (bank : DyadicGrid equation partition orders points depth target)
    (index : Fin (cells depth target).length) (period : QuarterPeriod.Quadrature) : Rational :=
  (sumFin fun leaf => (bank.leafCount index leaf : Rational)) *
    CellBank.targetWeight ((cells depth target).get index) period

/-- The exact weighted signed census on the retained target grid. -/
public def countSource (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun index => bank.countAtom index period

/-- The census sum reads its original target atoms in grid order. -/
public theorem countSource_eq_sum (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) :
    bank.countSource period = sumFin (fun index => bank.countAtom index period) := (rfl)

/-- The census atom reads exactly the weighted counts of its retained original leaf occurrences. -/
public theorem countAtom_eq_sum (bank : DyadicGrid equation partition orders points depth target)
    (index : Fin (cells depth target).length) (period : QuarterPeriod.Quadrature) :
    bank.countAtom index period = sumFin (fun leaf => (bank.leafCount index leaf : Rational) *
      CellBank.targetWeight ((cells depth target).get index) period) :=
  (sumFin_mul_right _ _).symm

/-- The count reading pays only omitted target rectangles. -/
public def countAllowance (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun index => match bank.get index with
  | none => omissionAllowance (owner := owner) ((cells depth target).get index) period
  | some _ => 0

/-- Sum the exact original target weights of only the missing inverse rectangles. -/
public def omittedWeight (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun index => match bank.get index with
  | none => CellBank.targetWeight ((cells depth target).get index) period
  | some _ => 0

/-- The same omitted weight reads the actual original grid entry at each original index. -/
public theorem omittedWeight_eq (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) :
    bank.omittedWeight period = sumFin (fun index => match bank.get index with
      | none => CellBank.targetWeight ((cells depth target).get index) period
      | some _ => 0) := (rfl)

/-- The exact omitted weight is nonnegative on the actual original target rectangles. -/
public theorem omittedWeight_nonnegative (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : 0 ≤ bank.omittedWeight period := by
  unfold omittedWeight
  refine sumFin_zero.symm.trans_le (sumFin_le fun index => ?_)
  cases bank.get index with
  | none => exact (CellBank.targetWeight_bounds ((cells depth target).get index) period).1
  | some saved => exact Basic.le_refl 0

/-- The signed retained count and exact omitted weight recover the whole target weight times Euler. -/
public theorem countSource_add_omittedWeight (bank : DyadicGrid equation partition orders points depth target)
    (surface : Manifold gluing orders) (period : QuarterPeriod.Quadrature) :
    bank.countSource period + (owner.eulerCharacteristic : Rational) * bank.omittedWeight period =
      (owner.eulerCharacteristic : Rational) * targetWeight depth target period := by
  unfold countSource omittedWeight targetWeight
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr
  intro index
  unfold countAtom leafCount
  cases bank.get index with
  | none =>
    have zero : (sumFin fun _ : Fin partition.leaves.length => ((0 : Int) : Rational)) = 0 := sumFin_zero
    rw [zero, Fraction.Field.zero_mul_direct, Fraction.Field.zero_add]
  | some saved =>
    rw [saved.bank.leafCounts_eq_count, saved.countEvidence.euler surface, Fraction.Field.mul_zero_direct]
    ring1

/-- The omission charge uses the exact positive target weights rather than their area upper bounds. -/
public def weightedCountAllowance (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  Fraction.abs (owner.eulerCharacteristic : Rational) * bank.omittedWeight period

/-- Read the exact count factor and the original omitted target weights. -/
public theorem weightedCountAllowance_eq (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : bank.weightedCountAllowance period =
      Fraction.abs (owner.eulerCharacteristic : Rational) * bank.omittedWeight period := (rfl)

/-- The complete inverse count's deficit is exactly the weighted omission charge in absolute value. -/
public theorem abs_countSource_sub_targetWeight_eq (bank : DyadicGrid equation partition orders points depth target)
    (surface : Manifold gluing orders) (period : QuarterPeriod.Quadrature) :
    Fraction.abs (bank.countSource period - (owner.eulerCharacteristic : Rational) *
      targetWeight depth target period) = bank.weightedCountAllowance period := by
  let counted := bank.countSource period
  let euler : Rational := owner.eulerCharacteristic
  let omitted := bank.omittedWeight period
  let all := targetWeight depth target period
  have sum := bank.countSource_add_omittedWeight surface period
  have diff : counted - euler * all = -(euler * omitted) := by
    change counted + euler * omitted = euler * all at sum
    rw [← sum]
    ring1
  change Fraction.abs (counted - euler * all) = Fraction.abs euler * omitted
  rw [diff, Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (bank.omittedWeight_nonnegative period)]

/-- The exact omission charge is at most the previous rectangle-content bound. -/
public theorem weightedCountAllowance_le_countAllowance
    (bank : DyadicGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : bank.weightedCountAllowance period ≤ bank.countAllowance period := by
  unfold weightedCountAllowance omittedWeight countAllowance
  rw [← sumFin_mul_left]
  apply sumFin_le
  intro index
  cases bank.get index with
  | none =>
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (CellBank.targetWeight_bounds ((cells depth target).get index) period).2 (Arithmetic.abs_nonneg_direct _)
  | some saved =>
    rw [Fraction.Field.mul_zero_direct]

/-- A complete cell's exact census gives the full signed mesh Euler count. -/
private theorem abs_countAtom_sub_le (bank : DyadicGrid equation partition orders points depth target)
    (index : Fin (cells depth target).length) (surface : Manifold gluing orders)
    (period : QuarterPeriod.Quadrature) :
    Fraction.abs (bank.countAtom index period -
      (owner.eulerCharacteristic : Rational) * CellBank.targetWeight ((cells depth target).get index) period) ≤
      (match bank.get index with
      | none => omissionAllowance (owner := owner) ((cells depth target).get index) period
      | some _ => 0) := by
  unfold countAtom leafCount
  cases bank.get index with
  | none =>
    have zero : (sumFin fun _ : Fin partition.leaves.length => ((0 : Int) : Rational)) = 0 := sumFin_zero
    rw [zero, Fraction.Field.zero_mul_direct]
    exact omitted_abs_sub_le _ period
  | some saved =>
    rw [saved.bank.leafCounts_eq_count, saved.countEvidence.euler surface]
    rw [show ((owner.eulerCharacteristic : Rational) * CellBank.targetWeight ((cells depth target).get index) period) -
      (owner.eulerCharacteristic : Rational) * CellBank.targetWeight ((cells depth target).get index) period = 0 by
        ring1]
    change Fraction.abs (0 : Rational) ≤ 0
    decide +kernel

/-- Compare the exact retained counts with Euler times the whole target weight. -/
public theorem abs_countSource_sub_euler_le (bank : DyadicGrid equation partition orders points depth target)
    (surface : Manifold gluing orders) (period : QuarterPeriod.Quadrature) :
    Fraction.abs (bank.countSource period -
      (owner.eulerCharacteristic : Rational) * targetWeight depth target period) ≤ bank.countAllowance period := by
  unfold countSource countAllowance targetWeight
  rw [← sumFin_mul_left, ← sumFin_sub]
  exact (abs_sumFin_le _).trans (sumFin_le fun index => bank.abs_countAtom_sub_le index surface period)

private theorem abs_total_sub_scaled_euler_le (period : QuarterPeriod.Quadrature)
    {actual count expected allowance error : Rational}
    (paid : Fraction.abs (actual - count * targetWeight depth target period) ≤ allowance)
    (normalized : Fraction.abs (targetWeight depth target period - expected) ≤ error) :
    Fraction.abs (actual - count * expected) ≤ allowance + Fraction.abs count * error := by
  let weight := targetWeight depth target period
  have scale := Arithmetic.mul_le_mul_of_nonneg_left_direct normalized (Arithmetic.abs_nonneg_direct count)
  rw [← Bounds.Abs.abs_mul_direct] at scale
  rw [show actual - count * expected = (actual - count * weight) + count * (weight - expected) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct paid scale)

/-- An enclosure of the full target weight combines with the actual inverse-grid error.

The same independent Euler count scales the quantitative normalization
error. A zero count removes that error without a division by the count.
-/
public theorem abs_sub_scaled_euler_le (bank : DyadicGrid equation partition orders points depth target)
    (surface : Manifold gluing orders) (period : QuarterPeriod.Quadrature) {expected error : Rational}
    (normalized : Fraction.abs (targetWeight depth target period - expected) ≤ error) :
    Fraction.abs (bank.source period - (owner.eulerCharacteristic : Rational) * expected) ≤
      bank.allowance period + Fraction.abs (owner.eulerCharacteristic : Rational) * error := by
  exact abs_total_sub_scaled_euler_le period (bank.abs_sub_euler_le surface period) normalized

/-- Apply the same target normalization using exact signed counts and only the omitted-cell allowance. -/
public theorem abs_countSource_sub_scaled_euler_le (bank : DyadicGrid equation partition orders points depth target)
    (surface : Manifold gluing orders) (period : QuarterPeriod.Quadrature) {expected error : Rational}
    (normalized : Fraction.abs (targetWeight depth target period - expected) ≤ error) :
    Fraction.abs (bank.countSource period - (owner.eulerCharacteristic : Rational) * expected) ≤
      bank.countAllowance period + Fraction.abs (owner.eulerCharacteristic : Rational) * error :=
  abs_total_sub_scaled_euler_le period (bank.abs_countSource_sub_euler_le surface period) normalized

end DyadicGrid

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
