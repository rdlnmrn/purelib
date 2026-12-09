module
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Quarter

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Quarter
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Height.Inspection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # The signed inverse-area fold of one target cell -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_right sumFin_sub sumFin_succ)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)
open Purelib.Integration.Partition renaming Interval → Tag
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray} {partition : box.Partition} {census : Named system partition}
variable {continued : Continuation census} {index : Fin partition.leaves.length}
variable {name : NamedPreimage system (partition.leaves.get index)} {same : census.leaf index = .inr name}
variable {cell : RayBox} {request : Rational}

/-- The exact doubled-area target sum over the two actual tagged halves of a rectangle. -/
public def doubledTargetQuarter (cell : RayBox) (grid : QuarterPeriod.Quadrature) : Rational :=
  TriangleRead.targetQuarter cell false grid + TriangleRead.targetQuarter cell true grid

set_option genInjectivity false in
/-- The two original inverse triangles and their common polynomial jet on one named leaf.

Their projected anchors stay in the same retained continuation. This
allows both signed graph curvature readings to use that leaf's normal
orientation even when the ambient rational readings have nonzero residuals.
-/
public structure InverseCell (continued : Continuation census) {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name)
    (cell : RayBox) (request : Rational) where
  /-- The original derivative cache used by both halves. -/
  jet : PolynomialJet (continued.sheet same).derivatives
  /-- The two actual inverse triangles in their original order. -/
  halves : (upper : Bool) → TriangleRead continued same cell upper request
  /-- Each actual projected anchor stays in the named sheet. -/
  anchors : ∀ upper, let q := projectiveCoordinates (halves upper).gradient
    (continued.sheet same).target.Contains ⟨q.x, q.y⟩

namespace InverseCell

/-- Prepare both exact retained inverse readings with the same original jet. -/
public def build (continued : Continuation census) (same : census.leaf index = .inr name)
    (cell : RayBox) (fits : cell.Refines continued.target) (request : Rational) (positive : 0 < request)
    (clearance : ∀ upper, request / name.pivotSign.margin +
      max (Fraction.abs ((cellTriangle cell upper).t.x - ray.x))
        (Fraction.abs ((cellTriangle cell upper).t.y - ray.y)) ≤ (continued.sheet same).radius) :
    InverseCell continued same cell request := by
  let lower := TriangleRead.build continued same cell fits false request
  let upper := TriangleRead.build continued same cell fits true request
  refine ⟨PolynomialJet.ofRanges (continued.sheet same).derivatives, (fun | false => lower | true => upper), ?_⟩
  intro side
  cases side
  · exact lower.projectedAnchor_inside positive (clearance false)
  · exact upper.projectedAnchor_inside positive (clearance true)

/-- The sum of the actual signed curvature readings on the two inverse triangles in doubled-area units. -/
public def source (saved : InverseCell continued same cell request) (grid : QuarterPeriod.Quadrature) : Rational :=
  (saved.halves false).signedSourceQuarter saved.jet grid + (saved.halves true).signedSourceQuarter saved.jet grid

/-- The two retained rational quarter allowances in the same doubled-area units. -/
public def allowance (saved : InverseCell continued same cell request) : Rational :=
  (saved.halves false).quarterAllowance saved.jet + (saved.halves true).quarterAllowance saved.jet

/-- The two actual inverse halves approximate the original target sum times the same named signed count. -/
public theorem abs_sub_le (saved : InverseCell continued same cell request) (grid : QuarterPeriod.Quadrature)
    (positive : 0 < request) :
    Fraction.abs (saved.source grid -
      ((name.contribution true + name.contribution false : Int) : Rational) * doubledTargetQuarter cell grid) ≤
      saved.allowance := by
  let count : Rational := (name.contribution true + name.contribution false : Int)
  let lower := saved.halves false
  let upper := saved.halves true
  let first := lower.signedSourceQuarter saved.jet grid
  let last := upper.signedSourceQuarter saved.jet grid
  let lowerTarget := lower.signedTargetQuarter saved.jet grid
  let upperTarget := upper.signedTargetQuarter saved.jet grid
  have firstPaid := lower.abs_signedSourceQuarter_sub_signedTargetQuarter_le saved.jet grid positive
  have lastPaid := upper.abs_signedSourceQuarter_sub_signedTargetQuarter_le saved.jet grid positive
  have target : lowerTarget + upperTarget = count * doubledTargetQuarter cell grid := by
    change lower.signedTargetQuarter saved.jet grid + upper.signedTargetQuarter saved.jet grid = _
    rw [lower.signedTargetQuarter_eq_count saved.jet grid (saved.anchors false),
      upper.signedTargetQuarter_eq_count saved.jet grid (saved.anchors true)]
    unfold doubledTargetQuarter
    ring1
  change Fraction.abs ((first + last) - (count * doubledTargetQuarter cell grid)) ≤ _
  rw [← target, show first + last - (lowerTarget + upperTarget) =
    (first - lowerTarget) + (last - upperTarget) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstPaid lastPaid)

end InverseCell

set_option genInjectivity false in
/-- One actual original leaf's result for the common target rectangle. -/
public inductive CellLeaf (continued : Continuation census) (index : Fin partition.leaves.length)
    (cell : RayBox) (request : Rational) where
  /-- The original leaf is excluded on both rays. -/
  | excluded (value : Exclusion system (partition.leaves.get index)) (same : census.leaf index = .inl value)
  /-- The original named leaf retains both of its actual inverse triangles. -/
  | read {name : NamedPreimage system (partition.leaves.get index)} {same : census.leaf index = .inr name}
      (saved : InverseCell continued same cell request)

namespace CellLeaf

/-- The original leaf's signed curvature term with doubled area. -/
public def source (entry : CellLeaf continued index cell request) (grid : QuarterPeriod.Quadrature) : Rational :=
  match entry with
  | .excluded _ _ => 0
  | .read saved => saved.source grid

/-- The retained per-leaf bound in doubled-area units. -/
public def allowance (entry : CellLeaf continued index cell request) : Rational :=
  match entry with
  | .excluded _ _ => 0
  | .read saved => saved.allowance

/-- The contribution known to the original census on both line orientations. -/
private def count (index : Fin partition.leaves.length) : Int :=
  census.contribution index true + census.contribution index false

/-- The per-leaf source bound uses that exact original census contribution. -/
private theorem abs_sub_le (entry : CellLeaf continued index cell request) (grid : QuarterPeriod.Quadrature)
    (positive : 0 < request) :
    Fraction.abs (entry.source grid -
      ((count (census := census) index : Int) : Rational) * doubledTargetQuarter cell grid) ≤ entry.allowance := by
  cases entry with
  | excluded excluded same =>
    have zero : (count (census := census) index : Int) = 0 := by
      unfold count
      rw [census.contribution_eq_match, census.contribution_eq_match, same]
      rfl
    rw [zero]
    change Fraction.abs (0 - ((0 : Int) : Rational) * doubledTargetQuarter cell grid) ≤ 0
    have castZero : ((0 : Int) : Rational) = 0 := by decide +kernel
    rw [castZero, Fraction.Field.zero_mul_direct]
    decide +kernel
  | @read actualName actualSame saved =>
    have found : count (census := census) index = actualName.contribution true + actualName.contribution false := by
      unfold count
      rw [census.contribution_eq_match, census.contribution_eq_match, actualSame]
    rw [found]
    exact saved.abs_sub_le grid positive

end CellLeaf

/-- The complete original inverse-cell readings in the unchanged census leaf order. -/
public abbrev CellBank (continued : Continuation census) (cell : RayBox) (request : Rational) :=
  DependentVector fun index : Fin partition.leaves.length => CellLeaf continued index cell request

namespace CellBank

/-- Build the two actual inverse triangles for every named leaf, preserving every original exclusion. -/
public def build (continued : Continuation census) (cell : RayBox) (fits : cell.Refines continued.target)
    (request : Rational) (positive : 0 < request)
    (clearance : ∀ index name (same : census.leaf index = .inr name) upper, request / name.pivotSign.margin +
      max (Fraction.abs ((cellTriangle cell upper).t.x - ray.x))
        (Fraction.abs ((cellTriangle cell upper).t.y - ray.y)) ≤ (continued.sheet same).radius) :
    CellBank continued cell request :=
  DependentVector.ofFn fun index =>
    match same : census.leaf index with
    | .inl value => .excluded value same
    | .inr name => .read (InverseCell.build continued same cell fits request positive (clearance index name same))

/-- The whole signed inverse reading of the original cell in doubled-area units. -/
public def source (bank : CellBank continued cell request) (grid : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun index => (bank.get index).source grid

/-- Sum the actual original per-leaf quarter allowances, with doubled area. -/
public def allowance (bank : CellBank continued cell request) : Rational :=
  sumFin fun index => (bank.get index).allowance

private theorem cast_sum {count : Nat} (values : Fin count → Int) :
    ((sumFin values : Int) : Rational) = sumFin (fun index => (values index : Rational)) := by
  induction count with
  | zero =>
    change ((0 : Int) : Rational) = 0
    decide +kernel
  | succ count earlier =>
    rw [sumFin_succ, sumFin_succ, Fraction.Cast.intCast_add_direct, earlier]

/-- The original signed count on the two rays of a single original leaf. -/
public def leafCount (_bank : CellBank continued cell request) (index : Fin partition.leaves.length) : Int :=
  CellLeaf.count (census := census) index

/-- The cast sum of original leaf counts is the retained original two-ray census count. -/
public theorem leafCounts_eq_count (bank : CellBank continued cell request) :
    (sumFin fun leaf => (bank.leafCount leaf : Rational)) =
      ((census.signedCount true + census.signedCount false : Int) : Rational) := by
  rw [census.signedCount_eq_sum, census.signedCount_eq_sum, ← sumFin_add, cast_sum]
  rfl

/-- The whole cell approximates its exact target tag sum times its two signed normal counts. -/
public theorem abs_sub_le (bank : CellBank continued cell request) (grid : QuarterPeriod.Quadrature)
    (positive : 0 < request) :
    Fraction.abs (bank.source grid -
      ((census.signedCount true + census.signedCount false : Int) : Rational) * doubledTargetQuarter cell grid) ≤
      bank.allowance := by
  let target := doubledTargetQuarter cell grid
  let actual : Fin partition.leaves.length → Rational := fun index => (bank.get index).source grid
  change Fraction.abs (sumFin actual -
    ((census.signedCount true + census.signedCount false : Int) : Rational) * target) ≤ bank.allowance
  rw [← bank.leafCounts_eq_count, ← sumFin_mul_right, ← sumFin_sub]
  exact (abs_sumFin_le _).trans (sumFin_le fun index => (bank.get index).abs_sub_le grid positive)

/-- The original physical height receipt replaces the two ray counts by the same mesh's Euler count. -/
public theorem abs_sub_euler_le {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    {points : Fin vertexCount → Vector3 Rational} (bank : CellBank continued cell request)
    (height : HeightReceipt census orders points) (surface : Manifold gluing orders)
    (grid : QuarterPeriod.Quadrature) (positive : 0 < request) :
    Fraction.abs (bank.source grid - (owner.eulerCharacteristic : Rational) * doubledTargetQuarter cell grid) ≤
      bank.allowance := by
  rw [← height.euler surface]
  exact bank.abs_sub_le grid positive

/-- The same two target tags give the rectangle's actual weight in full turns. -/
public def targetWeight (cell : RayBox) (grid : QuarterPeriod.Quadrature) : Rational :=
  doubledTargetQuarter cell grid / (2 * grid.fullTurnDenominator)

private theorem taggedReading_scale (tags : List Tag) (coefficient : Rational) (read : Rational → Rational) :
    Tag.taggedReading tags (fun time => coefficient * read time) = coefficient * Tag.taggedReading tags read := by
  induction tags with
  | nil => exact (Fraction.Field.mul_zero_direct coefficient).symm
  | cons tag remaining previous =>
    change tag.signedLength * (coefficient * read tag.start) +
      Tag.taggedReading remaining (fun time => coefficient * read time) =
      coefficient * (tag.signedLength * read tag.start + Tag.taggedReading remaining read)
    rw [previous]
    ring1

/-- The retained target weight is the equal-weight mean of its two actual projective anchor readings. -/
public theorem targetWeight_eq (cell : RayBox) (period : QuarterPeriod.Quadrature) :
    targetWeight cell period =
      boxContent cell *
        (projectiveQuarterArea period (cellTriangle cell false).t +
          projectiveQuarterArea period (cellTriangle cell true).t) / (2 * period.fullTurnDenominator) := by
  unfold targetWeight doubledTargetQuarter
  rw [TriangleRead.targetQuarter_eq, TriangleRead.targetQuarter_eq, taggedReading_scale, taggedReading_scale]
  rw [mul_add]

/-- Retag both exact target halves at a common rational point in a certified enclosure.

The enclosure contains the two original target tags and the replacement
tag. Its widths pay their finite period variation in full-turn units.
-/
public theorem abs_targetWeight_sub_retagged_le (cell enclosure : RayBox) (period : QuarterPeriod.Quadrature)
    (tag : Point Rational)
    (firstInside : let point := (cellTriangle cell false).t; enclosure.Contains ⟨point.x, point.y⟩)
    (lastInside : let point := (cellTriangle cell true).t; enclosure.Contains ⟨point.x, point.y⟩)
    (inside : enclosure.Contains ⟨tag.x, tag.y⟩)
    (bounded : ∀ p : Point Rational, enclosure.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1) :
    Fraction.abs (targetWeight cell period -
      (2 * boxContent cell) * projectiveQuarterArea period tag / (2 * period.fullTurnDenominator)) ≤
      (112 * (enclosure.widthX + enclosure.widthY) / (2 * period.fullTurnDenominator)) * boxContent cell := by
  let norm := 2 * period.fullTurnDenominator
  let a := (cellTriangle cell false).t
  let b := (cellTriangle cell true).t
  let read := projectiveQuarterArea period
  let content := boxContent cell
  let span := enclosure.widthX + enclosure.widthY
  have abound := bounded a firstInside
  have bbound := bounded b lastInside
  have tbound := bounded tag inside
  have first := abs_projectiveQuarterArea_retag_le period enclosure firstInside inside
    abound.1 abound.2 tbound.1 tbound.2
  have last := abs_projectiveQuarterArea_retag_le period enclosure lastInside inside bbound.1 bbound.2 tbound.1 tbound.2
  have combined : Fraction.abs ((read a - read tag) + (read b - read tag)) ≤ 112 * span :=
    ((Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct first last)).trans_eq (by
      change 56 * span + 56 * span = _
      ring1)
  have denomPos := (show (0 : Rational) < 4 by decide +kernel).trans_le period.four_le_fullTurnDenominator
  have normPos : 0 < norm :=
    Arithmetic.mul_pos_direct (show (0 : Rational) < 2 by decide +kernel) denomPos
  have factorNonnegative := Arithmetic.mul_nonneg_direct (boxContent_nonneg cell) (Field.inv_pos_direct normPos).le
  rw [targetWeight_eq]
  change Fraction.abs (content * (read a + read b) / norm - 2 * content * read tag / norm) ≤
    (112 * span / norm) * content
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  rw [show content * (read a + read b) * norm⁻¹ - 2 * content * read tag * norm⁻¹ =
    (content * norm⁻¹) * ((read a - read tag) + (read b - read tag)) by ring1,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative factorNonnegative]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct combined factorNonnegative).trans_eq (by ring1)

/-- The normalized period at one reference tag uses its actual rectangle content. -/
public def weightAt (cell : RayBox) (period : QuarterPeriod.Quadrature) (tag : Point Rational) : Rational :=
  boxContent cell * projectiveQuarterArea period tag / period.fullTurnDenominator

/-- Read the exact original area and period factors of the common target tag. -/
public theorem weightAt_formula (cell : RayBox) (period : QuarterPeriod.Quadrature) (tag : Point Rational) :
    weightAt cell period tag = boxContent cell * projectiveQuarterArea period tag / period.fullTurnDenominator := (rfl)

/-- The single-tag weight agrees with the doubled-area formula used by the inverse cells. -/
public theorem weightAt_eq (cell : RayBox) (period : QuarterPeriod.Quadrature) (tag : Point Rational) :
    weightAt cell period tag =
      (2 * boxContent cell) * projectiveQuarterArea period tag / (2 * period.fullTurnDenominator) := by
  let area := boxContent cell
  let read := projectiveQuarterArea period tag
  let denominator := period.fullTurnDenominator
  change area * read / denominator = ((2 * area) * read) / (2 * denominator)
  rw [show (2 * area) * read = 2 * (area * read) by ring1,
    Fraction.Field.mul_div_mul_left_direct _ _ _ (by decide +kernel : (2 : Rational) ≠ 0)]

private theorem targetQuarter_bounds (cell : RayBox) (upper : Bool) (period : QuarterPeriod.Quadrature) :
    0 ≤ TriangleRead.targetQuarter cell upper period ∧
      TriangleRead.targetQuarter cell upper period ≤ 2 * boxContent cell := by
  rw [TriangleRead.targetQuarter_eq, taggedReading_scale]
  have bounded := projectiveQuarterArea_bounds period (cellTriangle cell upper).t
  exact ⟨Arithmetic.mul_nonneg_direct (boxContent_nonneg cell) bounded.1,
    (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded.2 (boxContent_nonneg cell)).trans_eq (by ring1)⟩

/-- Each rectangle's retained projective weight is nonnegative in full turns.

Its upper bound uses the exact horizontal content of the same rectangle,
including when that rectangle is omitted from the inverse census.
-/
public theorem targetWeight_bounds (cell : RayBox) (period : QuarterPeriod.Quadrature) :
    0 ≤ targetWeight cell period ∧ targetWeight cell period ≤ 2 * boxContent cell / period.fullTurnDenominator := by
  have lower := targetQuarter_bounds cell false period
  have upper := targetQuarter_bounds cell true period
  have positive := (show (0 : Rational) < 4 by decide +kernel).trans_le period.four_le_fullTurnDenominator
  have twicePositive := Arithmetic.mul_pos_direct (show (0 : Rational) < 2 by decide +kernel) positive
  have numerator := Arithmetic.add_le_add_direct lower.2 upper.2
  unfold targetWeight doubledTargetQuarter
  constructor
  · apply Field.div_nonneg_direct _ twicePositive.le
    exact (Fraction.Field.zero_add (0 : Rational)).symm.trans_le (Arithmetic.add_le_add_direct lower.1 upper.1)
  · apply Field.div_le_div_of_cross twicePositive positive
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct numerator positive.le).trans_eq (by ring1)

/-- The actual finite inverse reading of the original cell, in full turns. -/
public def fullTurns (bank : CellBank continued cell request) (grid : QuarterPeriod.Quadrature) : Rational :=
  bank.source grid / (2 * grid.fullTurnDenominator)

/-- The actual signed contribution of one original leaf to the inverse cell, in full turns. -/
public def leafFullTurns (bank : CellBank continued cell request) (index : Fin partition.leaves.length)
    (grid : QuarterPeriod.Quadrature) : Rational :=
  (bank.get index).source grid / (2 * grid.fullTurnDenominator)

/-- The original cell reading sums the same normalized leaf readings. -/
public theorem fullTurns_eq_sum_leaves (bank : CellBank continued cell request) (grid : QuarterPeriod.Quadrature) :
    bank.fullTurns grid = sumFin (fun index => bank.leafFullTurns index grid) := by
  unfold fullTurns leafFullTurns source
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  exact (sumFin_mul_right _ _).symm

/-- The actual original leaf's retained allowance in full-turn units. -/
public def leafFullTurnAllowance (bank : CellBank continued cell request) (index : Fin partition.leaves.length)
    (grid : QuarterPeriod.Quadrature) : Rational :=
  (bank.get index).allowance / (2 * grid.fullTurnDenominator)

private theorem abs_normalized_sub_le (grid : QuarterPeriod.Quadrature)
    {original area count allowance : Rational} (paid : Fraction.abs (original - count * area) ≤ allowance) :
    Fraction.abs (original / (2 * grid.fullTurnDenominator) - count * (area / (2 * grid.fullTurnDenominator))) ≤
      allowance / (2 * grid.fullTurnDenominator) := by
  let normalizer := 2 * grid.fullTurnDenominator
  have normalizerPos : 0 < normalizer := Arithmetic.mul_pos_direct (by decide +kernel)
    ((show (0 : Rational) < 4 by decide +kernel).trans_le grid.four_le_fullTurnDenominator)
  change Fraction.abs (original / normalizer - count * (area / normalizer)) ≤ allowance / normalizer
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  rw [show original * normalizer⁻¹ - count * (area * normalizer⁻¹) =
    (original - count * area) * normalizer⁻¹ by ring1, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (Field.inv_pos_direct normalizerPos).le]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Field.inv_pos_direct normalizerPos).le

/-- One original inverse leaf approximates its own exact signed count times the target weight. -/
public theorem leafFullTurns_abs_sub_count_le (bank : CellBank continued cell request)
    (index : Fin partition.leaves.length) (grid : QuarterPeriod.Quadrature) (positive : 0 < request) :
    Fraction.abs (bank.leafFullTurns index grid - (bank.leafCount index : Rational) * targetWeight cell grid) ≤
      bank.leafFullTurnAllowance index grid :=
  abs_normalized_sub_le grid ((bank.get index).abs_sub_le grid positive)

/-- The whole inverse-cell allowance in the same full-turn units. -/
public def fullTurnAllowance (bank : CellBank continued cell request) (grid : QuarterPeriod.Quadrature) :
    Rational :=
  bank.allowance / (2 * grid.fullTurnDenominator)

/-- The original inverse bank approximates its exact signed two-ray count in full-turn units. -/
public theorem fullTurns_abs_sub_count_le (bank : CellBank continued cell request)
    (grid : QuarterPeriod.Quadrature) (positive : 0 < request) :
    Fraction.abs (bank.fullTurns grid -
      ((census.signedCount true + census.signedCount false : Int) : Rational) * targetWeight cell grid) ≤
      bank.fullTurnAllowance grid :=
  abs_normalized_sub_le grid (bank.abs_sub_le grid positive)

/-- In full turns, the original inverse bank differs from the rectangle's Euler-weighted area by its own allowance. -/
public theorem fullTurns_abs_sub_euler_le {vertexCount faceCount : Nat}
    {owner : Stokes.Triangulation vertexCount faceCount}
    {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    {points : Fin vertexCount → Vector3 Rational} (bank : CellBank continued cell request)
    (height : HeightReceipt census orders points) (surface : Manifold gluing orders)
    (grid : QuarterPeriod.Quadrature) (positive : 0 < request) :
    Fraction.abs (bank.fullTurns grid - (owner.eulerCharacteristic : Rational) * targetWeight cell grid) ≤
      bank.fullTurnAllowance grid :=
  abs_normalized_sub_le grid (bank.abs_sub_euler_le height surface grid positive)

end CellBank

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
