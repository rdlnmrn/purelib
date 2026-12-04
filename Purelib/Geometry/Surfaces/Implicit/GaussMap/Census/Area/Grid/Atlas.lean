module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Normalization
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Partition
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.BoundaryContent
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Fold all dominant normal charts over one original mesh and spatial partition -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_bijection sumFin_congr sumFin_sub sumFin_succ sumFin_zero)
open Purelib.Algebra.FiniteSum.Fin.Rational (sum_constant)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
  (cells boundaryIndices selectedContent_le_boundary)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
variable {equation : Sparse Rational 3} {ambient : Box} {partition : ambient.Partition}
variable {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
variable {points : Fin vertexCount → Vector3 Rational} {depth : Nat} {target : RayBox}

/-- One inverse grid for each actual dominant axis, taking both rays of each axis.

Every grid retains the cyclic image of the same original ambient split
tree, polynomial, and physical mesh vertices. The mesh incidence and
Euler owner are identical on all three axes.
-/
public abbrev AtlasGrid {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    (equation : Sparse Rational 3) {ambient : Box} (partition : ambient.Partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational)
    (depth : Nat) (target : RayBox) :=
  DependentVector fun axis : Fin 3 =>
    DyadicGrid (chartEquation axis equation) (chartPartition axis partition).partition
      orders (fun vertex => chartPoint axis (points vertex)) (depth + 1) target

namespace AtlasGrid

/-- Accumulate the signed actual inverse readings from all original chart grids in full turns. -/
public def source (atlas : AtlasGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun axis => (atlas.get axis).source period

/-- The actual signed inverse reading at one rectangle on its retained dominant axis. -/
public def atom (atlas : AtlasGrid equation partition orders points depth target) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) (period : QuarterPeriod.Quadrature) : Rational :=
  (atlas.get axis).atom index period

/-- The actual inverse contribution from one original ambient leaf before changing coordinates. -/
public def leafAtom (atlas : AtlasGrid equation partition orders points depth target) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) (leaf : Fin partition.leaves.length)
    (period : QuarterPeriod.Quadrature) : Rational :=
  (atlas.get axis).leafAtom index ((chartPartition axis partition).leaf leaf) period

/-- The signed inverse count on the same original ambient leaf before changing coordinates. -/
public def leafCount (atlas : AtlasGrid equation partition orders points depth target) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) (leaf : Fin partition.leaves.length) : Int :=
  (atlas.get axis).leafCount index ((chartPartition axis partition).leaf leaf)

/-- Test whether the actual inverse atlas omits this original target rectangle. -/
public def omits (atlas : AtlasGrid equation partition orders points depth target) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) : Bool :=
  ((atlas.get axis).get index).isNone

/-- The omission flag reads the absence of the exact retained grid option. -/
public theorem omits_eq (atlas : AtlasGrid equation partition orders points depth target) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) :
    atlas.omits axis index = ((atlas.get axis).get index).isNone := (rfl)

/-- Read the omission test as the exact absence of the original target entry. -/
public theorem omits_eq_true_iff (atlas : AtlasGrid equation partition orders points depth target) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) :
    atlas.omits axis index = true ↔ (atlas.get axis).get index = none := by
  unfold omits
  cases (atlas.get axis).get index with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some saved =>
    constructor <;> intro absent <;> cases absent

/-- The exact missing inverse atom contributes zero signed count at each original ambient leaf. -/
public theorem leafCount_eq_zero_of_omits (atlas : AtlasGrid equation partition orders points depth target)
    (axis : Fin 3) (index : Fin (cells (depth + 1) target).length) (leaf : Fin partition.leaves.length)
    (omitted : atlas.omits axis index = true) : atlas.leafCount axis index leaf = 0 :=
  (atlas.get axis).leafCount_eq_zero_of_none index ((chartPartition axis partition).leaf leaf)
    ((atlas.omits_eq_true_iff axis index).mp omitted)

/-- Count only the exact target rectangle content of the omitted original occurrences. -/
public def omittedContent (atlas : AtlasGrid equation partition orders points depth target) : Rational :=
  sumFin (fun axis => sumFin (fun index =>
    if atlas.omits axis index then boxContent ((cells (depth + 1) target).get index) else 0))

/-- The omitted content reads precisely the same original quadtree rectangle order. -/
public theorem omittedContent_eq (atlas : AtlasGrid equation partition orders points depth target) :
    atlas.omittedContent = sumFin (fun axis => sumFin (fun index =>
      if atlas.omits axis index then boxContent ((cells (depth + 1) target).get index) else 0)) :=
  (rfl)

/-- Omissions confined to actual original seam-side occurrences have an explicit shrinking total content. -/
public theorem omittedContent_le_boundary (atlas : AtlasGrid equation partition orders points depth target)
    (covered : ∀ axis index, atlas.omits axis index = true →
      ∃ side : Fin 4, index ∈ boundaryIndices (depth + 1) target side) :
    atlas.omittedContent ≤ 12 * boxContent target * (1 / 2 : Rational) ^ (depth + 1) := by
  let limit := 4 * boxContent target * (1 / 2 : Rational) ^ (depth + 1)
  rw [atlas.omittedContent_eq]
  calc
    _ ≤ (sumFin fun _ : Fin 3 => limit) :=
      sumFin_le (fun axis => selectedContent_le_boundary (depth + 1) target (atlas.omits axis) (covered axis))
    _ = _ := by rw [sum_constant]; change (3 : Rational) * limit = _; unfold limit; ring1

/-- The inverse atom sums over the original ambient leaves in the unchanged physical partition. -/
public theorem atom_eq_sum_leaves (atlas : AtlasGrid equation partition orders points depth target) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) (period : QuarterPeriod.Quadrature) :
    atlas.atom axis index period = sumFin (fun leaf => atlas.leafAtom axis index leaf period) := by
  let saved := chartPartition axis partition
  let bijection : Bijection partition.leaves.length saved.partition.leaves.length :=
    ⟨saved.leaf, saved.originalLeaf, saved.originalLeaf_leaf, saved.leaf_originalLeaf⟩
  exact ((atlas.get axis).atom_eq_sum_leaves index period).trans
    (sumFin_bijection bijection (fun leaf => (atlas.get axis).leafAtom index leaf period)).symm

/-- Read the exact target weight of an original ambient leaf's retained signed count. -/
public def leafCountWeight (atlas : AtlasGrid equation partition orders points depth target) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) (leaf : Fin partition.leaves.length)
    (period : QuarterPeriod.Quadrature) : Rational :=
  (atlas.leafCount axis index leaf : Rational) *
    CellBank.targetWeight ((cells (depth + 1) target).get index) period

/-- The target-weighted count uses the original signed occurrence at this actual rectangle. -/
public theorem leafCountWeight_eq (atlas : AtlasGrid equation partition orders points depth target)
    (axis : Fin 3) (index : Fin (cells (depth + 1) target).length) (leaf : Fin partition.leaves.length)
    (period : QuarterPeriod.Quadrature) :
    atlas.leafCountWeight axis index leaf period = (atlas.leafCount axis index leaf : Rational) *
      CellBank.targetWeight ((cells (depth + 1) target).get index) period := (rfl)

/-- The exact signed counts on all retained target atoms, weighted in full-turn units. -/
public def countSource (atlas : AtlasGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun axis => (atlas.get axis).countSource period

/-- The count reading folds the same original ambient leaves on all axes and target atoms. -/
public theorem countSource_eq_sum_leafWeights (atlas : AtlasGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) :
    atlas.countSource period =
      sumFin (fun axis => sumFin (fun index => sumFin (fun leaf => atlas.leafCountWeight axis index leaf period))) := by
  unfold countSource
  apply sumFin_congr
  intro axis
  rw [(atlas.get axis).countSource_eq_sum period]
  apply sumFin_congr
  intro index
  let saved := chartPartition axis partition
  let bijection : Bijection partition.leaves.length saved.partition.leaves.length :=
    ⟨saved.leaf, saved.originalLeaf, saved.originalLeaf_leaf, saved.leaf_originalLeaf⟩
  rw [(atlas.get axis).countAtom_eq_sum index period]
  exact (sumFin_bijection bijection (fun leaf => ((atlas.get axis).leafCount index leaf : Rational) *
    CellBank.targetWeight ((cells (depth + 1) target).get index) period)).symm

/-- The whole inverse atlas is exactly the sum over axes and their original rectangles. -/
public theorem source_eq_sum_atoms (atlas : AtlasGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) :
    atlas.source period = sumFin (fun axis => sumFin (fun index => atlas.atom axis index period)) := by
  unfold source atom
  exact sumFin_congr (fun axis => (atlas.get axis).source_eq_sum_atoms period)

/-- Total allowance for the atlas's retained inverse, omitted, and chart-normalization contributions. -/
public def allowance (atlas : AtlasGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  let normalization := Fraction.abs (owner.eulerCharacteristic : Rational) *
    DyadicGrid.normalizationAllowance target depth period
  sumFin fun axis => (atlas.get axis).allowance period + normalization

private theorem sum_thirds (count : Rational) :
    (sumFin fun _ : Fin 3 => count * (1 / 3)) = count := by
  rw [sumFin_succ, sumFin_succ, sumFin_succ]
  change count * (1 / 3) + (count * (1 / 3) + (count * (1 / 3) + 0)) = count
  calc
    _ = count * ((1 / 3) * 3) := by ring1
    _ = _ := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel : (3 : Rational) ≠ 0),
        Fraction.Field.mul_one_direct]

private theorem abs_axisSum_sub_euler_le
    (actual allowance : Fin 3 → Rational) (period : QuarterPeriod.Quadrature)
    (target : RayBox) (depth : Nat)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1)
    (axisPaid : ∀ axis, Fraction.abs (DyadicGrid.targetWeight (depth + 1) target period - 1 / 3) ≤
      DyadicGrid.normalizationAllowance target depth period →
      Fraction.abs (actual axis - (owner.eulerCharacteristic : Rational) * (1 / 3)) ≤
        allowance axis + Fraction.abs (owner.eulerCharacteristic : Rational) *
          DyadicGrid.normalizationAllowance target depth period) :
    Fraction.abs (sumFin actual - (owner.eulerCharacteristic : Rational)) ≤
      sumFin (fun axis => allowance axis + Fraction.abs (owner.eulerCharacteristic : Rational) *
        DyadicGrid.normalizationAllowance target depth period) := by
  let count : Rational := owner.eulerCharacteristic
  let rate := DyadicGrid.normalizationAllowance target depth period
  let cost (axis : Fin 3) : Rational := allowance axis + Fraction.abs count * rate
  let third (_ : Fin 3) : Rational := count * (1 / 3)
  have normalized : Fraction.abs (DyadicGrid.targetWeight (depth + 1) target period - 1 / 3) ≤ rate :=
    DyadicGrid.abs_targetWeight_sub_third_le target depth period left right bottom top
  have paid (axis : Fin 3) : Fraction.abs (actual axis - third axis) ≤ cost axis := axisPaid axis normalized
  change Fraction.abs (sumFin actual - count) ≤ sumFin cost
  calc
    _ = Fraction.abs (sumFin actual - sumFin third) :=
      congrArg (fun mass => Fraction.abs (sumFin actual - mass)) (sum_thirds count).symm
    _ = Fraction.abs (sumFin (fun axis => actual axis - third axis)) :=
      congrArg Fraction.abs (sumFin_sub actual third).symm
    _ ≤ _ := (abs_sumFin_le _).trans (sumFin_le paid)

/-- The total allowance from omitted atoms and the finite full-turn normalization. -/
public def countAllowance (atlas : AtlasGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  let normalization := Fraction.abs (owner.eulerCharacteristic : Rational) *
    DyadicGrid.normalizationAllowance target depth period
  sumFin fun axis => (atlas.get axis).countAllowance period + normalization

/-- The exact weighted signed atlas counts pay their difference from mesh Euler. -/
public theorem abs_countSource_sub_euler_le (atlas : AtlasGrid equation partition orders points depth target)
    (surface : Manifold gluing orders) (period : QuarterPeriod.Quadrature)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) :
    Fraction.abs (atlas.countSource period - (owner.eulerCharacteristic : Rational)) ≤
      atlas.countAllowance period :=
  abs_axisSum_sub_euler_le _ _ period target depth left right bottom top (fun axis normalized =>
    (atlas.get axis).abs_countSource_sub_scaled_euler_le surface period normalized)

/-- The inverse atlas reads the exact target weights of its actual omissions. -/
public def omittedWeight (atlas : AtlasGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun axis => (atlas.get axis).omittedWeight period

/-- The omitted weight is the actual original rectangle fold with the existing absence test. -/
public theorem omittedWeight_eq (atlas : AtlasGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) :
    atlas.omittedWeight period = sumFin (fun axis => sumFin (fun index =>
      if atlas.omits axis index then CellBank.targetWeight ((cells (depth + 1) target).get index) period else 0)) := by
  unfold omittedWeight
  apply sumFin_congr
  intro axis
  rw [(atlas.get axis).omittedWeight_eq]
  apply sumFin_congr
  intro index
  unfold omits
  cases (atlas.get axis).get index with
  | none => rfl
  | some saved => rfl

/-- Charge the exact omitted target weights and normalization only for a nonzero Euler count. -/
public def weightedCountAllowance (atlas : AtlasGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : Rational :=
  if owner.eulerCharacteristic = 0 then 0 else
    let normalization := Fraction.abs (owner.eulerCharacteristic : Rational) *
      DyadicGrid.normalizationAllowance target depth period
    sumFin fun axis => (atlas.get axis).weightedCountAllowance period + normalization

/-- The zero-count branch reads exactly the original sum of weighted omission and normalization charges. -/
public theorem weightedCountAllowance_eq (atlas : AtlasGrid equation partition orders points depth target)
    (period : QuarterPeriod.Quadrature) : atlas.weightedCountAllowance period =
    sumFin (fun axis => (atlas.get axis).weightedCountAllowance period +
      Fraction.abs (owner.eulerCharacteristic : Rational) * DyadicGrid.normalizationAllowance target depth period) := by
  unfold weightedCountAllowance
  by_cases zero : owner.eulerCharacteristic = 0
  · rw [ite_eq_left zero]
    symm
    apply (sumFin_congr (fun axis => ?_)).trans sumFin_zero
    rw [DyadicGrid.weightedCountAllowance_eq, zero, show Fraction.abs (((0 : Int) : Rational)) = 0 by decide +kernel,
      Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct, Fraction.Field.zero_add]
  · exact ite_eq_right zero

/-- Weighing the actual omitted rectangles can only tighten the previous inverse count allowance. -/
public theorem weightedCountAllowance_le_countAllowance
    (atlas : AtlasGrid equation partition orders points depth target) (period : QuarterPeriod.Quadrature) :
    atlas.weightedCountAllowance period ≤ atlas.countAllowance period := by
  rw [weightedCountAllowance_eq]
  unfold countAllowance
  exact sumFin_le fun axis => Arithmetic.add_le_add_direct
    ((atlas.get axis).weightedCountAllowance_le_countAllowance period) (Basic.le_refl _)

/-- The same actual inverse count attains the tighter allowance for omitted rectangle weights. -/
public theorem abs_countSource_sub_euler_le_weighted (atlas : AtlasGrid equation partition orders points depth target)
    (surface : Manifold gluing orders) (period : QuarterPeriod.Quadrature)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) :
    Fraction.abs (atlas.countSource period - (owner.eulerCharacteristic : Rational)) ≤
      atlas.weightedCountAllowance period := by
  rw [weightedCountAllowance_eq]
  apply abs_axisSum_sub_euler_le _ _ period target depth left right bottom top
  intro axis normalized
  let euler : Rational := owner.eulerCharacteristic
  let count := (atlas.get axis).countSource period
  let whole := DyadicGrid.targetWeight (depth + 1) target period
  have actual := (atlas.get axis).abs_countSource_sub_targetWeight_eq surface period
  have moved := Arithmetic.mul_le_mul_of_nonneg_left_direct normalized (Arithmetic.abs_nonneg_direct euler)
  change Fraction.abs (count - euler * (1 / 3)) ≤
    (atlas.get axis).weightedCountAllowance period + Fraction.abs euler *
      DyadicGrid.normalizationAllowance target depth period
  rw [show count - euler * (1 / 3) = (count - euler * whole) + euler * (whole - 1 / 3) by ring1]
  apply (Bounds.Abs.abs_add_le_direct _ _).trans
  rw [actual, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.add_le_add_direct (Basic.le_refl _) moved

/-- The complete three-axis inverse reading pays its difference from the independent mesh Euler count.

The checked local counts use the same incidence and exact physical
vertices. The full-turn budget pays the actual omitted target cells and
the finite normalization of the original projective square on each axis.
-/
public theorem abs_sub_euler_le (atlas : AtlasGrid equation partition orders points depth target)
    (surface : Manifold gluing orders) (period : QuarterPeriod.Quadrature)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) :
    Fraction.abs (atlas.source period - (owner.eulerCharacteristic : Rational)) ≤
      atlas.allowance period :=
  abs_axisSum_sub_euler_le _ _ period target depth left right bottom top (fun axis normalized =>
    (atlas.get axis).abs_sub_scaled_euler_le surface period normalized)

end AtlasGrid

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
