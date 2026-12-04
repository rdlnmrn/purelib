module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.UniformBracket.Projected
public import Purelib.Integration.Cell.Basic
import Purelib.Geometry.Surfaces.Implicit.Curvature.Enclosure.Polynomial
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Fold
import Purelib.Tactic.Ring

/-! # Signed finite area of the actual ambient trim on a general implicit graph -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (constant hull hull_contains_left hull_contains_right)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational renaming Box → Rectangle
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration (IntegrationCell integralBound weightedEvaluation weightedEvaluation_mem_integralBound)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {ambient : Box} {normal : Fin 3}
variable {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient}
variable {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat}

set_option genInjectivity false in
/-- The actual trim range marks the whole cell kept, discarded, or still unresolved. -/
public inductive Mask (range : Bounds) where
  /-- The original nonpositive side includes all of the cell. -/
  | kept (nonpositive : range.upper ≤ 0)
  /-- The original trim is strictly positive throughout the cell. -/
  | discarded (positive : 0 < range.lower)
  /-- The original enclosure has both a possible kept value and a positive upper endpoint. -/
  | unresolved (possible : range.lower ≤ 0) (positiveUpper : 0 < range.upper)

namespace Mask

/-- Decide the supported case by the actual whole-cell endpoints. -/
public def inspect (range : Bounds) : Mask range :=
  if kept : range.upper ≤ 0 then .kept kept
  else if discarded : 0 < range.lower then .discarded discarded
  else .unresolved (Arithmetic.le_of_not_gt_direct discarded) (Arithmetic.lt_of_not_ge_direct kept)

/-- Produce the signed range for a kept-or-discarded curvature coefficient on this cell. -/
@[expose] public def enclosure {range : Bounds} (mask : Mask range) (curvature : Bounds) : Bounds :=
  match mask with
  | .kept _ => curvature
  | .discarded _ => constant 0
  | .unresolved _ _ => hull curvature (constant 0)

/-- The original signed coefficient of any point with the retained trim reading lies in the mask enclosure. -/
public theorem contains {range curvature : Bounds} {trimValue value : Rational} (mask : Mask range)
    (trimInside : range.Contains trimValue) (inside : curvature.Contains value) :
    (mask.enclosure curvature).Contains (if trimValue ≤ 0 then value else 0) := by
  cases mask with
  | kept nonpositive =>
    rw [ite_eq_left (trimInside.2.trans nonpositive)]
    exact inside
  | discarded positive =>
    rw [ite_eq_right (positive.trans_le trimInside.1).2]
    exact ⟨le_rfl, le_rfl⟩
  | unresolved _ _ =>
    by_cases included : trimValue ≤ 0
    · rw [ite_eq_left included]
      exact hull_contains_left _ _ inside
    · rw [ite_eq_right included]
      exact hull_contains_right _ _ ⟨le_rfl, le_rfl⟩

end Mask

/-- Preserve the original signed curvature coefficient precisely when the ambient trim is nonpositive. -/
@[expose] public def maskedValue (trim : Sparse Rational 3) (jet : PolynomialJet first)
    (normal : Fin 3) (grid : Quadrature) (point : Fin 3 → Rational) : Rational :=
  if trim.eval point ≤ 0 then jet.fullTurnValue normal grid point else 0

/-- The local signed jet encloses the same original curvature throughout the retained cell.

When the local normal interval fails the strict test, the shared
parent-chart enclosure still applies on the original cell.
-/
private def localCurvature (jet : PolynomialJet first) (grid : Quadrature)
    (fallback : {range : Bounds // ∀ point, ambient.Contains point →
      range.Contains (jet.fullTurnValue normal grid point)})
    (region : Box) (inside : region.Refines ambient) :
    {range : Bounds // ∀ point, region.Contains point → range.Contains (jet.fullTurnValue normal grid point)} :=
  let derivatives := DerivativeRanges.ofEquation equation region
  match StrictSign.check (derivatives.bounds.get normal) with
  | .signed positive =>
    let localJet := PolynomialJet.ofRanges derivatives
    let enclosure := localJet.fullTurnReadRange normal (localJet.encloseCurvature normal positive) grid
    ⟨enclosure.val, fun point covered => by
      rw [jet.fullTurnValue_eq localJet, localJet.fullTurnValue_formula]
      exact enclosure.property point covered⟩
  | .possible _ => ⟨fallback.val, fun point covered => fallback.property point (inside.contains covered)⟩

set_option genInjectivity false in
/-- One original leaf with its physical height attempt and signed area range.

The trim range is evaluated on the actual retained prism. The stored
nominal reading is the curvature at the original rational graph tag,
masked by the actual second equation at that same point.
-/
public structure AreaLeaf (patch : Patch equation ambient normal) (trim : Sparse Rational 3)
    (jet : PolynomialJet first) (grid : Quadrature) (depth : Nat) where
  /-- The original planar leaf. -/
  cell : Rectangle
  /-- The exact original tag on that leaf. -/
  tag : Tagged cell
  /-- The finite original height bracket and whole-cell height check. -/
  height : ProjectedHeight patch tag depth
  /-- The original ambient G range over the retained whole-cell prism. -/
  trimRange : ValueRange trim height.region
  /-- The checked case of this same trim range. -/
  mask : Mask trimRange.range
  /-- A signed curvature enclosure for the same original jet over this prism. -/
  curvature : Bounds
  /-- The retained curvature enclosure applies to each physical point in the prism. -/
  curvature_contains (point : Fin 3 → Rational) (inside : height.region.Contains point) :
    curvature.Contains (jet.fullTurnValue normal grid point)
  /-- The finite signed masked curvature at the same original lift. -/
  value : Rational
  /-- The reading uses both original polynomials at the retained physical tag. -/
  value_eq : value = maskedValue trim jet normal grid height.point

namespace AreaLeaf

/-- The signed original mask reading per unit projected area in this leaf. -/
@[expose] public def range (leaf : AreaLeaf patch trim jet grid depth) : Bounds := leaf.mask.enclosure leaf.curvature

/-- The whole-cell tests and signed enclosure apply at every original physical point in this prism. -/
public theorem point_contains (leaf : AreaLeaf patch trim jet grid depth) {point : Fin 3 → Rational}
    (inside : leaf.height.region.Contains point) :
    leaf.range.Contains (maskedValue trim jet normal grid point) :=
  leaf.mask.contains (leaf.trimRange.contains inside) (leaf.curvature_contains _ inside)

/-- In particular, the range covers every actual original graph zero projecting into the original leaf. -/
public theorem root_contains (leaf : AreaLeaf patch trim jet grid depth) {point : Fin 3 → Rational}
    (inside : ambient.Contains point) (zero : equation.eval point = 0)
    (projected : leaf.cell.Contains ⟨(patch.project point).x, (patch.project point).y⟩) :
    leaf.range.Contains (maskedValue trim jet normal grid point) :=
  leaf.point_contains (leaf.height.root_inside inside zero projected)

/-- The cached nominal reading uses the same original certified prism. -/
public theorem value_contains (leaf : AreaLeaf patch trim jet grid depth) : leaf.range.Contains leaf.value := by
  rw [leaf.value_eq]
  exact leaf.point_contains leaf.height.point_inside

/-- Identify the cells whose whole original trim test has mixed or unresolved sign. -/
@[expose] public def unresolved (leaf : AreaLeaf patch trim jet grid depth) : Bool :=
  match leaf.mask with
  | .unresolved _ _ => true
  | _ => false

/-- The original projected content is the weight of the corresponding signed integration cell. -/
@[expose] public def integrationCell (leaf : AreaLeaf patch trim jet grid depth) :
    IntegrationCell (AreaLeaf patch trim jet grid depth) :=
  let range := leaf.range
  ⟨leaf, Rectangle.Content.boxContent leaf.cell, Rectangle.Content.boxContent_nonneg leaf.cell,
    range.lower, range.upper, range.valid⟩

/-- Read the same original projections, normal map, and signed curvature throughout a tagged leaf. -/
private def inspectLeaf (patch : Patch equation ambient normal) (trim : Sparse Rational 3)
    (jet : PolynomialJet first) (grid : Quadrature) (depth : Nat)
    (fallback : {range : Bounds // ∀ point, ambient.Contains point →
      range.Contains (jet.fullTurnValue normal grid point)})
    {cell : Rectangle} (tag : Tagged cell) (nested : cell.Refines patch.parameterBox) :
    AreaLeaf patch trim jet grid depth :=
  let height := ProjectedHeight.inspect patch tag depth nested
  let region := height.region
  let trimRange := ValueRange.ofEquation trim region
  let mask := Mask.inspect trimRange.range
  let observed : {range : Bounds // ∀ point, region.Contains point →
      range.Contains (jet.fullTurnValue normal grid point)} := match mask with
    | .discarded _ =>
      ⟨fallback.val, fun point inside => fallback.property point (height.region_refines.contains inside)⟩
    | _ => localCurvature jet grid fallback region height.region_refines
  let point := height.point
  ⟨cell, tag, height, trimRange, mask, observed.val, observed.property, maskedValue trim jet normal grid point, rfl⟩

end AreaLeaf

variable {cell : Rectangle}

/-- Read an original tagged mesh in cut-tree order, retaining each actual signed integration cell. -/
private def inspectCells (patch : Patch equation ambient normal) (trim : Sparse Rational 3)
    (jet : PolynomialJet first) (grid : Quadrature) (depth : Nat)
    (fallback : {range : Bounds // ∀ point, ambient.Contains point →
      range.Contains (jet.fullTurnValue normal grid point)}) :
    {cell : Rectangle} → Mesh cell → cell.Refines patch.parameterBox →
      List (IntegrationCell (AreaLeaf patch trim jet grid depth))
  | _, .leaf tag, nested => [(AreaLeaf.inspectLeaf patch trim jet grid depth fallback tag nested).integrationCell]
  | cell, .vertical cut inside left right, nested =>
    inspectCells patch trim jet grid depth fallback left ((cell.verticalLeft_refines cut inside).trans nested) ++
    inspectCells patch trim jet grid depth fallback right ((cell.verticalRight_refines cut inside).trans nested)
  | cell, .horizontal cut inside lower upper, nested =>
    inspectCells patch trim jet grid depth fallback lower ((cell.horizontalLower_refines cut inside).trans nested) ++
    inspectCells patch trim jet grid depth fallback upper ((cell.horizontalUpper_refines cut inside).trans nested)

/-- The mask never changes the ordered physical cell/tag occurrences of the original mesh. -/
private theorem inspectCells_geometry (patch : Patch equation ambient normal) (trim : Sparse Rational 3)
    (jet : PolynomialJet first) (grid : Quadrature) (depth : Nat)
    (fallback : {range : Bounds // ∀ point, ambient.Contains point →
      range.Contains (jet.fullTurnValue normal grid point)})
    (source : Canonical → Rational) (mesh : Mesh cell) (nested : cell.Refines patch.parameterBox) :
    ((inspectCells patch trim jet grid depth fallback mesh nested).map
      fun row => (⟨row.item.cell, row.item.tag⟩ : (box : Rectangle) × Tagged box)) =
      ((mesh.samples source).map fun sample => ⟨sample.box, sample.tag⟩) := by
  induction mesh with
  | leaf tag => rfl
  | vertical cut inside left right leftIH rightIH =>
    change (List.map _ (_ ++ _)) = List.map _ (_ ++ _)
    rw [Purelib.Data.List.Map.map_append, Purelib.Data.List.Map.map_append, leftIH, rightIH]
  | horizontal cut inside lower upper lowerIH upperIH =>
    change (List.map _ (_ ++ _)) = List.map _ (_ ++ _)
    rw [Purelib.Data.List.Map.map_append, Purelib.Data.List.Map.map_append, lowerIH, upperIH]

/-- The retained finite nominal values read the exact original masked graph at its original mesh tags. -/
private theorem inspectCells_value (patch : Patch equation ambient normal) (trim : Sparse Rational 3)
    (jet : PolynomialJet first) (grid : Quadrature) (depth : Nat)
    (fallback : {range : Bounds // ∀ point, ambient.Contains point →
      range.Contains (jet.fullTurnValue normal grid point)})
    (mesh : Mesh cell) (nested : cell.Refines patch.parameterBox) :
    weightedEvaluation AreaLeaf.value (inspectCells patch trim jet grid depth fallback mesh nested) =
      mesh.reading (fun tag => maskedValue trim jet normal grid (patch.taggedLift depth tag)) := by
  have append (left right : List (IntegrationCell (AreaLeaf patch trim jet grid depth))) :
      weightedEvaluation AreaLeaf.value (left ++ right) =
        weightedEvaluation AreaLeaf.value left + weightedEvaluation AreaLeaf.value right := by
    rw [Purelib.Integration.weightedEvaluation_eq_sum, Purelib.Integration.weightedEvaluation_eq_sum,
      Purelib.Integration.weightedEvaluation_eq_sum, Purelib.Data.List.Map.map_append]
    exact Purelib.Data.List.Fold.sum_append (fun value : Rational => by ring1) Fraction.Field.add_assoc _ _
  induction mesh with
  | leaf tag =>
    let leaf := AreaLeaf.inspectLeaf patch trim jet grid depth fallback tag nested
    have point : leaf.height.point = patch.taggedLift depth tag.point :=
      leaf.height.point_eq.trans (patch.taggedLift_eq depth tag.point (nested.contains tag.inside)).symm
    change leaf.integrationCell.weight * leaf.value + 0 = _
    rw [leaf.value_eq, point]
    change _ = maskedValue trim jet normal grid (patch.taggedLift depth tag.point) * leaf.integrationCell.weight
    ring1
  | vertical cut inside left right leftIH rightIH =>
    change weightedEvaluation AreaLeaf.value (_ ++ _) = left.reading _ + right.reading _
    rw [append, leftIH, rightIH]
  | horizontal cut inside lower upper lowerIH upperIH =>
    change weightedEvaluation AreaLeaf.value (_ ++ _) = lower.reading _ + upper.reading _
    rw [append, lowerIH, upperIH]

set_option genInjectivity false in
/-- A signed area reading retains the original cells, their actual masks, and the weighted enclosure. -/
public structure AreaReading (patch : Patch equation ambient normal) (trim : Sparse Rational 3)
    (jet : PolynomialJet first) (grid : Quadrature) (depth : Nat) (mesh : Mesh patch.parameterBox) where
  /-- The original ordered signed area receipts and weights. -/
  cells : List (IntegrationCell (AreaLeaf patch trim jet grid depth))
  /-- The original physical leaf/tag pairs survive in their original order. -/
  geometry (source : Canonical → Rational) :
    (cells.map fun row => (⟨row.item.cell, row.item.tag⟩ : (box : Rectangle) × Tagged box)) =
      (mesh.samples source).map (fun sample => ⟨sample.box, sample.tag⟩)
  /-- Each integration cell uses precisely its original projected content and local masked range. -/
  weight_range : ∀ row ∈ cells, row = row.item.integrationCell
  /-- The sum of the actual signed lower and upper weighted bounds. -/
  enclosure : Interval
  /-- Both bounds use the stored original integration cells. -/
  enclosure_eq : enclosure = integralBound cells
  /-- One signed finite area read of the same actual original tagged graph samples. -/
  value : Rational
  /-- The nominal total uses the retained original per-tag readings and weights. -/
  value_eq : value = weightedEvaluation AreaLeaf.value cells
  /-- The cached value is the same original signed mask on the exact original mesh. -/
  value_original : value = mesh.reading (fun tag => maskedValue trim jet normal grid (patch.taggedLift depth tag))

/-- Each original cell is assembled into the weighted sum using its own exact mask interval. -/
private theorem inspectCells_weight_range (patch : Patch equation ambient normal) (trim : Sparse Rational 3)
    (jet : PolynomialJet first) (grid : Quadrature) (depth : Nat)
    (fallback : {range : Bounds // ∀ point, ambient.Contains point →
      range.Contains (jet.fullTurnValue normal grid point)})
    (mesh : Mesh cell) (nested : cell.Refines patch.parameterBox) :
    ∀ row ∈ inspectCells patch trim jet grid depth fallback mesh nested, row = row.item.integrationCell := by
  induction mesh with
  | leaf tag =>
    intro row found
    obtain rfl := Purelib.Data.List.Membership.mem_singleton.mp found
    rfl
  | vertical cut inside left right leftIH rightIH =>
    intro row found
    rcases Purelib.Data.List.Membership.mem_append.mp found with found | found
    · exact leftIH _ row found
    · exact rightIH _ row found
  | horizontal cut inside lower upper lowerIH upperIH =>
    intro row found
    rcases Purelib.Data.List.Membership.mem_append.mp found with found | found
    · exact lowerIH _ row found
    · exact upperIH _ row found

/-- Compute signed curvature and whole-cell trim uncertainty on the actual supplied projected mesh. -/
public def observeArea (patch : Patch equation ambient normal) (trim : Sparse Rational 3)
    (jet : PolynomialJet first) (grid : Quadrature) (depth : Nat) (mesh : Mesh patch.parameterBox) :
    AreaReading patch trim jet grid depth mesh :=
  let fallback := patch.curvatureRange jet grid
  let nested : patch.parameterBox.Refines patch.parameterBox := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  let cells := inspectCells patch trim jet grid depth fallback mesh nested
  ⟨cells, fun source => inspectCells_geometry patch trim jet grid depth fallback source mesh nested,
    inspectCells_weight_range patch trim jet grid depth fallback mesh nested,
    integralBound cells, rfl, weightedEvaluation AreaLeaf.value cells, rfl,
    inspectCells_value patch trim jet grid depth fallback mesh nested⟩

namespace AreaReading

variable {mesh : Mesh patch.parameterBox}

/-- Every reading in its original leaf interval is covered by the same signed area bounds. -/
public theorem contains (saved : AreaReading patch trim jet grid depth mesh)
    (read : AreaLeaf patch trim jet grid depth → Rational)
    (paid : ∀ row ∈ saved.cells, row.item.range.Contains (read row.item)) :
    saved.enclosure.Contains (weightedEvaluation read saved.cells) := by
  rw [saved.enclosure_eq]
  apply weightedEvaluation_mem_integralBound
  intro row inside
  have readInside := paid row inside
  rw [saved.weight_range row inside]
  exact readInside

/-- The nominal area read itself belongs to the exact signed enclosure. -/
public theorem value_contains (saved : AreaReading patch trim jet grid depth mesh) :
    saved.enclosure.Contains saved.value := by
  rw [saved.value_eq]
  exact saved.contains _ (fun row _ => row.item.value_contains)

/-- The exact accumulated enclosure width pays the error from the nominal area to any leafwise admissible reading. -/
public theorem abs_sub_value_le (saved : AreaReading patch trim jet grid depth mesh)
    (read : AreaLeaf patch trim jet grid depth → Rational)
    (paid : ∀ row ∈ saved.cells, row.item.range.Contains (read row.item)) :
    Fraction.abs (weightedEvaluation read saved.cells - saved.value) ≤ saved.enclosure.width := by
  let range : Bounds := ⟨saved.enclosure.lower, saved.enclosure.upper, saved.enclosure.valid⟩
  exact Bounds.abs_sub_le_width (interval := range) (saved.contains read paid) saved.value_contains

/-- Reading any original graph zero in each leaf remains within the same signed area enclosure. -/
public theorem contains_original_roots (saved : AreaReading patch trim jet grid depth mesh)
    (select : AreaLeaf patch trim jet grid depth → Fin 3 → Rational)
    (original : ∀ row ∈ saved.cells, let point := select row.item
      ambient.Contains point ∧ equation.eval point = 0 ∧
        row.item.cell.Contains ⟨(patch.project point).x, (patch.project point).y⟩) :
    saved.enclosure.Contains (weightedEvaluation (fun leaf => maskedValue trim jet normal grid (select leaf))
      saved.cells) :=
  saved.contains _ fun row present =>
    let covered := original row present
    row.item.root_contains covered.1 covered.2.1 covered.2.2

/-- The total original projected weight whose trim sign could not be decided. -/
@[expose] public def unresolvedWeight (saved : AreaReading patch trim jet grid depth mesh) : Rational :=
  weightedEvaluation (fun leaf => if leaf.unresolved then 1 else 0) saved.cells

end AreaReading

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
