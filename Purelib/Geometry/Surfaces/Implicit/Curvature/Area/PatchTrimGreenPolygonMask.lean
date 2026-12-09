module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.PatchTrimGreenPolygon
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Uniform
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualComparison
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Variation
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Retag
-- The exact radius is the one computed by the original public rational allowance.
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Compare original implicit mask tags with the exact clipped area of the original polygon faces -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.PolygonGreen

open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_add sumFin_congr sumFin_mul_right sumFin_sub sumFin_swap)
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum_eq_sum coordinateSum_map_eq_sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_sq_direct)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational renaming Box → Rectangle
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
  (Overlaps boxCuts gridCutWords uniform_samples_cutWords_perm)
open Purelib.Integration (IntegrationCell weightedEvaluation_eq_sum)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {ambient : Box} {normal : Fin 3}
  {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient}
  {jet : PolynomialJet first} {grid : Quadrature} {depth areaDepth spatialDepth : Nat}
  {loops : List (List (Point Rational))} {region : Region loops}

/-- The uniform target uses the actual original cells, tags, and signed mask receipts. -/
public abbrev UniformArea (patch : Patch equation ambient normal) (trim : Sparse Rational 3)
    (jet : PolynomialJet first) (grid : Quadrature) (areaDepth spatialDepth : Nat) :=
  AreaReading patch trim jet grid areaDepth (Mesh.uniform patch.parameterBox spatialDepth)

variable {area : UniformArea patch trim jet grid areaDepth spatialDepth}

/-- Clip each original polygon triangle against each actual original area cell exactly once. -/
public abbrev OverlapTable (region : Region loops) (area : UniformArea patch trim jet grid areaDepth spatialDepth) :=
  Overlaps region.triangles.faces area.cells (fun face => [face]) (fun cell => cell.item.cell)

/-- The original nominal mask multiplies its exact graph tag by either its original weight or zero. -/
public def nominalWeight (cell : IntegrationCell (AreaLeaf patch trim jet grid areaDepth)) : Rational :=
  if trim.eval cell.item.height.point ≤ 0 then cell.weight else 0

/-- The finite column uses the independently stored radius of the same original curvature tag. -/
public def columnFee (cell : IntegrationCell (AreaLeaf patch trim jet grid areaDepth)) (mass : Rational) : Rational :=
  Fraction.abs (mass - nominalWeight cell) * cell.item.curvature.magnitude

/-- All original indexed face vertices are inside the parent rectangle. -/
private theorem face_covered (saved : Reading patch jet grid depth region)
    (index : Fin region.triangles.faces.length) :
    let face := region.triangles.faces.get index
    patch.parameterBox.Contains face.first ∧ patch.parameterBox.Contains face.second ∧
      patch.parameterBox.Contains face.third := by
  let mesh := region.triangles.mesh
  let face := mesh.triangulation.faces index
  have coordinate := mesh.face_coordinates index
  dsimp only
  exact ⟨coordinate.1 ▸ saved.inside face.first, coordinate.2.1 ▸ saved.inside face.second,
    coordinate.2.2 ▸ saved.inside face.third⟩

/-- The original area row boxes cut the same finite Cartesian grid as their actual uniform mesh. -/
private theorem uniform_words (area : UniformArea patch trim jet grid areaDepth spatialDepth) :
    List.Perm (area.cells.map fun cell => boxCuts cell.item.cell)
      (gridCutWords
        (ClockCell.dyadic
          ⟨patch.parameterBox.xLower, patch.parameterBox.xUpper, patch.parameterBox.x_valid⟩ spatialDepth)
        (ClockCell.dyadic
          ⟨patch.parameterBox.yLower, patch.parameterBox.yUpper, patch.parameterBox.y_valid⟩ spatialDepth)) := by
  let read := fun tag : (box : Rectangle) × Tagged box => boxCuts tag.1
  let zero := fun _ : Canonical => (0 : Rational)
  have exactTags := congrArg (List.map read) (area.geometry zero)
  rw [Map.map_map, Map.map_map] at exactTags
  change (area.cells.map fun cell => boxCuts cell.item.cell) =
    ((Mesh.uniform patch.parameterBox spatialDepth).samples zero).map (fun sample => boxCuts sample.box)
    at exactTags
  rw [exactTags]
  exact uniform_samples_cutWords_perm patch.parameterBox spatialDepth zero

/-- The exact overlap weights preserve a face's original signed affine area. -/
private theorem faceMass_eq (saved : Reading patch jet grid depth region)
    (overlap : OverlapTable region area) (index : Fin region.triangles.faces.length) :
    sumFin (overlap.weight index) = let face := region.triangles.faces.get index
      coordinateTriangleArea face.first face.second face.third := by
  let rectangle := patch.parameterBox
  let width := (⟨rectangle.xLower, rectangle.xUpper, rectangle.x_valid⟩ : Interval.Bounds)
  let height := (⟨rectangle.yLower, rectangle.yUpper, rectangle.y_valid⟩ : Interval.Bounds)
  have weights := overlap.source_area_of_perm rectangle (ClockCell.dyadic_chain width spatialDepth)
    (ClockCell.dyadic_chain height spatialDepth) (ClockCell.dyadic_ordered width spatialDepth)
    (ClockCell.dyadic_ordered height spatialDepth) (uniform_words area) index (by
      intro face stays
      have exactFace := Membership.mem_singleton.mp stays
      rw [exactFace]
      exact face_covered saved index)
  refine weights.trans ?_
  let face := region.triangles.faces.get index
  change coordinateTriangleArea face.first face.second face.third + 0 = _
  ring1

/-- The original nominal masked area is the sum of its exact weighted finite graph samples. -/
private theorem nominalArea_eq (area : UniformArea patch trim jet grid areaDepth spatialDepth) :
    area.value = sumFin (fun index : Fin area.cells.length =>
      let cell := area.cells.get index
      nominalWeight cell * jet.fullTurnValue normal grid cell.item.height.point) := by
  let read (cell : IntegrationCell (AreaLeaf patch trim jet grid areaDepth)) :=
    cell.weight * cell.item.value
  rw [area.value_eq, weightedEvaluation_eq_sum]
  change (area.cells.map read).sum = _
  have enumeration : (area.cells.map read).sum = sumFin (fun index : Fin area.cells.length =>
      read (area.cells.get index)) := by
    have fold := coordinateSum_map_eq_sumFin area.cells read
    exact (coordinateSum_eq_sum _).symm.trans fold
  refine enumeration.trans (sumFin_congr fun index => ?_)
  let cell := area.cells.get index
  change cell.weight * cell.item.value = nominalWeight cell * jet.fullTurnValue normal grid cell.item.height.point
  unfold nominalWeight
  rw [cell.item.value_eq, maskedValue]
  by_cases kept : trim.eval cell.item.height.point ≤ 0
  · rw [ite_eq_left kept, ite_eq_left kept]
  · rw [ite_eq_right kept, ite_eq_right kept]
    ring1

/-- Change either original finite tag using the common original curvature variation rate. -/
private theorem density_gap (saved : Reading patch jet grid depth region)
    (area : UniformArea patch trim jet grid areaDepth spatialDepth)
    (variation : PolynomialJet.PeriodVariation jet normal)
    (face : Fin region.triangles.faces.length) (cell : Fin area.cells.length) :
    Fraction.abs (saved.density face - jet.fullTurnValue normal grid (area.cells.get cell).item.height.point) ≤
      retagAllowance variation grid (saved.anchor face) (area.cells.get cell).item.height.point := by
  let leaf := (area.cells.get cell).item
  let radius := maximum fun axis => Fraction.abs (saved.anchor face axis - leaf.height.point axis)
  have nonnegative : 0 ≤ radius := maximum_nonnegative _
  have paid := spatialAllowance_paid variation grid radius nonnegative
  rw [saved.density_eq]
  unfold retagAllowance
  apply jet.fullTurnValue_abs_sub_le variation grid (saved.anchor_inside face)
    (leaf.height.region_refines.contains leaf.height.point_inside)
    (Arithmetic.sq_nonneg_direct radius) paid.1 _ paid.2
  intro axis
  rw [← abs_sq_direct]
  exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) (le_maximum _ axis) 2

/-- The overlap calculation preserves the original density and every original source and target occurrence. -/
private theorem overlapMask_identity (saved : Reading patch jet grid depth region)
    (area : UniformArea patch trim jet grid areaDepth spatialDepth) (overlap : OverlapTable region area) :
    saved.nominalArea - area.value =
      (sumFin fun face => sumFin fun cell : Fin area.cells.length =>
        overlap.weight face cell *
          (saved.density face - jet.fullTurnValue normal grid (area.cells.get cell).item.height.point)) +
      (sumFin fun cell : Fin area.cells.length =>
        (sumFin (fun face => overlap.weight face cell) - nominalWeight (area.cells.get cell)) *
          jet.fullTurnValue normal grid (area.cells.get cell).item.height.point) := by
  let gamma (cell : Fin area.cells.length) := jet.fullTurnValue normal grid (area.cells.get cell).item.height.point
  let polygon := fun face : Fin region.triangles.faces.length =>
    sumFin fun cell : Fin area.cells.length => overlap.weight face cell * saved.density face
  let common := fun cell : Fin area.cells.length => sumFin (fun face => overlap.weight face cell) * gamma cell
  let original := fun cell : Fin area.cells.length => nominalWeight (area.cells.get cell) * gamma cell
  have areaRead : saved.nominalArea = sumFin polygon := by
    rw [saved.nominalArea_faces]
    apply sumFin_congr
    intro face
    unfold polygon
    rw [sumFin_mul_right, faceMass_eq saved overlap face]
  have mirrored : (sumFin fun face => sumFin fun cell => overlap.weight face cell * gamma cell) = sumFin common := by
    rw [sumFin_swap]
    exact sumFin_congr fun cell => sumFin_mul_right (fun face => overlap.weight face cell) (gamma cell)
  have density : (sumFin fun face => sumFin fun cell =>
      overlap.weight face cell * (saved.density face - gamma cell)) = sumFin polygon - sumFin common := by
    calc
      _ = (sumFin fun face => polygon face - (sumFin fun cell => overlap.weight face cell * gamma cell)) := by
        apply sumFin_congr
        intro face
        rw [← sumFin_sub]
        apply sumFin_congr
        intro cell
        ring1
      _ = _ := by rw [sumFin_sub, mirrored]
  have masks : (sumFin fun cell =>
      (sumFin (fun face => overlap.weight face cell) - nominalWeight (area.cells.get cell)) * gamma cell) =
      sumFin common - sumFin original := by
    rw [← sumFin_sub]
    apply sumFin_congr
    intro cell
    unfold common original
    ring1
  change saved.nominalArea - area.value = _ + _
  rw [areaRead, nominalArea_eq area, density, masks]
  unfold original
  ring1

/-- Evaluate the exact density discrepancy against each retained signed overlap coefficient. -/
public def densityFee (saved : Reading patch jet grid depth region)
    (area : UniformArea patch trim jet grid areaDepth spatialDepth) (overlap : OverlapTable region area)
    (target : Purelib.Data.Vector Rational area.cells.length) : Rational :=
  sumFin fun face => sumFin fun cell : Fin area.cells.length =>
    Fraction.abs (overlap.weight face cell) * Fraction.abs (saved.density face - target cell)

set_option genInjectivity false in
/-- Cache the exact overlap matrix, column masses and unmasked tag densities for one uniform area reading. -/
public structure MaskOverlap (region : Region loops)
    (area : UniformArea patch trim jet grid areaDepth spatialDepth) where
  /-- The exact matrix keeps each original coordinate triangle and original cell. -/
  overlap : OverlapTable region area
  /-- The matrix entries are the original coordinate clips on the actual source and target occurrences. -/
  overlap_eq : overlap =
    Overlaps.build region.triangles.faces area.cells (fun face => [face]) (fun cell => cell.item.cell)
  /-- Each original target box retains the exact total clipped polygon weight. -/
  masses : Purelib.Data.Vector Rational area.cells.length
  /-- The original matrix columns are read without changing the kept mask. -/
  mass_eq (index : Fin area.cells.length) : masses index = sumFin (fun face => overlap.weight face index)
  /-- One original curvature reading at each actual retained area tag. -/
  tagDensities : Purelib.Data.Vector Rational area.cells.length
  /-- The density cache uses the original unmasked jet at the same finite tag. -/
  tagDensity_eq (index : Fin area.cells.length) :
    tagDensities index = jet.fullTurnValue normal grid (area.cells.get index).item.height.point

set_option genInjectivity false in
/-- Separate the clipped polygon discrepancy across the kept, discarded and unresolved mask branches. -/
public structure MaskBranches (area : UniformArea patch trim jet grid areaDepth spatialDepth)
    (masses : Purelib.Data.Vector Rational area.cells.length) where
  /-- The measured magnitude of the actual polygon deficit on original kept rows. -/
  keptDeficit : Rational
  /-- Every kept cell pays its actual clipped polygon discrepancy. -/
  keptDeficit_eq : keptDeficit = sumFin fun index : Fin area.cells.length =>
    let cell := area.cells.get index
    match cell.item.mask with
    | .kept _ => columnFee cell (masses index)
    | .discarded _ | .unresolved _ _ => 0
  /-- The measured magnitude of the polygon excess on original discarded rows. -/
  discardedExcess : Rational
  /-- Every discarded cell pays its actual clipped polygon discrepancy. -/
  discardedExcess_eq : discardedExcess = sumFin fun index : Fin area.cells.length =>
    let cell := area.cells.get index
    match cell.item.mask with
    | .discarded _ => columnFee cell (masses index)
    | .kept _ | .unresolved _ _ => 0
  /-- The independently measured original mixed-cell discrepancy. -/
  mixedDiscrepancy : Rational
  /-- Only unresolved original rows contribute to the mixed fee. -/
  mixedDiscrepancy_eq : mixedDiscrepancy = sumFin fun index : Fin area.cells.length =>
    let cell := area.cells.get index
    match cell.item.mask with
    | .unresolved _ _ => columnFee cell (masses index)
    | .kept _ | .discarded _ => 0

set_option genInjectivity false in
/-- Cache the exact overlap masses and the independent costs of retagging and all three mask branches. -/
public structure MaskReading (polygon : Reading patch jet grid depth region)
    (area : UniformArea patch trim jet grid areaDepth spatialDepth) where
  /-- The exact overlap matrix, column masses and unmasked tag densities. -/
  cache : MaskOverlap region area
  /-- The independent original density change between face and area anchors. -/
  densityRetag : Rational
  /-- The reported density fee uses the exact same source and target matrix. -/
  densityRetag_eq : densityRetag = densityFee polygon area cache.overlap cache.tagDensities
  /-- The separate clipped polygon discrepancies on kept, discarded and mixed cells. -/
  branches : MaskBranches area cache.masses
  /-- The error pays the unchanged original finite mask and polygon face readings. -/
  bound : Fraction.abs (polygon.nominalArea - area.value) ≤
    densityRetag + branches.keptDeficit + branches.discardedExcess + branches.mixedDiscrepancy

/-- Compare the actual clipped polygon weights with the original masked area.

A discrepancy on a strictly tested row is a measured fee for the
polygon support. The original kept, discarded and mixed cases retain
their separate signed-area error bounds. All density samples are from
the same original graph jet and the same rational period grid.
-/
public def inspectMask (saved : Reading patch jet grid depth region)
    (area : UniformArea patch trim jet grid areaDepth spatialDepth) : MaskReading saved area := by
  let overlap : OverlapTable region area :=
    Overlaps.build region.triangles.faces area.cells (fun face => [face]) (fun cell => cell.item.cell)
  let column (cell : Fin area.cells.length) := sumFin fun face => overlap.weight face cell
  let masses := vectorOfFn column
  have massEq (cell : Fin area.cells.length) : masses cell = column cell := vectorOfFn_apply column cell
  let gamma (cell : Fin area.cells.length) :=
    jet.fullTurnValue normal grid (area.cells.get cell).item.height.point
  let tagDensities := vectorOfFn gamma
  have tagDensityEq (cell : Fin area.cells.length) : tagDensities cell = gamma cell := vectorOfFn_apply _ _
  let densityRetag := densityFee saved area overlap tagDensities
  let fee (cell : Fin area.cells.length) := columnFee (area.cells.get cell) (masses cell)
  let kept (cell : Fin area.cells.length) := match (area.cells.get cell).item.mask with
    | .kept _ => fee cell
    | .discarded _ | .unresolved _ _ => 0
  let discarded (cell : Fin area.cells.length) := match (area.cells.get cell).item.mask with
    | .discarded _ => fee cell
    | .kept _ | .unresolved _ _ => 0
  let mixed (cell : Fin area.cells.length) := match (area.cells.get cell).item.mask with
    | .unresolved _ _ => fee cell
    | .kept _ | .discarded _ => 0
  have paidDensity :
      Fraction.abs (sumFin fun face => sumFin fun cell =>
        overlap.weight face cell * (saved.density face - gamma cell)) ≤ densityRetag := by
    unfold densityRetag densityFee
    apply (abs_sumFin_le _).trans
    apply sumFin_le
    intro face
    apply (abs_sumFin_le _).trans
    apply sumFin_le
    intro cell
    rw [abs_mul_direct, tagDensityEq]
  have paidColumns : Fraction.abs (sumFin fun cell =>
      (column cell - nominalWeight (area.cells.get cell)) * gamma cell) ≤ sumFin fee := by
    apply (abs_sumFin_le _).trans
    apply sumFin_le
    intro cell
    let row := area.cells.get cell
    have present := row.item.curvature_contains _ row.item.height.point_inside
    unfold fee columnFee
    rw [massEq, abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Interval.Bounds.abs_le_magnitude present)
      (Arithmetic.abs_nonneg_direct _)
  have partition : sumFin fee = sumFin kept + sumFin discarded + sumFin mixed := by
    rw [← sumFin_add kept discarded, ← sumFin_add (fun index => kept index + discarded index) mixed]
    apply sumFin_congr
    intro index
    unfold kept discarded mixed
    cases (area.cells.get index).item.mask <;> ring1
  have bound : Fraction.abs (saved.nominalArea - area.value) ≤
      densityRetag + sumFin kept + sumFin discarded + sumFin mixed := by
    rw [overlapMask_identity saved area overlap]
    exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct paidDensity paidColumns)).trans_eq (by
      rw [partition]
      ring1)
  refine ⟨⟨overlap, rfl, masses, massEq, tagDensities, tagDensityEq⟩, densityRetag, rfl,
    ⟨sumFin kept, ?_, sumFin discarded, ?_, sumFin mixed, ?_⟩, bound⟩
  · apply sumFin_congr
    intro index
    dsimp only [kept, fee]
    cases (area.cells.get index).item.mask <;> rfl
  · apply sumFin_congr
    intro index
    dsimp only [discarded, fee]
    cases (area.cells.get index).item.mask <;> rfl
  · apply sumFin_congr
    intro index
    dsimp only [mixed, fee]
    cases (area.cells.get index).item.mask <;> rfl

/-- The measured density fee obeys the existing original chart's rational spatial variation budget. -/
public theorem MaskReading.densityRetag_le_spatial {saved : Reading patch jet grid depth region}
    (report : MaskReading saved area) :
    report.densityRetag ≤ sumFin fun face => sumFin fun cell : Fin area.cells.length =>
      Fraction.abs (report.cache.overlap.weight face cell) *
        retagAllowance (patch.periodVariation jet) grid (saved.anchor face)
          (area.cells.get cell).item.height.point := by
  rw [report.densityRetag_eq]
  unfold densityFee
  apply sumFin_le
  intro face
  apply sumFin_le
  intro cell
  rw [report.cache.tagDensity_eq]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (density_gap saved area (patch.periodVariation jet) face cell) (Arithmetic.abs_nonneg_direct _)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.PolygonGreen
