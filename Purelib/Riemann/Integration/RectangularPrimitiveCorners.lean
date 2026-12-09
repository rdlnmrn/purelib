module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Riemann.Branches.RectangularSheetGauge

import Purelib.LinearAlgebra.Grid.Offsets
import Purelib.Topology.Grid.Signs
public import Purelib.Integration.Polynomial.Rectangle.Boundary.Corners
import Purelib.Riemann.Integration.RectangularPrimitiveOverlap
import Purelib.Tactic.Ring
public import Purelib.Riemann.Integration.RectangularPrimitiveAccuracy

open Purelib.Integration.Polynomial.Rectangle.Boundary

@[expose] public section

/-!
# Cached corner corrections of the actual translated primitive grid

Read each old corner cache and spanning-tree translation once.  The resulting
corner polygons are the endpoint corrections of those very local primitive
models.  Their bounds use the computed grid mismatch; no separate corner
smallness certificate or primitive-value ceiling is requested.
-/

namespace Purelib.Riemann.Integration.RectangularPrimitiveCorners

open Purelib.Riemann.Comparison.PrimitiveEdgeComparison (RegionClearance PrimitiveOverlapBounds)
open Purelib.Riemann.Normalization.RectangularInverseModels (Transitions)

open Purelib.Riemann.Normalization.RectangularInverseModels (Geometry Bank)
open Purelib.Riemann.Integration.RectangularPrimitiveModels (Primitives)
open Purelib.Riemann.Integration.RectangularPrimitiveGluing (PrimitiveAnchors CornerValues)
open Purelib.Riemann.Integration.RectangularPrimitiveAccuracy (GridPrimitiveAccuracy)

open Purelib.Riemann.Normalization.InverseRootPolynomial
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

open Purelib.LinearAlgebra in
set_option genInjectivity false in
/-- Agreement of retained corner caches with the aligned primitive at all four rectangle vertices. -/
structure CornerValueLaws {polynomial numerator : Polynomial} {columns rows : Nat} {geometry : Geometry columns rows}
    {models : Bank polynomial geometry} {primitives : Primitives models numerator}
    (anchors : PrimitiveAnchors primitives) (offsets : Grid.Offsets anchors.edges)
    (values : Corners.Values columns rows) : Prop where
  /-- The lower-left cache equals the aligned primitive at that geometric vertex. -/
  lowerLeft_eq : ∀ column row,
    (values column row).lowerLeft = anchors.alignedValue offsets column row (geometry.vertex column.castSucc
      row.castSucc)
  /-- The lower-right cache equals the aligned primitive at that geometric vertex. -/
  lowerRight_eq : ∀ column row,
    (values column row).lowerRight = anchors.alignedValue offsets column row (geometry.vertex column.succ row.castSucc)
  /-- The upper-left cache equals the aligned primitive at that geometric vertex. -/
  upperLeft_eq : ∀ column row,
    (values column row).upperLeft = anchors.alignedValue offsets column row (geometry.vertex column.castSucc row.succ)
  /-- The upper-right cache equals the aligned primitive at that geometric vertex. -/
  upperRight_eq : ∀ column row,
    (values column row).upperRight = anchors.alignedValue offsets column row (geometry.vertex column.succ row.succ)

open Purelib.Data in
set_option genInjectivity false in
/-- Cached interior corner corrections and aggregate boundary totals for a primitive grid. -/
structure CornerCorrections (columns rows : Nat) where
  /-- The structural grid of cached interior corner corrections. -/
  cornerAreas : Data.Vector (Data.Vector Gaussian rows) columns
  /-- The cached exterior joining correction. -/
  exteriorJoins : Gaussian
  /-- The cached total endpoint correction. -/
  endpointTotal : Gaussian
  /-- The cached sum of all interior corner corrections. -/
  cornerTotal : Gaussian

set_option genInjectivity false in
/-- Exact evaluation laws tying cached corner corrections and totals to retained corner values. -/
structure CornerCorrectionLaws {columns rows : Nat} (values : Corners.Values columns rows)
    (corrections : CornerCorrections columns rows) : Prop where
  /-- Each cached correction equals the corner polygon area of the retained values. -/
  cornerAreas_eq : ∀ column row,
    corrections.cornerAreas column row = Corners.interiorCorner values column row
  /-- The joining cache equals the exterior correction of the retained values. -/
  exteriorJoins_eq : corrections.exteriorJoins = Corners.exteriorJoins values
  /-- The endpoint cache equals the endpoint sum of the retained values. -/
  endpointTotal_eq : corrections.endpointTotal = Corners.endpointSum values
  /-- The corner cache equals the corner sum of the retained values. -/
  cornerTotal_eq : corrections.cornerTotal = Corners.cornerSum values

open Purelib.LinearAlgebra in
set_option genInjectivity false in
/-- Translated primitive corner values with cached junction and endpoint corrections.

Every corner agrees with the same anchored primitive and retained grid offset. Structural caches retain the interior
corner areas and their exact aggregate identities. -/
structure AlignedCorners {polynomial numerator : Polynomial} {columns rows : Nat} {geometry : Geometry columns rows}
    {models : Bank polynomial geometry} {primitives : Primitives models numerator}
    (anchors : PrimitiveAnchors primitives) (offsets : Grid.Offsets anchors.edges) where
  /-- The retained translated values at each rectangle's four corners. -/
  values : Corners.Values columns rows
  /-- Agreement of the retained corner values with the aligned primitive at every vertex. -/
  valueLaws : CornerValueLaws anchors offsets values
  /-- Cached interior corner corrections and aggregate boundary totals. -/
  corrections : CornerCorrections columns rows
  /-- Defining equations for the cached corner corrections and aggregate totals. -/
  correctionLaws : CornerCorrectionLaws values corrections

constructive_injectivity AlignedCorners

namespace AlignedCorners

variable {polynomial numerator : Polynomial} {columns rows : Nat} {geometry : Geometry columns rows}
    {models : Bank polynomial geometry} {primitives : Primitives models numerator}
    {anchors : PrimitiveAnchors primitives} {offsets : LinearAlgebra.Grid.Offsets anchors.edges}

/-- The lower-left cache equals the aligned primitive at that geometric vertex. -/
theorem lowerLeft_eq (corners : AlignedCorners anchors offsets) :
    ∀ column row, (corners.values column row).lowerLeft =
      anchors.alignedValue offsets column row (geometry.vertex column.castSucc row.castSucc) :=
  corners.valueLaws.lowerLeft_eq

/-- The lower-right cache equals the aligned primitive at that geometric vertex. -/
theorem lowerRight_eq (corners : AlignedCorners anchors offsets) :
    ∀ column row, (corners.values column row).lowerRight =
      anchors.alignedValue offsets column row (geometry.vertex column.succ row.castSucc) :=
  corners.valueLaws.lowerRight_eq

/-- The upper-left cache equals the aligned primitive at that geometric vertex. -/
theorem upperLeft_eq (corners : AlignedCorners anchors offsets) :
    ∀ column row, (corners.values column row).upperLeft =
      anchors.alignedValue offsets column row (geometry.vertex column.castSucc row.succ) :=
  corners.valueLaws.upperLeft_eq

/-- The upper-right cache equals the aligned primitive at that geometric vertex. -/
theorem upperRight_eq (corners : AlignedCorners anchors offsets) :
    ∀ column row, (corners.values column row).upperRight =
      anchors.alignedValue offsets column row (geometry.vertex column.succ row.succ) :=
  corners.valueLaws.upperRight_eq

open Purelib.Data in
/-- The structural grid of cached interior corner corrections. -/
abbrev cornerAreas (corners : AlignedCorners anchors offsets) : Data.Vector (Data.Vector Gaussian rows) columns :=
  corners.corrections.cornerAreas

/-- Each cached correction equals the corner polygon area of the retained values. -/
theorem cornerAreas_eq (corners : AlignedCorners anchors offsets) :
    ∀ column row, corners.cornerAreas column row = Corners.interiorCorner corners.values column row :=
  corners.correctionLaws.cornerAreas_eq

/-- The cached exterior joining correction. -/
abbrev exteriorJoins (corners : AlignedCorners anchors offsets) : Gaussian :=
  corners.corrections.exteriorJoins

/-- The joining cache equals the exterior correction of the retained values. -/
theorem exteriorJoins_eq (corners : AlignedCorners anchors offsets) :
    corners.exteriorJoins = Corners.exteriorJoins corners.values :=
  corners.correctionLaws.exteriorJoins_eq

/-- The cached total endpoint correction. -/
abbrev endpointTotal (corners : AlignedCorners anchors offsets) : Gaussian :=
  corners.corrections.endpointTotal

/-- The endpoint cache equals the endpoint sum of the retained values. -/
theorem endpointTotal_eq (corners : AlignedCorners anchors offsets) :
    corners.endpointTotal = Corners.endpointSum corners.values :=
  corners.correctionLaws.endpointTotal_eq

/-- The cached sum of all interior corner corrections. -/
abbrev cornerTotal (corners : AlignedCorners anchors offsets) : Gaussian :=
  corners.corrections.cornerTotal

/-- The corner cache equals the corner sum of the retained values. -/
theorem cornerTotal_eq (corners : AlignedCorners anchors offsets) :
    corners.cornerTotal = Corners.cornerSum corners.values :=
  corners.correctionLaws.cornerTotal_eq

open Purelib.Algebra in
open Purelib.LinearAlgebra in
/-- Translate cached primitive corner readings and retain all corner corrections.

Reuse each existing corner value and grid offset without reevaluating a polynomial, then sum the cached interior areas.
-/
def build (anchors : PrimitiveAnchors primitives) (offsets : Grid.Offsets anchors.edges) : AlignedCorners
  anchors offsets :=
  let values := vectorOfFn fun column => vectorOfFn fun row =>
    let old := anchors.corners.values column row
    let shift := offsets.values column row
    (⟨shift + old.lowerLeft, shift + old.lowerRight, shift + old.upperLeft, shift + old.upperRight⟩ : CornerValues)
  let cornerAreas := vectorOfFn fun column => vectorOfFn fun row =>
    Corners.interiorCorner values column row
  { values := values
    valueLaws :=
      { lowerLeft_eq := fun column row => by
          dsimp only [values]
          rw [vectorOfFn_apply, vectorOfFn_apply]
          exact congrArg (offsets.values column row + ·) (anchors.corners.lowerLeft_eq column row)
        lowerRight_eq := fun column row => by
          dsimp only [values]
          rw [vectorOfFn_apply, vectorOfFn_apply]
          exact congrArg (offsets.values column row + ·) (anchors.corners.lowerRight_eq column row)
        upperLeft_eq := fun column row => by
          dsimp only [values]
          rw [vectorOfFn_apply, vectorOfFn_apply]
          exact congrArg (offsets.values column row + ·) (anchors.corners.upperLeft_eq column row)
        upperRight_eq := fun column row => by
          dsimp only [values]
          rw [vectorOfFn_apply, vectorOfFn_apply]
          exact congrArg (offsets.values column row + ·) (anchors.corners.upperRight_eq column row) }
    corrections :=
      { cornerAreas := cornerAreas
        exteriorJoins := Corners.exteriorJoins values
        endpointTotal := Corners.endpointSum values
        cornerTotal := FiniteSum.Fin.sumFin fun column => FiniteSum.Fin.sumFin fun row => cornerAreas column row }
    correctionLaws :=
      { cornerAreas_eq := fun column row => by dsimp only [cornerAreas]; rw [vectorOfFn_apply, vectorOfFn_apply]
        exteriorJoins_eq := rfl
        endpointTotal_eq := rfl
        cornerTotal_eq := by
          apply FiniteSum.Fin.sumFin_congr
          intro column
          apply FiniteSum.Fin.sumFin_congr
          intro row
          dsimp only [cornerAreas]
          rw [vectorOfFn_apply, vectorOfFn_apply] } }

open Purelib.Integration in
/-- The endpoint correction splits into exterior joins and interior corner corrections. -/
theorem endpoint_decomposition (corners : AlignedCorners anchors offsets) :
    corners.endpointTotal = corners.exteriorJoins + corners.cornerTotal := by
  rw [corners.endpointTotal_eq, corners.exteriorJoins_eq, corners.cornerTotal_eq]
  exact Corners.endpointSum_eq corners.values

open Purelib.Algebra in
/-- Read the total corner correction as the double sum of its structural area cache. -/
theorem cornerTotal_eq_sum (corners : AlignedCorners anchors offsets) :
    corners.cornerTotal = FiniteSum.Fin.sumFin
      (fun column => FiniteSum.Fin.sumFin (fun row => corners.cornerAreas column row)) := by
  rw [corners.cornerTotal_eq]
  apply FiniteSum.Fin.sumFin_congr
  intro column
  apply FiniteSum.Fin.sumFin_congr
  intro row
  exact (corners.cornerAreas_eq column row).symm

end AlignedCorners

namespace GridPrimitiveAccuracy

variable {polynomial numerator : Polynomial} {ambient : Box} {clearance : RegionClearance polynomial ambient}
    {bounds : PrimitiveOverlapBounds clearance numerator} {columns rows : Nat} {target : Coordinate}
    {geometry : Geometry columns rows} {bank : Bank polynomial geometry}

open Purelib.Riemann in
open Purelib.Integration in
open Purelib.Topology in
open Purelib.Data in
open Purelib.LinearAlgebra in
/-- Bound one cached corner correction by sixty-four times the squared global overlap bound.

Every model box refines the common ambient box; adjacent and diagonal overlap estimates apply to the same aligned corner
readings. -/
theorem corner_bound (request : GridPrimitiveAccuracy bounds columns target)
    {transitions : Transitions (bank.refine request.index)} {gauge : Grid.Signs.Gauge transitions.flatGrid}
    {primitives : Primitives (Branches.RectangularSheetGauge.Transitions.oriented transitions gauge) numerator} {anchors
      : PrimitiveAnchors primitives}
    {offsets : Grid.Offsets anchors.edges} (corners : AlignedCorners anchors offsets)
    (refines : ∀ column row, (geometry.box column row).Refines ambient) (column : Fin columns) (row : Fin rows) :
    normSq (corners.cornerAreas column row) ≤ 64 * request.globalBound ^ 2 := by
  have nonnegative := request.edgeBound_nonnegative.trans request.edgeBound_le_globalBound
  have north := RectangularPrimitiveOverlap.GridPrimitiveAccuracy.same_column_bound request anchors offsets
    refines column.castSucc row.succ row.castSucc
    (geometry.lowerRight_mem column.castSucc row.succ) (geometry.upperRight_mem column.castSucc row.castSucc)
  have east := RectangularPrimitiveOverlap.GridPrimitiveAccuracy.same_row_bound request anchors offsets
    refines column.succ column.castSucc row.castSucc
    (geometry.upperLeft_mem column.succ row.castSucc) (geometry.upperRight_mem column.castSucc row.castSucc)
  have diagonal := GridPrimitiveAccuracy.overlap_bound request anchors offsets
    refines column.succ column.castSucc row.succ row.castSucc
    (geometry.lowerLeft_mem column.succ row.succ) (geometry.upperRight_mem column.castSucc row.castSucc)
  rw [← Gaussian.Norm.Basic.normSq_eq_canonical] at north diagonal east
  rw [corners.cornerAreas_eq, Corners.interiorCorner,
    corners.upperRight_eq, corners.lowerRight_eq, corners.lowerLeft_eq, corners.upperLeft_eq]
  have scalarBound := Corners.cornerArea_bound nonnegative
    (Rat.Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) nonnegative) north diagonal east
  rw [Gaussian.Norm.Basic.normSq_eq_canonical] at scalarBound
  exact scalarBound.trans_eq (by ring1)

open Purelib.Algebra in
open Purelib.Riemann in
open Purelib.Topology in
open Purelib.Data in
open Purelib.LinearAlgebra in
/-- Bound the total corner correction using only the coarse grid size and overlap bound.

Its squared norm is at most sixty-four times the squared junction count times the squared global mismatch bound. -/
theorem cornerTotal_bound (request : GridPrimitiveAccuracy bounds columns target)
    {transitions : Transitions (bank.refine request.index)} {gauge : Grid.Signs.Gauge transitions.flatGrid}
    {primitives : Primitives (Branches.RectangularSheetGauge.Transitions.oriented transitions gauge) numerator} {anchors
      : PrimitiveAnchors primitives}
    {offsets : Grid.Offsets anchors.edges} (corners : AlignedCorners anchors offsets)
    (refines : ∀ column row, (geometry.box column row).Refines ambient) :
    normSq corners.cornerTotal ≤ 64 * ((columns : Coordinate) * (rows : Coordinate)) ^ 2 * request.globalBound ^ 2 := by
  rw [corners.cornerTotal_eq_sum]
  have rowBound (column : Fin columns) :
      Gaussian.Norm.Basic.normSq (FiniteSum.Fin.sumFin (fun row => corners.cornerAreas column row)) ≤
        (rows : Coordinate) ^ 2 * (64 * request.globalBound ^ 2) := by
    apply Gaussian.Norm.Sum.Indexed.normSq_sumFin_le
    intro row
    have scalar := corner_bound request corners refines column row
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using scalar
  have estimate := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le
    (fun column => FiniteSum.Fin.sumFin (fun row => corners.cornerAreas column row))
    ((rows : Coordinate) ^ 2 * (64 * request.globalBound ^ 2)) rowBound
  rw [Gaussian.Norm.Basic.normSq_eq_canonical] at estimate
  exact estimate.trans_eq (by ring1)

end GridPrimitiveAccuracy

end Purelib.Riemann.Integration.RectangularPrimitiveCorners
