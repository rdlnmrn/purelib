module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.AffineReading
public import Purelib.Geometry.Triangles.Metric.Sector.Period.Affine
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Clock-independent transport budgets for the original atlas vertex sectors -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Column

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Topology.Polygon
open Purelib.Geometry.Triangles
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Topology.Surface.Triangulation (LinkOrder)

universe u

variable {Ambient : Type u} {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount}
  {points : Occurrence owner → Point Rational}
  {vertices : Fin vertexCount → Ambient}
  {commonPoints : Purelib.Data.Vector (Point Rational) vertexCount}
  {commonPosition : Fin vertexCount → Point Rational → Ambient}
  {maps : Occurrence owner → RationalMap} {expressions : ∀ corner, RationalMap.Expressions (maps corner)}
  {mapAdmitted : ∀ corner : Occurrence owner, (expressions corner).Admitted
    (points corner)}
  {mapData : ∀ corner : Occurrence owner, RationalMap.Differential (expressions corner)
    (points corner) (mapAdmitted corner)}
  {metrics : Fin vertexCount → Field} {nativeMetrics : Occurrence owner → Field}
  {sourceAdmitted : ∀ corner : Occurrence owner, (nativeMetrics corner).Admitted
    (points corner)}
  {sourceData : ∀ corner : Occurrence owner, Field.Differential (nativeMetrics corner)
    (points corner) (sourceAdmitted corner)}
  {commonAdmitted : ∀ vertex, (metrics vertex).Admitted (commonPoints vertex)}
  {commonData : ∀ vertex, Field.Differential (metrics vertex) (commonPoints vertex) (commonAdmitted vertex)}
  {native : ∀ corner : Occurrence owner, Metric.Sector (sourceData corner).form}
  (column : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
    (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
    (commonData := commonData) (native := native))

/-- The original native and transported sectors pay a dyadic error on every original native clock.

The unweighted tag fold is bounded by its original unit-chain coefficient
ceiling. The normalized full-turn denominator is bounded below by four
at every selected period grid.
-/
theorem affineReading_uniform_error (code : Fin (faceCount * 3)) (grid clock : Quadrature)
    (domain : Interval.Bounds) (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (sourceInside : domain.Contains (sourceData (Occurrence.ofCode owner code)).form.determinant)
    (targetInside : domain.Contains (commonData (Occurrence.ofCode owner code).vertex).form.determinant) :
    let corner := Occurrence.ofCode owner code
    let source := native corner
    let target := column.sectors.get code
    Fraction.abs (source.affineReading grid clock - target.affineReading grid clock) ≤
      source.affineRate domain * ((1 / 2 : Rational) ^ grid.depth / 4) := by
  let corner := Occurrence.ofCode owner code
  let source := native corner
  let form := (sourceData corner).form
  let first := source.corner.left
  let last := source.corner.right
  let coefficient := form.affineTurningForm first last
  let tags := Fraction.abs (Cell.taggedReading clock.cells coefficient)
  let floor := source.affineFloor
  let ceiling := form.cornerCoefficientCeiling first last floor.val
  let decay := (1 / 2 : Rational) ^ grid.depth
  let scale := Quadrature.squareScale domain domain.lower
  let rate := 2 * (1 + domain.upper) * (decay * scale)
  let denominator := grid.fullTurnDenominator
  have tagged : tags ≤ ceiling :=
    form.affineCornerTagged_abs_le first last (sourceData corner).positive floor.val floor.property.1
      floor.property.2 clock
  have scaleNonnegative : 0 ≤ scale := Quadrature.squareScale_nonnegative domain positive (Basic.le_refl _)
  have factorPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (by decide +kernel : (0 : Rational) < 1) ((by decide +kernel : (0 : Rational) ≤ 1).trans unit.2)
  have rateNonnegative : 0 ≤ rate := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel) factorPositive.le)
    (Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) _) scaleNonnegative)
  have four : (0 : Rational) < 4 := by decide +kernel
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct tagged rateNonnegative
  calc
    _ ≤ (rate * tags) / denominator := column.affineReading_error code grid clock domain positive unit
      sourceInside targetInside
    _ ≤ (rate * tags) / 4 := Field.div_le_div_of_nonneg_left_direct
      (Arithmetic.mul_nonneg_direct rateNonnegative (Arithmetic.abs_nonneg_direct _))
      four grid.four_le_fullTurnDenominator
    _ ≤ (rate * ceiling) / 4 := (Field.div_le_iff_pos four).mpr
      (scaled.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ _ four.ne').symm)
    _ = source.affineRate domain * (decay / 4) := by
      dsimp only [Metric.Sector.affineRate, Gram.cornerClearanceBudget, rate, ceiling, scale, floor]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The clock-independent transport rate sums the original native sector rates.

The rate keeps every original link occurrence and divides by the common
full-turn denominator's uniform lower bound.
-/
def affineTransportRate (order : LinkOrder owner) (domain : Interval.Bounds) : Rational :=
  let rate (code : Fin (faceCount * 3)) := (native (Occurrence.ofCode owner code)).affineRate domain
  ((order.corners.map Occurrence.code).map rate).sum / 4

/-- Elect the common period grid depth from the original link transport rate and requested allowance. -/
def affineTransportPeriodDepth (order : LinkOrder owner) (domain : Interval.Bounds) (radius : Rational) : Nat :=
  firstQuarterBelow (affineTransportRate (native := native) order domain ^ 2) 0 (radius ^ 2)

/-- The paired readings of the original ordered link have a clock-independent dyadic transport bound.

Each occurrence uses the same clock on its native and transported sector.
Different occurrences can use different clocks, since only their exact
unit-chain weights enter the uniform rate.
-/
theorem affineReadings_uniform_error (order : LinkOrder owner) (grid : Quadrature)
    (clock : Fin (faceCount * 3) → Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (sourceInside : ∀ code ∈ order.corners.map Occurrence.code,
      domain.Contains (sourceData (Occurrence.ofCode owner code)).form.determinant)
    (targetInside : ∀ code ∈ order.corners.map Occurrence.code,
      domain.Contains (commonData (Occurrence.ofCode owner code).vertex).form.determinant) :
    let codes := order.corners.map Occurrence.code
    let source := fun code => (native (Occurrence.ofCode owner code)).affineReading grid (clock code)
    let target := fun code => (column.sectors.get code).affineReading grid (clock code)
    Fraction.abs ((codes.map source).sum - (codes.map target).sum) ≤
      affineTransportRate (native := native) order domain * (1 / 2 : Rational) ^ grid.depth := by
  let codes := order.corners.map Occurrence.code
  let source := fun code => (native (Occurrence.ofCode owner code)).affineReading grid (clock code)
  let target := fun code => (column.sectors.get code).affineReading grid (clock code)
  let rate := fun code => (native (Occurrence.ofCode owner code)).affineRate domain
  let decay := (1 / 2 : Rational) ^ grid.depth
  have paid := Purelib.Data.List.Rat.sum_sub_le source target (fun code => rate code * (decay / 4)) codes
    (fun code member => column.affineReading_uniform_error code grid (clock code) domain positive unit
      (sourceInside code member) (targetInside code member))
  rw [Purelib.Data.List.Rat.Linear.sum_mul_right] at paid
  refine paid.trans_eq ?_
  unfold affineTransportRate
  change (codes.map rate).sum * (decay / 4) = (codes.map rate).sum / 4 * decay
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Any period grid at or beyond the elected depth pays the requested transport allowance.

The comparison retains the original linked column, both actual affine
readings and their common normalization. The bound has no native clock
depth requirement.
-/
theorem affineReadings_error_of_transportDepth (order : LinkOrder owner) (grid : Quadrature)
    (clock : Fin (faceCount * 3) → Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (sourceInside : ∀ code ∈ order.corners.map Occurrence.code,
      domain.Contains (sourceData (Occurrence.ofCode owner code)).form.determinant)
    (targetInside : ∀ code ∈ order.corners.map Occurrence.code,
      domain.Contains (commonData (Occurrence.ofCode owner code).vertex).form.determinant)
    (radius : Rational) (radiusPositive : 0 < radius)
    (fine : affineTransportPeriodDepth (native := native) order domain radius ≤ grid.depth) :
    let codes := order.corners.map Occurrence.code
    let source := fun code => (native (Occurrence.ofCode owner code)).affineReading grid (clock code)
    let target := fun code => (column.sectors.get code).affineReading grid (clock code)
    Fraction.abs ((codes.map source).sum - (codes.map target).sum) ≤ radius := by
  refine (column.affineReadings_uniform_error order grid clock domain positive unit
    sourceInside targetInside).trans ?_
  let rate := affineTransportRate (native := native) order domain
  let squared := Arithmetic.sq_nonneg_direct rate
  have paid := (quarterRadius_antitone squared fine).trans
    (firstQuarterBelow_accurate _ squared 0 _ (Arithmetic.exact_rational_sq_pos radiusPositive.ne')).le
  apply Arithmetic.le_of_sq_le_sq_direct radiusPositive.le
  rewrite [Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq, ← quarterRadius_eq_mul_pow]
  exact paid

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Column
