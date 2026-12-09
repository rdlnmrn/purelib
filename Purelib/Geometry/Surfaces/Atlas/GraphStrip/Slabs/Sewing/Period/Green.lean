module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Connection
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodGreen.Direct
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Green estimates over the original banks of a sewn region -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.List.Rat.Linear
open Purelib.Data.List.OfFn.Basic (map_ofFn ofFn_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (weightedConnectionCoefficient)
open Purelib.Integration.Partition renaming Interval → SideCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {inside : Point Rational → Prop} {region : Region prepared inside}
  {metric : Field} {grid clock : QuarterPeriod.Quadrature} {spatial : Nat}

/-- The magnitude of the original endpoint correction before taking any edge samples.

Both sums use endpoint evaluations of the saved original curves at the
selected period density. Neither depends on the chosen spatial clock.
-/
@[expose] def PeriodSources.cellSeamMagnitude (sources : PeriodSources layout metric)
    (grid : QuarterPeriod.Quadrature) : Rational :=
  Fraction.abs (EdgeSamples.seamEndpointTotal sources.occurrences
    (fun _ jet => jet.connectionCoefficient sources.connection grid) -
      ConnectionSamples.diagonalEndpointTotal sources.occurrences sources.connection grid)

namespace PeriodSamples

/-- Read a cell's original side connection from the existing sewn occurrence cache.

The native GraphStrip side and the sewn occurrence read the same physical
point and tangent at every retained tag.
-/
theorem cellSideConnection_eq (samples : PeriodSamples region metric grid clock spatial) (bank : Fin bankCount)
    (cell : (layout.banks bank).Cell) (side : Boundary.Index)
    (native : Boundary.Side ((layout.banks bank).stripAt cell) side) :
    EdgeSamples.atCorner samples.occurrenceSamples.connections (layout.cellSide bank cell side) =
      SideCell.taggedReading clock.cells (native.connectionCoefficient samples.connection grid.density) := by
  rw [EdgeSamples.atCorner_eq]
  apply SideCell.taggedReading_congr
  intro tag member
  let occurrence := layout.cellSide bank cell side
  let jet := samples.occurrences.atCorner occurrence
  have inside := (clock.contained member).1
  dsimp only [EdgeJet.connectionCoefficient, Boundary.Side.connectionCoefficient, weightedConnectionCoefficient]
  rw [EdgeJet.point_eq_cellSide layout bank cell side jet native tag.start inside.1 inside.2,
    EdgeJet.tangent_eq_cellSide layout bank cell side jet native tag.start inside.1 inside.2]

/-- Sum the four already cached original directed connections of the given generated cell. -/
@[expose] def cellConnection (samples : PeriodSamples region metric grid clock spatial)
    (bank : Fin bankCount) (cell : (layout.banks bank).Cell) : Rational :=
  (List.ofFn fun side =>
    EdgeSamples.atCorner samples.occurrenceSamples.connections (layout.cellSide bank cell side)).sum

/-- Green's estimate uses this generated cell's observed signed area and four original directed edges.

The shared boundary clock has the same depth as the area mesh, while the
period grid is independent. Its native strip side is identified at the same
physical position and time with the already retained sewn occurrence.
-/
theorem cellGreen_le (samples : PeriodSamples region metric grid clock clock.depth)
    (bank : Fin bankCount) (cell : (layout.banks bank).Cell) {depth : Nat}
    (checked : Prepared ((layout.banks bank).stripAt cell) [] depth)
    (bounds : PeriodGreenBounds checked samples.curvatureExpressions (samples.toPeriodSources.cellChart bank cell)
      (samples.toPeriodSources.cellAdmission bank cell)) :
    Fraction.abs (((samples.areas.get bank).get cell).total + samples.cellConnection bank cell) ≤
      (1 / 2 : Rational) ^ grid.depth * bounds.scale +
        PeriodGreen.directScale checked (samples.toPeriodSources.cellAdmission bank cell)
          (samples.toPeriodSources.cellChart bank cell)
          samples.curvatureExpressions grid * (1 / 2 : Rational) ^ clock.depth := by
  let native := Boundary.ofStrip ((layout.banks bank).stripAt cell)
  have sides : samples.cellConnection bank cell = (List.ofFn fun side => SideCell.taggedReading clock.cells
      ((native.get side).connectionCoefficient samples.connection grid.density)).sum := by
    apply congrArg List.sum
    exact ofFn_congr (fun side => samples.cellSideConnection_eq bank cell side (native.get side))
  rw [sides]
  exact PeriodEulerSamples.uniform_signedArea_add_connection_le checked
    (samples.toPeriodSources.cellAdmission bank cell) (samples.toPeriodSources.cellChart bank cell)
    samples.curvatureExpressions bounds grid clock native ((samples.areas.get bank).get cell)

/-- Bounds for individual signed summands bound their finite sum. -/
private theorem ofFn_abs_sum_le {count : Nat} (term budget : Fin count → Rational)
    (paid : ∀ index, Fraction.abs (term index) ≤ budget index) :
    Fraction.abs (List.ofFn term).sum ≤ (List.ofFn budget).sum := by
  let indices := List.ofFn fun index : Fin count => index
  have summed := sum_sub_le term (fun _ => 0) budget indices (by
    intro index _
    rw [show term index - 0 = term index by ring1]
    exact paid index)
  rw [sum_zero indices, show (indices.map term).sum - 0 = (indices.map term).sum by ring1] at summed
  unfold indices at summed
  rw [map_ofFn, map_ofFn] at summed
  exact summed

/-- Finite rational sums over the original indices distribute over addition. -/
private theorem ofFn_sum_add {count : Nat} (first last : Fin count → Rational) :
    (List.ofFn fun index => first index + last index).sum = (List.ofFn first).sum + (List.ofFn last).sum := by
  have summed := sum_add first last (List.ofFn fun index : Fin count => index)
  rw [map_ofFn, map_ofFn, map_ofFn] at summed
  exact summed

/-- Fold the proved cell Green bounds and the exact quotients' reversal correction.

The exterior is read from the same stored signed entries as the local cell
boundaries. The additional dyadic term only pays the actual endpoint
correction of their common directed clock.
-/
theorem green_le (samples : PeriodSamples region metric grid clock spatial)
    (payment : (bank : Fin bankCount) → (layout.banks bank).Cell → Rational)
    (localGreen : ∀ bank cell, Fraction.abs (((samples.areas.get bank).get cell).total +
      samples.cellConnection bank cell) ≤ payment bank cell) :
    Fraction.abs (samples.rawCurvature + samples.rawConnection) ≤
      (List.ofFn fun bank => (List.ofFn (payment bank)).sum).sum +
        (1 / 2 : Rational) ^ clock.depth * samples.toPeriodSources.cellSeamMagnitude grid := by
  let cellTotal (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :=
    ((samples.areas.get bank).get cell).total + samples.cellConnection bank cell
  let bankTotal (bank : Fin bankCount) := (List.ofFn (cellTotal bank)).sum
  let clearance (bank : Fin bankCount) := (List.ofFn (payment bank)).sum
  have bounded := ofFn_abs_sum_le bankTotal clearance
    (fun bank => ofFn_abs_sum_le (cellTotal bank) (payment bank) (localGreen bank))
  let allSides := ConnectionSamples.cellSides samples.occurrenceSamples.connections
  have identity : (List.ofFn bankTotal).sum = samples.rawCurvature + allSides := by
    unfold bankTotal
    calc
      _ = (List.ofFn fun bank =>
          (List.ofFn fun cell => ((samples.areas.get bank).get cell).total).sum +
          (List.ofFn (samples.cellConnection bank)).sum).sum := by
        apply congrArg List.sum
        exact ofFn_congr (fun bank => ofFn_sum_add _ _)
      _ = _ := ofFn_sum_add _ _
  rw [identity] at bounded
  have correction := samples.occurrenceSamples.connections.cellSides_sub_exterior_eq prepared region.accepted
  rw [← samples.rawConnection_eq_exterior] at correction
  have error : Fraction.abs (samples.rawConnection - allSides) =
      (1 / 2 : Rational) ^ clock.depth * samples.toPeriodSources.cellSeamMagnitude grid := by
    rw [abs_sub_comm_direct]
    change Fraction.abs (ConnectionSamples.cellSides samples.occurrenceSamples.connections - samples.rawConnection) = _
    rw [correction, abs_mul_direct, abs_of_nonnegative
      (Fraction.Order.Arithmetic.pow_nonneg_direct (by decide +kernel) clock.depth)]
    rfl
  have reassemble : samples.rawCurvature + samples.rawConnection =
      (samples.rawCurvature + allSides) + (samples.rawConnection - allSides) := by ring1
  rw [reassemble]
  exact (abs_add_le_direct _ _).trans (Fraction.Order.Arithmetic.add_le_add_direct bounded error.le)

end PeriodSamples

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
