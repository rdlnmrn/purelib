module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Green.Preparation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Clock
import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Observation
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period

/-! # Combine original sewn exterior winding and cell Green bounds -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.PeriodSources

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Approximation.Rational.Request
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {inside : Point Rational → Prop} {region : Region prepared inside} {metric : Field}
  {sources : PeriodSources layout metric}

/-- The original exterior curve is admitted by the metric check of its owning bank. -/
public theorem edgeAdmitted (sources : PeriodSources layout metric)
    (index : Fin layout.triangulation.boundary.length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    metric.Admitted
      ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩) := by
  let corner := layout.incidence.property.boundaryCorner index
  rw [layout.edgeMap_eval corner time lower upper]
  exact (sources.admission (layout.source corner.face).1).admitted _
    (layout.edgePoint_mem corner time lower upper)

/-- Original exterior jets read the same edge bank used by the Green and signed observations. -/
@[expose] public def exteriorJets (sources : PeriodSources layout metric) (region : Region prepared inside) :
    BoundaryJets prepared region.accepted :=
  sources.occurrences.exterior prepared region.accepted

set_option genInjectivity false in
/-- Calibration of the original exterior, with bounds uniform over the auxiliary period grid.

The integer counts refer to the ordered original components; they agree
with the original independently sewn Euler count. Each period grid gives
scans of the same actual exterior curves and a pointwise angular budget
on the original retained metric and their unit clocks.
-/
public structure ExteriorWinding (sources : PeriodSources layout metric) (region : Region prepared inside) where
  /-- The signed charge of each original exterior component. -/
  charge : (sources.exteriorJets region).boundary.traversal.Component → Int
  /-- The original component charges add to the independently counted Euler characteristic. -/
  euler : (((sources.exteriorJets region).boundary.decomposition.components.map charge).foldl Int.add 0) =
    layout.triangulation.eulerCharacteristic
  /-- The exact original calibrated sources scanned at each auxiliary period grid. -/
  scans : ∀ (grid : QuarterPeriod.Quadrature) item,
    Comparison ((sources.exteriorJets region).calibratedSource metric grid item).2.edge 1
  /-- The moving coframe preserves the charge of each original component. -/
  scanCharge : ∀ (grid : QuarterPeriod.Quadrature)
      (component : (sources.exteriorJets region).boundary.traversal.Component),
    ((((sources.exteriorJets region).calibratedComponentWord component).map
      (fun item => (scans grid item).traversal.crossings)).foldl Int.add 0) = charge component
  /-- The uniform per-occurrence difference rate for the original and calibrated coefficients. -/
  rate : Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length) → Rational
  /-- The same original coefficient comparison holds on every allowed tag of each actual clock. -/
  errors : ∀ (grid : QuarterPeriod.Quadrature) item time, 0 ≤ time → time ≤ 1 →
    let jets := sources.exteriorJets region
    let framed := ((jets.calibratedSource metric grid item).2.turningCoefficient 1 time).re
    Fraction.abs (framed - jets.normalizedAngle sources.connection grid item time) ≤
      (1 / 2 : Rational) ^ grid.depth * rate item

namespace ExteriorWinding

/-- The total difference rate of the original ordered angle occurrences. -/
private def totalRate (winding : ExteriorWinding sources region) : Rational :=
  ((sources.exteriorJets region).angleWord.map winding.rate).sum

/-- All grids above this depth pay the original angle coefficient discrepancies. -/
private def errorDepth (winding : ExteriorWinding sources region) (radius : Rational) : Nat :=
  Plane.Metric.Turning.Period.Budget.halfDepth winding.totalRate radius

/-- The selected period stage bounds the total paid difference of the original clock coefficients. -/
private theorem coefficient_paid (winding : ExteriorWinding sources region)
    (radius : Rational) (positive : 0 < radius) {grid : QuarterPeriod.Quadrature}
    (later : winding.errorDepth radius ≤ grid.depth) :
    winding.totalRate * (1 / 2 : Rational) ^ grid.depth ≤ radius :=
  Plane.Metric.Turning.Period.Budget.halfDepth_paid winding.totalRate radius positive later

/-- The sample objects with the exact same retained sources pay the angular tag discrepancy. -/
private theorem tag_paid (winding : ExteriorWinding sources region) {grid clock : QuarterPeriod.Quadrature}
    (samples : PeriodSamples region metric grid clock clock.depth) (same : samples.toPeriodSources = sources)
    (radius : Rational) (positive : 0 < radius) (later : winding.errorDepth radius ≤ grid.depth) :
    Fraction.abs ((samples.angleWord.map (fun item => Cell.taggedReading clock.cells
      (samples.calibratedAngularCoefficient item))).sum -
      (samples.rawAngular / grid.read 1 + samples.rawCorners / grid.read 1)) ≤ radius := by
  subst sources
  let step := (1 / 2 : Rational) ^ grid.depth
  have paid : ∀ item ∈ samples.angleWord, ∀ cell ∈ clock.cells,
      Fraction.abs (samples.calibratedAngularCoefficient item cell.start -
        samples.nativeAngularCoefficient item cell.start) ≤ step * winding.rate item := by
    intro item _ cell member
    have inside := (clock.contained member).1
    unfold PeriodSamples.calibratedAngularCoefficient PeriodSamples.nativeAngularCoefficient
    rw [samples.jetsCache.eq]
    exact winding.errors grid item cell.start inside.1 inside.2
  have bound := samples.calibratedAngular_tagged_error_le (fun item => step * winding.rate item) paid
  apply bound.trans
  rw [show (samples.angleWord.map fun item => step * winding.rate item).sum =
      (samples.angleWord.map fun item => winding.rate item * step).sum from
        Rat.Linear.sum_congr _ _ _ (fun item _ => Fraction.Field.mul_comm _ _),
    Rat.Linear.sum_mul_right]
  have original : samples.angleWord = (samples.toPeriodSources.exteriorJets region).angleWord :=
    congrArg BoundaryJets.angleWord samples.jetsCache.eq
  rw [original]
  exact winding.coefficient_paid radius positive later

/-- Choose the observation grids from the accuracy request and read the certified original region.

Only the selected grid's framed exterior is prepared. The complete
signed observations use the same original chart and edge-jet tables
as the Green and winding comparisons.
-/
@[noinline] public def read (winding : ExteriorWinding sources region) (green : sources.Green)
    (request : Observation.Request) :
    PaidPeriodReading region metric request := by
  let jets := sources.exteriorJets region
  let radius := Square.pairTarget 4 1 request.targetSq
  have positive : 0 < radius := Square.pairTarget_pos (by decide +kernel) (by decide +kernel) request.positive
  let budget := radius / 4
  have budgetPositive : 0 < budget := Field.div_pos_direct positive (by decide +kernel)
  let canonical := Source.build 1 (by decide +kernel)
  let period := canonical.observePeriod
  let required := jets.exteriorPeriodDepth canonical winding.charge budget
  let periodFloor := max (winding.errorDepth budget) required
  let clock (grid : QuarterPeriod.Quadrature) (later : periodFloor ≤ grid.depth) :=
    BoundaryJets.exteriorClockCutoff (saved := jets) sources.connection sources.edgeAdmitted (winding.scans grid)
      canonical period.1 period.2.property.1 period.2.val period.2.property.2.1 period.2.property.2.2 winding.charge
      (winding.scanCharge grid) budget budgetPositive ((Data.Nat.Order.le_max_right _ _).trans later)
  apply green.readFromWinding region request periodFloor (fun grid later => (clock grid later).val)
  intro grid sampledClock samples later same finer
  have before := winding.tag_paid samples same budget budgetPositive
    ((Data.Nat.Order.le_max_left _ _).trans later)
  have after := (clock grid later).property sampledClock finer
  change Fraction.abs (((jets.angleWord).map (fun item => Cell.taggedReading sampledClock.cells
    (fun time => ((jets.calibratedSource metric grid item).2.turningCoefficient 1 time).re))).sum -
    (((jets.boundary.decomposition.components.map winding.charge).foldl Int.add 0 : Int) : Rational) *
      (4 * grid.read 1)) ≤ budget at after
  rw [winding.euler] at after
  have jetsOriginal : samples.jetsCache.value = jets :=
    samples.jetsCache.eq.trans (congrArg (fun actual => actual.exteriorJets region) same)
  have original : Fraction.abs ((samples.angleWord.map (fun item => Cell.taggedReading sampledClock.cells
      (samples.calibratedAngularCoefficient item))).sum -
      (layout.triangulation.eulerCharacteristic : Rational) * (4 * grid.read 1)) ≤ budget := by
    unfold PeriodSamples.angleWord PeriodSamples.calibratedAngularCoefficient
    rw [jetsOriginal]
    exact after
  refine (samples.winding_error_le budget budget before original).trans_eq ?_
  calc
    2 * (budget + budget) = budget * 4 := by ring1
    _ = radius := Fraction.Field.div_mul_cancel_of_ne radius 4 (by decide +kernel)

end ExteriorWinding

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.PeriodSources
