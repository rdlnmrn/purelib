module

import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Corner.Comparison
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison.Exhaustion.Read
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison.Refinement
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison.Truncation
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Exhaustion
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Sewing
import TestPurelib.Geometry.ImplicitTrimSharedCycle
import TestPurelib.Geometry.ImplicitGraphPatch.TrimCycle

namespace TestPurelib.Geometry.ImplicitHeightTrimArcMain

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
open Slab (ExhaustionPlan capDepthRate cornerDepthRate capDepthRate_nonnegative cornerDepthRate_nonnegative)
open Slab.ExhaustionPlan (Budget)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialConnection polynomialMetric polynomialPosition)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- Compare the exact fast geodesic rate to the original induced connection at a true level point. -/
private def intrinsicAgreement (grid : Quadrature) : Bool :=
  let time : Rational := -(2 / 3)
  let original :=
    Connection.Geodesic.weightedTurningCoefficient Arc.velocity Arc.acceleration (polynomialConnection height)
      grid.density time / grid.fullTurnDenominator
  decide (Arc.curve.point time = ⟨2 / 3, 1 / 8⟩ ∧
    (Arc.velocity.tangent time).re = -1 ∧ 0 < (Arc.velocity.tangent time).im ∧
    Arc.coefficient grid time = original ∧ original < 0)

/-- The actual retained arc and its nonrational endpoint span read negative signed geodesic curvature. -/
private def originalReading (grid : Quadrature) (saved : Slab unit 15) : Bool :=
  let omitted := saved.omittedArc grid saved.arcEndpoint ⟨le_rfl, le_rfl⟩ 3
  let allowance : Rational := 144 * saved.lower.interval.width
  decide (saved.readArc grid 4 < 0 ∧ omitted.total < 0 ∧
    Purelib.Data.Rat.Fraction.abs omitted.total ≤ allowance ∧ allowance < 1 / 64)

/-- A midpoint tag of an original finite parameter cell. -/
private def center (cell : Clock) : Rational := (cell.start + cell.finish) / 2

/-- The original signed area reading at tags selected by the actual height inequality. -/
private def maskedArea (grid : Quadrature) : Rational :=
  let cells := Clock.dyadic unit 3
  let source := curvatureSource grid
  (cells.map fun horizontal =>
    (cells.map fun vertical =>
      let point : Canonical := ⟨center horizontal, center vertical⟩
      if fiber point.im point.re ≤ 1 / 2 then
        horizontal.signedLength * vertical.signedLength * source point
      else 0).sum).sum

/-- Read induced geodesic curvature on a straight parameter side in its original direction. -/
private def straight (grid : Quadrature) (connection : Connection.Expressions (polynomialMetric height)
    (Field.Expressions.ofMetric (polynomialMetric height))) (span : Bounds) (point : Rational → Point Rational)
    (velocity : Point Rational) : Rational :=
  Clock.taggedReading (Clock.dyadic span 3) (fun time =>
    let position := point time
    let metric := (polynomialMetric height).formAt position
    grid.density metric.determinant *
      Connection.Geodesic.covariantTurningExpression connection position velocity velocity ⟨0, 0⟩ /
      grid.fullTurnDenominator)

/-- Compare the complete fixed signed numerical observation to the disk Euler value.

The original signed mask, directed sides, and four corner samples share
the original induced metric and period grid. The two bottom traces use
the same inside bracket marker of their nonrational meet.
-/
private def totalAgainstDisk (grid : Quadrature) (saved : Slab unit 15) : Bool :=
  let connection := polynomialConnection height
  let lo := saved.lower.interval.lower
  let firstSpan : Bounds := ⟨0, lo, (show (0 : Rational) ≤ 1 / 2 by decide +kernel).trans saved.refines.1.1⟩
  let topSpan : Bounds := ⟨-(1 / 2), 0, by decide +kernel⟩
  let leftSpan : Bounds := ⟨-1, 0, by decide +kernel⟩
  let bottom := straight grid connection firstSpan (fun time => ⟨time, 0⟩) ⟨1, 0⟩
  let top := straight grid connection topSpan (fun time => ⟨-time, 1⟩) ⟨-1, 0⟩
  let left := straight grid connection leftSpan (fun time => ⟨0, -time⟩) ⟨0, -1⟩
  let corner := fun point first last => ((polynomialMetric height).formAt point).affineCornerReading
    grid grid first last
  let turns := corner ⟨0, 0⟩ ⟨0, -1⟩ bottomRay + saved.bottomCorner grid grid +
    corner ⟨1 / 2, 1⟩ (levelRay ⟨1 / 2, 1⟩) ⟨-1, 0⟩ + corner ⟨0, 1⟩ ⟨-1, 0⟩ ⟨0, -1⟩
  let area := maskedArea grid
  let smooth := bottom + saved.readArc grid 4 + top + left
  let euler := (saved.truncationSlabs.triangulation.eulerCharacteristic : Rational)
  decide (area < 0 ∧ smooth < 0 ∧ 0 < turns ∧
    Purelib.Data.Rat.Fraction.abs (area + smooth + turns - euler) < 1 / 16)

/-- Read a certified interval and its complete original observation after refining both actual clocks.

The later marker genuinely extends the two original sides. The area
portion retains the mesh selected by the original trim cover, and the
bottom corner uses the same later marker as the two added side pieces.
-/
private def combinedPayment : Bool :=
  let first := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 18
  let last := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 21
  let cornerClock := Quadrature.build 3
  let grid := Quadrature.build 3
  let extra : Rational := 6
  let paid := first.gaussBonnetEnclosure cornerClock 1 3 2 1
    (show (0 : Rational) < extra from by decide +kernel)
  let observed := first.gaussBonnetReading last (by decide +kernel) grid cornerClock 1 4 2 extra
  let area := first.maskedAreaObservation grid 1 extra
  let smooth := first.arcReadingEnclosure 3 2
  decide (first.lower.interval.lower < last.lower.interval.lower ∧ area.total < 0 ∧
    (first.maskedAreaCore grid 1 extra) < 0 ∧ smooth.upper < 0 ∧
    smooth.width < 1 ∧ paid.Contains observed ∧
    paid.Contains (first.truncationSlabs.triangulation.eulerCharacteristic : Rational))

/-- A true curved-height point selects its own disk and retracts through the actual original charts.

The original last exterior slot carries the positive temporary cap.
Successive exterior occurrences read their common transported endpoints.
-/
private def truncationTopology : Bool :=
  let point := levelPoint (2 / 3)
  let physical := polynomialPosition height 2 point
  have belongs : Trimmed physical := levelPoint_trimmed (by decide +kernel) (by decide +kernel)
  let selected := Slab.ambientTruncation physical belongs
  let saved := selected.2.val
  let slabs := saved.truncationSlabs
  let cap := saved.truncationCap (1 / 3)
  let lower := Slab.truncationLower point
  let eulerMatches := decide (slabs.triangulation.eulerCharacteristic = 1)
  let exteriorJoins := List.ofFn fun slot : Fin slabs.triangulation.boundary.length =>
    decide (saved.truncationBoundary slot 1 = saved.truncationBoundary (slabs.topology.nextBoundary slot) 0)
  eulerMatches && exteriorJoins.all id &&
    decide (point.x ≤ saved.lower.interval.lower ∧
      Slab.truncationLift lower = point ∧
      saved.truncationBoundary saved.truncationCapSlot (1 / 3) = cap ∧
      cap.x = (bottomMeet.sample selected.1).re ∧
      0 < cap.y ∧ cap.y ≤ 8 * saved.lower.interval.width)

/-- Check the two actual positive cap corners against the same named original bottom on distinct clocks. -/
private def capCornerTransfer : Bool :=
  let first := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 18
  let last := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 21
  let grid := Quadrature.build 3
  let wholeClock := Quadrature.build 6
  let lowerClock := Quadrature.build 5
  let upperClock := Quadrature.build 4
  let x := last.lower.interval.lower
  let actual := last.truncationCap 1
  let reading := last.capCorners grid lowerClock upperClock
  let error := last.capHeightAllowance + Slab.capClockAllowance wholeClock lowerClock upperClock +
    first.bottomCornerError
  let difference := Purelib.Data.Rat.Fraction.abs (reading - first.bottomCorner grid wholeClock)
  let covariant := Connection.Geodesic.covariantTurningExpression (polynomialConnection height)
    (last.truncationCap (1 / 3)) last.capVelocity last.capVelocity ⟨0, 0⟩
  decide (0 < actual.y ∧ actual.x = (bottomMeet.sample 21).re ∧
    0 < Cap.lowerCorner grid lowerClock x ∧ 0 < Cap.upperCorner grid upperClock x actual.y ∧
    covariant = 0 ∧ difference ≤ error ∧ difference < 1 / 8)

/-- The genuine narrower disk discards nonzero original area and pays the combined interval. -/
private def cappedDiskPayment : Bool :=
  let saved := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 2
  let grid := Quadrature.build 1
  let corner := Quadrature.build 3
  let lower := Quadrature.build 4
  let upper := Quadrature.build 5
  let extra : Rational := 2
  let positive : 0 < extra := by decide +kernel
  let ordinaryArea := (saved.maskedAreaObservation grid 1 extra).total
  let actualArea := saved.truncationAreaReading grid 1 extra
  let ordinary := saved.gaussBonnetReading saved (Nat.le_refl _) grid corner 1 4 2 extra
  let actual := saved.cappedGaussBonnetReading grid corner lower upper 1 4 2 extra
  let error := saved.cappedGaussBonnetAllowance grid corner lower upper 1 extra
  let paid := saved.cappedGaussBonnetEnclosure corner lower upper 1 3 1 0 positive
  decide ((1 / 2 : Rational) < saved.lower.interval.lower ∧
    ordinaryArea < actualArea ∧ actualArea < 0 ∧
    -error ≤ actual - ordinary ∧ actual - ordinary ≤ error ∧ paid.Contains actual ∧
    paid.Contains (saved.truncationSlabs.triangulation.eulerCharacteristic : Rational))

/-- The exact sewn disks keep the original arc, actual vertical cap and independent disk Euler count. -/
private def sewnDiskReadback : Bool :=
  let saved := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 2
  if proper : (1 / 2 : Rational) < saved.lower.interval.lower then
    let layout := saved.sewnDiskLayout proper
    let cap := layout.boundaryCurve (saved.sewnDiskCapSlot proper) (1 / 2)
    let arc := layout.boundaryCurve (saved.sewnDiskArcSlot proper) (1 / 2)
    decide (layout.triangulation.eulerCharacteristic = 1 ∧
      cap = ⟨5 / 8, 7 / 50⟩ ∧ arc = ⟨9 / 16, 47 / 81⟩)
  else false

/-- Compare the six original native corners with independently chosen rational clock depths. -/
private def independentCornerClocks : Bool :=
  let saved := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 2
  if proper : (1 / 2 : Rational) < saved.lower.interval.lower then
    let grid := Quadrature.build 1
    let clock := Quadrature.build 2
    let original := Quadrature.build 1
    let lower := Quadrature.build 2
    let upper := Quadrature.build 3
    let jets := Sewing.BoundaryJets.ofPreparation (saved.sewnDiskPreparation proper)
      (saved.sewnDiskRegion proper).accepted
    let exactCorner (index : Fin 6) :=
      Clock.taggedReading clock.cells
        (jets.cornerCoefficient (polynomialMetric height) grid (saved.sewnDiskSlot proper index)) /
          grid.fullTurnDenominator
    let oldCorner := saved.sewnDiskReferenceCorner grid original lower upper
    let allowance := saved.sewnDiskCornerAllowance grid clock original lower upper
    let slots := List.ofFn fun index : Fin 6 => index
    slots.all (fun index => decide (ratAbs (exactCorner index - oldCorner index) ≤ allowance index)) &&
      decide (exactCorner 0 = 0 ∧ oldCorner 0 = 0 ∧ allowance 0 = 0 ∧ 0 < exactCorner 3 ∧ 0 < exactCorner 4 ∧
        (slots.map oldCorner).sum = rationalCorners grid original + saved.capCorners grid lower upper)
  else false

/-- A coarse absolute tolerance keeps the original cap test within its small native budget. -/
private def exhaustionTolerance : Rational := 16 * (capDepthRate + cornerDepthRate + 1024)

/-- The exhaustionTolerance original request has a positive absolute tolerance. -/
private theorem exhaustionTolerance_pos : 0 < exhaustionTolerance := by
  have rates : 0 ≤ capDepthRate + cornerDepthRate :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct capDepthRate_nonnegative cornerDepthRate_nonnegative)
  have past := Arithmetic.add_le_add_right_direct rates 1024
  exact Arithmetic.mul_pos_direct (by decide +kernel)
    ((show (0 : Rational) < 0 + 1024 by decide +kernel).trans_le past)

/-- Use the same original period and quadrature schedule across budget results. -/
private def exhaustionBudget (charts : Nat) : Budget := ⟨6, 6, charts, 1, 2, 0⟩

/-- The exact original plan rejects a zero geometry budget before enumerating any selected clocks. -/
private def scheduleLimited : Bool :=
  let reading := ExhaustionPlan.read 1 (by decide +kernel) { exhaustionBudget 3 with scheduleLimit := 0 }
  match reading.2 with
  | .scheduleLimited _ => decide (0 < reading.1.capDepth)
  | _ => false

/-- The exact original midpoint depth is retained without building its cells when the area budget is exhausted. -/
private def areaLimited : Bool :=
  let limits := { exhaustionBudget 3 with areaLimit := 0 }
  let reading := ExhaustionPlan.read exhaustionTolerance exhaustionTolerance_pos limits
  match reading.2 with
  | .areaLimited _ chosen _ _ => decide (0 < chosen ∧ reading.1.capDepth = 2)
  | _ => false

/-- Insufficient chart depth preserves the original unresolved chart entries. -/
private def chartLimited : Bool :=
  let reading := ExhaustionPlan.read exhaustionTolerance exhaustionTolerance_pos (exhaustionBudget 2)
  match reading.2 with
  | .inspected _ _ _ _ (.chartsUnresolved inspection unresolved _ _) _ _ =>
    decide (0 < unresolved.length ∧ inspection.unresolved = unresolved)
  | _ => false


/-- The original signed trim compares distinct area meshes, periods, side and corner clocks, and later endpoints. -/
private def jointOriginalGrids : Bool :=
  let first := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 2
  let last := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 4
  let firstEnd := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 3
  let lastEnd := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ 5
  let firstGrid := Quadrature.build 1
  let lastGrid := Quadrature.build 2
  let firstCorner := Quadrature.build 2
  let lastCorner := Quadrature.build 1
  let before := first.gaussBonnetReading firstEnd (by decide +kernel) firstGrid firstCorner 0 2 4 2
  let after := last.gaussBonnetReading lastEnd (by decide +kernel) lastGrid lastCorner 1 3 2 1
  let allowance := first.originalEndpointAllowance +
    first.refinementAllowance last firstGrid lastGrid firstCorner lastCorner 0 1 2 3 2 1 +
    last.originalEndpointAllowance
  decide (first.lower.interval.lower < firstEnd.lower.interval.lower ∧
    last.lower.interval.lower < lastEnd.lower.interval.lower ∧
    (first.maskedAreaObservation firstGrid 0 2).samples.length <
      (last.maskedAreaObservation lastGrid 1 1).samples.length ∧
    0 < before ∧ 0 < after ∧ before ≠ after ∧ ratAbs (before - after) ≤ allowance)

end TestPurelib.Geometry.ImplicitHeightTrimArcMain

open TestPurelib.Geometry.ImplicitHeightTrimArcMain in
/-- Run the original height arc, signed comparison and closed trim-cycle checks. -/
public def main : IO Unit := do
  let grid := Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature.build 2
  let saved := Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab.atDepth
    Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.unit ⟨le_rfl, le_rfl⟩ 15
  unless intrinsicAgreement grid do
    throw (IO.userError "The original height-level arc disagrees with its induced geodesic coefficient.")
  unless originalReading grid saved do
    throw (IO.userError "The original height-level arc did not pay its nonrational endpoint uncertainty.")
  unless totalAgainstDisk grid saved do
    throw (IO.userError "The fixed signed height-trim readings did not agree with the disk Euler value.")
  unless combinedPayment do
    throw (IO.userError "The original height-trim contributions did not fit their combined signed enclosure.")
  unless truncationTopology do
    throw (IO.userError "The original height-trim disk lost its retained cap or oriented boundary incidence.")
  unless capCornerTransfer do
    throw (IO.userError "The two actual cap turns failed their original named bottom corner comparison.")
  unless cappedDiskPayment do
    throw (IO.userError "The original truncated area and cap turns failed their shared signed enclosure.")
  unless sewnDiskReadback do
    throw (IO.userError "The sewn disk lost its original directed cap, level arc or Euler count.")
  unless independentCornerClocks do
    throw (IO.userError "The signed sewn corner clocks did not fit their independent rational retagging bounds.")
  unless scheduleLimited && areaLimited && chartLimited do
    throw (IO.userError "The original advancing-cap attempt lost an exact budget obstruction.")
  unless jointOriginalGrids do
    throw (IO.userError "Independently advancing signed trim readings exceeded their joint allowance.")
  TestPurelib.Geometry.ImplicitTrimSharedCycle.run
  unless TestPurelib.Geometry.ImplicitGraphPatch.TrimCycle.checkCurvedTrimGreen do
    throw (IO.userError "The original curved trim did not pay its geometric Euler comparison.")
