module

public import Purelib.Geometry.Rational.Polygon.Vertical.Period.Angular
public import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Integration.Partition.Interval.Reading

/-! # Uniform angular calibration rates on the original polygon boundary -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources.AngularBank

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (weightedAngularCoefficient weightedAngularCoefficient_scale)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame (nativeAngularMagnitude)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (PeriodFrame)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Triangles.Surface
open SquareBoundaryJets (AnglePiece angleWord)

variable {loops : List (List (Point Rational))} {region : Region loops} {metric : Field} {metricDepth : Nat}
variable {sources : PeriodSources region metric metricDepth}

/-- The stage-independent comparison budget of one original half-side. -/
private def halfRate (bank : AngularBank sources) (side : SquareSide region.triangles) : Rational :=
  let data := bank.cell side.1
  let admitted := sources.admission side.1
  let bound := SquareSide.Jets.directionMagnitude region.surface side
  let speed := 2 * ((9 * bound) * data.ceilings.determinantDerivative)
  let angular := nativeAngularMagnitude data.ceilings.row data.ceilings.derivative data.ceilings.determinantDerivative
    (9 * bound) (108 * bound) (side.tangentFloor region.surface) admitted.firstLower admitted.determinantLower
    data.ceilings.trace
  PeriodFrame.sideComparisonBudget data.domain speed angular

/-- The exact original incoming half-side identifies the square owning the true corner. -/
private def incomingSide (region : Region loops) (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
    SquareSide region.triangles :=
  SquareSide.lastHalf (region.surface.exteriorCorner slot)

/-- Each original occurrence has a rational calibration rate uniform over the auxiliary grid. -/
def pieceRate (bank : AngularBank sources) : AnglePiece region.triangles → Rational
  | .inl (slot, false) => bank.halfRate (SquareSide.firstHalf (region.surface.exteriorCorner slot))
  | .inl (slot, true) => bank.halfRate (incomingSide region slot)
  | .inr slot =>
    let point := sources.jets.cornerPoint slot
    let data := bank.cell (incomingSide region slot).1
    let form := metric.formAt point
    form.cornerComparisonBudget (sources.jets.incomingRay slot) (sources.jets.outgoingRay slot)
      (bank.corners.get slot) data.domain

/-- The original half-side's normalized tagged angular read fits its uniform rate on every grid. -/
private theorem half_tagged_le (bank : AngularBank sources) {side : SquareSide region.triangles}
    (half : side.Jets region.surface) (grid clock : Quadrature) :
    let read := fun time => ((half.coframe metric grid).direction.turningCoefficient 1 time).re
    let original := weightedAngularCoefficient half.first half.second sources.connection grid.density
    Fraction.abs (Cell.taggedReading clock.cells read - Cell.taggedReading clock.cells original / grid.read 1) ≤
      (1 / 2 : Rational) ^ grid.depth * bank.halfRate side := by
  let data := bank.cell side.1
  let original := weightedAngularCoefficient half.first half.second sources.connection grid.density
  let normalized := weightedAngularCoefficient half.first half.second sources.connection
    (fun value => grid.density value / grid.read 1)
  have compare : Cell.taggedReading clock.cells normalized =
      Cell.taggedReading clock.cells original / grid.read 1 := by
    rw [← Cell.taggedReading_div]
    apply Cell.taggedReading_congr
    intro cell _
    exact weightedAngularCoefficient_scale half.first half.second sources.connection grid.density
      (grid.read 1)⁻¹ cell.start
  have paid := half.calibrated_tagged_error_le sources.connection (sources.admission side.1) data.ceilings
    grid clock data.domain data.positive data.unit data.covered
  dsimp only at paid
  rw [compare] at paid
  exact paid

/-- The actual calibrated and native tag readings of every original angular occurrence have the certified rate. -/
theorem piece_tagged_le (bank : AngularBank sources) (grid clock : Quadrature)
    (piece : AnglePiece region.triangles) :
    let read := fun time => ((sources.jets.calibratedSource metric grid piece).2.turningCoefficient 1 time).re
    let original := sources.jets.nativeAngleCoefficient sources.connection grid piece
    Fraction.abs (Cell.taggedReading clock.cells read - Cell.taggedReading clock.cells original / grid.read 1) ≤
      (1 / 2 : Rational) ^ grid.depth * bank.pieceRate piece := by
  cases piece with
  | inl tagged =>
    obtain ⟨slot, firstOrLast⟩ := tagged
    cases firstOrLast
    · exact bank.half_tagged_le (sources.jets.first.get slot) grid clock
    · exact bank.half_tagged_le (sources.jets.last.get slot) grid clock
  | inr slot =>
    let side := incomingSide region slot
    let data := bank.cell side.1
    let point := sources.jets.cornerPoint slot
    let form := metric.formAt point
    let first := sources.jets.incomingRay slot
    let last := sources.jets.outgoingRay slot
    let native := bank.corners.get slot
    let half := sources.jets.last.get slot
    have image : region.surface.squareImage side.1 point := by
      have actual := half.position_mem 1 (by decide +kernel) (by decide +kernel)
      change region.surface.squareImage side.1 ((side.positionMap region.surface).eval ⟨1, 0⟩) at actual
      rw [side.positionMap_eval region.surface half 1 (by decide +kernel) (by decide +kernel)] at actual
      exact actual
    exact form.calibratedCorner_tagged_error_le grid clock first last
      (cornerAdmitted sources.jets sources.admission slot).2 native data.domain data.positive data.unit
      (data.covered point image)

/-- Sum the certified rates over the same original finite exterior order. -/
def totalRate (bank : AngularBank sources) : Rational :=
  ((angleWord region.surface).map bank.pieceRate).sum

/-- All stages above this explicit rational search depth pay the original requested angular radius. -/
def errorDepth (bank : AngularBank sources) (radius : Rational) : Nat :=
  Plane.Metric.Turning.Period.Budget.halfDepth bank.totalRate radius

/-- The total original angular error fits the radius at every later period grid. -/
private theorem rate_paid (bank : AngularBank sources) (radius : Rational)
    (positive : 0 < radius) {grid : Quadrature} (later : bank.errorDepth radius ≤ grid.depth) :
    bank.totalRate * (1 / 2 : Rational) ^ grid.depth ≤ radius :=
  Plane.Metric.Turning.Period.Budget.halfDepth_paid bank.totalRate radius positive later

/-- The actual calibrated exterior total stays within the paid radius of the original normalized angle. -/
theorem tagged_paid (bank : AngularBank sources) (grid clock : Quadrature) (radius : Rational)
    (positive : 0 < radius) (later : bank.errorDepth radius ≤ grid.depth) :
    let word := angleWord region.surface
    let read := fun piece => Cell.taggedReading clock.cells
      (fun time => ((sources.jets.calibratedSource metric grid piece).2.turningCoefficient 1 time).re)
    let actual := sources.jets.smooth sources.connection grid clock -
      sources.jets.readConnection sources.connection grid clock + sources.jets.corners metric grid clock
    Fraction.abs ((word.map read).sum - actual / grid.read 1) ≤ radius := by
  let word := angleWord region.surface
  let read := fun piece => Cell.taggedReading clock.cells
    (fun time => ((sources.jets.calibratedSource metric grid piece).2.turningCoefficient 1 time).re)
  let native := fun piece => Cell.taggedReading clock.cells
    (sources.jets.nativeAngleCoefficient sources.connection grid piece)
  let step := (1 / 2 : Rational) ^ grid.depth
  have bound := Rat.sum_sub_le read (fun piece => native piece / grid.read 1)
    (fun piece => step * bank.pieceRate piece) word (fun piece _ => bank.piece_tagged_le grid clock piece)
  have nativeEq : (word.map fun piece => native piece / grid.read 1).sum =
      (sources.jets.smooth sources.connection grid clock -
        sources.jets.readConnection sources.connection grid clock + sources.jets.corners metric grid clock) /
        grid.read 1 := by
    change (word.map fun piece => native piece * (grid.read 1)⁻¹).sum =
      (sources.jets.smooth sources.connection grid clock - sources.jets.readConnection sources.connection grid clock +
        sources.jets.corners metric grid clock) * (grid.read 1)⁻¹
    rw [Rat.Linear.sum_mul_right]
    exact congrArg (· * (grid.read 1)⁻¹) (sources.jets.nativeAngleReading_eq sources.connection grid clock)
  have rateEq : (word.map fun piece => step * bank.pieceRate piece).sum = bank.totalRate * step := by
    rw [Rat.Linear.sum_congr _ (fun piece => bank.pieceRate piece * step) _ (fun _ _ => Fraction.Field.mul_comm _ _),
      Rat.Linear.sum_mul_right]
    rfl
  rw [nativeEq, rateEq] at bound
  exact bound.trans (bank.rate_paid radius positive later)

end Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources.AngularBank

end
