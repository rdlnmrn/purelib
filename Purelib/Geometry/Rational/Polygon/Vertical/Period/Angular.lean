module

public import Purelib.Geometry.Rational.Polygon.Vertical.Period
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.PeriodBoundary.CalibratedWinding
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Coframe.Scan
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Coframe.Error
public import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Enclosure

/-! # Original per-cell angular bounds and retained calibrated boundary observations -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → DirectionPreparation
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Triangles.Surface
open SquareBoundaryJets (AnglePiece)

variable {loops : List (List (Point Rational))} {region : Region loops} {metric : Field} {metricDepth : Nat}

set_option genInjectivity false in
/-- The exact original square metric's diagonal, derivative and determinant interval bounds. -/
structure AngularCell (sources : PeriodSources region metric metricDepth) (cell : SquareCell region.triangles) where
  /-- The same original physical coefficient and derivative bounds for all its sides. -/
  ceilings : (sources.admission cell).AngularCeilings
  /-- A retained positive determinant interval also containing the Euclidean parameter. -/
  domain : Interval.Bounds
  /-- The interval has a positive lower endpoint. -/
  positive : 0 < domain.lower
  /-- The Euclidean reference parameter is in that same interval. -/
  unit : domain.Contains 1
  /-- Every original point in the actual square image has its determinant in that interval. -/
  covered : ∀ point, region.surface.squareImage cell point → domain.Contains (metric.formAt point).determinant

/-- Derive the original angular bounds from the same retained metric check and actual generated square. -/
def angularCell (sources : PeriodSources region metric metricDepth) (cell : SquareCell region.triangles) :
    AngularCell sources cell :=
  let admitted := sources.admission cell
  let original := region.surface.squareEnclosure cell (region.surface.squareCoordinateFloors cell)
  let ceilings := admitted.angularCeilings original.val original.property
  let bound := admitted.determinantDomain sources.connection original.val original.property
  ⟨ceilings, bound.val, bound.property.1, bound.property.2.1, bound.property.2.2⟩

set_option genInjectivity false in
/-- Cache the original angular bounds for each original generated square. -/
structure AngularBank (sources : PeriodSources region metric metricDepth) where
  /-- All original chart angular floors and ceilings in their original index order. -/
  cells : DependentVector (fun index : Fin (region.triangles.faces.length * 3) =>
    AngularCell sources (squareCellOfCode region.triangles index))
  /-- Each original affine corner's exact native fan scan, evaluated once. -/
  corners : DependentVector (fun slot => Comparison (nativeCornerEdge sources.jets slot) 1)
  /-- Every retained scan is the original link scan under the exact chart endpoint identification. -/
  corner_turn : ∀ slot, (corners.get slot).traversal.turn =
    (sources.winding.fans.exteriorScan sources.windingPaid (by decide +kernel) slot).traversal.turn

namespace AngularBank

variable {sources : PeriodSources region metric metricDepth}

/-- Compute the exact original angular bank in the same order as the original square metric checks. -/
@[noinline] def ofSources (sources : PeriodSources region metric metricDepth) : AngularBank sources :=
  let corner (slot) := nativeCornerScan sources.jets sources.winding sources.windingPaid slot
  ⟨DependentVector.ofFn (fun index => sources.angularCell (squareCellOfCode region.triangles index)),
    DependentVector.ofFn corner, fun slot => by
      rw [DependentVector.ofFn_get]
      exact nativeCornerScan_turn sources.jets sources.winding sources.windingPaid slot⟩

/-- Read the original square's cached angular bounds at its actual square index. -/
def cell (bank : AngularBank sources) (index : SquareCell region.triangles) : AngularCell sources index :=
  squareCellOfCode_code index ▸ bank.cells.get (squareCellCode index)

/-- The signed crossing of each original directed exterior occurrence before metric framing. -/
@[expose] def nativeCrossings (bank : AngularBank sources) : AnglePiece region.triangles → Int
  | .inl _ => 0
  | .inr slot => (bank.corners.get slot).traversal.crossings

end AngularBank

set_option genInjectivity false in
/-- One original exterior observation retains its exact framed source and scan at a common auxiliary grid. -/
structure CalibratedPiece (sources : PeriodSources region metric metricDepth) (bank : AngularBank sources)
    (grid : Quadrature) (piece : AnglePiece region.triangles) where
  /-- The actual original retained rational preparation. -/
  source : (curve : RationalCurve) × DirectionPreparation curve 0 1
  /-- The preparation is the actual one used by the original geometric word. -/
  source_eq : source = sources.jets.calibratedSource metric grid piece
  /-- The scan uses the exact retained source, with real finite clearance and signed branches. -/
  scan : Comparison source.2.edge 1
  /-- Its same exact signed crossing equals the cached original native count. -/
  crossings_eq : scan.traversal.crossings = bank.nativeCrossings piece

namespace CalibratedPiece

variable {sources : PeriodSources region metric metricDepth} {grid : Quadrature}
variable {bank : AngularBank sources} {piece : AnglePiece region.triangles}

/-- Read an actual cached scan under the exact original occurrence expression. -/
@[expose] def originalScan (saved : CalibratedPiece sources bank grid piece) :
    Comparison (sources.jets.calibratedSource metric grid piece).2.edge 1 :=
  saved.scan.cast (congrArg (fun entry => entry.2.edge) saved.source_eq)

/-- The exact source transport preserves the cached finite signed count. -/
theorem originalScan_crossings (saved : CalibratedPiece sources bank grid piece) :
    saved.originalScan.traversal.crossings = bank.nativeCrossings piece := by
  unfold originalScan
  rw [Comparison.cast_crossings]
  exact saved.crossings_eq

end CalibratedPiece

/-- Prepare the original chosen metric frame and original direction scan of one exterior occurrence. -/
@[noinline] def calibratedPiece (sources : PeriodSources region metric metricDepth) (bank : AngularBank sources)
    (grid : Quadrature) (piece : AnglePiece region.triangles) : CalibratedPiece sources bank grid piece := by
  let prepareSide {side : SquareSide region.triangles} (jets : side.Jets region.surface) :
      (source : (curve : RationalCurve) × DirectionPreparation curve 0 1) ×
        {scan : Comparison source.2.edge 1 // scan.traversal.crossings = 0} :=
    let data := bank.cell side.1
    let image := jets.coframe metric grid
    let scan := jets.calibratedScan data.ceilings grid image data.domain data.positive data.unit data.covered
    ⟨⟨_, image.direction⟩, scan, jets.calibratedCrossings_zero sources.connection (sources.admission side.1)
      data.ceilings grid data.domain data.positive data.unit data.covered scan⟩
  cases piece with
  | inl tagged =>
      obtain ⟨slot, heading⟩ := tagged
      cases heading
      · let pair := prepareSide (sources.jets.first.get slot)
        exact ⟨pair.1, rfl, pair.2.val, pair.2.property⟩
      · let pair := prepareSide (sources.jets.last.get slot)
        exact ⟨pair.1, rfl, pair.2.val, pair.2.property⟩
  | inr slot =>
      let form := metric.formAt (sources.jets.cornerPoint slot)
      let first := sources.jets.incomingRay slot
      let last := sources.jets.outgoingRay slot
      let positive := (cornerAdmitted sources.jets sources.admission slot).2
      let native := bank.corners.get slot
      let curve := form.calibratedCornerSource grid first last
      let scan := form.calibratedCornerScan grid first last positive native
      exact ⟨⟨_, curve⟩, rfl, scan,
        form.calibratedCorner_crossings_eq grid first last positive native scan⟩

end Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources

end
