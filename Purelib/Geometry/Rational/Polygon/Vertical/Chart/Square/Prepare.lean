module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Metric
public import Purelib.Geometry.Plane.Metric.Field.Admission.Inventory
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Enclosure
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric
import Purelib.Geometry.Plane.Metric.Field.Admission.Composition
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Topology.Surface.Triangulation.Corner

/-! # Retained finite original metric checks for generated polygon squares -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane.Metric.Field (Admission)
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.Topology.Surface.Triangulation (Corner)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- Read each square through the same bounded finite code of its original cyclic triangle corner. -/
def squareCellOfCode (triangles : Triangles saved) (index : Fin (triangles.faces.length * 3)) :
    SquareCell triangles :=
  let corner := Corner.ofCode triangles.mesh.triangulation index
  (corner.face, corner.position)

/-- Encode an original square with the original face and cyclic vertex order. -/
def squareCellCode (cell : SquareCell triangles) : Fin (triangles.faces.length * 3) :=
  Corner.code (⟨cell.1, cell.2⟩ : Corner triangles.mesh.triangulation)

/-- Decoding the original square code gives the same original chart index. -/
theorem squareCellOfCode_code (cell : SquareCell triangles) :
    squareCellOfCode triangles (squareCellCode cell) = cell := by
  obtain ⟨face, vertex⟩ := cell
  exact congrArg (fun corner => (corner.face, corner.position))
    (Corner.ofCode_code (⟨face, vertex⟩ : Corner triangles.mesh.triangulation))

/-- The same actual generated affine face presented by its three original physical vertices. -/
private def metricFace (surface : triangles.Surface) (face : Fin triangles.faces.length) : Stellar.Triangle :=
  let points := triangles.faces[face.val]'face.isLt
  have positive : 0 < signedArea points := surface.positive face
  have actual := Eq.mp (congrArg (fun area : Rational => 0 < area) (signedArea_eq points)) positive
  ⟨Chain.point points.first, Chain.point points.second, Chain.point points.third,
    actual⟩

/-- Lift the original physical admission to its own unchanged generated square composition. -/
def squareMetricOfPhysical (surface : triangles.Surface) (cell : SquareCell triangles)
    (metric : Field) (saved : metric.Admission (surface.squareImage cell)) :
    (metric.compose (surface.squareMap cell)).Admission (Admission.BoxDomain Box.unit) := by
  let bounds := surface.squareCoordinateFloors cell
  refine saved.compose (surface.squareMap cell)
    (fun coordinate => bounds.val.get coordinate)
    (fun coordinate => (bounds.property coordinate).1)
    (fun point inside => surface.squareMap_defined cell point inside)
    (fun point inside => ⟨point, inside, rfl⟩) ?_
  intro point inside coordinate
  have bound := (bounds.property coordinate).2 ⟨point.x, point.y⟩ inside
  rwa [vectorOfFn_apply] at bound

/-- Check the exact square first and reuse a certified original physical enclosure when its native test is unresolved.

Only a paid enclosure transports to the native composed coefficients.
The original square keeps its actual exclusion witness or unresolved
depth report when the enclosure cannot certify the complete image.
-/
private def squareMetricWithEnclosure (surface : triangles.Surface) (cell : SquareCell triangles)
    (metric : Field) (depth : Nat) :
    Admission.BoxCheck Box.unit (metric.compose (surface.squareMap cell)) depth :=
  match surface.checkSquareMetric cell metric depth with
  | .certified original => .certified original
  | .invalid witness => .invalid witness
  | .inconclusive pending =>
    let face := surface.metricFace cell.1
    match face.checkMetric metric depth with
    | .certified retained =>
      let physical := face.metricAdmission retained
      let restrict {read : Point Rational → Rational} (floor : Field.FloorOn face.Contains read) :
          Field.FloorOn (surface.squareImage cell) read :=
        ⟨floor.val, floor.property.1, fun point inside => by
          obtain ⟨native, unit, rfl⟩ := inside
          exact floor.property.2 _ (surface.squareImages cell (mem_squareCells _ _) native unit).2⟩
      .certified (surface.squareMetricOfPhysical cell metric
        ⟨restrict physical.xxDenominator, restrict physical.xyDenominator, restrict physical.yyDenominator,
          restrict physical.first, restrict physical.determinant⟩)
    | _ => .inconclusive pending

/-- Inspect the selected original metric on the exact native coordinates of one coded square. -/
def squareMetricCheckAt (surface : triangles.Surface) (metric : Field) (depth : Nat)
    (index : Fin (triangles.faces.length * 3)) :
    Admission.BoxCheck Box.unit (metric.compose (surface.squareMap (squareCellOfCode triangles index)))
      depth :=
  surface.squareMetricWithEnclosure (squareCellOfCode triangles index) metric depth

/-- A finite producer of original metric entries on the generated square coordinates. -/
abbrev SquareMetricTest (surface : triangles.Surface) (metric : Field) (depth : Nat) :=
  (index : Fin (triangles.faces.length * 3)) →
    Admission.BoxCheck Box.unit
      (metric.compose (surface.squareMap (squareCellOfCode triangles index))) depth

/-- The exact metric inventory indexed by its actual retained producer. -/
abbrev SquareMetricInspection (surface : triangles.Surface) (metric : Field) (depth : Nat)
    (producer : surface.SquareMetricTest metric depth := surface.squareMetricCheckAt metric depth) :=
  Admission.BoxInventory (fun _ => Box.unit)
    (fun index => metric.compose (surface.squareMap (squareCellOfCode triangles index))) depth producer

/-- Reuse the original physical cells to prepare the same native square metric inventory.

This producer transports already checked admission. Its rows retain that
producer and the original native composed fields.
-/
def squareMetricOfAdmissions (surface : triangles.Surface) (metric : Field) (depth : Nat)
    (admitted : (cell : SquareCell triangles) → metric.Admission (surface.squareImage cell)) :
    (producer : surface.SquareMetricTest metric depth) ×
      {saved : surface.SquareMetricInspection metric depth producer // saved.Certified} :=
  let native := fun index => surface.squareMetricOfPhysical (squareCellOfCode triangles index) metric
    (admitted (squareCellOfCode triangles index))
  let producer : surface.SquareMetricTest metric depth := fun index => .certified (native index)
  let saved := Admission.CheckInventory.ofChecks producer
  ⟨producer, saved, saved.certified_of_entries native saved.entries_eq⟩

namespace SquareMetricInspection

variable {surface : triangles.Surface} {metric : Field} {depth : Nat}

/-- Read one original certified composed field directly from the retained native check. -/
def nativeAdmission (inspection : SquareMetricInspection surface metric depth) (certified : inspection.Certified)
    (cell : SquareCell triangles) :
    (metric.compose (surface.squareMap cell)).Admission (Admission.BoxDomain Box.unit) := by
  let index := squareCellCode cell
  have original : squareCellOfCode triangles index = cell := squareCellOfCode_code cell
  exact original ▸ inspection.admission certified index

/-- The exact original image receives all five original metric floor values from the same checked native cell. -/
def physicalAdmission (inspection : SquareMetricInspection surface metric depth) (certified : inspection.Certified)
    (cell : SquareCell triangles) : metric.Admission (surface.squareImage cell) :=
  surface.squareAdmission cell metric (inspection.nativeAdmission certified cell)

/-- A reported failure of the checked composed field excludes the original metric at the same original image. -/
theorem originalViolation (index : Fin (triangles.faces.length * 3))
    (witness : Admission.BoxViolation Box.unit
      (metric.compose (surface.squareMap (squareCellOfCode triangles index)))) :
    let cell := squareCellOfCode triangles index
    let physical := (surface.squareMap cell).eval witness.point
    surface.squareImage cell physical ∧ ¬ metric.Admitted physical := by
  let cell := squareCellOfCode triangles index
  have inside : BarycentricSquare.Domain witness.point := witness.inside
  exact ⟨⟨witness.point, inside, rfl⟩, surface.squareMetricViolation cell metric witness⟩

end SquareMetricInspection

/-- Check all original generated polygon cells once at the requested native depth.

Each retained slot reads its same original check. The outcome keeps
actual failure witnesses and every unresolved check at the attempted depth.
-/
def prepareSquareMetric (surface : triangles.Surface) (metric : Field) (depth : Nat) :
    (inspection : SquareMetricInspection surface metric depth) × inspection.Outcome :=
  let inspection := Admission.CheckInventory.ofChecks (surface.squareMetricCheckAt metric depth)
  ⟨inspection, inspection.outcome⟩

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

end
