module

import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Topology.Polygon.Stokes
public import Purelib.Integration.Polynomial.Rectangle.ClippedPerimeterEntries
import Purelib.Integration.Polynomial.Rectangle.StitchedSideAreas

open Purelib.Integration.InverseModel
open Purelib.Integration.Readings

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Geometry.Rectangle.Partition

@[expose] public section

/-! Transport a retained perimeter across an exact mesh equality. Its cached
areas and endpoint readings are preserved without evaluating them again. -/
namespace Purelib.Integration.Polynomial.Rectangle.ClippedPerimeterTransport

open Purelib.Integration.Polynomial.Rectangle.ClippedPerimeterEntries.Perimeter
variable {columns rows : Nat} {geometry : RectangularInverseModels.Geometry columns rows}
  {cuts : RectangularSegmentSplitting.GridCuts geometry} {box :
  InverseRootPolynomial.Box}
  {first last : RectangularObservationMesh.ObservationMesh cuts box}
  {values : Fin (columns + 1) → Fin (rows + 1) → InverseRootPolynomial.Gaussian →
    Purelib.Topology.Polygon.Stokes.PrimitivePoint}
  {assembly : RectangularObservationAssembly.ObservationMesh.ClippedAssembly first values}

/-- Transport a retained stitched perimeter along equality of its original mesh owner.

The operation uses equality elimination, retaining the same assembly data under the transported index. -/
def cast (equal : first = last) (perimeter : RectangularObservationAssembly.ObservationMesh.ClippedAssembly.Perimeter
  assembly) : RectangularObservationAssembly.ObservationMesh.ClippedAssembly.Perimeter (equal ▸ assembly) := by
  cases equal
  exact perimeter

open Purelib.Integration.Polynomial.Rectangle in
/-- Transporting the perimeter preserves all four exact side entries. -/
theorem cast_entries (equal : first = last) (perimeter :
  RectangularObservationAssembly.ObservationMesh.ClippedAssembly.Perimeter assembly) :
    ClippedPerimeterEntries.Perimeter.bottomEntry (ClippedPerimeterTransport.cast equal perimeter) =
      ClippedPerimeterEntries.Perimeter.bottomEntry perimeter ∧
    ClippedPerimeterEntries.Perimeter.rightEntry (ClippedPerimeterTransport.cast equal perimeter) =
      ClippedPerimeterEntries.Perimeter.rightEntry perimeter ∧
    ClippedPerimeterEntries.Perimeter.topEntry (ClippedPerimeterTransport.cast equal perimeter) =
      ClippedPerimeterEntries.Perimeter.topEntry perimeter ∧
    ClippedPerimeterEntries.Perimeter.leftEntry (ClippedPerimeterTransport.cast equal perimeter) =
      ClippedPerimeterEntries.Perimeter.leftEntry perimeter := by
  cases equal
  exact ⟨rfl, rfl, rfl, rfl⟩

end Purelib.Integration.Polynomial.Rectangle.ClippedPerimeterTransport
