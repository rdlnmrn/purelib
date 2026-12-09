module

public import Purelib.Curves.Superelliptic.Sheets.Construction
public import Purelib.RootIsolation.Power.Grid.LiftedVertices

/-!
# Curve sheet values at the original indexed grid vertices

Each lifted index reads its original base point and bounded root label.
The same cached frame occurrence supplies the curve coordinate, apartness
and operational equation. Constructing these views repeats no isolation.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.RootIsolation

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {degree : Nat.Positive.RootDegree} {ambient : Box}

/-- Construct a curve sheet coordinate from the same cached power-root occurrence at an original lifted grid index. -/
@[expose] def Curve.gridSheetValue (curve : Curve sheets DegreeShape) (same : degree.value = sheets)
    {grid : ClearGrid curve.polynomial ambient} (frames : Power.Grid.FrameBank grid degree)
    (vertices : Power.Grid.VertexBank grid) (index : Fin (vertices.liftedCount degree)) :
    SheetValue curve (vertices.liftedCoordinate degree index) :=
  let point := vertices.liftedCoordinate degree index
  let member := vertices.liftedCoordinate_onGrid degree index
  let occurrence := frames.vertexOwner vertices index
  SheetValue.ofOccurrence curve point (frames.nonzero point member) same (vertices.liftedSheet degree index) occurrence

/-- The indexed curve coordinate retains the same original bounded sheet label. -/
theorem Curve.gridSheetValue_sheet (curve : Curve sheets DegreeShape) (same : degree.value = sheets)
    {grid : ClearGrid curve.polynomial ambient} (frames : Power.Grid.FrameBank grid degree)
    (vertices : Power.Grid.VertexBank grid) (index : Fin (vertices.liftedCount degree)) :
    (curve.gridSheetValue same frames vertices index).sheet = Fin.cast same (vertices.liftedSheet degree index) := rfl

/-- The indexed curve coordinate is exactly the root program of the same cached original frame occurrence. -/
theorem Curve.gridSheetValue_value (curve : Curve sheets DegreeShape) (same : degree.value = sheets)
    {grid : ClearGrid curve.polynomial ambient} (frames : Power.Grid.FrameBank grid degree)
    (vertices : Power.Grid.VertexBank grid) (index : Fin (vertices.liftedCount degree)) :
    (curve.gridSheetValue same frames vertices index).value =
      (frames.vertexOwner vertices index).value (frames.nonzero (vertices.liftedCoordinate degree index)
        (vertices.liftedCoordinate_onGrid degree index)) := rfl

end Purelib.Curves.Superelliptic
