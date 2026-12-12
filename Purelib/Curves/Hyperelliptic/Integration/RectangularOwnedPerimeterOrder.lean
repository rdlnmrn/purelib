module

import Purelib.Integration.Path.JoinedTrace
public import Purelib.Curves.Hyperelliptic.Paths.RectangularOwnedPerimeterTraces
import Purelib.Curves.Hyperelliptic.Integration.RectangularCenteredPerimeter
import Purelib.Curves.Hyperelliptic.Paths.RectangularHorizontalTraceLengths
import Purelib.Curves.Hyperelliptic.Paths.RectangularVerticalTraceLengths
public import Purelib.Integration.Path.TraceLengths
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh

public section

/-! Owned perimeter traces preserve the forward ordering and exact physical
endpoints of the original dyadic traces. -/
namespace Purelib.Curves.Hyperelliptic.Integration.RectangularOwnedPerimeterOrder
open Purelib.Approximation.InverseRootPolynomial (Box Gaussian)
open Purelib.Integration.Path.JoinedTrace (VertexTrace)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
open Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces (PerimeterTraces)
open Purelib.Curves.Hyperelliptic.Paths.RectangularOwnedPerimeterTraces (bottomOwned topOwned leftOwned rightOwned)
open Purelib.Curves.Hyperelliptic.Integration.RectangularCenteredPerimeter
open Purelib.Integration.Path.TraceLengths.VertexTrace (Ordered ordered_ofIndexed)

variable {columns rows : Nat} {geometry : Geometry columns rows} {cuts : GridCuts geometry} {box : Box}
  {mesh : ObservationMesh cuts box}

open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The retained bottom perimeter vertices are ordered by their original real coordinates. -/
theorem bottomOwned_ordered (traces : PerimeterTraces mesh) :
    TraceLengths.VertexTrace.Ordered (bottomOwned traces) (fun owner => owner.point.re) := by
  apply TraceLengths.VertexTrace.ordered_ofIndexed
  intro edge
  exact TraceLengths.VertexTrace.ordered_indexed traces.bottom.vertices (fun vertex => (traces.bottom.point vertex).re)
    (RectangularHorizontalTraceLengths.ordered traces.bottom) edge

open Purelib.Curves.Hyperelliptic.Integration in
/-- The first retained bottom vertex is the original lower-left box corner. -/
theorem bottomOwned_first_point (traces : PerimeterTraces mesh) :
    (bottomOwned traces).first.point = ⟨box.xLower, box.yLower⟩ :=
  RectangularCenteredPerimeter.bottom_first_point traces

open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Integration in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The last retained bottom vertex is the original lower-right box corner. -/
theorem bottomOwned_last_point (traces : PerimeterTraces mesh) :
    (bottomOwned traces).last.point = ⟨box.xUpper, box.yLower⟩ := by
  rw [RectangularOwnedPerimeterTraces.bottomOwned, JoinedTrace.VertexTrace.ofIndexed_last]
  exact RectangularCenteredPerimeter.bottom_last_point traces

open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The retained top perimeter vertices are ordered by their original real coordinates. -/
theorem topOwned_ordered (traces : PerimeterTraces mesh) :
    TraceLengths.VertexTrace.Ordered (topOwned traces) (fun owner => owner.point.re) := by
  apply TraceLengths.VertexTrace.ordered_ofIndexed
  intro edge
  exact TraceLengths.VertexTrace.ordered_indexed traces.top.vertices (fun vertex => (traces.top.point vertex).re)
    (RectangularHorizontalTraceLengths.ordered traces.top) edge

open Purelib.Curves.Hyperelliptic.Integration in
/-- The first retained top vertex is the original upper-left box corner. -/
theorem topOwned_first_point (traces : PerimeterTraces mesh) :
    (topOwned traces).first.point = ⟨box.xLower, box.yUpper⟩ :=
  RectangularCenteredPerimeter.top_first_point traces

open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Integration in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The last retained top vertex is the original upper-right box corner. -/
theorem topOwned_last_point (traces : PerimeterTraces mesh) :
    (topOwned traces).last.point = ⟨box.xUpper, box.yUpper⟩ := by
  rw [RectangularOwnedPerimeterTraces.topOwned, JoinedTrace.VertexTrace.ofIndexed_last]
  exact RectangularCenteredPerimeter.top_last_point traces

open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The retained left perimeter vertices are ordered by their original imaginary coordinates. -/
theorem leftOwned_ordered (traces : PerimeterTraces mesh) :
    TraceLengths.VertexTrace.Ordered (leftOwned traces) (fun owner => owner.point.im) := by
  apply TraceLengths.VertexTrace.ordered_ofIndexed
  intro edge
  exact TraceLengths.VertexTrace.ordered_indexed traces.left.vertices (fun vertex => (traces.left.point vertex).im)
    (RectangularVerticalTraceLengths.ordered traces.left) edge

open Purelib.Curves.Hyperelliptic.Integration in
/-- The first retained left vertex is the original lower-left box corner. -/
theorem leftOwned_first_point (traces : PerimeterTraces mesh) :
    (leftOwned traces).first.point = ⟨box.xLower, box.yLower⟩ :=
  RectangularCenteredPerimeter.left_first_point traces

open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Integration in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The last retained left vertex is the original upper-left box corner. -/
theorem leftOwned_last_point (traces : PerimeterTraces mesh) :
    (leftOwned traces).last.point = ⟨box.xLower, box.yUpper⟩ := by
  rw [RectangularOwnedPerimeterTraces.leftOwned, JoinedTrace.VertexTrace.ofIndexed_last]
  exact RectangularCenteredPerimeter.left_last_point traces

open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The retained right perimeter vertices are ordered by their original imaginary coordinates. -/
theorem rightOwned_ordered (traces : PerimeterTraces mesh) :
    TraceLengths.VertexTrace.Ordered (rightOwned traces) (fun owner => owner.point.im) := by
  apply TraceLengths.VertexTrace.ordered_ofIndexed
  intro edge
  exact TraceLengths.VertexTrace.ordered_indexed traces.right.vertices (fun vertex => (traces.right.point vertex).im)
    (RectangularVerticalTraceLengths.ordered traces.right) edge

open Purelib.Curves.Hyperelliptic.Integration in
/-- The first retained right vertex is the original lower-right box corner. -/
theorem rightOwned_first_point (traces : PerimeterTraces mesh) :
    (rightOwned traces).first.point = ⟨box.xUpper, box.yLower⟩ :=
  RectangularCenteredPerimeter.right_first_point traces

open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Integration in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The last retained right vertex is the original upper-right box corner. -/
theorem rightOwned_last_point (traces : PerimeterTraces mesh) :
    (rightOwned traces).last.point = ⟨box.xUpper, box.yUpper⟩ := by
  rw [RectangularOwnedPerimeterTraces.rightOwned, JoinedTrace.VertexTrace.ofIndexed_last]
  exact RectangularCenteredPerimeter.right_last_point traces

end Purelib.Curves.Hyperelliptic.Integration.RectangularOwnedPerimeterOrder
