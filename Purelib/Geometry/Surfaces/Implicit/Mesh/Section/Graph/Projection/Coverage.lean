module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Projection
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualSourceComplement
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Uniform
import Purelib.Data.Fin.Cases

/-! # Original mesh face assignments and graph boundary strips -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Graph.Patch.Boundary (Subedge)
open Graph.Patch.Boundary.Subedge (Arrangement)

variable {box : Box} {sourceInput targetInput : SectionInput box} {equation : Sparse Rational 3}
  {source : Prepared sourceInput equation} {target : Prepared targetInput equation}

namespace FaceCorners

variable {face : Fin source.flat.faceCount} {depth : Nat} {ambient : Box} {normal : Fin 3}

/-- The original retained global face corner in the supplied graph's parameter plane. -/
@[expose] public def parameter (saved : FaceCorners source face depth) (chart : Graph.Patch equation ambient normal)
    (slot : Fin 3) : Point Rational :=
  chart.project (saved.get slot).point

/-- The exact signed double area of the original retained face in the supplied projection. -/
public def doubleArea (saved : FaceCorners source face depth) (chart : Graph.Patch equation ambient normal) :
    Rational :=
  Determinant.positionDeterminant (Vector.displacement (saved.parameter chart 0) (saved.parameter chart 1))
    (Vector.displacement (saved.parameter chart 0) (saved.parameter chart 2))

set_option genInjectivity false in
/-- A projection into one supplied chart keeps its actual corner obstruction or directed triangle. -/
public inductive TriangleOutcome (saved : FaceCorners source face depth)
    (chart : Graph.Patch equation ambient normal) where
  /-- The same original corner was outside this graph's ambient box. -/
  | outside (corner : Fin 3) (failed : ¬ ambient.Contains (saved.get corner).point)
  /-- The original ordered projection has no positive double area. -/
  | orientation (failed : ¬ 0 < saved.doubleArea chart)
  /-- The retained directed triangle uses the original oriented parameters in all three slots. -/
  | admitted (triangle : Triangle)
      (read : ∀ slot, triangle.vertex slot = saved.parameter chart slot)
      (vertices : ∀ slot, chart.Contains (triangle.vertex slot))

/-- Test the original three corners and orientation in the supplied graph's displayed parameter plane. -/
public def inspectTriangle (saved : FaceCorners source face depth) (chart : Graph.Patch equation ambient normal) :
    saved.TriangleOutcome chart :=
  match saved.inspectChart ambient with
  | .invalid slot failed => .outside slot failed
  | .valid inside =>
    if positive : 0 < saved.doubleArea chart then
      let triangle : Triangle := ⟨saved.parameter chart 0, saved.parameter chart 1, saved.parameter chart 2, positive⟩
      have read : ∀ slot, triangle.vertex slot = saved.parameter chart slot := by
        intro slot
        rcases Purelib.Data.Fin.Cases.three slot with rfl | rfl | rfl <;> rfl
      .admitted triangle read (fun slot => (read slot).symm ▸ chart.project_inside (inside slot))
    else .orientation positive

/-- Bound an original directed face edge using the chart's exact original subedge constructor. -/
public def edgeBound (chart : Graph.Patch equation ambient normal) (triangle : Triangle)
    (vertices : ∀ slot, chart.Contains (triangle.vertex slot)) (slot : Fin 3)
    (depth : Nat) (residual : Rational) (nonnegative : 0 ≤ residual) :
    (edge : Subedge chart triangle slot) × edge.Bound (DerivativeRanges.ofEquation equation ambient) residual :=
  let clocks : ClockCell := ⟨0, 1⟩
  let edge := Subedge.prepare chart triangle slot vertices clocks (by decide +kernel) (by decide +kernel) depth depth
  ⟨edge, edge.prepareBound (DerivativeRanges.ofEquation equation ambient) residual nonnegative⟩

end FaceCorners

variable {sourceSize targetSize stripCount : Nat} {sourceDepth targetDepth : Nat}
  {sourceFaces : Fin sourceSize → Fin source.flat.faceCount}
  {targetFaces : Fin targetSize → Fin target.flat.faceCount}
  {firstBox lastBox : Box} {firstAxis lastAxis : Fin 3}
  {first : Graph.Patch equation firstBox firstAxis}
  {triangles : Fin stripCount → Triangle} {sides : Fin stripCount → Fin 3}
  {edges : ∀ strip, Subedge first (triangles strip) (sides strip)}
  {firstRanges : DerivativeRanges equation firstBox} {residual : Rational}

/-- Cut the actual retained original target face rows against the original projected source rows and graph strips.

Each arrangement slot decodes directly to its supplied original global
face index. A failed placement, directed source boundary or strip
completion stays attached to the same original face banks.
-/
public def CornersBank.inspectCoverage
    (left : CornersBank source sourceFaces sourceDepth) (right : CornersBank target targetFaces targetDepth)
    (chart : Graph.Patch equation lastBox lastAxis)
    (bounds : ∀ strip, (edges strip).Bound firstRanges residual) :
    (scans : Arrangement (fun row => (left.get row).project chart) bounds chart
      (fun row => (right.get row).project chart)) × scans.Outcome :=
  let scans := Arrangement.inspect (fun row => (left.get row).project chart) bounds chart
    (fun row => (right.get row).project chart)
  ⟨scans, scans.verify⟩

set_option genInjectivity false in
/-- A chart-consistent original projection preserves either its exact failed corner or the whole coverage attempt. -/
public inductive CornersBank.Alignment
    (left : CornersBank source sourceFaces sourceDepth) (right : CornersBank target targetFaces targetDepth)
    (chart : Graph.Patch equation lastBox lastAxis) (bounds : ∀ strip, (edges strip).Bound firstRanges residual) where
  /-- The actual selected source corner is outside the target chart's original box. -/
  | sourceOutside (face : Fin sourceSize) (slot : Fin 3) (failed : ¬ lastBox.Contains ((left.get face).get slot).point)
  /-- The actual selected target corner is outside the target chart's original box. -/
  | targetOutside (face : Fin targetSize) (slot : Fin 3) (failed : ¬ lastBox.Contains ((right.get face).get slot).point)
  /-- Keep all exact original face and strip tests together with both chart memberships. -/
  | inspected (sourceInside : ∀ face slot, lastBox.Contains ((left.get face).get slot).point)
      (targetInside : ∀ face slot, lastBox.Contains ((right.get face).get slot).point)
      (scans : Arrangement (fun row => (left.get row).project chart) bounds chart
        (fun row => (right.get row).project chart))
      (checked : scans.Outcome)

/-- Check the source and target sample memberships before cutting their actual projected faces in the common chart. -/
public def CornersBank.inspectAlignment
    (left : CornersBank source sourceFaces sourceDepth) (right : CornersBank target targetFaces targetDepth)
    (chart : Graph.Patch equation lastBox lastAxis) (bounds : ∀ strip, (edges strip).Bound firstRanges residual) :
    left.Alignment right chart bounds :=
  match left.inspectChart lastBox with
  | .outside face slot failed => .sourceOutside face slot failed
  | .inside sourceInside =>
    match right.inspectChart lastBox with
    | .outside face slot failed => .targetOutside face slot failed
    | .inside targetInside =>
      let attempted := left.inspectCoverage right chart bounds
      .inspected sourceInside targetInside attempted.1 attempted.2

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
