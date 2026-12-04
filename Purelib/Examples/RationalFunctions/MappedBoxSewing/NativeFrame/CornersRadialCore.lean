module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersCore

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized

public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.RationalFunctions.Curve.Scale
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Data.Gaussian.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Corners.Radial

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Data.Rat (Interval)

open Jacobian.Boundary.PhysicalSources
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared

/-- Retain the original first two endpoint tuples and materialize only the two phase-scaled corner pairs. -/
@[expose] public def endpoints : VectorData (Canonical × Canonical) 4 :=
  .cons (PhysicalSources.Affine.endpoints.get 0) (.cons (PhysicalSources.Affine.endpoints.get 1)
    (.cons (Source.factors.get 0 * (PhysicalSources.Affine.endpoints.get 2).1,
      Source.factors.get 0 * (PhysicalSources.Affine.endpoints.get 2).2)
      (.cons (Source.factors.get 0 * (PhysicalSources.Affine.endpoints.get 3).1,
        Source.factors.get 0 * (PhysicalSources.Affine.endpoints.get 3).2) .nil)))

/-- The exact native endpoint vector follows from the original physical tuples and retained face phase. -/
private theorem endpoints_value (side : Fin 4) : endpoints.get side =
    (VectorData.cons ((⟨1, 0⟩ : Canonical), (⟨0, 4⟩ : Canonical))
      (.cons (⟨-4, 4⟩, ⟨0, -2⟩) (.cons (⟨-4, -2⟩, ⟨-2, -6⟩)
        (.cons (⟨-4, -2⟩, ⟨1, -2⟩) .nil)))).get side := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals dsimp only [endpoints, VectorData.get]
  all_goals rewrite [Normalized.corner_points]
  all_goals try rewrite [Endpoints.factor_value]
  all_goals decide

/-- Finite coefficient identities identify the full scaled curve with its genuine affine endpoints. -/
public theorem curve_original (side : Fin 4) : Corners.curves.get side =
    Line.segment (endpoints.get side).1 (endpoints.get side).2 := by
  rewrite [endpoints_value]
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact (PhysicalSources.Affine.curve_original 0).trans
      (congrArg (fun pair : Canonical × Canonical => Line.segment pair.1 pair.2) (Normalized.corner_points 0))
  · exact (PhysicalSources.Affine.curve_original 1).trans
      (congrArg (fun pair : Canonical × Canonical => Line.segment pair.1 pair.2) (Normalized.corner_points 1))
  · change (PhysicalSources.Affine.curves.get 2).scale (Source.factors.get 0) = _
    rewrite [PhysicalSources.Affine.curve_original, Normalized.corner_points, Endpoints.factor_value]
    rfl
  · change (PhysicalSources.Affine.curves.get 3).scale (Source.factors.get 0) = _
    rewrite [PhysicalSources.Affine.curve_original, Normalized.corner_points, Endpoints.factor_value]
    rfl

/-- Adopt the same entire genuine preparation at its exact original affine-curve index. -/
@[expose] public def prepared (side : Fin 4) : CurvePrepared
    (Line.segment (endpoints.get side).1 (endpoints.get side).2) 0 1 :=
  (Corners.preparations.get side).cast (curve_original side)

/-- Every displayed affine edge is the same complete retained corner preparation's original edge. -/
private theorem edge_original (side : Fin 4) : (prepared side).edge = (Corners.preparations.get side).edge :=
  (Corners.preparations.get side).cast_edge (curve_original side)

/-- Genuine finite endpoint determinants exclude zero on each same affine corner. -/
public theorem noncollinear (side : Fin 4) :
    (endpoints.get side).1.re * (endpoints.get side).2.im -
      (endpoints.get side).1.im * (endpoints.get side).2.re ≠ 0 := by
  rewrite [endpoints_value]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals decide

/-- The first two complete original prepared edges are unchanged by the genuine curve-index adoptions. -/
public theorem old_edge (side : Fin 4) (which : side = 0 ∨ side = 1) :
    (prepared side).edge = PhysicalSources.Affine.edge side := by
  apply (edge_original side).trans
  rcases which with rfl | rfl
  · exact ((Corners.original 0).cast_edge (PhysicalSources.Affine.curve_original 0)).symm
  · exact ((Corners.original 1).cast_edge (PhysicalSources.Affine.curve_original 1)).symm

/-- Scan only the genuinely shifted second-face corner, preserving its supplied preparation and scalar readbacks. -/
public def newScan (side : Fin 4) : Comparison (prepared side).edge 1 :=
  Comparison.ofAffine (prepared side).edge (by decide) (endpoints.get side).1 (endpoints.get side).2
    (Line.segment_edge_real _ _ (prepared side)) (Line.segment_edge_imaginary _ _ (prepared side))
    (prepared side).edge_start (prepared side).edge_stop (noncollinear side)

/-- Reuse the two complete old scans and retain only the missing shifted scans in their original corner order. -/
@[expose] public def scans : DependentVector fun side : Fin 4 => Comparison (prepared side).edge 1 :=
  .cons ((Normalized.corners.get 0).cast (old_edge 0 (.inl rfl)).symm)
    (.cons ((Normalized.corners.get 1).cast (old_edge 1 (.inr rfl)).symm)
      (.cons (newScan 2) (.cons (newScan 3) .nil)))

/-- Each original or shifted comparison retains its genuine same unit interval. -/
public theorem scan_interval (side : Fin 4) : (scans.get side).interval = ⟨0, 1, by decide⟩ :=
  (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(scans.get side).start_eq.trans (prepared side).edge_start,
      (scans.get side).stop_eq.trans (prepared side).edge_stop⟩

/-- Every same actual original programme admits the adopted affine preparation without a derivative reconstruction. -/
public theorem admitted (side : Fin 4) : (PhysicalSources.source true side).program.Admits
    ((prepared side).turningCoefficient 1) :=
  (Corners.admitted side).congr fun time _ _ =>
    CurvePrepared.turningCoefficient_heq (curve_original side) (Corners.preparations.get side) (prepared side)
      ((Corners.preparations.get side).cast_original _).symm 1 time

/-- Read each original or shifted initial sample directly at its same retained raw owner. -/
@[expose] public def initial (side : Fin 4) : Direction (1 : Rational) :=
  if side.val < 2 then (Normalized.corners.get side).traversal.initial.direction
  else (scans.get side).traversal.initial.direction

/-- Read the full original or genuinely shifted displacement without expanding a closed vector of other scans. -/
@[expose] public def turn (side : Fin 4) : Lifted (1 : Rational) :=
  if side.val < 2 then (Normalized.corners.get side).traversal.turn else (scans.get side).traversal.turn

/-- The displayed initial vector is the same actual retained raw sample, including both erased edge transports. -/
public theorem initial_original (side : Fin 4) : initial side = (scans.get side).traversal.initial.direction := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact ((Normalized.corners.get 0).cast_initial_direction (old_edge 0 (.inl rfl)).symm).symm
  · exact ((Normalized.corners.get 1).cast_initial_direction (old_edge 1 (.inr rfl)).symm).symm
  · rfl
  · rfl

/-- Every turn vector entry retains the complete same raw scan displacement. -/
public theorem turn_original (side : Fin 4) : turn side = (scans.get side).traversal.turn := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact ((Normalized.corners.get 0).cast_turn (old_edge 0 (.inl rfl)).symm).symm
  · exact ((Normalized.corners.get 1).cast_turn (old_edge 1 (.inr rfl)).symm).symm
  · rfl
  · rfl

attribute [local irreducible] Normalized.corners Normalized.cornerSegments Normalized.cornerSources

/-- Normalize a missing shifted corner from its raw independent comparison and genuine determinant. -/
@[expose] public def newSegment (side : Fin 4) :
    Segment (scans.get side).traversal.initial.direction (scans.get side).traversal.turn :=
  Segment.ofNoncollinearComparison (scans.get side) (endpoints.get side).1 (endpoints.get side).2
    (Line.segment_edge_real _ _ (prepared side)) (Line.segment_edge_imaginary _ _ (prepared side))
    (prepared side).edge_start (prepared side).edge_stop (noncollinear side)

/-- Retain both complete original normalized segments and only the two missing shifted segment caches. -/
@[expose] public def segments : DependentVector fun side : Fin 4 => Segment (initial side) (turn side) :=
  .cons (Normalized.cornerSegments.get 0) (.cons (Normalized.cornerSegments.get 1)
    (.cons (newSegment 2) (.cons (newSegment 3) .nil)))

/-- The first original normalized segment is retained as the complete same tuple. -/
private theorem segment_zero : segments.get 0 = Normalized.cornerSegments.get 0 := rfl

/-- The second original normalized segment is retained as the complete same tuple. -/
private theorem segment_one : segments.get 1 = Normalized.cornerSegments.get 1 := rfl

/-- The first shifted tuple is the same once-constructed normalized segment. -/
public theorem segment_two : segments.get 2 = newSegment 2 := by rfl

/-- The second shifted tuple is the same once-constructed normalized segment. -/
public theorem segment_three : segments.get 3 = newSegment 3 := by rfl

/-- The exact source family keeps the same original normalized segment as a compact dependent index. -/
@[expose] public def Source (side : Fin 4) := Segment.Sources (segments.get side)

/-- Adopt the first complete original radial source through its exact retained segment equation. -/
public def sourceZero : Source 0 := by
  dsimp only [Source]
  rewrite [segment_zero]
  exact Normalized.cornerSources.get 0

/-- Adopt the second complete original radial source through its exact retained segment equation. -/
public def sourceOne : Source 1 := by
  dsimp only [Source]
  rewrite [segment_one]
  exact Normalized.cornerSources.get 1

/-- Preserve the old two full radial banks and materialize only the two missing shifted banks. -/
@[expose] public def sources : DependentVector Source :=
  .cons sourceZero (.cons sourceOne
    (.cons (Segment.sources (segments.get 2)) (.cons (Segment.sources (segments.get 3)) .nil)))

/-- Every normalized product keeps the exact actual retained raw terminal ray. -/
public theorem product_original (side : Fin 4) : (segments.get side).product =
    (scans.get side).traversal.terminal.direction := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · rewrite [segment_zero]
    exact (Normalized.corner_product 0).trans
      ((Normalized.corners.get 0).cast_terminal_direction (old_edge 0 (.inl rfl)).symm).symm
  · rewrite [segment_one]
    exact (Normalized.corner_product 1).trans
      ((Normalized.corners.get 1).cast_terminal_direction (old_edge 1 (.inr rfl)).symm).symm
  · rewrite [segment_two]
    exact Segment.ofNoncollinearComparison_product (scans.get 2) _ _
      (Line.segment_edge_real _ _ (prepared 2)) (Line.segment_edge_imaginary _ _ (prepared 2))
      (prepared 2).edge_start (prepared 2).edge_stop (noncollinear 2)
  · rewrite [segment_three]
    exact Segment.ofNoncollinearComparison_product (scans.get 3) _ _
      (Line.segment_edge_real _ _ (prepared 3)) (Line.segment_edge_imaginary _ _ (prepared 3))
      (prepared 3).edge_start (prepared 3).edge_stop (noncollinear 3)

end Jacobian.Boundary.SurfaceReference.NativeFrame.Corners.Radial

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
