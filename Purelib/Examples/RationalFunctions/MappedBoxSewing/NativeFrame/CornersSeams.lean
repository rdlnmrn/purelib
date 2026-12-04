module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersCore

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Algebra.Quadratic.Pair.Parameter
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Corners
open Purelib.Geometry.Rational.Plane.Turn
open Jacobian.Boundary.PhysicalSources
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
namespace Seams

open Purelib.Topology.Surface.Triangulation

open Purelib.Geometry.Rational

open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Traces.Sources.Chords
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Read the same physical west endpoint of the original corner-one Jacobian ray pair. -/
private def westPoint : Point Rational :=
  let actual := (PhysicalSources.Affine.endpoints.get 1).2
  ⟨actual.re, actual.im⟩

/-- The actual retained corner endpoint gives the full west tangent at its true source vertex. -/
private theorem west_point : westPoint = (⟨0, -2⟩ : Point Rational) :=
  congrArg (fun actual : Canonical × Canonical => (⟨actual.2.re, actual.2.im⟩ : Point Rational))
    (PhysicalSources.Normalized.corner_points 1)

/-- Retain only the missing inverse of the same genuine base frame's original matrix cache. -/
private def inverse : Matrix2.Invertible Rational := (frames.get 0).map.inverse

/-- Express that actual physical west tangent in the same retained original base-frame coordinates once. -/
private def west : Point Rational := Point.Vector.transform inverse.matrix westPoint

/-- Its actual physical endpoint is nonzero by the original finite coordinate readback. -/
private theorem west_point_nonzero : westPoint ≠ (⟨0, 0⟩ : Point Rational) := by
  rewrite [west_point]
  decide

/-- Genuine base-frame invertibility retains nonzero evidence for the same derived source vector. -/
private theorem west_nonzero : west ≠ (⟨0, 0⟩ : Point Rational) :=
  Point.Vector.transform_nonzero inverse westPoint west_point_nonzero

/-- The actual cached frame inverse gives the entire physical west vector, not the base source-west ray. -/
private theorem west_image : Point.Vector.transform baseMatrix west = westPoint := by
  have actual := Point.Vector.transform_after_inverse (frames.get 0).map westPoint
  change Point.Vector.transform (frames.get 0).map.matrix west = westPoint at actual
  exact (congrArg (fun matrix : Matrix2 Rational => Point.Vector.transform matrix west) (frame_matrix 0)).symm.trans
    actual

/-- Retain the actual inverse seam-map image of that same derived source vector once. -/
public def before : Point Rational :=
  Point.Vector.transform (Crossings.bank.map BoundaryWord.seamCell true).matrix west

/-- The original seam inverse retains the actual nonzero source-vector evidence. -/
public theorem before_nonzero : before ≠ (⟨0, 0⟩ : Point Rational) :=
  Point.Vector.transform_nonzero (Crossings.bank.map BoundaryWord.seamCell true) west west_nonzero

/-- The genuine coordinate-map readback preserves this physical vector without trivializing its face phase. -/
private theorem before_image : Point.Vector.transform baseMatrix before = westPoint := by
  have matrix := congrArg Matrix2.Invertible.matrix (Crossings.selected_identity BoundaryWord.seamCell true)
  change (Crossings.bank.map BoundaryWord.seamCell true).matrix = Matrix2.identity at matrix
  have actual := (congrArg (fun matrix : Matrix2 Rational => Point.Vector.transform matrix west) matrix).trans
    (Point.Vector.transform_identity west)
  exact (congrArg (Point.Vector.transform baseMatrix) actual).trans west_image

/-- Retain the actual target-face ray at the true inverse seam image of the moving physical west tangent. -/
@[expose]
public def start : Direction (1 : Rational) := Seam.cellRay common BoundaryWord.seamCell false before before_nonzero

/-- Realize only the missing west-shifted original arc on its same retained full phase and step bank. -/
@[expose] public def forward : CoordinateRealization common.positive id start
    (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).entries :=
  (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).realize start

/-- Compute only the missing true reversal of that same independently scanned west-shifted chain. -/
@[expose] public def backwards : CoordinateRealization.Reversed forward := forward.chain.reverse

/-- Original arc and inverse-map geometry identify the actual west-shifted endpoint. -/
private theorem terminal : forward.terminal = Seam.cellRay common BoundaryWord.seamCell true west west_nonzero :=
  BoundaryWord.arcs.reverse_terminal BoundaryWord.seamCell west west_nonzero forward

/-- True frame coordinates and the original sample point align the shifted ray with the next native side. -/
public theorem native_phase : start = (Scans.scans.get 2).traversal.initial.direction := by
  apply Direction.ext
  have actual := Crossings.ray_coordinates
    (Seam.sourceCorner (surface := Quadrilateral.surface) BoundaryWord.seamCell false).face before before_nonzero
  have sourceFace : (Seam.sourceCorner (surface := Quadrilateral.surface) BoundaryWord.seamCell false).face = 0 :=
    by decide
  rewrite [sourceFace, before_image, west_point, phase_value] at actual
  have old := Endpoints.initial_value 2
  rewrite [Endpoints.point_value] at old
  exact actual.trans ((by decide :
    Direction.normalizedPair ((⟨1, -2⟩ : Pair Rational 1) * ⟨0, -2⟩) =
      Direction.normalizedPair (⟨-4, -2⟩ : Pair Rational 1)).trans old.symm)

/-- A retained Relative terminal sample reads its own original reference-line point and normalization. -/
public theorem relative_terminal_value (side : Fin 4) :
    (Relative.Scans.lineScans.get side).traversal.terminal.direction.value =
      Direction.normalizedPair (Relative.Scans.linePoint side 1) := by
  have defined (time : Rational) : (Relative.Scans.lineCurves.get side).denominatorAt time ≠ 0 := by
    intro zero
    exact (by decide : (1 : Canonical) ≠ 0) ((Relative.Scans.line_denominator side time).symm.trans zero)
  let sample := (Relative.Scans.lineScans.get side).traversal.terminal
  have actual := (congrArg Direction.value sample.direction_eq).symm.trans
    ((Relative.Scans.linePreparations.get side).normalized_sample 1 _ sample (defined _))
  have time := congrArg Interval.Bounds.upper (Relative.Scans.line_scan_interval side)
  exact actual.trans ((congrArg (fun time : Rational => Direction.normalizedPair
    ((Relative.Scans.linePreparations.get side).position 1 time)) time).trans
      (congrArg Direction.normalizedPair (Relative.Scans.line_position side 1)))

/-- The true shifted endpoint reuses the old complete south endpoint through its actual normalized point. -/
public theorem terminal_phase : forward.terminal = (Relative.Scans.lineScans.get 3).traversal.terminal.direction := by
  apply Direction.ext
  have actual := Crossings.ray_coordinates
    (Seam.sourceCorner (surface := Quadrilateral.surface) BoundaryWord.seamCell true).face west west_nonzero
  have sourceFace : (Seam.sourceCorner (surface := Quadrilateral.surface) BoundaryWord.seamCell true).face = 1 :=
    by decide
  rewrite [sourceFace, west_image, west_point, phase_value] at actual
  have old := relative_terminal_value 3
  change (Relative.Scans.lineScans.get 3).traversal.terminal.direction.value =
    Direction.normalizedPair (⟨0, -1⟩ : Pair Rational 1) at old
  apply (congrArg Direction.value terminal).trans
  exact actual.trans ((by decide :
    Direction.normalizedPair ((⟨1, 0⟩ : Pair Rational 1) * ⟨0, -2⟩) =
      Direction.normalizedPair (⟨0, -1⟩ : Pair Rational 1)).trans old.symm)

/-- The same original corner-one programme endpoint is the actual shifted reverse arc's initial normalized point. -/
public theorem corner_endpoint :
    Direction.normalizedPair
      (⟨((Corners.curves.get 1).point 1).re, ((Corners.curves.get 1).point 1).im⟩ : Pair Rational 1) =
        forward.terminal.value := by
  have actual := Crossings.ray_coordinates
    (Seam.sourceCorner (surface := Quadrilateral.surface) BoundaryWord.seamCell true).face west west_nonzero
  have sourceFace : (Seam.sourceCorner (surface := Quadrilateral.surface) BoundaryWord.seamCell true).face = 1 :=
    by decide
  rewrite [sourceFace, west_image, west_point, phase_value] at actual
  rewrite [Corners.point_value]
  exact (by decide : Direction.normalizedPair (⟨0, -2⟩ : Pair Rational 1) =
    Direction.normalizedPair ((⟨1, 0⟩ : Pair Rational 1) * ⟨0, -2⟩)).trans
      (actual.symm.trans (congrArg Direction.value terminal).symm)

/-- Every shifted independent forward scan retains the original full arc displacement. -/
public theorem forward_turn : forward.chain.turn =
    (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).displacement :=
  (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).realize_turn start

/-- The actual reverse occurrence retains the same shifted scanner cache and complete endpoints. -/
@[expose] public def reversePath : Refinement common.positive forward.terminal start backwards.targets :=
  .backward forward backwards rfl

/-- Genuine reversal gives the signed displacement of the same original arc without an endpoint-only inference. -/
public theorem reverse_turn : reversePath.turn =
    (BoundaryWord.arcs.forward.get BoundaryWord.seamCell).displacement.inverse :=
  backwards.turn_eq.trans (congrArg Lifted.inverse forward_turn)

/-- Retain the actual complete next-native-side endpoint tuple through the true shifted-ray equality. -/
@[expose] public def middleAnchor : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds start :=
  (Endpoints.initials.get 2).cast native_phase.symm

/-- Retain the old complete south endpoint tuple at the actual reverse-arc input. -/
@[expose] public def firstAnchor : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds forward.terminal :=
  (Relative.Scans.lastAnchor 3).cast terminal_phase.symm

/-- Materialize the missing west-shifted original source and reversed programme observations. -/
public def signedOriginal : RefinementSources.Original true forward := RefinementSources.Original.prepare true forward

/-- Adopt that same genuine reverse source bank with both retained complete endpoint owners. -/
@[expose] public def sources : RefinementSources Anchors.canonical Anchors.canonicalFolds false
    reversePath firstAnchor middleAnchor :=
  RefinementSources.ofBackward forward backwards rfl firstAnchor middleAnchor signedOriginal

/-- Complete the new inverse occurrence reading on the same saved source payload and original canonical banks. -/
@[expose] public def observed : RefinementSources.Observation (canonical := Anchors.canonical)
    (period := Anchors.canonicalFolds) (negative := false) reversePath sources :=
  RefinementSources.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
    Anchors.canonicalHeads Anchors.canonicalHead_original reversePath sources

/-- The genuine new occurrence retains both complete original anchor folds and its own independent scanner integer. -/
@[expose] public def reading := observed.reading

/-- The forward east occurrence adopts the exact original realization and refinement pointer. -/
private def eastPath := BoundaryWord.forwardPath

/-- The forward east occurrence reuses the exact old complete source bank and both original anchors. -/
private def eastSources := BoundaryWord.forwardSources

/-- Every original corner input meets its same native side through the full retained point and sample readbacks. -/
public theorem corner_initial (side : Fin 4) :
    Direction.normalizedPair
      (⟨((Corners.curves.get side).point 0).re, ((Corners.curves.get side).point 0).im⟩ : Pair Rational 1) =
        (Scans.scans.get side).traversal.terminal.direction.value := by
  have actual := Scans.terminal_value side
  change (Scans.scans.get side).traversal.terminal.direction.value = Direction.normalizedPair
    (⟨((Source.curves.get side).point 1).re, ((Source.curves.get side).point 1).im⟩ : Pair Rational 1) at actual
  rewrite [Endpoints.point_value] at actual
  rewrite [Corners.point_value]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals
    apply Eq.trans (b := _) _ actual.symm
    decide

/-- Corners zero and two end in the next side's actual sample in their unchanged original native face. -/
public theorem same_face_terminal (side : Fin 4) (same : side = 0 ∨ side = 2) :
    Direction.normalizedPair
      (⟨((Corners.curves.get side).point 1).re, ((Corners.curves.get side).point 1).im⟩ : Pair Rational 1) =
        (Scans.scans.get (Anchors.Sewing.following.get side)).traversal.initial.direction.value := by
  have actual := Endpoints.initial_value (Anchors.Sewing.following.get side)
  rewrite [Endpoints.point_value] at actual
  rewrite [Corners.point_value]
  rcases same with rfl | rfl
  all_goals
    apply Eq.trans (b := _) _ actual.symm
    decide

/-- The old east-shifted seam starts at the complete phase-scaled corner-three endpoint. -/
public theorem east_corner_endpoint :
    Direction.normalizedPair
      (⟨((Corners.curves.get 3).point 1).re, ((Corners.curves.get 3).point 1).im⟩ : Pair Rational 1) =
        BoundaryWord.middle.value := by
  have matrix := congrArg Matrix2.Invertible.matrix
    (Crossings.selected_identity BoundaryWord.seamCell true)
  change (Crossings.bank.map BoundaryWord.seamCell true).matrix = Matrix2.identity at matrix
  have beforeSame : BoundaryWord.before = BoundaryWord.vector :=
    (congrArg (fun matrix : Matrix2 Rational => Point.Vector.transform matrix BoundaryWord.vector) matrix).trans
      (Point.Vector.transform_identity BoundaryWord.vector)
  have image : Point.Vector.transform baseMatrix BoundaryWord.before = (⟨1, 0⟩ : Point Rational) := by
    rewrite [beforeSame, base_matrix_value]
    rfl
  have actual := Crossings.ray_coordinates
    (Seam.sourceCorner (surface := Quadrilateral.surface) BoundaryWord.seamCell false).face
    BoundaryWord.before BoundaryWord.before_nonzero
  have face : (Seam.sourceCorner (surface := Quadrilateral.surface) BoundaryWord.seamCell false).face = 0 :=
    by decide
  rewrite [face, image, phase_value] at actual
  rewrite [Corners.point_value]
  exact (by decide : Direction.normalizedPair (⟨1, -2⟩ : Pair Rational 1) =
    Direction.normalizedPair ((⟨1, -2⟩ : Pair Rational 1) * ⟨1, 0⟩)).trans actual.symm

/-- The same retained east-forward seam ends at the original side-zero sample and complete initial anchor. -/
public theorem east_terminal : BoundaryWord.forward.terminal = (Scans.scans.get 0).traversal.initial.direction :=
  BoundaryWord.terminal.trans BoundaryWord.initial_phase

/-- The shifted reverse occurrence retains the exact old next-side complete fold. -/
public theorem middle_fold : middleAnchor.fold = (Endpoints.initials.get 2).fold :=
  (Endpoints.initials.get 2).cast_fold native_phase.symm

/-- The shifted reverse input keeps the exact original complete source-frame south endpoint fold. -/
private theorem first_fold : firstAnchor.fold = (Relative.Scans.lastAnchor 3).fold :=
  (Relative.Scans.lastAnchor 3).cast_fold terminal_phase.symm

end Seams

end Jacobian.Boundary.SurfaceReference.NativeFrame.Corners

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
