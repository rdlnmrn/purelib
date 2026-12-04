module

public import Purelib.Geometry.Surfaces.Triangulation.Face.Radial
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.Ring

/-! # Original straight sides for radial triangle transport -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement transform)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Family (SourceComparison)
open Purelib.Geometry.Plane.Metric.Connection.Scaled.Sources (TransportGeometry CollapsedGeometry)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Topology.Polygon.Stokes (Triangulation OrientedEdge)
open Purelib.Topology.Surface.Triangulation (Corner Incidence Gluing)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Mesh
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)

variable {vertexCount faceCount : Nat} (owner : Triangulation vertexCount faceCount)
  (physical : Fin vertexCount → Point Rational)

/-- Read the same original rational point as a Gaussian coordinate pair. -/
private def gaussian (point : Point Rational) : Canonical := ⟨point.x, point.y⟩

/-- The actual radial cell uses the original face's three sides and its stationary fourth. -/
def straightCells : VectorData (IndexedQuadrilateral vertexCount) faceCount :=
  vectorOfFn fun face => IndexedQuadrilateral.ofTriangle (owner.faces face)

/-- Every stored cell retains its original triangular face index. -/
theorem straightCells_original (face : Fin faceCount) :
    (straightCells owner).get face = IndexedQuadrilateral.ofTriangle (owner.faces face) :=
  vectorOfFn_apply _ _

/-- Cache the four original geometric segments at each exact radial cell-side occurrence. -/
def straightCurves (cells : VectorData (IndexedQuadrilateral vertexCount) faceCount) :
    VectorData (VectorData RationalCurve 4) faceCount :=
  vectorOfFn fun face => vectorOfFn fun side =>
    let edge := (cells.get face).boundaryEdge side
    Line.segment (gaussian (physical edge.start)) (gaussian (physical edge.finish))

/-- Read back the original segment between the same two bounded endpoint indices. -/
theorem straightCurves_original (cells : VectorData (IndexedQuadrilateral vertexCount) faceCount)
    (face : Fin faceCount) (side : Fin 4) :
    let edge := (cells.get face).boundaryEdge side
    ((straightCurves physical cells).get face).get side =
      Line.segment ⟨(physical edge.start).x, (physical edge.start).y⟩
        ⟨(physical edge.finish).x, (physical edge.finish).y⟩ := by
  unfold straightCurves
  rw [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Cache the formal derivative of each true retained straight segment once. -/
def straightDifferentials (curves : VectorData (VectorData RationalCurve 4) faceCount) :
    DependentVector (fun face => DependentVector fun side => ((curves.get face).get side).Differential) :=
  DependentVector.ofFn fun face => DependentVector.ofFn fun side =>
    RationalCurve.Differential.ofCurve ((curves.get face).get side)

/-- Read the same affine source point on the original unit-box side. -/
private def unitSidePoint (side : Fin 4) (time : Rational) : Point Rational :=
  let start := Corners.sideStart Box.unit side
  let finish := Corners.sideFinish Box.unit side
  let point := Purelib.Geometry.Rational.Affine.line start (finish - start) time
  ⟨point.re, point.im⟩

/-- The signed velocity is the original unit-box side displacement. -/
private def unitSideTangent (side : Fin 4) : Point Rational :=
  let velocity := Corners.sideFinish Box.unit side - Corners.sideStart Box.unit side
  ⟨velocity.re, velocity.im⟩

/-- The original affine line reads the scalar interpolation from its two retained endpoints. -/
private theorem line_original (first last : Canonical) (time : Rational) :
    Purelib.Geometry.Rational.Affine.line first (last - first) time =
      ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ := by
  apply Purelib.Data.Gaussian.Basic.ext <;>
    dsimp only [Purelib.Geometry.Rational.Affine.line, Purelib.Data.Gaussian.Cast.Path.ofCoordinate] <;>
    simp only [Canonical.add_re, Canonical.add_im, Canonical.mul_re, Canonical.mul_im,
      Canonical.sub_re, Canonical.sub_im] <;> ring1

/-- The original unit-box source point has its four ordered radial parameter readings. -/
private theorem unitSidePoint_original (side : Fin 4) (time : Rational) :
    unitSidePoint side time =
      if side.val = 0 then ⟨time, 0⟩ else if side.val = 1 then ⟨1, time⟩
      else if side.val = 2 then ⟨1 - time, 1⟩ else ⟨0, 1 - time⟩ := by
  unfold unitSidePoint
  dsimp only
  rw [line_original]
  rcases (by decide : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
    rfl | rfl | rfl | rfl
  · change (⟨(0 : Rational) + time * (1 - 0), (0 : Rational) + time * (0 - 0)⟩ : Point Rational) = ⟨time, 0⟩
    apply Point.ext <;> dsimp only <;> ring1
  · change (⟨(1 : Rational) + time * (1 - 1), (0 : Rational) + time * (1 - 0)⟩ : Point Rational) = ⟨1, time⟩
    apply Point.ext <;> dsimp only <;> ring1
  · change (⟨(1 : Rational) + time * (0 - 1), (1 : Rational) + time * (1 - 1)⟩ : Point Rational) = ⟨1 - time, 1⟩
    apply Point.ext <;> dsimp only <;> ring1
  · change (⟨(0 : Rational) + time * (0 - 0), (1 : Rational) + time * (0 - 1)⟩ : Point Rational) = ⟨0, 1 - time⟩
    apply Point.ext <;> dsimp only <;> ring1

/-- The four ordered radial source velocities are the actual signed unit coordinate directions. -/
private theorem unitSideTangent_original (side : Fin 4) :
    unitSideTangent side =
      if side.val = 0 then ⟨1, 0⟩ else if side.val = 1 then ⟨0, 1⟩
      else if side.val = 2 then ⟨-1, 0⟩ else ⟨0, -1⟩ := by
  rcases (by decide : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
    rfl | rfl | rfl | rfl <;> decide

/-- A true retained rational segment reads its actual affine interpolation and formal displacement. -/
private theorem segment_readings {curve : RationalCurve} (differential : curve.Differential)
    (first last : Point Rational) (original : curve = Line.segment (gaussian first) (gaussian last))
    (time : Rational) :
    curve.point time = gaussian (Affine.affineCombination (1 - time) first time last) ∧
      differential.tangent time = gaussian (displacement first last) := by
  cases original
  constructor
  · rw [Line.segment_point]
    apply Purelib.Data.Gaussian.Basic.ext <;> dsimp only [gaussian, Affine.affineCombination] <;> ring1
  · rw [Line.segment_tangent]
    rfl

variable (inputs : Fin faceCount → FaceData)
  (vertices : ∀ face position, (inputs face).points position =
    physical ((⟨face, position⟩ : Corner owner).vertex))
  (nonzero : ∀ face, (inputs face).area ≠ 0) (matrices : Fin faceCount → Matrix.Invertible Rational)
  (matrixOriginal : ∀ face, matrices face = matrix (inputs face) (nonzero face))
  (linears maps : Fin faceCount → RationalMap)
  (linearOriginal : ∀ face,
    linears face = RationalMap.Affine.ofMatrix (matrices face).matrix ((inputs face).points 0))
  (mapOriginal : ∀ face, maps face = Triangles.Radial.ofAffine (linears face))
  (linearPartials : ∀ face, RationalMap.Expressions (linears face))
  (radialPartials : RationalMap.Expressions Triangles.Radial.map)
  (partials : ∀ face, RationalMap.Expressions (maps face))

include vertices matrixOriginal linearOriginal mapOriginal linearPartials radialPartials in
/-- True original straight segment data supplies the actual mapped side point and velocity.

The retained unit-square radial map, affine edge columns and original
Jacobian banks determine the point and tangent at every unit time. The
stationary side uses the original face's collapsed fourth occurrence.
-/
theorem straightGeometry
    (cells : VectorData (IndexedQuadrilateral vertexCount) faceCount)
    (cellsOriginal : ∀ face, cells.get face = IndexedQuadrilateral.ofTriangle (owner.faces face))
    (curves : VectorData (VectorData RationalCurve 4) faceCount)
    (curvesOriginal : ∀ face side, let edge := (cells.get face).boundaryEdge side
      (curves.get face).get side = Line.segment ⟨(physical edge.start).x, (physical edge.start).y⟩
        ⟨(physical edge.finish).x, (physical edge.finish).y⟩)
    (differentials : DependentVector (fun face =>
      DependentVector fun side => ((curves.get face).get side).Differential))
    (face : Fin faceCount) (side : Fin 4) :
    TransportGeometry (boxes := fun _ => Box.unit) (maps := maps) (expressions := partials)
      face side ((differentials.get face).get side) := by
  intro time _ _
  let point := unitSidePoint side time
  let velocity := unitSideTangent side
  refine ⟨point, velocity, defined (inputs face) (linearOriginal face) (mapOriginal face) point,
    rfl, rfl, ?_, ?_⟩
  all_goals
    let data := inputs face
    have points := boundary_points data (matrixOriginal face) (linearOriginal face) (mapOriginal face) time
    have tangents := boundary_tangents data (matrixOriginal face) (linearOriginal face) (mapOriginal face)
      (linearPartials face) radialPartials (partials face) time
    let edge := (cells.get face).boundaryEdge side
    have read := segment_readings ((differentials.get face).get side) (physical edge.start) (physical edge.finish)
      (curvesOriginal face side) time
    dsimp only [point, velocity]
    rw [unitSidePoint_original]
    try rw [unitSideTangent_original]
    dsimp only [edge] at read
    dsimp only [data] at points tangents
    rw [cellsOriginal face] at read
    rcases (by decide : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3) side with
      rfl | rfl | rfl | rfl
  · have position := (congrArg gaussian points.1).symm
    change _ = gaussian ((maps face).eval ⟨time, 0⟩) at position
    rw [vertices face 0, vertices face 1] at position
    exact read.1.trans position
  · have position := (congrArg gaussian points.2.1).symm
    change _ = gaussian ((maps face).eval ⟨1, time⟩) at position
    rw [vertices face 1, vertices face 2] at position
    exact read.1.trans position
  · have position := (congrArg gaussian points.2.2.1).symm
    change _ = gaussian ((maps face).eval ⟨1 - time, 1⟩) at position
    rw [vertices face 2, vertices face 0] at position
    exact read.1.trans position
  · have position := (congrArg gaussian points.2.2.2).symm
    change gaussian (data.points 0) = gaussian ((maps face).eval ⟨0, 1 - time⟩) at position
    have endpoints : Affine.affineCombination (1 - time) (data.points 0) time (data.points 0) = data.points 0 := by
      apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
    apply read.1.trans
    rw [IndexedQuadrilateral.ofTriangle_collapsed]
    have same := vertices face 0
    change (inputs face).points 0 = physical (owner.faces face).first at same
    change gaussian (Affine.affineCombination (1 - time) (physical (owner.faces face).first)
      time (physical (owner.faces face).first)) = gaussian ((maps face).eval ⟨0, 1 - time⟩)
    rw [← same, endpoints]
    exact position
  · have movement := (congrArg gaussian tangents.1).symm
    rw [vertices face 0, vertices face 1] at movement
    exact read.2.trans movement
  · have movement := (congrArg gaussian tangents.2.1).symm
    rw [vertices face 1, vertices face 2] at movement
    exact read.2.trans movement
  · have movement := (congrArg gaussian tangents.2.2.1).symm
    rw [vertices face 2, vertices face 0] at movement
    exact read.2.trans movement
  · have movement := (congrArg gaussian tangents.2.2.2).symm
    apply read.2.trans
    rw [IndexedQuadrilateral.ofTriangle_collapsed]
    have same := vertices face 0
    change (inputs face).points 0 = physical (owner.faces face).first at same
    change gaussian (displacement (physical (owner.faces face).first) (physical (owner.faces face).first)) =
      gaussian (transform
        (Matrix.RationalFunctions.eval (⟨0, 1 - time⟩ : Point Rational).environment (partials face).jacobian)
        ⟨0, -1⟩)
    rw [← same]
    have zero : displacement (data.points 0) (data.points 0) = ⟨0, 0⟩ := by
      apply Point.ext <;> dsimp only [displacement] <;> ring1
    rw [zero]
    exact movement

include linearOriginal mapOriginal matrixOriginal linearPartials radialPartials in
/-- The original radial map's fourth side has actual Jacobian collapse over its unit-box domain. -/
theorem straightCollapsed (face : Fin faceCount) :
    CollapsedGeometry (boxes := fun _ => Box.unit) (maps := maps) (expressions := partials) face 3 := by
  intro time _ _
  let point := unitSidePoint 3 time
  let velocity := unitSideTangent 3
  refine ⟨point, velocity, defined (inputs face) (linearOriginal face) (mapOriginal face) point,
    rfl, rfl, ?_⟩
  dsimp only [point, velocity]
  rw [unitSidePoint_original, unitSideTangent_original]
  exact (boundary_tangents (inputs face) (matrixOriginal face) (linearOriginal face) (mapOriginal face)
    (linearPartials face) radialPartials (partials face) time).2.2.2

variable (cells : VectorData (IndexedQuadrilateral vertexCount) faceCount)
  (cellsOriginal : ∀ face, cells.get face = IndexedQuadrilateral.ofTriangle (owner.faces face))
  (curves : VectorData (VectorData RationalCurve 4) faceCount)
  (curvesOriginal : ∀ face side, let edge := (cells.get face).boundaryEdge side
    (curves.get face).get side = Line.segment ⟨(physical edge.start).x, (physical edge.start).y⟩
      ⟨(physical edge.finish).x, (physical edge.finish).y⟩)
  (differentials : SourceComparison.Differentials curves)

include curvesOriginal in
/-- The stored differential reads its original signed physical side displacement at every parameter. -/
private theorem straightTangent (face : Fin faceCount) (side : Fin 4) (time : Rational) :
    let edge := (cells.get face).boundaryEdge side
    ((differentials.get face).get side).tangent time =
      gaussian (physical edge.finish) - gaussian (physical edge.start) := by
  dsimp only
  let actual := (differentials.get face).get side
  let same := curvesOriginal face side
  exact (actual.cast_tangent same time).symm.trans (Line.segment_tangent _ _ (actual.cast same) time)

include cellsOriginal curvesOriginal in
/-- Actual opposite incidence gives reversal of the retained original straight curves and true tangents. -/
theorem straightOpposite {gluing : Gluing owner} (checked : Incidence gluing)
    (pair : (Fin faceCount × Fin 4) × (Fin faceCount × Fin 4)) (member : pair ∈ checked.radialPairs) :
    SourceComparison.Opposite cells curves differentials pair := by
  have opposite : (cells.get pair.2.1).boundaryEdge pair.2.2 =
      ((cells.get pair.1.1).boundaryEdge pair.1.2).reverse := by
    obtain ⟨first, last, firstSide, lastSide, reversal⟩ := checked.radialPairs_corners pair member
    rw [firstSide, lastSide, cellsOriginal, cellsOriginal]
    exact (Corner.radialSide_edge last).trans
      (reversal.trans (congrArg OrientedEdge.reverse (Corner.radialSide_edge first)).symm)
  refine ⟨opposite, ?_⟩
  intro time _ _
  have start := congrArg OrientedEdge.start opposite
  have finish := congrArg OrientedEdge.finish opposite
  change ((cells.get pair.2.1).boundaryEdge pair.2.2).start =
    ((cells.get pair.1.1).boundaryEdge pair.1.2).finish at start
  change ((cells.get pair.2.1).boundaryEdge pair.2.2).finish =
    ((cells.get pair.1.1).boundaryEdge pair.1.2).start at finish
  constructor
  · rw [curvesOriginal pair.2.1 pair.2.2, curvesOriginal pair.1.1 pair.1.2, start, finish]
    exact Line.segment_reverse _ _ time
  · rw [straightTangent physical cells curves curvesOriginal differentials pair.2.1 pair.2.2 time,
      straightTangent physical cells curves curvesOriginal differentials pair.1.1 pair.1.2 (1 - time),
      start, finish]
    apply Purelib.Data.Gaussian.Basic.ext <;>
      simp only [Canonical.sub_re, Canonical.sub_im, Canonical.neg_re, Canonical.neg_im] <;> ring1

include cellsOriginal curvesOriginal in
/-- The true formal differential of the original fourth segment is stationary. -/
theorem straightStationary (face : Fin faceCount) (time : Rational) :
    ((differentials.get face).get 3).tangent time = 0 := by
  have actual := straightTangent physical cells curves curvesOriginal differentials face 3 time
  dsimp only at actual
  rw [cellsOriginal face, IndexedQuadrilateral.ofTriangle_collapsed] at actual
  exact actual.trans (by
    apply Purelib.Data.Gaussian.Basic.ext <;>
      simp only [Canonical.sub_re, Canonical.sub_im, Canonical.zero_re, Canonical.zero_im] <;> ring1)

include cellsOriginal curvesOriginal in
/-- A checked exterior slot retains the original polygon segment with its exact ordered endpoints. -/
theorem straightBoundary_original {gluing : Gluing owner} (checked : Incidence gluing)
    (index : Fin owner.boundary.length) :
    let side := checked.radialSide (.boundary index)
    let original := owner.boundary.get index
    (curves.get side.1).get side.2 = Line.segment ⟨(physical original.start).x, (physical original.start).y⟩
      ⟨(physical original.finish).x, (physical original.finish).y⟩ := by
  dsimp only
  rw [curvesOriginal, cellsOriginal, checked.radialSide_edge]
  rfl

end Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

end
