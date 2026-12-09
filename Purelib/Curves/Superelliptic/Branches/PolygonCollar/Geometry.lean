module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Basic
import Batteries.Logic
import Purelib.Curves.Superelliptic.Branches.Punctures
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
public import Purelib.Data.Gaussian.Norm.Stability
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Interior
public import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

/-! # Retained polygon collar geometry -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Data.List (at_cast)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles.PolygonStokes (BoundaryCycleDecomposition)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare} {path : ParameterPath overlaps requested}

namespace Collar

open Purelib.Geometry.Rational

/-- The fixed seam frame retains its original bounded source and stored endpoint. -/
private abbrev SideAt (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length)
    (normal candidate : Canonical) : Prop :=
  Rational.Polygon.Collar.VertexSide (polygon.joinedReadings[index.val]'index.isLt).2.1.1
    (collar.inner index) normal candidate

/-- Every face vertex lies on the positive side of its original starting seam or on that seam's segment.

The original next source has positive normal projection. The stored next
offset retains its strict side, while the current source and offset give
the two explicit endpoint parameters of the same radial segment.
-/
private theorem face_sides_start (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length)) :
    let edge := IndexedQuadrilaterals.edgeIndex index
    let triangle := collar.mesh.faces index
    SideAt polygon collar edge (directions.get edge).val (vertex polygon collar triangle.first) ∧
      SideAt polygon collar edge (directions.get edge).val (vertex polygon collar triangle.second) ∧
      SideAt polygon collar edge (directions.get edge).val (vertex polygon collar triangle.third) := by
  let edge := IndexedQuadrilaterals.edgeIndex index
  have projections := polygon.corner_projections directions edge
  have sides := (seam_sides polygon collar) edge
  dsimp only [SideAt]
  rewrite [collar.faces_eq index]
  unfold IndexedQuadrilaterals.cyclicFace IndexedQuadrilaterals.IndexedQuadrilateral.face
  split
  · dsimp only [IndexedQuadrilaterals.cyclicQuadrilateral,
      IndexedQuadrilaterals.IndexedQuadrilateral.firstTriangle]
    rewrite [vertex_outer, vertex_outer, vertex_inner]
    exact ⟨Or.inl projections.1,
      Or.inr ⟨0, by decide, Affine.line_zero _ _⟩,
      Or.inr ⟨1, by decide, Affine.line_one _ _⟩⟩
  · dsimp only [IndexedQuadrilaterals.cyclicQuadrilateral,
      IndexedQuadrilaterals.IndexedQuadrilateral.secondTriangle]
    rewrite [vertex_outer, vertex_inner, vertex_inner]
    exact ⟨Or.inl projections.1,
      Or.inr ⟨1, by decide, Affine.line_one _ _⟩, Or.inl sides.2.1⟩

/-- Every face vertex lies on the negative side of its original ending seam or on that seam's segment.

The original incoming source and stored incoming offset lie strictly on
the reversed normal side. The next source and its same stored offset are
the retained endpoints, independently of which original triangle is read.
-/
private theorem face_sides_finish (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin (2 * polygon.joinedReadings.length)) :
    let edge := IndexedQuadrilaterals.edgeIndex index
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos edge
    let triangle := collar.mesh.faces index
    SideAt polygon collar next (-(directions.get next).val) (vertex polygon collar triangle.first) ∧
      SideAt polygon collar next (-(directions.get next).val) (vertex polygon collar triangle.second) ∧
      SideAt polygon collar next (-(directions.get next).val) (vertex polygon collar triangle.third) := by
  let edge := IndexedQuadrilaterals.edgeIndex index
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos edge
  let source := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  have projections := polygon.corner_projections directions edge
  have sides := (seam_sides polygon collar) edge
  have outerSide : 0 < Rational.Polygon.Collar.projection source
      (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1 (-(directions.get next).val) :=
    projections.2.trans_eq (Rational.Polygon.Collar.projection_reverse_neg source _ _).symm
  have innerSide : 0 < Rational.Polygon.Collar.projection source
      (collar.inner edge) (-(directions.get next).val) :=
    sides.2.2.trans_eq (Rational.Polygon.Collar.projection_reverse_neg source _ _).symm
  dsimp only [SideAt]
  rewrite [collar.faces_eq index]
  unfold IndexedQuadrilaterals.cyclicFace IndexedQuadrilaterals.IndexedQuadrilateral.face
  split
  · dsimp only [IndexedQuadrilaterals.cyclicQuadrilateral,
      IndexedQuadrilaterals.IndexedQuadrilateral.firstTriangle]
    rewrite [vertex_outer, vertex_outer, vertex_inner]
    exact ⟨Or.inr ⟨0, by decide, Affine.line_zero _ _⟩, Or.inl outerSide, Or.inl innerSide⟩
  · dsimp only [IndexedQuadrilaterals.cyclicQuadrilateral,
      IndexedQuadrilaterals.IndexedQuadrilateral.secondTriangle]
    rewrite [vertex_outer, vertex_inner, vertex_inner]
    exact ⟨Or.inr ⟨0, by decide, Affine.line_zero _ _⟩, Or.inl innerSide,
      Or.inr ⟨1, by decide, Affine.line_one _ _⟩⟩

/-- Points in neighboring retained faces coincide exactly on their same original radial seam.

The index equation identifies the actual cyclic neighboring edge positions.
All geometric side evidence comes from the paid mesh and its retained
coordinates, including the final-to-first join.
-/
private theorem adjacent_points_iff (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (first last : Fin (2 * polygon.joinedReadings.length))
    (neighbor : IndexedQuadrilaterals.edgeIndex first = Successor.cyclicSuccessor polygon.joinedReadings_pos
      (IndexedQuadrilaterals.edgeIndex last))
    {firstOuter firstInner lastOuter lastInner : Fraction.Rational}
    (firstOuterUnit : 0 ≤ firstOuter ∧ firstOuter ≤ 1) (firstInnerUnit : 0 ≤ firstInner ∧ firstInner ≤ 1)
    (lastOuterUnit : 0 ≤ lastOuter ∧ lastOuter ≤ 1) (lastInnerUnit : 0 ≤ lastInner ∧ lastInner ≤ 1) :
    facePoint polygon collar first firstOuter firstInner = facePoint polygon collar last lastOuter lastInner ↔
      let seam := Successor.cyclicSuccessor polygon.joinedReadings_pos (IndexedQuadrilaterals.edgeIndex last)
      let source := (polygon.joinedReadings[seam.val]'seam.isLt).2.1.1
      ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
        Affine.line source (collar.inner seam - source) time = facePoint polygon collar first firstOuter firstInner ∧
        Affine.line source (collar.inner seam - source) time = facePoint polygon collar last lastOuter lastInner := by
  let seam := Successor.cyclicSuccessor polygon.joinedReadings_pos (IndexedQuadrilaterals.edgeIndex last)
  let source := (polygon.joinedReadings[seam.val]'seam.isLt).2.1.1
  let normal := (directions.get seam).val
  constructor
  · intro same
    have leftSides := face_sides_start polygon collar first
    have rightSides := face_sides_finish polygon collar last
    have transport {point : Canonical}
        (inside : SideAt polygon collar (IndexedQuadrilaterals.edgeIndex first)
          (directions.get (IndexedQuadrilaterals.edgeIndex first)).val point) :
        SideAt polygon collar seam normal point :=
      Eq.mp (congrArg (fun index : Fin polygon.joinedReadings.length =>
        SideAt polygon collar index (directions.get index).val point) neighbor) inside
    exact Rational.Polygon.Collar.triangles_meet_on_segment source (collar.inner seam) normal
      _ _ _ _ _ _ ((seam_sides polygon collar) seam).1
      (transport leftSides.1) (transport leftSides.2.1) (transport leftSides.2.2)
      rightSides.1 rightSides.2.1 rightSides.2.2
      firstOuterUnit firstInnerUnit lastOuterUnit lastInnerUnit same
  · rintro ⟨_time, _unit, firstEq, lastEq⟩
    exact firstEq.symm.trans lastEq

/-- The original two incident face occurrences parameterize their shared radial seam exactly.

The incoming second triangle uses its last edge and the outgoing first
triangle uses its opposite edge. Their face indices are the original finite
pair encodings; both readings use the same stored seam endpoints.
-/
theorem seam_points (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) (time : Fraction.Rational) :
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    let source := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
    facePoint polygon collar (Code.encode index (1 : Fin 2)) time 1 =
        Affine.line source (collar.inner next - source) time ∧
      facePoint polygon collar (Code.encode next (0 : Fin 2)) 1 time =
        Affine.line source (collar.inner next - source) time := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  have incoming : collar.mesh.faces (Code.encode index (1 : Fin 2)) =
      ⟨IndexedQuadrilaterals.outerIndex next, IndexedQuadrilaterals.innerIndex index,
        IndexedQuadrilaterals.innerIndex next⟩ := by
    exact (collar.faces_eq _).trans (by
      unfold IndexedQuadrilaterals.cyclicFace
      rewrite [IndexedQuadrilaterals.edgeIndex_encode, IndexedQuadrilaterals.sideIndex_encode]
      rfl)
  have outgoing : collar.mesh.faces (Code.encode next (0 : Fin 2)) =
      ⟨IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos next),
        IndexedQuadrilaterals.outerIndex next, IndexedQuadrilaterals.innerIndex next⟩ := by
    exact (collar.faces_eq _).trans (by
      unfold IndexedQuadrilaterals.cyclicFace
      rewrite [IndexedQuadrilaterals.edgeIndex_encode, IndexedQuadrilaterals.sideIndex_encode]
      rfl)
  constructor
  · unfold facePoint
    rewrite [incoming]
    dsimp only
    rewrite [vertex_outer, vertex_inner, vertex_inner, Affine.Triangle.point_last]
    rfl
  · unfold facePoint
    rewrite [outgoing]
    dsimp only
    rewrite [vertex_outer, vertex_outer, vertex_inner, Affine.Triangle.point_one]
    rfl

/-- A point belongs to one original indexed quadrilateral through one of its two actual filled faces. -/
@[expose] def QuadContains (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) (point : Canonical) : Prop :=
  ∃ side : Fin 2, FaceContains polygon collar (Code.encode index side) point

/-- The two retained faces of an original quadrilateral have their original bounded vertex triples. -/
private theorem quad_faces (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) :
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    collar.mesh.faces (Code.encode index (0 : Fin 2)) =
        ⟨IndexedQuadrilaterals.outerIndex next, IndexedQuadrilaterals.outerIndex index,
          IndexedQuadrilaterals.innerIndex index⟩ ∧
      collar.mesh.faces (Code.encode index (1 : Fin 2)) =
        ⟨IndexedQuadrilaterals.outerIndex next, IndexedQuadrilaterals.innerIndex index,
          IndexedQuadrilaterals.innerIndex next⟩ := by
  constructor
  · exact (collar.faces_eq _).trans (by
      unfold IndexedQuadrilaterals.cyclicFace
      rewrite [IndexedQuadrilaterals.edgeIndex_encode, IndexedQuadrilaterals.sideIndex_encode]
      rfl)
  · exact (collar.faces_eq _).trans (by
      unfold IndexedQuadrilaterals.cyclicFace
      rewrite [IndexedQuadrilaterals.edgeIndex_encode, IndexedQuadrilaterals.sideIndex_encode]
      rfl)

/-- Both actual face readings retain the same original diagonal endpoints and stored inner coordinates. -/
private theorem quad_points (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length)
    (outer inner : Fraction.Rational) :
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
    let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
    facePoint polygon collar (Code.encode index (0 : Fin 2)) outer inner =
        Affine.Triangle.point target source (collar.inner index) outer inner ∧
      facePoint polygon collar (Code.encode index (1 : Fin 2)) outer inner =
        Affine.Triangle.point target (collar.inner index) (collar.inner next) outer inner := by
  have faces := quad_faces polygon collar index
  constructor
  · unfold facePoint
    rewrite [faces.1]
    dsimp only
    rewrite [vertex_outer, vertex_outer, vertex_inner]
    rfl
  · unfold facePoint
    rewrite [faces.2]
    dsimp only
    rewrite [vertex_outer, vertex_inner, vertex_inner]
    rfl

/-- The first face of an original quadrilateral reaches its ending radial seam only at its outer corner.

The ending normal has strictly positive readings at both remaining face
vertices. Its reversed projection vanishes along the same stored radial
segment, forcing every common filled point to that original outer vertex.
-/
theorem first_face_finish_seam (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length)
    (point : Canonical) (member : FaceContains polygon collar (Code.encode index (0 : Fin 2)) point)
    (onSeam :
      let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
      let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
      ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
        Affine.line target (collar.inner next - target) time = point) :
    point = (polygon.joinedReadings[(Successor.cyclicSuccessor polygon.joinedReadings_pos index).val]'
      (Successor.cyclicSuccessor polygon.joinedReadings_pos index).isLt).2.1.1 := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
  let normal := (directions.get next).val
  have sides := seam_sides polygon collar index
  have projections := polygon.corner_projections directions index
  have firstZero : Rational.Polygon.Collar.projection target target (-normal) = 0 := by
    dsimp [Rational.Polygon.Collar.projection]
    ring1
  have secondPositive : 0 < Rational.Polygon.Collar.projection target source (-normal) :=
    projections.2.trans_eq (Rational.Polygon.Collar.projection_reverse_neg target source normal).symm
  have thirdPositive : 0 < Rational.Polygon.Collar.projection target (collar.inner index) (-normal) :=
    sides.2.2.trans_eq (Rational.Polygon.Collar.projection_reverse_neg target (collar.inner index) normal).symm
  have seamZero : Rational.Polygon.Collar.projection target (collar.inner next) (-normal) = 0 := by
    have zero := (seam_sides polygon collar next).1
    have negated : Rational.Polygon.Collar.projection target (collar.inner next) (-normal) =
        -Rational.Polygon.Collar.projection target (collar.inner next) normal := by
      simp only [Rational.Polygon.Collar.projection, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
      ring1
    exact negated.trans ((congrArg (fun value => -value) zero).trans (by ring1))
  have pointZero := Rational.Polygon.Collar.projection_segment_zero target (collar.inner next) (-normal)
    point seamZero onSeam
  obtain ⟨outer, inner, outerUnit, innerUnit, equal⟩ := member
  have reading := (quad_points polygon collar index outer inner).1.symm.trans equal
  have zero := (congrArg (fun candidate => Rational.Polygon.Collar.projection target candidate (-normal))
    reading).trans pointZero
  exact reading.symm.trans (Affine.Triangle.eq_first_of_read_zero
    (fun candidate => Rational.Polygon.Collar.projection target candidate (-normal))
    (fun first last time => Rational.Polygon.Collar.projection_line target first last (-normal) time)
    target source (collar.inner index) firstZero secondPositive thirdPositive outerUnit innerUnit zero)

/-- The second face of an original quadrilateral reaches its starting radial seam only at its inner corner.

The starting normal is zero at that stored inner corner and strictly
positive at the other two retained face vertices. A common filled point
therefore has the same original inner coordinate.
-/
theorem second_face_start_seam (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length)
    (point : Canonical) (member : FaceContains polygon collar (Code.encode index (1 : Fin 2)) point)
    (onSeam :
      let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
      ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
        Affine.line source (collar.inner index - source) time = point) :
    point = collar.inner index := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
  let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  let normal := (directions.get index).val
  have sides := seam_sides polygon collar index
  have projections := polygon.corner_projections directions index
  have pointZero := Rational.Polygon.Collar.projection_segment_zero source (collar.inner index) normal
    point sides.1 onSeam
  obtain ⟨outer, inner, outerUnit, innerUnit, equal⟩ := member
  have reading := (quad_points polygon collar index outer inner).2.symm.trans equal
  have zero := (congrArg (fun candidate => Rational.Polygon.Collar.projection source candidate normal)
    reading).trans pointZero
  exact reading.symm.trans (Affine.Triangle.eq_second_of_read_zero
    (fun candidate => Rational.Polygon.Collar.projection source candidate normal)
    (fun first last time => Rational.Polygon.Collar.projection_line source first last normal time)
    target (collar.inner index) (collar.inner next) projections.1 sides.1 sides.2.1 outerUnit innerUnit zero)

/-- Both actual faces realize every point of their original shared diagonal with explicit parameters. -/
theorem diagonal_points (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) (time : Fraction.Rational) :
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
    facePoint polygon collar (Code.encode index (0 : Fin 2)) time 1 =
        Affine.line target (collar.inner index - target) time ∧
      facePoint polygon collar (Code.encode index (1 : Fin 2)) time 0 =
        Affine.line target (collar.inner index - target) time := by
  constructor
  · exact (quad_points polygon collar index time 1).1.trans (Affine.Triangle.point_last _ _ _ _)
  · exact (quad_points polygon collar index time 0).2.trans (by
      unfold Affine.Triangle.point
      rewrite [Affine.line_zero]
      rfl)

/-- Each original quadrilateral's two filled faces intersect exactly along their shared closed diagonal.

The diagonal runs from the original next outer vertex to the retained
current inner vertex. Both directions preserve the actual face indices
and explicit unit parameters, including at the cyclic closing occurrence.
-/
@[expose] def DiagonalIntersections (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Prop :=
  ∀ index : Fin polygon.joinedReadings.length, ∀ point : Canonical,
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
    FaceContains polygon collar (Code.encode index (0 : Fin 2)) point ∧
        FaceContains polygon collar (Code.encode index (1 : Fin 2)) point ↔
      ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
        Affine.line target (collar.inner index - target) time = point

/-- The same paid collar has exactly its original diagonal as each pair of faces' common set. -/
theorem diagonal_intersections (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : DiagonalIntersections polygon collar := by
  intro index point
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
  let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  have faces := quad_faces polygon collar index
  have firstPositive := faceArea_positive polygon collar (Code.encode index (0 : Fin 2))
  have lastPositive := faceArea_positive polygon collar (Code.encode index (1 : Fin 2))
  unfold faceArea at firstPositive lastPositive
  rewrite [faces.1] at firstPositive
  rewrite [faces.2] at lastPositive
  dsimp only at firstPositive lastPositive
  rewrite [vertex_outer, vertex_outer, vertex_inner] at firstPositive
  rewrite [vertex_outer, vertex_inner, vertex_inner] at lastPositive
  constructor
  · rintro ⟨⟨firstOuter, firstInner, firstOuterUnit, firstInnerUnit, firstEq⟩,
      ⟨lastOuter, lastInner, lastOuterUnit, lastInnerUnit, lastEq⟩⟩
    have firstReading := (quad_points polygon collar index firstOuter firstInner).1
    have lastReading := (quad_points polygon collar index lastOuter lastInner).2
    obtain ⟨time, unit, same, _lastSame⟩ := Rational.Polygon.Collar.triangles_meet_on_diagonal
      target source (collar.inner index) (collar.inner next) firstPositive lastPositive
      firstOuterUnit firstInnerUnit lastOuterUnit lastInnerUnit
      (firstReading.symm.trans (firstEq.trans (lastEq.symm.trans lastReading)))
    exact ⟨time, unit, same.trans (firstReading.symm.trans firstEq)⟩
  · rintro ⟨time, unit, same⟩
    have readings := diagonal_points polygon collar index time
    exact ⟨⟨time, 1, unit, by decide, readings.1.trans same⟩,
      ⟨time, 0, unit, by decide, readings.2.trans same⟩⟩

/-- Every original pair of neighboring quadrilaterals has exactly its retained closed radial segment in common.

Membership retains the actual bounded face occurrence and both unit
parameters. The common segment uses the next original source and the same
stored inner vertex, including the cyclic closing seam.
-/
@[expose] def AdjacentIntersections (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Prop :=
  ∀ index : Fin polygon.joinedReadings.length, ∀ point : Canonical,
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    QuadContains polygon collar index point ∧ QuadContains polygon collar next point ↔
      ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
        Affine.line (polygon.joinedReadings[next.val]'next.isLt).2.1.1
          (collar.inner next - (polygon.joinedReadings[next.val]'next.isLt).2.1.1) time = point

/-- Neighboring original collar quadrilaterals intersect exactly in their retained closed radial segment.

Both membership directions retain explicit unit parameters in the actual
face table. The common-seam witness is computed from those readings; the
reverse direction uses the original incoming and outgoing face occurrences.
-/
private theorem adjacent_quads_iff (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) (point : Canonical) :
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
    QuadContains polygon collar index point ∧ QuadContains polygon collar next point ↔
      ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
        Affine.line (polygon.joinedReadings[next.val]'next.isLt).2.1.1
          (collar.inner next - (polygon.joinedReadings[next.val]'next.isLt).2.1.1) time = point := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  constructor
  · rintro ⟨⟨firstSide, firstOuter, firstInner, firstOuterUnit, firstInnerUnit, firstEq⟩,
      ⟨lastSide, lastOuter, lastInner, lastOuterUnit, lastInnerUnit, lastEq⟩⟩
    have neighbor : IndexedQuadrilaterals.edgeIndex (Code.encode next lastSide) =
        Successor.cyclicSuccessor polygon.joinedReadings_pos
          (IndexedQuadrilaterals.edgeIndex (Code.encode index firstSide)) := by
      rewrite [IndexedQuadrilaterals.edgeIndex_encode, IndexedQuadrilaterals.edgeIndex_encode]
      rfl
    obtain ⟨time, unit, outgoingEq, _incomingEq⟩ :=
      (adjacent_points_iff polygon collar (Code.encode next lastSide) (Code.encode index firstSide) neighbor
        lastOuterUnit lastInnerUnit firstOuterUnit firstInnerUnit).mp (lastEq.trans firstEq.symm)
    have seamEq := congrArg (Successor.cyclicSuccessor polygon.joinedReadings_pos)
      (IndexedQuadrilaterals.edgeIndex_encode index firstSide)
    have lineEq := congrArg (fun seam : Fin polygon.joinedReadings.length =>
      Affine.line (polygon.joinedReadings[seam.val]'seam.isLt).2.1.1
        (collar.inner seam - (polygon.joinedReadings[seam.val]'seam.isLt).2.1.1) time) seamEq
    exact ⟨time, unit, lineEq.symm.trans (outgoingEq.trans lastEq)⟩
  · rintro ⟨time, unit, same⟩
    have readings := seam_points polygon collar index time
    exact ⟨⟨1, time, 1, unit, by decide, readings.1.trans same⟩,
      ⟨0, 1, time, by decide, unit, readings.2.trans same⟩⟩

/-- The original paid collar satisfies the complete neighboring-quadrilateral intersection property. -/
theorem adjacent_intersections (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : AdjacentIntersections polygon collar :=
  fun index point => adjacent_quads_iff polygon collar index point

open Purelib.Data.Gaussian

/-- Every filled mesh point stays within the displayed squared error of its own original source edge.

The face index retains its original cyclic edge position. Both unit
triangle parameters produce an explicit unit parameter on that same
source-to-successor segment, with a strict squared-distance bound.
-/
@[expose] def NearBoundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (tolerance : Fraction.Rational) : Prop :=
  ∀ (index : Fin (2 * polygon.joinedReadings.length)) (outer inner : Fraction.Rational),
    (0 ≤ outer ∧ outer ≤ 1) → (0 ≤ inner ∧ inner ≤ 1) →
      let edge := IndexedQuadrilaterals.edgeIndex index
      let next := Successor.cyclicSuccessor polygon.joinedReadings_pos edge
      let source := (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1
      let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
      ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
        Norm.Basic.normSq (facePoint polygon collar index outer inner -
          Affine.line source (target - source) time) < tolerance

/-- Every retained inner vertex stays within the displayed squared error of its same original outer vertex.

Both coordinates retain their original bounded position. This pointwise
payment compares the stored offset itself with its own source, rather than
with an unspecified nearby point on another part of the boundary.
-/
@[expose] def InnerClose (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (tolerance : Fraction.Rational) : Prop :=
  ∀ index : Fin polygon.joinedReadings.length,
    Norm.Basic.normSq (collar.inner index - (polygon.joinedReadings[index.val]'index.isLt).2.1.1) < tolerance

/-- Paired original and stored offset vertices control every point in their actual two-triangle mesh.

The first retained face collapses to target-source-source and the second
to target-source-target. Their original zero and one parameters stay
explicit, so the triangle estimate preserves the same boundary edge.
-/
theorem near_boundary_of_inner_close (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) {tolerance : Fraction.Rational} (positive : 0 < tolerance)
    (close : InnerClose polygon collar tolerance) :
    NearBoundary polygon collar tolerance := by
  intro index outer inner outerUnit innerUnit
  let edge := IndexedQuadrilaterals.edgeIndex index
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos edge
  let source := (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1
  let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  have sourceClose : Norm.Basic.normSq (source - Affine.line source (target - source) 0) < tolerance := by
    rewrite [Affine.line_zero, Gaussian.Basic.sub_self, Norm.Basic.normSq_zero]
    exact positive
  have targetClose : Norm.Basic.normSq (target - Affine.line source (target - source) 1) < tolerance := by
    rewrite [Affine.line_one, Gaussian.Basic.sub_self, Norm.Basic.normSq_zero]
    exact positive
  have innerSourceClose : Norm.Basic.normSq
      (collar.inner edge - Affine.line source (target - source) 0) < tolerance := by
    rewrite [Affine.line_zero]
    exact close edge
  have innerTargetClose : Norm.Basic.normSq
      (collar.inner next - Affine.line source (target - source) 1) < tolerance := by
    rewrite [Affine.line_one]
    exact close next
  by_cases firstSide : (IndexedQuadrilaterals.sideIndex index).val = 0
  · have reading : facePoint polygon collar index outer inner =
        Affine.Triangle.point target source (collar.inner edge) outer inner := by
      unfold facePoint
      rewrite [collar.faces_eq index]
      unfold IndexedQuadrilaterals.cyclicFace IndexedQuadrilaterals.IndexedQuadrilateral.face
      rewrite [ite_eq_left firstSide]
      dsimp only [IndexedQuadrilaterals.cyclicQuadrilateral,
        IndexedQuadrilaterals.IndexedQuadrilateral.firstTriangle]
      rewrite [vertex_outer, vertex_outer, vertex_inner]
      rfl
    obtain ⟨time, unit, bounded⟩ := Affine.Triangle.near_segment source target _ _ _
      (by decide) (by decide) (by decide) targetClose sourceClose innerSourceClose outerUnit innerUnit
    exact ⟨time, unit, (congrArg (fun point => Norm.Basic.normSq
      (point - Affine.line source (target - source) time)) reading).trans_lt bounded⟩
  · have reading : facePoint polygon collar index outer inner =
        Affine.Triangle.point target (collar.inner edge) (collar.inner next) outer inner := by
      unfold facePoint
      rewrite [collar.faces_eq index]
      unfold IndexedQuadrilaterals.cyclicFace IndexedQuadrilaterals.IndexedQuadrilateral.face
      rewrite [ite_eq_right firstSide]
      dsimp only [IndexedQuadrilaterals.cyclicQuadrilateral,
        IndexedQuadrilaterals.IndexedQuadrilateral.secondTriangle]
      rewrite [vertex_outer, vertex_inner, vertex_inner]
      rfl
    obtain ⟨time, unit, bounded⟩ := Affine.Triangle.near_segment source target _ _ _
      (by decide) (by decide) (by decide) targetClose innerSourceClose innerTargetClose outerUnit innerUnit
    exact ⟨time, unit, (congrArg (fun point => Norm.Basic.normSq
      (point - Affine.line source (target - source) time)) reading).trans_lt bounded⟩

/-- Build the original paid mesh with a requested error bound on every actual filled-face point.

One finite request bank reads each original direction quadrance once before
point production. Its positive minimum caps the original builder's width.
The returned mesh and coordinates are that same original builder's value;
all unit-parameter points retain their own original boundary edge, and the
same pointwise offset payments remain available to downstream comparisons.
-/
def buildNear (polygon : Polygon path) (directions : polygon.CornerDirections)
    (ceiling tolerance : Fraction.Rational) (ceilingPositive : 0 < ceiling) (tolerancePositive : 0 < tolerance) :
    {collar : Collar polygon directions // collar.width ≤ ceiling ∧
      NearBoundary polygon collar tolerance ∧ InnerClose polygon collar tolerance} := by
  let count := polygon.joinedReadings.length
  let request := fun index : Fin count =>
    Rational.Polygon.Collar.displacementRequest (directions.get index).val tolerance
  let requests := List.ofFn request
  let minimum := Rat.List.Minimum.positiveMinimum requests
  have minimumPositive : 0 < minimum := Rat.List.Minimum.positiveMinimum_pos requests (by
    intro value member
    obtain ⟨index, same⟩ := List.OfFn.Basic.mem_ofFn.mp member
    exact (Rational.Polygon.Collar.displacementRequest_positive (directions.get index).val tolerancePositive).trans_eq
      same)
  let built := build polygon directions (min ceiling minimum) (Basic.lt_min ceilingPositive minimumPositive)
  have paid (index : Fin count) : built.val.width ≤ request index :=
    (built.property.trans (Basic.min_le_right _ _)).trans
      (Rat.List.Minimum.positiveMinimum_le_of_mem (List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩))
  have close (index : Fin count) : Norm.Basic.normSq
      (built.val.inner index - (polygon.joinedReadings[index.val]'index.isLt).2.1.1) < tolerance :=
    (congrArg (fun point => Norm.Basic.normSq
      (point - (polygon.joinedReadings[index.val]'index.isLt).2.1.1)) (built.val.inner_eq index)).trans_lt
        (Rational.Polygon.Collar.point_close _ _ built.val.positive (paid index))
  exact ⟨built.val, built.property.trans (Basic.min_le_left _ _),
    near_boundary_of_inner_close polygon built.val tolerancePositive close, close⟩

/-- Every actual filled face excludes the same retained inner branch-cap square. -/
@[expose] def OutsideInnerCap (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (inner : InnerCap overlaps) : Prop :=
  ∀ (index : Fin (2 * polygon.joinedReadings.length)) (outer time : Fraction.Rational),
    (0 ≤ outer ∧ outer ≤ 1) → (0 ≤ time ∧ time ≤ 1) →
      ¬inner.val.box.Contains (facePoint polygon collar index outer time)

/-- The boundary segment of each retained mesh face has the original lower and upper quadrance bounds. -/
theorem source_edge_bounds (polygon : Polygon path)
    (index : Fin (2 * polygon.joinedReadings.length)) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    let edge := IndexedQuadrilaterals.edgeIndex index
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos edge
    let source := (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1
    let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
    overlaps.parameters.lower / 4 ≤ Norm.Basic.normSq (Affine.line source (target - source) time) ∧
      Norm.Basic.normSq (Affine.line source (target - source) time) ≤ 2 * overlaps.cap.radius ^ 2 := by
  let edge := IndexedQuadrilaterals.edgeIndex index
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos edge
  let source := (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1
  let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  have joined := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos edge)
  have member : (source, target) ∈ polygon.joinedParameterEdges := by
    rewrite [polygon.joinedParameterEdges_eq]
    exact List.Map.mem_map.mpr ⟨polygon.joinedReadings[edge.val]'edge.isLt, List.getElem_mem edge.isLt,
      Prod.ext rfl joined⟩
  exact ⟨polygon.joined_parameter_lower member unit,
    overlaps.cap.parameter_upper (polygon.joined_parameter_inside member unit)⟩

/-- The computed quadrance-gap payment separates every actual filled face from its retained inner cap.

The original boundary point stays in the original outer cap and above its
positive parameter floor. An alleged inner point has the smaller cap's
strict upper quadrance, so the same paid distance bound excludes it.
-/
theorem outside_inner_of_near (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (inner : InnerCap overlaps)
    (near : NearBoundary polygon collar (Norm.Stability.normGapDistanceSq
      (overlaps.parameters.lower / 4) (2 * inner.val.radius ^ 2)
      (2 * overlaps.cap.radius ^ 2 + 2 * inner.val.radius ^ 2))) : OutsideInnerCap polygon collar inner := by
  intro index outer time outerUnit timeUnit inside
  obtain ⟨parameter, unit, close⟩ := near index outer time outerUnit timeUnit
  let edge := IndexedQuadrilaterals.edgeIndex index
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos edge
  let source := (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1
  let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  have bounds := source_edge_bounds polygon index unit
  have upper := inner.val.parameter_upper inside
  have lower := Norm.Stability.normGapDistanceSq_le (Affine.line source (target - source) parameter)
    (facePoint polygon collar index outer time) inner.property.2.2.2 bounds.1 upper
    (Arithmetic.add_le_add_direct bounds.2 upper)
  exact close.not_ge (lower.trans_eq (Norm.Bounds.normSq_sub_symm _ _))

/-- Build an original positive collar whose entire filled mesh excludes the retained inner cap.

The original overlap bank and inner cap are value arguments. Their radius
readings and parameter floor compute one positive distance request before
the original near-boundary builder materializes any offset coordinates.
The result retains that same builder's mesh and its caller's width ceiling.
-/
def buildOutside (overlaps : BranchOverlaps cycle start capSquare) {path : ParameterPath overlaps requested}
    (polygon : Polygon path) (directions : polygon.CornerDirections) (inner : InnerCap overlaps)
    (ceiling : Fraction.Rational) (ceilingPositive : 0 < ceiling) :
    {collar : Collar polygon directions // collar.width ≤ ceiling ∧ OutsideInnerCap polygon collar inner} := by
  let outerBound := 2 * overlaps.cap.radius ^ 2
  let innerBound := 2 * inner.val.radius ^ 2
  let tolerance := Norm.Stability.normGapDistanceSq (overlaps.parameters.lower / 4) innerBound (outerBound + innerBound)
  have nonnegative : 0 ≤ outerBound + innerBound :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct overlaps.cap.radius))
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct inner.val.radius)))
  have positive : 0 < tolerance := Norm.Stability.normGapDistanceSq_positive inner.property.2.2.2 nonnegative
  let built := buildNear polygon directions ceiling tolerance ceilingPositive positive
  exact ⟨built.val, built.property.1, outside_inner_of_near polygon built.val inner built.property.2.1⟩

/-- Distinct nonneighboring original collar quadrilaterals have no common filled point. -/
@[expose] def NonneighborDisjoint (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Prop :=
  ∀ (first last : Fin polygon.joinedReadings.length),
    first ≠ last → Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last →
      Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first →
      ∀ point : Canonical, ¬(QuadContains polygon collar first point ∧ QuadContains polygon collar last point)

/-- Two original filled faces touch through an identical face, a common indexed corner or an opposite shared edge.

The same bounded face and vertex owners remain in every branch. A shared
edge retains both original directed boundary memberships and an explicit
unit parameter on its actual stored coordinates.
-/
@[expose] def FaceContact (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (first last : Fin (2 * polygon.joinedReadings.length))
    (point : Canonical) : Prop :=
  Rational.Triangulation.FaceContact (vertex polygon collar) collar.mesh first last point

/-- The two faces in one original quadrilateral retain their common diagonal as opposite boundary occurrences. -/
private theorem face_contact_diagonal (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) (point : Canonical)
    (members : FaceContains polygon collar (Code.encode index (1 : Fin 2)) point ∧
      FaceContains polygon collar (Code.encode index (0 : Fin 2)) point) :
    FaceContact polygon collar (Code.encode index (1 : Fin 2)) (Code.encode index (0 : Fin 2)) point := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  have faces := quad_faces polygon collar index
  obtain ⟨time, unit, same⟩ := (diagonal_intersections polygon collar index point).mp ⟨members.2, members.1⟩
  refine Or.inr (Or.inr ⟨⟨IndexedQuadrilaterals.outerIndex next, IndexedQuadrilaterals.innerIndex index⟩,
    ?_, ?_, time, unit, ?_⟩)
  · rewrite [faces.2]
    exact List.Membership.mem_cons.mpr (Or.inl rfl)
  · rewrite [faces.1]
    exact List.Membership.mem_cons.mpr (Or.inr
      (List.Membership.mem_cons.mpr (Or.inr (List.Membership.mem_singleton.mpr rfl))))
  · change Affine.line (vertex polygon collar (IndexedQuadrilaterals.outerIndex next))
      (vertex polygon collar (IndexedQuadrilaterals.innerIndex index) -
        vertex polygon collar (IndexedQuadrilaterals.outerIndex next)) time = point
    rewrite [vertex_outer, vertex_inner]
    exact same

/-- The original outer corner differs from its stored inner corner by strict positivity of an actual face area. -/
private theorem radial_corners_ne (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) :
    (polygon.joinedReadings[index.val]'index.isLt).2.1.1 ≠ collar.inner index := by
  intro same
  have positive := faceArea_positive polygon collar (Code.encode index (0 : Fin 2))
  have zero : faceArea polygon collar (Code.encode index (0 : Fin 2)) = 0 := by
    unfold faceArea
    rewrite [(quad_faces polygon collar index).1]
    dsimp only
    rewrite [vertex_outer, vertex_outer, vertex_inner, same]
    ring1
  exact (show ¬(0 : Fraction.Rational) < 0 by decide) (positive.trans_eq zero)

/-- Neighboring original faces retain exactly their common radial edge or their common indexed endpoint.

The first incoming face reaches the seam only at the original outer
corner; the second outgoing face reaches it only at the retained inner
corner. Strict positive area excludes the crossed pair. The remaining
pair retains both opposite occurrences of the full radial edge.
-/
private theorem face_contact_adjacent (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length)
    (firstSide lastSide : Fin 2) (point : Canonical)
    (members :
      FaceContains polygon collar
          (Code.encode (Successor.cyclicSuccessor polygon.joinedReadings_pos index) firstSide) point ∧
        FaceContains polygon collar (Code.encode index lastSide) point) :
    FaceContact polygon collar
      (Code.encode (Successor.cyclicSuccessor polygon.joinedReadings_pos index) firstSide)
      (Code.encode index lastSide) point := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  have faces := quad_faces polygon collar index
  have following := quad_faces polygon collar next
  have seam := (adjacent_intersections polygon collar index point).mp
    ⟨⟨lastSide, members.2⟩, ⟨firstSide, members.1⟩⟩
  have sideCases : ∀ side : Fin 2, side = 0 ∨ side = 1 := by decide
  rcases sideCases firstSide with rfl | rfl
  · rcases sideCases lastSide with rfl | rfl
    · have same := first_face_finish_seam polygon collar index point members.2 seam
      refine Or.inr (Or.inl ⟨IndexedQuadrilaterals.outerIndex next, ?_, ?_, ?_⟩)
      · rewrite [following.1]
        exact Or.inr (Or.inl rfl)
      · rewrite [faces.1]
        exact Or.inl rfl
      · exact (vertex_outer polygon collar next).trans same.symm
    · obtain ⟨time, unit, same⟩ := seam
      refine Or.inr (Or.inr ⟨⟨IndexedQuadrilaterals.outerIndex next, IndexedQuadrilaterals.innerIndex next⟩,
        ?_, ?_, time, unit, ?_⟩)
      · rewrite [following.1]
        exact List.Membership.mem_cons.mpr (Or.inr (List.Membership.mem_cons.mpr (Or.inl rfl)))
      · rewrite [faces.2]
        exact List.Membership.mem_cons.mpr (Or.inr
          (List.Membership.mem_cons.mpr (Or.inr (List.Membership.mem_singleton.mpr rfl))))
      · change Affine.line (vertex polygon collar (IndexedQuadrilaterals.outerIndex next))
          (vertex polygon collar (IndexedQuadrilaterals.innerIndex next) -
            vertex polygon collar (IndexedQuadrilaterals.outerIndex next)) time = point
        rewrite [vertex_outer, vertex_inner]
        exact same
  · rcases sideCases lastSide with rfl | rfl
    · have outerEq := first_face_finish_seam polygon collar index point members.2 seam
      have innerEq := second_face_start_seam polygon collar next point members.1 seam
      exact False.elim (radial_corners_ne polygon collar next (outerEq.symm.trans innerEq))
    · have same := second_face_start_seam polygon collar next point members.1 seam
      refine Or.inr (Or.inl ⟨IndexedQuadrilaterals.innerIndex next, ?_, ?_, ?_⟩)
      · rewrite [following.2]
        exact Or.inr (Or.inl rfl)
      · rewrite [faces.2]
        exact Or.inr (Or.inr rfl)
      · exact (vertex_inner polygon collar next).trans same.symm

/-- Every pair of encoded original faces has the contact prescribed by its actual shared indexed simplex.

Equal quadrilaterals use their retained diagonal, neighbors use their
radial incidences, and separated nonneighbors have no common point. The
same finite face encoding preserves both original side positions.
-/
private theorem face_contact_encoded (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (separated : NonneighborDisjoint polygon collar)
    (first last : Fin polygon.joinedReadings.length) (firstSide lastSide : Fin 2) (point : Canonical)
    (members : FaceContains polygon collar (Code.encode first firstSide) point ∧
      FaceContains polygon collar (Code.encode last lastSide) point) :
    FaceContact polygon collar (Code.encode first firstSide) (Code.encode last lastSide) point := by
  by_cases same : first = last
  · cases same
    have sideCases : ∀ side : Fin 2, side = 0 ∨ side = 1 := by decide
    rcases sideCases firstSide with rfl | rfl
    · rcases sideCases lastSide with rfl | rfl
      · exact Or.inl ⟨rfl, members.1⟩
      · exact Rational.Triangulation.FaceContact.symm
          (face_contact_diagonal polygon collar first point ⟨members.2, members.1⟩)
    · rcases sideCases lastSide with rfl | rfl
      · exact face_contact_diagonal polygon collar first point members
      · exact Or.inl ⟨rfl, members.1⟩
  · by_cases forward : Successor.cyclicSuccessor polygon.joinedReadings_pos first = last
    · subst last
      exact Rational.Triangulation.FaceContact.symm
        (face_contact_adjacent polygon collar first lastSide firstSide point ⟨members.2, members.1⟩)
    · by_cases backward : Successor.cyclicSuccessor polygon.joinedReadings_pos last = first
      · subst first
        exact face_contact_adjacent polygon collar last firstSide lastSide point members
      · exact False.elim (separated first last same forward backward point
          ⟨⟨firstSide, members.1⟩, ⟨lastSide, members.2⟩⟩)

/-- Filled original faces meet precisely through their actual common indexed face, corner or edge.

Every pair of bounded face occurrences is covered, including cyclic
closing neighbors. A common edge retains opposite original orientations
and its explicit unit coordinate parameter.
-/
@[expose] def FaceIntersections (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Prop :=
  Rational.Triangulation.FaceIntersections (vertex polygon collar) collar.mesh

/-- Original nonneighbor separation makes the same retained positive collar a faithful indexed face realization.

The two original finite side coordinates reconstruct each actual face.
Diagonal and radial intersection laws establish the forward implication;
original corner and boundary-edge membership establish the converse.
-/
theorem face_intersections (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (separated : NonneighborDisjoint polygon collar) :
    FaceIntersections polygon collar := by
  intro first last point
  constructor
  · intro members
    have firstEq : Code.encode (IndexedQuadrilaterals.edgeIndex first)
        (IndexedQuadrilaterals.sideIndex first) = first := Code.encode_decode (by decide) first
    have lastEq : Code.encode (IndexedQuadrilaterals.edgeIndex last)
        (IndexedQuadrilaterals.sideIndex last) = last := Code.encode_decode (by decide) last
    have firstMember := Eq.mpr (congrArg (fun index => FaceContains polygon collar index point) firstEq) members.1
    have lastMember := Eq.mpr (congrArg (fun index => FaceContains polygon collar index point) lastEq) members.2
    have contact := face_contact_encoded polygon collar separated (IndexedQuadrilaterals.edgeIndex first)
      (IndexedQuadrilaterals.edgeIndex last) (IndexedQuadrilaterals.sideIndex first)
      (IndexedQuadrilaterals.sideIndex last) point ⟨firstMember, lastMember⟩
    exact Eq.mp (congrArg₂ (fun left right => FaceContact polygon collar left right point) firstEq lastEq) contact
  · exact Rational.Triangulation.FaceContact.members

/-- The encoded face's source segment reads its same original cached boundary edge.

Finite-pair readback keeps the bounded edge position. The original paired
cyclic closure then identifies the next stored source with the original
target; both transports act on that one scalar line point.
-/
theorem source_line_encode (polygon : Polygon path) (edge : Fin polygon.joinedReadings.length)
    (side : Fin 2) (time : Fraction.Rational) :
    let decoded := IndexedQuadrilaterals.edgeIndex (Code.encode edge side)
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos decoded
    let source := (polygon.joinedReadings[decoded.val]'decoded.isLt).2.1.1
    let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
    Affine.line source (target - source) time =
      Affine.line (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1
        ((polygon.joinedReadings[edge.val]'edge.isLt).2.2.1 -
          (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1) time := by
  have indexEq := IndexedQuadrilaterals.edgeIndex_encode edge side
  have pointEq := congrArg (fun position : Fin polygon.joinedReadings.length =>
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos position
    Affine.line (polygon.joinedReadings[position.val]'position.isLt).2.1.1
      ((polygon.joinedReadings[next.val]'next.isLt).2.1.1 -
        (polygon.joinedReadings[position.val]'position.isLt).2.1.1) time) indexEq
  have targetEq := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos edge)
  exact pointEq.trans (congrArg (fun target =>
    Affine.line (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1
      (target - (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1) time) targetEq).symm

/-- A larger error tolerance preserves each original boundary-point witness. -/
theorem near_boundary_mono (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) {first last : Fraction.Rational}
    (near : NearBoundary polygon collar first) (bounded : first ≤ last) : NearBoundary polygon collar last := by
  intro index outer inner outerUnit innerUnit
  obtain ⟨time, unit, close⟩ := near index outer inner outerUnit innerUnit
  exact ⟨time, unit, close.trans_le bounded⟩

/-- Every filled face belongs to the same retained original branch neighborhood.

Membership keeps the actual bounded face and its original rational point.
The source box belongs to the overlap packet's own cap and branch occurrence,
so the original inverse coordinate can consume the resulting containment.
-/
@[expose] def ChartContains (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Prop :=
  ∀ (index : Fin (2 * polygon.joinedReadings.length)) (point : Canonical),
    FaceContains polygon collar index point →
      (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains point

/-- Paying the retained cap's strict chart margin puts every actual filled face in that original source box. -/
theorem chart_contains_of_near (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (near : NearBoundary polygon collar
      ((Box.Interior.strictBoxGap overlaps.cap.box
        (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index) / 2) ^ 2)) :
    ChartContains polygon collar := by
  intro index point member
  obtain ⟨outer, inner, outerUnit, innerUnit, same⟩ := member
  obtain ⟨time, unit, close⟩ := near index outer inner outerUnit innerUnit
  let edge := IndexedQuadrilaterals.edgeIndex index
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos edge
  let source := (polygon.joinedReadings[edge.val]'edge.isLt).2.1.1
  let target := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  have joined := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos edge)
  have included : (source, target) ∈ polygon.joinedParameterEdges := by
    rewrite [polygon.joinedParameterEdges_eq]
    exact List.Map.mem_map.mpr ⟨polygon.joinedReadings[edge.val]'edge.isLt, List.getElem_mem edge.isLt,
      Prod.ext rfl joined⟩
  have referenceInside := polygon.joined_parameter_inside included unit
  have pointClose := (congrArg (fun value => Norm.Basic.normSq
    (value - Affine.line source (target - source) time)) same).symm.trans_lt close
  exact Box.Interior.contains_of_normSq_sub_le_halfGap overlaps.cap.strict_neighborhood
    referenceInside pointClose.le

/-- A larger pointwise allowance preserves each retained offset's same original source comparison. -/
theorem inner_close_mono (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) {first last : Fraction.Rational}
    (close : InnerClose polygon collar first) (bounded : first ≤ last) : InnerClose polygon collar last :=
  fun index => (close index).trans_le bounded

/-- Paying a quarter of the retained boundary clearance separates every nonneighboring filled quadrilateral.

A shared point would be close to both of its own original boundary edges.
The squared triangle inequality would put those independent edge readings
strictly below their same retained clearance, contradicting its certificate.
-/
theorem nonneighbor_disjoint_of_near (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (clearance : polygon.NonneighborClearance)
    (near : NearBoundary polygon collar (clearance.val / 4)) : NonneighborDisjoint polygon collar := by
  intro first last different notNext notPrevious point common
  obtain ⟨firstSide, firstOuter, firstInner, firstOuterUnit, firstInnerUnit, firstEq⟩ := common.1
  obtain ⟨lastSide, lastOuter, lastInner, lastOuterUnit, lastInnerUnit, lastEq⟩ := common.2
  obtain ⟨firstTime, firstUnit, firstNear⟩ := near (Code.encode first firstSide)
    firstOuter firstInner firstOuterUnit firstInnerUnit
  obtain ⟨lastTime, lastUnit, lastNear⟩ := near (Code.encode last lastSide)
    lastOuter lastInner lastOuterUnit lastInnerUnit
  let firstPoint := Affine.line (polygon.joinedReadings[first.val]'first.isLt).2.1.1
    ((polygon.joinedReadings[first.val]'first.isLt).2.2.1 -
      (polygon.joinedReadings[first.val]'first.isLt).2.1.1) firstTime
  let lastPoint := Affine.line (polygon.joinedReadings[last.val]'last.isLt).2.1.1
    ((polygon.joinedReadings[last.val]'last.isLt).2.2.1 -
      (polygon.joinedReadings[last.val]'last.isLt).2.1.1) lastTime
  have firstClose : Norm.Basic.normSq (point - firstPoint) < clearance.val / 4 :=
    (congrArg₂ (fun value source : Canonical => Norm.Basic.normSq (value - source)) firstEq
      (source_line_encode polygon first firstSide firstTime)).symm.trans_lt firstNear
  have lastClose : Norm.Basic.normSq (point - lastPoint) < clearance.val / 4 :=
    (congrArg₂ (fun value source : Canonical => Norm.Basic.normSq (value - source)) lastEq
      (source_line_encode polygon last lastSide lastTime)).symm.trans_lt lastNear
  have lower := clearance.property.2 first last ⟨different, notNext, notPrevious⟩ firstTime lastTime firstUnit lastUnit
  have sum := Arithmetic.add_lt_add_direct
    ((Norm.Bounds.normSq_sub_symm firstPoint point).trans_lt firstClose) lastClose
  have payment : 2 * (clearance.val / 4 + clearance.val / 4) = clearance.val :=
    (show 2 * (clearance.val / 4 + clearance.val / 4) = (clearance.val / 4) * 4 by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  have upper := (Norm.Bounds.normSq_sub_le_via firstPoint point lastPoint).trans_lt
    ((Arithmetic.mul_lt_mul_of_pos_left_direct (show (0 : Fraction.Rational) < 2 by decide) sum).trans_eq payment)
  exact upper.not_ge lower

/-- Read the original inner boundary edge from the same cached count and retained inner coordinates.

The finite successor uses the collar's stored count. Exact bounded-index
transports retain the original polygon positions without reading its word
or recomputing the offset bank for a later parameter request.
-/
def innerPoint (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) : Canonical :=
  let positive : 0 < collar.count := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let next := Successor.cyclicSuccessor positive (Fin.cast collar.count_eq.symm index)
  Affine.line (collar.inner index) (collar.inner (Fin.cast collar.count_eq next) - collar.inner index) time

/-- The cached successor reads the same original directed inner edge at every rational parameter.

The retained count equality transports the original bounded index in both
directions. Its successor is the same original cyclic successor.
-/
theorem inner_point_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) (time : Fraction.Rational) :
    innerPoint polygon collar index time =
      Affine.line (collar.inner index)
        (collar.inner (Successor.cyclicSuccessor polygon.joinedReadings_pos index) - collar.inner index) time := by
  have aligned {count : Nat} (same : count = polygon.joinedReadings.length) (positive : 0 < count) :
      Fin.cast same (Successor.cyclicSuccessor positive (Fin.cast same.symm index)) =
        Successor.cyclicSuccessor polygon.joinedReadings_pos index := by
    cases same
    rfl
  exact congrArg (fun next => Affine.line (collar.inner index) (collar.inner next - collar.inner index) time)
    (aligned collar.count_eq _)

/-- Parameter zero retains the original starting inner coordinate. -/
private theorem inner_point_zero (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) :
    innerPoint polygon collar index 0 = collar.inner index :=
  (inner_point_eq polygon collar index 0).trans (Affine.line_zero _ _)

/-- Parameter one retains the original successor's inner coordinate. -/
private theorem inner_point_one (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) :
    innerPoint polygon collar index 1 =
      collar.inner (Successor.cyclicSuccessor polygon.joinedReadings_pos index) :=
  (inner_point_eq polygon collar index 1).trans (Affine.line_one _ _)

/-- Every inner-edge reading belongs to its own original filled quadrilateral.

Outer parameter one in the second stored triangle follows the two retained
inner vertices. The original unit parameter supplies filled-face membership.
-/
theorem inner_point_quad (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    QuadContains polygon collar index (innerPoint polygon collar index time) := by
  refine ⟨1, 1, time, by decide, unit, ?_⟩
  exact (quad_points polygon collar index 1 time).2.trans
    ((Affine.Triangle.point_one _ _ _ _).trans (inner_point_eq polygon collar index time).symm)

/-- Every point of the retained radial seam has zero projection along that same original corner normal.

Both original seam endpoints have zero projection. Their affine projection
identity therefore vanishes at every displayed rational parameter.
-/
private theorem seam_projection_zero (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) (time : Fraction.Rational) :
    let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
    Rational.Polygon.Collar.projection source (Affine.line source (collar.inner index - source) time)
      (directions.get index).val = 0 := by
  have zero := (seam_sides polygon collar index).1
  have sourceZero : Rational.Polygon.Collar.projection
      (polygon.joinedReadings[index.val]'index.isLt).2.1.1
      (polygon.joinedReadings[index.val]'index.isLt).2.1.1 (directions.get index).val = 0 := by
    dsimp [Rational.Polygon.Collar.projection]
    ring1
  exact (Rational.Polygon.Collar.projection_line _ _ _ _ time).trans (by rewrite [sourceZero, zero]; ring1)

/-- An inner edge reaches its starting seam only at its original zero parameter.

The starting inner vertex has zero normal projection and the next inner
vertex has strictly positive projection. Scalar cancellation fixes the parameter.
-/
private theorem inner_point_start_time (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) (time : Fraction.Rational)
    (onSeam : Rational.Polygon.Collar.projection (polygon.joinedReadings[index.val]'index.isLt).2.1.1
      (innerPoint polygon collar index time) (directions.get index).val = 0) : time = 0 := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
  let normal := (directions.get index).val
  have sides := seam_sides polygon collar index
  have reading : Rational.Polygon.Collar.projection source (innerPoint polygon collar index time) normal =
      time * Rational.Polygon.Collar.projection source (collar.inner next) normal :=
    (congrArg (fun point => Rational.Polygon.Collar.projection source point normal)
      (inner_point_eq polygon collar index time)).trans
        ((Rational.Polygon.Collar.projection_line _ _ _ _ time).trans (by rewrite [sides.1]; ring1))
  exact Fraction.Field.mul_right_cancel_of_ne sides.2.1.ne'
    (reading.symm.trans (onSeam.trans (Fraction.Field.zero_mul_direct _).symm))

/-- An inner edge reaches its ending seam only at its original unit parameter.

The original ending normal gives a nonzero projection at the starting
inner vertex and zero at the ending vertex. Its affine reading can vanish
only when the starting weight is zero.
-/
private theorem inner_point_finish_time (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) (time : Fraction.Rational)
    (onSeam :
      let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
      Rational.Polygon.Collar.projection (polygon.joinedReadings[next.val]'next.isLt).2.1.1
        (innerPoint polygon collar index time) (directions.get next).val = 0) : time = 1 := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let source := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  let normal := (directions.get next).val
  have sides := seam_sides polygon collar index
  have nextSides := seam_sides polygon collar next
  have opposite : Rational.Polygon.Collar.projection (collar.inner index) source normal =
      -Rational.Polygon.Collar.projection source (collar.inner index) normal := by
    dsimp [Rational.Polygon.Collar.projection]
    ring1
  have nonzero : Rational.Polygon.Collar.projection source (collar.inner index) normal ≠ 0 := by
    intro zero
    exact sides.2.2.ne' (opposite.trans ((congrArg (fun value => -value) zero).trans (by ring1)))
  have reading : Rational.Polygon.Collar.projection source (innerPoint polygon collar index time) normal =
      (1 - time) * Rational.Polygon.Collar.projection source (collar.inner index) normal :=
    (congrArg (fun point => Rational.Polygon.Collar.projection source point normal)
      (inner_point_eq polygon collar index time)).trans
        ((Rational.Polygon.Collar.projection_line _ _ _ _ time).trans (by rewrite [nextSides.1]; ring1))
  have complement : 1 - time = 0 := Fraction.Field.mul_right_cancel_of_ne nonzero
    (reading.symm.trans (onSeam.trans (Fraction.Field.zero_mul_direct _).symm))
  calc
    time = 1 - (1 - time) := by ring1
    _ = 1 - 0 := congrArg (fun value => 1 - value) complement
    _ = 1 := by ring1

/-- Coincident readings on one retained inner edge have identical original parameters.

The strict starting-seam projection makes the actual inner displacement
nonzero. Affine injectivity then identifies the two scalar parameters.
-/
private theorem inner_point_injective (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) :
    Function.Injective (innerPoint polygon collar index) := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let source := (polygon.joinedReadings[index.val]'index.isLt).2.1.1
  let normal := (directions.get index).val
  have sides := seam_sides polygon collar index
  have nonzero : collar.inner next - collar.inner index ≠ 0 := by
    intro zero
    have projected := congrArg (fun direction : Canonical => direction.re * normal.re + direction.im * normal.im) zero
    have targetZero : Rational.Polygon.Collar.projection source (collar.inner next) normal = 0 := by
      calc
        _ = Rational.Polygon.Collar.projection source (collar.inner index) normal +
            ((collar.inner next - collar.inner index).re * normal.re +
              (collar.inner next - collar.inner index).im * normal.im) := by
          simp only [Rational.Polygon.Collar.projection, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
          ring1
        _ = 0 := by rewrite [sides.1, projected]; change 0 + (0 * normal.re + 0 * normal.im) = 0; ring1
    exact sides.2.1.ne' targetZero
  intro first last same
  exact Affine.line_injective (collar.inner index) (collar.inner next - collar.inner index) nonzero
    ((inner_point_eq polygon collar index first).symm.trans
      (same.trans (inner_point_eq polygon collar index last)))

/-- Neighboring retained inner edges meet only at their same original successor endpoint.

The original filled quadrilaterals meet exactly on their retained radial
seam. Zero projection at that common reading forces the incoming unit
parameter and the outgoing zero parameter.
-/
private theorem inner_adjacent_parameters (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (same : innerPoint polygon collar index firstTime =
      innerPoint polygon collar (Successor.cyclicSuccessor polygon.joinedReadings_pos index) lastTime) :
    firstTime = 1 ∧ lastTime = 0 := by
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let source := (polygon.joinedReadings[next.val]'next.isLt).2.1.1
  let normal := (directions.get next).val
  have firstMember := inner_point_quad polygon collar index firstUnit
  have lastMember := inner_point_quad polygon collar next lastUnit
  obtain ⟨time, _unit, seamEq⟩ := (adjacent_intersections polygon collar index
    (innerPoint polygon collar index firstTime)).mp ⟨firstMember,
      Eq.mp (congrArg (fun point => QuadContains polygon collar next point) same.symm) lastMember⟩
  have firstZero : Rational.Polygon.Collar.projection source (innerPoint polygon collar index firstTime) normal = 0 :=
    (congrArg (fun point => Rational.Polygon.Collar.projection source point normal) seamEq).symm.trans
      (seam_projection_zero polygon collar next time)
  have lastZero := (congrArg (fun point => Rational.Polygon.Collar.projection source point normal) same).symm.trans
    firstZero
  exact ⟨inner_point_finish_time polygon collar index firstTime firstZero,
    inner_point_start_time polygon collar next lastTime lastZero⟩

/-- The retained inner boundary has exactly its original directed cyclic endpoint identifications.

All bounded edge occurrences retain their original positions and cached
vertices. Independent unit parameters coincide precisely on the same edge
at the same parameter or at the shared unit and zero endpoints of cyclic
neighbors; no other inner-edge meeting is admitted.
-/
@[expose] def InnerEmbedded (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) : Prop :=
  ∀ (first last : Fin polygon.joinedReadings.length) (firstTime lastTime : Fraction.Rational),
    (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
      (innerPoint polygon collar first firstTime = innerPoint polygon collar last lastTime ↔
        (first = last ∧ firstTime = lastTime) ∨
          (Successor.cyclicSuccessor polygon.joinedReadings_pos first = last ∧ firstTime = 1 ∧ lastTime = 0) ∨
            (Successor.cyclicSuccessor polygon.joinedReadings_pos last = first ∧ firstTime = 0 ∧ lastTime = 1))

/-- Separated original quadrilaterals make their same retained inner boundary an embedded polygon.

Each edge is injective, neighboring edges have their exact common endpoint,
and separated nonneighbors have no common filled point. These cases exhaust
the original bounded positions and retain both independent unit parameters.
-/
theorem inner_embedded (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (separated : NonneighborDisjoint polygon collar) :
    InnerEmbedded polygon collar := by
  intro first last firstTime lastTime firstUnit lastUnit
  constructor
  · intro same
    by_cases equal : first = last
    · cases equal
      exact Or.inl ⟨rfl, inner_point_injective polygon collar first same⟩
    · by_cases nextEq : Successor.cyclicSuccessor polygon.joinedReadings_pos first = last
      · have times := inner_adjacent_parameters polygon collar first firstUnit lastUnit
          (same.trans (congrArg (fun index => innerPoint polygon collar index lastTime) nextEq).symm)
        exact Or.inr (Or.inl ⟨nextEq, times.1, times.2⟩)
      · by_cases previousEq : Successor.cyclicSuccessor polygon.joinedReadings_pos last = first
        · have times := inner_adjacent_parameters polygon collar last lastUnit firstUnit
            (same.symm.trans (congrArg (fun index => innerPoint polygon collar index firstTime) previousEq).symm)
          exact Or.inr (Or.inr ⟨previousEq, times.2, times.1⟩)
        · exact (separated first last equal nextEq previousEq (innerPoint polygon collar first firstTime)
            ⟨inner_point_quad polygon collar first firstUnit,
              Eq.mp (congrArg (fun point => QuadContains polygon collar last point) same.symm)
                (inner_point_quad polygon collar last lastUnit)⟩).elim
  · rintro (⟨rfl, rfl⟩ | ⟨nextEq, rfl, rfl⟩ | ⟨previousEq, rfl, rfl⟩)
    · rfl
    · exact (inner_point_one polygon collar first).trans
        ((congrArg collar.inner nextEq).trans (inner_point_zero polygon collar last).symm)
    · exact ((inner_point_one polygon collar last).trans
        ((congrArg collar.inner previousEq).trans (inner_point_zero polygon collar first).symm)).symm

/-- The same retained inner-edge embedding gives the complete original coordinate-boundary intersection law. -/
theorem InnerEmbedded.coordinates (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (embedded : InnerEmbedded polygon collar) :
    Rational.Polygon.Boundary.Embedded polygon.joinedReadings_pos (fun index => collar.inner index) := by
  intro first last firstTime lastTime firstUnit lastUnit
  constructor
  · intro same
    exact (embedded first last firstTime lastTime firstUnit lastUnit).mp
      ((inner_point_eq polygon collar first firstTime).trans
        (same.trans (inner_point_eq polygon collar last lastTime).symm))
  · intro contact
    exact (inner_point_eq polygon collar first firstTime).symm.trans
      (((embedded first last firstTime lastTime firstUnit lastUnit).mpr contact).trans
        (inner_point_eq polygon collar last lastTime))

/-- An original outer coordinate differs from every retained inner coordinate.

Equal positions are separated by a positive face area. Neighboring
positions have a strict original seam projection. A coincidence at
nonneighboring positions would belong to both separated filled quads.
-/
private theorem outer_inner_ne (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (separated : NonneighborDisjoint polygon collar)
    (first last : Fin polygon.joinedReadings.length) :
    (polygon.joinedReadings[first.val]'first.isLt).2.1.1 ≠ collar.inner last := by
  intro same
  by_cases equal : first = last
  · cases equal
    exact radial_corners_ne polygon collar first same
  · by_cases forward : Successor.cyclicSuccessor polygon.joinedReadings_pos first = last
    · subst last
      have positive := (seam_sides polygon collar first).2.1
      have sourceZero : Rational.Polygon.Collar.projection
          (polygon.joinedReadings[first.val]'first.isLt).2.1.1
          (polygon.joinedReadings[first.val]'first.isLt).2.1.1 (directions.get first).val = 0 := by
        dsimp [Rational.Polygon.Collar.projection]
        ring1
      have projected := congrArg (fun candidate : Canonical => Rational.Polygon.Collar.projection
        (polygon.joinedReadings[first.val]'first.isLt).2.1.1 candidate (directions.get first).val) same
      exact positive.ne' (projected.symm.trans sourceZero)
    · by_cases backward : Successor.cyclicSuccessor polygon.joinedReadings_pos last = first
      · subst first
        have positive := (seam_sides polygon collar last).2.2
        have sourceZero : Rational.Polygon.Collar.projection (collar.inner last) (collar.inner last)
            (directions.get (Successor.cyclicSuccessor polygon.joinedReadings_pos last)).val = 0 := by
          dsimp [Rational.Polygon.Collar.projection]
          ring1
        have projected := congrArg (fun candidate : Canonical => Rational.Polygon.Collar.projection
          (collar.inner last) candidate
          (directions.get (Successor.cyclicSuccessor polygon.joinedReadings_pos last)).val) same
        exact positive.ne' (projected.trans sourceZero)
      · have firstMember : FaceContains polygon collar (Code.encode first (0 : Fin 2))
            (polygon.joinedReadings[first.val]'first.isLt).2.1.1 :=
          ⟨1, 0, by decide, by decide, (quad_points polygon collar first 1 0).1.trans
            ((Affine.Triangle.point_one _ _ _ _).trans (Affine.line_zero _ _))⟩
        have lastMember : FaceContains polygon collar (Code.encode last (0 : Fin 2)) (collar.inner last) :=
          ⟨1, 1, by decide, by decide, (quad_points polygon collar last 1 1).1.trans
            ((Affine.Triangle.point_one _ _ _ _).trans (Affine.line_one _ _))⟩
        have lastAt := Eq.mpr (congrArg (FaceContains polygon collar (Code.encode last (0 : Fin 2))) same)
          lastMember
        exact separated first last equal forward backward _ ⟨⟨0, firstMember⟩, ⟨0, lastAt⟩⟩

/-- Embeddedness of the retained inner boundary separates its original zero-parameter vertices. -/
private theorem inner_coordinates_injective (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (separated : NonneighborDisjoint polygon collar) :
    Function.Injective collar.inner := by
  intro first last same
  have reading := (inner_point_zero polygon collar first).trans
    (same.trans (inner_point_zero polygon collar last).symm)
  have cases := (inner_embedded polygon collar separated first last 0 0 (by decide) (by decide)).mp reading
  rcases cases with ⟨equal, _times⟩ | ⟨_next, impossible, _last⟩ | ⟨_previous, _first, impossible⟩
  · exact equal
  · exact (Fraction.Field.zero_ne_one impossible).elim
  · exact (Fraction.Field.zero_ne_one impossible).elim

/-- Distinct original vertices of the separated embedded collar have distinct actual retained coordinates.

The original doubled-bank layer cases preserve every bounded index. Outer
coordinates use the original polygon's source injectivity; inner coordinates
use their retained boundary's zero-parameter law. Strict seam projections
and filled-quad separation exclude all cross-layer coincidences.
-/
theorem vertex_injective (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (embedded : polygon.Embedded)
    (separated : NonneighborDisjoint polygon collar) : Function.Injective (vertex polygon collar) := by
  intro first last same
  rcases IndexedQuadrilaterals.vertex_cases first with ⟨first, rfl⟩ | ⟨first, rfl⟩
  · rcases IndexedQuadrilaterals.vertex_cases last with ⟨last, rfl⟩ | ⟨last, rfl⟩
    · rewrite [vertex_outer, vertex_outer] at same
      exact congrArg IndexedQuadrilaterals.outerIndex (polygon.joined_source_injective embedded first last same)
    · rewrite [vertex_outer, vertex_inner] at same
      exact (outer_inner_ne polygon collar separated first last same).elim
  · rcases IndexedQuadrilaterals.vertex_cases last with ⟨last, rfl⟩ | ⟨last, rfl⟩
    · rewrite [vertex_inner, vertex_outer] at same
      exact (outer_inner_ne polygon collar separated last first same.symm).elim
    · rewrite [vertex_inner, vertex_inner] at same
      exact congrArg IndexedQuadrilaterals.innerIndex (inner_coordinates_injective polygon collar separated same)

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
