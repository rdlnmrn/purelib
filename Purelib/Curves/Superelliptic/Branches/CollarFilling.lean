module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Data.Fin.Cyclic.Reversal
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Reverse
import Purelib.Data.List.Reverse
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Triangulation.Map
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Mesh.EdgeCancellation.PairedBoundary
public import Purelib.Topology.Polygon.Stokes.Append
import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles
import Purelib.Tactic.QuotientFreeOmega

/-!
# The original inner filling in its retained collar

The anchored opposite inner word has precisely the reverse directed boundary
of the stored inner collar cycle. Mapping its original filling into the same
second vertex layer retains every face and signed internal occurrence.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)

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
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

namespace Collar

open Purelib.Data.List
open Purelib.Geometry.Rational.Affine

/-- Equal finite bounds preserve the same original cyclic successor. -/
private theorem successor_cast {source target : Nat} (same : source = target)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) (index : Fin source) :
    Fin.cast same (Successor.cyclicSuccessor sourcePositive index) =
      Successor.cyclicSuccessor targetPositive (Fin.cast same index) := by
  cases same
  rfl

/-- Equal finite bounds preserve anchored reversal of the same original bounded occurrence. -/
private theorem reversal_cast {source target : Nat} (same : source = target)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) (index : Fin source) :
    Fin.cast same (Reversal.index sourcePositive index) =
      Reversal.index targetPositive (Fin.cast same index) := by
  cases same
  rfl

/-- Anchored reversal of the next original vertex is the complementary edge position. -/
private theorem reversal_successor_eq_rev {count : Nat} (positive : 0 < count) (index : Fin count) :
    Reversal.index positive (Successor.cyclicSuccessor positive index) = index.rev := by
  have next : (Successor.cyclicSuccessor positive index).val =
      if index.val + 1 < count then index.val + 1 else 0 := by
    unfold Successor.cyclicSuccessor
    split <;> rfl
  have bound := index.isLt
  apply Fin.ext
  rewrite [Reversal.index_val, next]
  change (if (if index.val + 1 < count then index.val + 1 else 0) = 0 then 0
    else count - (if index.val + 1 < count then index.val + 1 else 0)) = count - (index.val + 1)
  repeat' split
  all_goals omega0

/-- The same anchored opposite inner word has exactly the reversed directed cached inner boundary.

Both edge lists retain their original bounded labels and complete order.
The zero anchor agrees exactly: the first filling edge is the reverse of
the last forward collar edge, so no cyclic rotation is introduced.
-/
theorem innerWord_boundary_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) :
    (Stokes.VertexWord.boundary values).map
        (VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex) =
      (innerBoundary polygon collar).reverse.map Stokes.OrientedEdge.reverse := by
  let rootPositive := Nat.zero_lt_succ (collar.count - 3 + 2)
  let countPositive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let same := (innerWord_count polygon collar).trans collar.count_eq
  let edges : Fin polygon.joinedReadings.length →
      Stokes.OrientedEdge (2 * polygon.joinedReadings.length) := fun index =>
    ⟨IndexedQuadrilaterals.innerIndex index,
      IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos index)⟩
  have cached : innerBoundary polygon collar = List.ofFn edges :=
    (innerBoundary_eq polygon collar).trans (OfFn.Basic.ofFn_congr fun index =>
      IndexedQuadrilaterals.cyclic_inner_edge polygon.joinedReadings_pos collar.mesh collar.faces_eq index)
  have label (index : Fin (collar.count - 3 + 3)) : innerWord polygon collar index =
      Reversal.index polygon.joinedReadings_pos (Fin.cast same index) :=
    (innerWord_apply polygon collar index).trans
      ((reversal_cast collar.count_eq countPositive polygon.joinedReadings_pos
        (Fin.cast (innerWord_count polygon collar) index)).trans
          (congrArg (Reversal.index polygon.joinedReadings_pos) (Fin.ext rfl)))
  calc
    (Stokes.VertexWord.boundary values).map
        (VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex) =
        (Stokes.VertexWord.boundary (innerWord polygon collar)).map
          (VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex) :=
      congrArg (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
        (Stokes.VertexWord.boundary word).map
          (VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex)) word_eq
    _ = List.ofFn (fun index : Fin (collar.count - 3 + 3) =>
        VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex
          (⟨innerWord polygon collar index,
            innerWord polygon collar (Successor.cyclicSuccessor rootPositive index)⟩ :
              Stokes.OrientedEdge polygon.joinedReadings.length)) := by
      exact (congrArg (fun boundary : List (Stokes.OrientedEdge polygon.joinedReadings.length) =>
        boundary.map (VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex))
          (Stokes.VertexWord.boundary_eq_ofFn rootPositive (innerWord polygon collar))).trans
            OfFn.Basic.map_ofFn
    _ = List.ofFn (fun index : Fin polygon.joinedReadings.length => (edges index.rev).reverse) := by
      apply OfFn.Basic.ofFn_congr_size same
      intro first last scalar
      have original : Fin.cast same first = last := Fin.ext scalar
      have next : Fin.cast same (Successor.cyclicSuccessor rootPositive first) =
          Successor.cyclicSuccessor polygon.joinedReadings_pos last :=
        (successor_cast same rootPositive polygon.joinedReadings_pos first).trans
          (congrArg (Successor.cyclicSuccessor polygon.joinedReadings_pos) original)
      have firstReading : innerWord polygon collar first =
          Successor.cyclicSuccessor polygon.joinedReadings_pos last.rev := by
        have reversed := Reversal.successor_index_successor polygon.joinedReadings_pos last
        rewrite [reversal_successor_eq_rev] at reversed
        exact (label first).trans
          ((congrArg (Reversal.index polygon.joinedReadings_pos) original).trans reversed.symm)
      have lastReading : innerWord polygon collar (Successor.cyclicSuccessor rootPositive first) = last.rev :=
        (label (Successor.cyclicSuccessor rootPositive first)).trans
          ((congrArg (Reversal.index polygon.joinedReadings_pos) next).trans
            (reversal_successor_eq_rev polygon.joinedReadings_pos last))
      change (⟨IndexedQuadrilaterals.innerIndex (innerWord polygon collar first),
        IndexedQuadrilaterals.innerIndex
          (innerWord polygon collar (Successor.cyclicSuccessor rootPositive first))⟩ :
            Stokes.OrientedEdge (2 * polygon.joinedReadings.length)) =
        ⟨IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos last.rev),
          IndexedQuadrilaterals.innerIndex last.rev⟩
      rewrite [firstReading, lastReading]
      rfl
    _ = (List.ofFn edges).reverse.map Stokes.OrientedEdge.reverse := by
      rewrite [Reverse.map_reverse, OfFn.Basic.map_ofFn, OfFn.reverse_ofFn]
      rfl
    _ = (innerBoundary polygon collar).reverse.map Stokes.OrientedEdge.reverse :=
      congrArg (fun boundary => boundary.reverse.map Stokes.OrientedEdge.reverse) cached.symm

/-- The original cached outer collar word contains no pair of opposite occurrences.

The retained simple-cycle decomposition excludes opposite directions in
its complete boundary. Restricting that same absence to its original
outer component supplies the reduced word without a cancellation scan.
-/
theorem outerBoundary_reduced (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) :
    (outerBoundary polygon collar).Pairwise (fun first last => first ≠ last.reverse) := by
  have original {edge : Stokes.OrientedEdge (2 * polygon.joinedReadings.length)}
      (member : edge ∈ outerBoundary polygon collar) : edge ∈ collar.cycles.val.cycles.flatten := by
    rewrite [cycles_eq polygon collar]
    exact Membership.mem_append.mpr (.inl member)
  exact EdgeCancellation.reduced_of_reverse_absent _ (fun _ member opposite =>
    collar.cycles.val.no_reverse (original member) (original opposite))

namespace InnerFilling

/-- Map the same original inner mesh using its retained count as every executable vertex bound. -/
private def mapInner {originalCount faceCount : Nat} (count : Nat) (same : count = originalCount)
    (mesh : Stokes.Triangulation originalCount faceCount) : Stokes.Triangulation (2 * originalCount) faceCount :=
  let retained := Eq.ndrec (motive := fun size => Stokes.Triangulation size faceCount) mesh same.symm
  let mapped := retained.map (IndexedQuadrilaterals.innerIndex (count := count))
  Eq.ndrec (motive := fun size => Stokes.Triangulation (2 * size) faceCount) mapped same

/-- Transporting the vertex bound preserves the complete original inner-layer mapping. -/
private theorem mapInner_eq {originalCount faceCount : Nat} (count : Nat) (same : count = originalCount)
    (mesh : Stokes.Triangulation originalCount faceCount) :
    mapInner count same mesh = mesh.map IndexedQuadrilaterals.innerIndex := by
  cases same
  rfl

/-- Place the same original successful filling in the retained collar's second vertex layer.

The original mesh is a value argument to its existing vertex-map operation.
Every bounded face, boundary occurrence and signed internal representative
is mapped once, with its original incidence witness and face count. The
retained count is captured before the mapping callbacks read any vertex.
-/
def inCollar (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) :
    Stokes.Triangulation (2 * polygon.joinedReadings.length) (collar.count - 3 + 1) :=
  mapInner collar.count collar.count_eq filled.val.1.val

/-- Each bounded face reads the same original filling triangle in the collar's inner layer. -/
theorem inCollar_faces (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (index : Fin (collar.count - 3 + 1)) :
    (inCollar polygon collar filled).faces index =
      VertexSewing.OrientedTriangle.map IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces index) := by
  unfold inCollar
  exact (congrArg (fun mesh => mesh.faces index)
    (mapInner_eq collar.count collar.count_eq filled.val.1.val)).trans
      (Stokes.Triangulation.map_faces filled.val.1.val IndexedQuadrilaterals.innerIndex index)

/-- The embedded filling boundary retains the same original signed occurrences in order. -/
theorem inCollar_boundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) :
    (inCollar polygon collar filled).boundary =
      filled.val.1.val.boundary.map (VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex) :=
  (congrArg Stokes.Triangulation.boundary
    (mapInner_eq collar.count collar.count_eq filled.val.1.val)).trans
      (Stokes.Triangulation.map_boundary filled.val.1.val IndexedQuadrilaterals.innerIndex)

/-- The embedded filling retains exactly its original ordered signed internal representatives. -/
theorem inCollar_internalEdges (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) :
    (inCollar polygon collar filled).internalEdges =
      filled.val.1.val.internalEdges.map (VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex) :=
  (congrArg Stokes.Triangulation.internalEdges
    (mapInner_eq collar.count collar.count_eq filled.val.1.val)).trans
      (Stokes.Triangulation.map_internalEdges filled.val.1.val IndexedQuadrilaterals.innerIndex)

/-- The original filling's positive faces stay positive in the same retained collar coordinate bank. -/
theorem inCollar_positive (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (index : Fin (collar.count - 3 + 1)) :
    0 < Triangle.determinant
      (vertex polygon collar ((inCollar polygon collar filled).faces index).first)
      (vertex polygon collar ((inCollar polygon collar filled).faces index).second)
      (vertex polygon collar ((inCollar polygon collar filled).faces index).third) := by
  rewrite [inCollar_faces polygon collar filled index]
  change 0 < Triangle.determinant
    (vertex polygon collar (IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces index).first))
    (vertex polygon collar (IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces index).second))
    (vertex polygon collar (IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces index).third))
  rewrite [vertex_inner, vertex_inner, vertex_inner]
  exact filled.val.1.property.2 index

/-- The same original inner-filling contacts remain exact in the retained collar vertex bank.

The original successful mesh supplies its existing face-intersection
certificate. Mapping each label to its same inner-layer coordinate retains
the original bounded faces, shared corners and opposite edge parameters.
-/
theorem inCollar_intersections (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) :
    Rational.Triangulation.FaceIntersections (vertex polygon collar) (inCollar polygon collar filled) := by
  have mapped := filled.property.map_vertices (fun index => collar.inner index) (vertex polygon collar)
    IndexedQuadrilaterals.innerIndex (vertex_inner polygon collar) filled.val.1.val
  unfold inCollar
  exact Eq.mpr (congrArg (Rational.Triangulation.FaceIntersections (vertex polygon collar))
    (mapInner_eq collar.count collar.count_eq filled.val.1.val)) mapped

/-- The same retained filling attaches to exactly the opposite directed stored inner collar boundary. -/
theorem inCollar_boundary_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) :
    (inCollar polygon collar filled).boundary =
      (innerBoundary polygon collar).reverse.map Stokes.OrientedEdge.reverse :=
  (inCollar_boundary polygon collar filled).trans
    ((congrArg (fun boundary => boundary.map
      (VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex)) filled.val.1.property.1).trans
        (innerWord_boundary_eq polygon collar values word_eq))

/-- Append the original collar and its same retained inner filling with their cached face counts. -/
private def joinedMesh (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) :
    Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (2 * collar.count + (collar.count - 3 + 1)) :=
  let collarCount := 2 * collar.count
  let fillingCount := collar.count - 3 + 1
  let retained := Eq.ndrec (motive := fun count =>
    Stokes.Triangulation (2 * polygon.joinedReadings.length) count) collar.mesh
      (congrArg (fun count => 2 * count) collar.count_eq.symm)
  let inward := inCollar polygon collar filled
  Stokes.Triangulation.append collarCount fillingCount retained inward

/-- The appended first block reads the same original collar face through its count identity. -/
private theorem joinedMesh_left (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (index : Fin (2 * collar.count)) :
    (joinedMesh polygon collar filled).faces (Fin.castAdd (collar.count - 3 + 1) index) =
      collar.mesh.faces (Fin.cast (congrArg (fun count => 2 * count) collar.count_eq) index) := by
  unfold joinedMesh
  exact (Stokes.Triangulation.append_left _ _ _ _ index).trans
    (Stokes.Triangulation.cast_faces _ collar.mesh index)

/-- The appended second block reads the same original mapped inner-filling face. -/
private theorem joinedMesh_right (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (index : Fin (collar.count - 3 + 1)) :
    (joinedMesh polygon collar filled).faces (Fin.natAdd (2 * collar.count) index) =
      (inCollar polygon collar filled).faces index := by
  unfold joinedMesh
  exact Stokes.Triangulation.append_right _ _ _ _ index

/-- Appending keeps the same collar boundary before the same original mapped filling boundary. -/
private theorem joinedMesh_boundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) :
    (joinedMesh polygon collar filled).boundary =
      collar.mesh.boundary ++ (inCollar polygon collar filled).boundary := by
  unfold joinedMesh
  rewrite [Stokes.Triangulation.append_boundary, Stokes.Triangulation.cast_boundary]
  rfl

/-- Appending preserves both complete original signed internal banks in order. -/
private theorem joinedMesh_internalEdges (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) :
    (joinedMesh polygon collar filled).internalEdges =
      collar.mesh.internalEdges ++ (inCollar polygon collar filled).internalEdges := by
  unfold joinedMesh
  rewrite [Stokes.Triangulation.append_internalEdges, Stokes.Triangulation.cast_internalEdges]
  rfl

/-- The original appended boundary reorders to its retained outer word and declared opposite inner words. -/
private theorem joinedMesh_boundary_order (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) :
    Stokes.EdgeReordering (joinedMesh polygon collar filled).boundary
      (outerBoundary polygon collar ++ innerBoundary polygon collar ++
        (innerBoundary polygon collar).reverse.map Stokes.OrientedEdge.reverse) := by
  rewrite [joinedMesh_boundary, inCollar_boundary_eq polygon collar values word_eq filled]
  have original : Stokes.EdgeReordering collar.mesh.boundary
      (outerBoundary polygon collar ++ innerBoundary polygon collar) := by
    rewrite [outerBoundary_eq, innerBoundary_eq]
    exact boundary_complete polygon collar
  exact EdgeCancellation.EdgeReordering.append_right original _

/-- Close the retained collar's inner incidence boundary using its same original filling.

Both original bounded face blocks and their signed internal banks are
retained. The exact opposite inner words specify their common seam pairs,
leaving the cached original outer word. This constructs the triangulation's
incidence certificate; geometric cross-face contacts and surface sewing
require their separate geometric laws.
-/
def closeBoundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) :
    Stokes.Triangulation (2 * polygon.joinedReadings.length)
      (2 * collar.count + (collar.count - 3 + 1)) :=
  let original := joinedMesh polygon collar filled
  let paired := EdgeCancellation.pairedBoundary (outerBoundary polygon collar)
    (innerBoundary polygon collar) (outerBoundary_reduced polygon collar)
  let cancellation := EdgeCancellation.reorderInput paired
    (joinedMesh_boundary_order polygon collar values word_eq filled)
  original.withBoundaryCancellation cancellation

/-- Closing the inner seam reads the same original appended face bank at every bounded position. -/
theorem closeBoundary_faces (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (index : Fin (2 * collar.count + (collar.count - 3 + 1))) :
    (closeBoundary polygon collar values word_eq filled).faces index =
      (Stokes.Triangulation.append (2 * collar.count) (collar.count - 3 + 1)
        (Eq.ndrec (motive := fun count => Stokes.Triangulation (2 * polygon.joinedReadings.length) count)
          collar.mesh (congrArg (fun count => 2 * count) collar.count_eq.symm))
        (inCollar polygon collar filled)).faces index := by
  unfold closeBoundary
  exact Stokes.Triangulation.withBoundaryCancellation_faces _ _ index

/-- Closing the inner boundary preserves the same original collar face and bounded position. -/
theorem closeBoundary_left (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (index : Fin (2 * collar.count)) :
    (closeBoundary polygon collar values word_eq filled).faces
        (Fin.castAdd (collar.count - 3 + 1) index) =
      collar.mesh.faces (Fin.cast (congrArg (fun count => 2 * count) collar.count_eq) index) := by
  unfold closeBoundary
  exact (Stokes.Triangulation.withBoundaryCancellation_faces _ _ _).trans
    (joinedMesh_left polygon collar filled index)

/-- Closing the inner boundary preserves the same original inner-filling face in its retained layer. -/
theorem closeBoundary_right (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values)
    (index : Fin (collar.count - 3 + 1)) :
    (closeBoundary polygon collar values word_eq filled).faces (Fin.natAdd (2 * collar.count) index) =
      VertexSewing.OrientedTriangle.map IndexedQuadrilaterals.innerIndex (filled.val.1.val.faces index) := by
  unfold closeBoundary
  exact (Stokes.Triangulation.withBoundaryCancellation_faces _ _ _).trans
    ((joinedMesh_right polygon collar filled index).trans (inCollar_faces polygon collar filled index))

/-- Closing the declared inner seam leaves exactly the same cached original outer collar boundary. -/
theorem closeBoundary_boundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) :
    (closeBoundary polygon collar values word_eq filled).boundary = outerBoundary polygon collar := by
  unfold closeBoundary
  exact (EdgeCancellation.reorderInput_boundary _ _).trans
    (EdgeCancellation.pairedBoundary_boundary _ _ _)

/-- Closing the declared inner seam retains its original representatives before both original internal banks. -/
theorem closeBoundary_internalEdges (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) :
    (closeBoundary polygon collar values word_eq filled).internalEdges =
      innerBoundary polygon collar ++ (collar.mesh.internalEdges ++
        filled.val.1.val.internalEdges.map (VertexSewing.OrientedEdge.map IndexedQuadrilaterals.innerIndex)) := by
  unfold closeBoundary
  change _ ++ (joinedMesh polygon collar filled).internalEdges = _
  rewrite [EdgeCancellation.reorderInput_internalEdges, EdgeCancellation.pairedBoundary_internalEdges,
    joinedMesh_internalEdges, inCollar_internalEdges]
  rfl

end InnerFilling

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
