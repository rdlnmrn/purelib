module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement.Sewing
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Append
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Sewing

/-! The same retained refined rows and inward filling provide an intrinsic
BoundaryCaps attachment. All meshes, word occurrences and structural face
caches are actual supplied values; their original scalar laws derive the
incidence and preserve the saved closed mesh without another cancellation. -/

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
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

namespace Collar

open Purelib.Data.List
open Purelib.Geometry.Rational.Affine

namespace InnerFilling

open IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Surface
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Topology.Surface.Cut.BoundaryPairs.SewingForest

open Purelib.Topology.Surface.Boundary

/-- Identity vertex mapping preserves each original oriented edge word. -/
private theorem edges_identity {count : Nat} (word : List (Stokes.OrientedEdge count)) :
    word.map (VertexSewing.OrientedEdge.map (fun index => index)) = word := by
  induction word with
  | nil => rfl
  | cons edge tail ih =>
      have head : VertexSewing.OrientedEdge.map (fun index => index) edge = edge := by
        cases edge
        rfl
      exact congrArg₂ List.cons head ih

/-- The singleton identity-mapped word retains precisely the original edge occurrences. -/
private theorem singleton_edges_identity {count : Nat} (word : List (Stokes.OrientedEdge count)) :
    ([word].flatten.map (VertexSewing.OrientedEdge.map (fun index => index))) = word := by
  have flattened : ([word] : List (List (Stokes.OrientedEdge count))).flatten = word :=
    Append.append_nil word
  exact (congrArg (List.map (VertexSewing.OrientedEdge.map (fun index => index))) flattened).trans
    (edges_identity word)

/-- Identity vertex mapping preserves each original oriented face list. -/
private theorem faces_identity {count : Nat} (triangles : List (Stokes.OrientedTriangle count)) :
    triangles.map (VertexSewing.OrientedTriangle.map (fun index => index)) = triangles := by
  induction triangles with
  | nil => rfl
  | cons triangle tail ih =>
      have head : VertexSewing.OrientedTriangle.map (fun index => index) triangle = triangle := by
        cases triangle
        rfl
      exact congrArg₂ List.cons head ih

/-- Indexing a supplied mesh changes only its displayed face-count equality. -/
private theorem indexed_mesh_heq {count faceCount : Nat}
    (triangles : List (Stokes.OrientedTriangle count)) (same : faceCount = triangles.length)
    (faceBank : Data.Vector (Stokes.OrientedTriangle count) faceCount)
    (faceBank_eq : List.ofFn faceBank = triangles) (mesh : Stokes.Triangulation count faceCount)
    (faceBank_read : ∀ index, mesh.faces index = faceBank index) :
    HEq (BoundaryCaps.Indexed.ofTriangulation triangles same faceBank faceBank_eq mesh
      faceBank_read).triangulation mesh := by
  have saved := BoundaryCaps.Indexed.ofTriangulation_mesh triangles same faceBank faceBank_eq mesh faceBank_read
  exact (heq_of_eq saved).trans (by cases same; rfl)

/-- Indexing a supplied mesh retains its original ordered boundary word. -/
private theorem indexed_boundary {count faceCount : Nat}
    (triangles : List (Stokes.OrientedTriangle count)) (same : faceCount = triangles.length)
    (faceBank : Data.Vector (Stokes.OrientedTriangle count) faceCount)
    (faceBank_eq : List.ofFn faceBank = triangles) (mesh : Stokes.Triangulation count faceCount)
    (faceBank_read : ∀ index, mesh.faces index = faceBank index) :
    (BoundaryCaps.Indexed.ofTriangulation triangles same faceBank faceBank_eq mesh
      faceBank_read).triangulation.boundary = mesh.boundary := by
  have saved := BoundaryCaps.Indexed.ofTriangulation_mesh triangles same faceBank faceBank_eq mesh faceBank_read
  exact (congrArg Stokes.Triangulation.boundary saved).trans (by cases same; rfl)

/-- Indexing a supplied mesh retains the complete supplied structural face vector. -/
private theorem indexed_faces_heq {count faceCount : Nat}
    (triangles : List (Stokes.OrientedTriangle count)) (same : faceCount = triangles.length)
    (faceBank : Data.Vector (Stokes.OrientedTriangle count) faceCount)
    (faceBank_eq : List.ofFn faceBank = triangles) (mesh : Stokes.Triangulation count faceCount)
    (faceBank_read : ∀ index, mesh.faces index = faceBank index) :
    HEq (BoundaryCaps.Indexed.ofTriangulation triangles same faceBank faceBank_eq mesh
      faceBank_read).faces faceBank := by
  cases same
  apply heq_of_eq
  apply Data.Vector.Basic.vector_ext
  intro index
  exact BoundaryCaps.Indexed.ofTriangulation_face triangles rfl faceBank faceBank_eq mesh faceBank_read index

/-- Retain the same refined inner closure as an incidence attachment on its original words.

The actual cap list, full face list and structural vector are supplied
caches. Original block readbacks and the same saved filling boundary
prove their attachment internally. Only Indexed.ofTriangulation transports
the saved vector and closed mesh; no row, filling, cut or cancellation runs.
-/
public def attachment (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
  (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
    ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
  (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
    (caps : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (cap_faces : List.ofFn inward.faces = caps)
    (triangles : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (faceBank : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior))
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
    (faceBank_read : ∀ index, closed.faces index = faceBank index)
    (faceBank_eq : List.ofFn faceBank = triangles)
    : BoundaryCaps.Attachment rows.mesh
      (fun _ => refinedVertexCount collar.count interior) (fun _ index => index) [innerEdges] [outerEdges] := by
  have completeFaces : List.ofFn closed.faces = triangles :=
    (OfFn.Basic.ofFn_congr faceBank_read).trans faceBank_eq
  have leftFaces : List.ofFn (fun index : Fin (Fin.Family.total collar.count (fun _ => interior + 2)) =>
      closed.faces (index.castLE (Nat.le_add_right _ _))) = List.ofFn rows.mesh.faces := by
    apply OfFn.Basic.ofFn_congr
    intro index
    have sameIndex : index.castLE (Nat.le_add_right _ _) =
        Fin.castAdd (collar.count - 3 + 1) index := by
      apply Fin.ext
      rfl
    exact (congrArg closed.faces sameIndex).trans
      (refined_left polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
        inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq index)
  have rightFaces : List.ofFn (fun index : Fin (collar.count - 3 + 1) =>
      closed.faces (index.natAdd (Fin.Family.total collar.count (fun _ => interior + 2)))) =
        List.ofFn inward.faces :=
    OfFn.Basic.ofFn_congr (fun index => refined_right polygon collar values word_eq filled interior rows cut same
      pair pair_eq cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
        index)
  have blocks : List.ofFn closed.faces = List.ofFn rows.mesh.faces ++ List.ofFn inward.faces :=
    (OfFn.Basic.ofFn_add (function := closed.faces)).trans (congrArg₂ List.append leftFaces rightFaces)
  have faceWord : triangles =
      (List.ofFn rows.mesh.faces).map (VertexSewing.OrientedTriangle.map (fun index => index)) ++ caps :=
    completeFaces.symm.trans (blocks.trans
      (congrArg₂ List.append (faces_identity (List.ofFn rows.mesh.faces)).symm cap_faces))
  have inwardRead : inward.boundary = innerEdges.reverse.map Stokes.OrientedEdge.reverse :=
    ((congrArg Stokes.Triangulation.boundary inward_eq).trans
      (inRefinement_boundary_eq polygon collar values word_eq filled interior)).trans
        (congrArg (fun edges => edges.reverse.map Stokes.OrientedEdge.reverse) inner_eq).symm
  have capBoundary : inward.boundary =
      (([innerEdges].flatten.map (VertexSewing.OrientedEdge.map (fun index => index))).reverse.map
        Stokes.OrientedEdge.reverse) :=
    inwardRead.trans (congrArg (fun edges => edges.reverse.map Stokes.OrientedEdge.reverse)
      (singleton_edges_identity innerEdges).symm)
  have holesRead : outerEdges =
      [outerEdges].flatten.map (VertexSewing.OrientedEdge.map (fun index => index)) :=
    (singleton_edges_identity outerEdges).symm
  have countSame :
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)) = triangles.length :=
    (OfFn.Basic.length_ofFn (function := fun index => faceBank index)).symm.trans
      (congrArg List.length faceBank_eq)
  let indexed := BoundaryCaps.Indexed.ofTriangulation triangles countSame faceBank faceBank_eq closed faceBank_read
  exact BoundaryCaps.Attachment.ofRetained rows.mesh (fun index => index) [innerEdges] [outerEdges]
    caps inward cap_faces capBoundary triangles faceWord outerEdges holesRead indexed

/-- The inner attachment retains precisely the same supplied inward face list. -/
public theorem attachment_caps (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
  (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
    ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
  (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
    (caps : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (cap_faces : List.ofFn inward.faces = caps)
    (triangles : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (faceBank : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior))
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
    (faceBank_read : ∀ index, closed.faces index = faceBank index)
    (faceBank_eq : List.ofFn faceBank = triangles) :
    (attachment polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
      caps cap_faces triangles faceBank faceBank_read faceBank_eq).caps = caps := by
  unfold attachment
  apply BoundaryCaps.Attachment.ofRetained_caps

/-- The inner attachment retains precisely the same supplied complete face list. -/
public theorem attachment_triangles (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
  (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
    ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
  (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
    (caps : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (cap_faces : List.ofFn inward.faces = caps)
    (triangles : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (faceBank : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior))
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
    (faceBank_read : ∀ index, closed.faces index = faceBank index)
    (faceBank_eq : List.ofFn faceBank = triangles) :
    (attachment polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
      caps cap_faces triangles faceBank faceBank_read faceBank_eq).triangles = triangles := by
  unfold attachment
  apply BoundaryCaps.Attachment.ofRetained_triangles

/-- The inner attachment retains precisely the same original residual outer word. -/
public theorem attachment_holes (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
  (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
    ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
  (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
    (caps : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (cap_faces : List.ofFn inward.faces = caps)
    (triangles : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (faceBank : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior))
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
    (faceBank_read : ∀ index, closed.faces index = faceBank index)
    (faceBank_eq : List.ofFn faceBank = triangles) :
    (attachment polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
      caps cap_faces triangles faceBank faceBank_read faceBank_eq).holes = outerEdges := by
  unfold attachment
  apply BoundaryCaps.Attachment.ofRetained_holes

/-- The inner attachment retains the same actual closed triangulation under its face-count transport. -/
public theorem attachment_mesh (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
  (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
    ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
  (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
    (caps : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (cap_faces : List.ofFn inward.faces = caps)
    (triangles : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (faceBank : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior))
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
    (faceBank_read : ∀ index, closed.faces index = faceBank index)
    (faceBank_eq : List.ofFn faceBank = triangles) :
    HEq (attachment polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
      caps cap_faces triangles faceBank faceBank_read faceBank_eq).indexed.triangulation closed := by
  unfold attachment
  apply HEq.trans (BoundaryCaps.Attachment.ofRetained_mesh _ _ _ _ _ _ _ _ _ _ _ _ _)
  exact indexed_mesh_heq triangles _ faceBank faceBank_eq closed faceBank_read

/-- The inner attachment retains the complete supplied structural face-vector cache. -/
public theorem attachment_faces (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
  (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
    ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
  (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
    (caps : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (cap_faces : List.ofFn inward.faces = caps)
    (triangles : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (faceBank : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior))
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
    (faceBank_read : ∀ index, closed.faces index = faceBank index)
    (faceBank_eq : List.ofFn faceBank = triangles) :
    HEq (attachment polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
      caps cap_faces triangles faceBank faceBank_read faceBank_eq).indexed.faces faceBank := by
  unfold attachment
  apply HEq.trans (BoundaryCaps.Attachment.ofRetained_faces _ _ _ _ _ _ _ _ _ _ _ _ _)
  exact indexed_faces_heq triangles _ faceBank faceBank_eq closed faceBank_read

/-- The inner attachment has precisely the same original residual outer boundary word. -/
public theorem attachment_boundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
  (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
    ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
  (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
    (caps : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (cap_faces : List.ofFn inward.faces = caps)
    (triangles : List (Stokes.OrientedTriangle (refinedVertexCount collar.count interior)))
    (faceBank : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior))
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
    (faceBank_read : ∀ index, closed.faces index = faceBank index)
    (faceBank_eq : List.ofFn faceBank = triangles) :
    (attachment polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
      inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq
      caps cap_faces triangles faceBank faceBank_read faceBank_eq).indexed.triangulation.boundary = outerEdges := by
  have closedRead : closed.boundary = outerEdges :=
    (congrArg Stokes.Triangulation.boundary closed_eq).trans
      (closeRefinedBoundary_boundary polygon collar values word_eq filled interior rows cut same pair pair_eq
        cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
  unfold attachment
  exact (BoundaryCaps.Attachment.ofRetained_boundary _ _ _ _ _ _ _ _ _ _ _ _ _).trans
    ((indexed_boundary triangles _ faceBank faceBank_eq closed faceBank_read).trans closedRead)

/-- Materialize the required face caches once from the same saved refined inner closure.

The cap list, structural complete face vector and its ordered list are
created once. The cached-value attachment constructor consumes those
actual values and the original closed mesh. No source geometry, row
sewing, filling worker or edge cancellation is performed.
-/
public def prepareAttachment (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
  (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
    ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
  (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
    : BoundaryCaps.Attachment rows.mesh
      (fun _ => refinedVertexCount collar.count interior) (fun _ index => index) [innerEdges] [outerEdges] :=
  let caps := List.ofFn inward.faces
  let faceBank := Data.Vector.Basic.vectorOfFn closed.faces
  let triangles := List.ofFn (fun index => faceBank index)
  attachment polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled cancelled_eq
    inward inward_eq outerEdges innerEdges outer_eq inner_eq closed closed_eq caps rfl triangles faceBank
      (fun index => (Data.Vector.Basic.vectorOfFn_apply closed.faces index).symm) rfl

/-- The automatically indexed inner closure retains the same actual closed mesh. -/
public theorem prepareAttachment_mesh (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
  (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
    ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
  (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq) :
    HEq (prepareAttachment polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq closed
      closed_eq).indexed.triangulation closed := by
  unfold prepareAttachment
  apply attachment_mesh

/-- The same retained source rows have precisely the original outer and selected inner occurrences.

The order is derived from the actual saved row cut and cancellation.
It is a theorem about those original values, not an additional input
topology certificate for the attachment constructor.
-/
public theorem attachment_source_order (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
      interior) :
    Stokes.EdgeReordering rows.mesh.boundary (outerEdges ++ innerEdges) := by
  have boundaryRead : cancelled.boundary = outerEdges ++ innerEdges :=
    ((congrArg EdgeCancellation.boundary cancelled_eq).trans
      (rows.closingCancellation_boundary ((Nat.le_trans (by decide : 3 ≤ 4)
          polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)).trans
        (congrArg₂ List.append outer_eq inner_eq).symm
  exact Eq.mp (congrArg (Stokes.EdgeReordering rows.mesh.boundary) boundaryRead)
    (rows.boundary_order ((Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq
      collar.count_eq.symm) cut same pair pair_eq cancelled cancelled_eq)

end InnerFilling

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
