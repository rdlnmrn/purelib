module
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Data.List.Membership
import Purelib.Data.Fin.Family
import Purelib.Data.Vector.Basic
import Purelib.Data.Fin.Cyclic.Successor

import Purelib.Curves.Superelliptic.Branches.CollarFilling
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Sewing
public import Purelib.Topology.Polygon.Stokes.Append
import Purelib.Topology.Polygon.Stokes.Attachment
import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Topology.Mesh.EdgeCancellation.PairedBoundary
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse

/-! The same saved inner filling closes the exact ordered physical boundary
of the same original outer-refined cyclic row mesh. Actual boundary words
and mapped filling data are retained value arguments, without edge search. -/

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

namespace InnerFilling

open IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

/-- Map the same actual raw inner filling through its retained count into the enlarged original vertex bank. -/
private def mapInnerAt {originalCount faceCount : Nat} (count interior : Nat) (same : count = originalCount)
    (mesh : Stokes.Triangulation originalCount faceCount) :
    Stokes.Triangulation (refinedVertexCount count interior) faceCount :=
  let retained := Eq.ndrec (motive := fun size => Stokes.Triangulation size faceCount) mesh same.symm
  retained.map (fun vertex => retainVertex interior (innerIndex vertex))

/-- The mapped raw face reads the same original triangle and three transported vertex labels. -/
private theorem mapInnerAt_faces {originalCount faceCount : Nat} (count interior : Nat)
    (same : count = originalCount) (mesh : Stokes.Triangulation originalCount faceCount) (face : Fin faceCount) :
    (mapInnerAt count interior same mesh).faces face =
      VertexSewing.OrientedTriangle.map
        (fun vertex => retainVertex interior (innerIndex (Fin.cast same.symm vertex))) (mesh.faces face) := by
  cases same
  exact Stokes.Triangulation.map_faces mesh (fun vertex => retainVertex interior (innerIndex vertex)) face

/-- The mapped raw boundary keeps the same ordered original occurrences. -/
private theorem mapInnerAt_boundary {originalCount faceCount : Nat} (count interior : Nat)
    (same : count = originalCount) (mesh : Stokes.Triangulation originalCount faceCount) :
    (mapInnerAt count interior same mesh).boundary = mesh.boundary.map
      (VertexSewing.OrientedEdge.map (fun vertex => retainVertex interior (innerIndex (Fin.cast same.symm vertex)))) :=
          by
  cases same
  exact Stokes.Triangulation.map_boundary mesh (fun vertex => retainVertex interior (innerIndex vertex))

/-- The mapped raw signed internal bank keeps the same ordered original representatives. -/
private theorem mapInnerAt_internalEdges {originalCount faceCount : Nat} (count interior : Nat)
    (same : count = originalCount) (mesh : Stokes.Triangulation originalCount faceCount) :
    (mapInnerAt count interior same mesh).internalEdges = mesh.internalEdges.map
      (VertexSewing.OrientedEdge.map (fun vertex => retainVertex interior (innerIndex (Fin.cast same.symm vertex)))) :=
          by
  cases same
  exact Stokes.Triangulation.map_internalEdges mesh (fun vertex => retainVertex interior (innerIndex vertex))

/-- Mapping the same declared opposite word preserves both its reversal and original signed orientations. -/
private theorem opposite_word_map {source target : Nat} (vertex : Fin source → Fin target)
    (word : List (Stokes.OrientedEdge source)) :
    (word.reverse.map Stokes.OrientedEdge.reverse).map (VertexSewing.OrientedEdge.map vertex) =
      (word.map (VertexSewing.OrientedEdge.map vertex)).reverse.map Stokes.OrientedEdge.reverse :=
  (Map.map_map (VertexSewing.OrientedEdge.map vertex) Stokes.OrientedEdge.reverse word.reverse).trans
    ((Map.map_congr_left (fun edge _member => VertexSewing.OrientedEdge.map_reverse vertex edge)).trans
      ((Map.map_map Stokes.OrientedEdge.reverse (VertexSewing.OrientedEdge.map vertex) word.reverse).symm.trans
        (congrArg (List.map Stokes.OrientedEdge.reverse)
          (Reverse.map_reverse (VertexSewing.OrientedEdge.map vertex) word))))

/-- A same original opposite inner cycle becomes the opposite retained inner cycle at the actual saved count. -/
private theorem mapInnerAt_boundary_eq {originalCount faceCount : Nat} (count interior : Nat)
    (same : count = originalCount) (originalPositive : 0 < originalCount) (positive : 0 < count)
    (mesh : Stokes.Triangulation originalCount faceCount) (word : List (Stokes.OrientedEdge (2 * originalCount)))
    (word_eq : word = List.ofFn (fun index : Fin originalCount =>
      (⟨innerIndex index, innerIndex (Successor.cyclicSuccessor originalPositive index)⟩ :
        Stokes.OrientedEdge (2 * originalCount))))
    (opposite : mesh.boundary.map (VertexSewing.OrientedEdge.map innerIndex) =
      word.reverse.map Stokes.OrientedEdge.reverse) :
    (mapInnerAt count interior same mesh).boundary =
      (retainedInnerBoundary positive interior).reverse.map Stokes.OrientedEdge.reverse := by
  subst originalCount
  have mappedWord : word.map (VertexSewing.OrientedEdge.map (retainVertex interior)) =
      retainedInnerBoundary positive interior :=
    (congrArg (List.map (VertexSewing.OrientedEdge.map (retainVertex interior))) word_eq).trans
      ((OfFn.Basic.map_ofFn (function := fun index : Fin count =>
        (⟨innerIndex index, innerIndex (Successor.cyclicSuccessor originalPositive index)⟩ :
          Stokes.OrientedEdge (2 * count)))
        (transform := VertexSewing.OrientedEdge.map (retainVertex interior))).trans
          (OfFn.Basic.ofFn_congr (fun _index => rfl)))
  have composed : (mapInnerAt count interior rfl mesh).boundary =
      (mesh.boundary.map (VertexSewing.OrientedEdge.map innerIndex)).map
        (VertexSewing.OrientedEdge.map (retainVertex interior)) :=
    (mapInnerAt_boundary count interior rfl mesh).trans
      (Map.map_map (VertexSewing.OrientedEdge.map (retainVertex interior))
        (VertexSewing.OrientedEdge.map innerIndex) mesh.boundary).symm
  exact composed.trans
    ((congrArg (List.map (VertexSewing.OrientedEdge.map (retainVertex interior))) opposite).trans
      ((opposite_word_map (retainVertex interior) word).trans
        (congrArg (fun edges => edges.reverse.map Stokes.OrientedEdge.reverse) mappedWord)))

/-- Place the same successful raw inner filling in the enlarged original refined vertex bank.

The actual saved filling mesh is mapped once. The retained collar count
is captured before any vertex callback; the only cast changes its bound.
No collar, geometric preparation, filling worker or edge cancellation runs.
-/
def inRefinement (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (interior : Nat) :
    Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1) :=
  mapInnerAt collar.count interior collar.count_eq filled.val.1.val

/-- The enlarged filling reads each same original raw face through the retained count transport. -/
theorem inRefinement_faces (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (interior : Nat) (face : Fin (collar.count - 3 + 1)) :
    (inRefinement polygon collar filled interior).faces face = VertexSewing.OrientedTriangle.map
      (fun vertex => retainVertex interior (innerIndex (Fin.cast collar.count_eq.symm vertex)))
        (filled.val.1.val.faces face) :=
  mapInnerAt_faces collar.count interior collar.count_eq filled.val.1.val face

/-- The enlarged filling retains the same ordered raw boundary occurrences. -/
theorem inRefinement_boundary (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (interior : Nat) :
    (inRefinement polygon collar filled interior).boundary = filled.val.1.val.boundary.map
      (VertexSewing.OrientedEdge.map (fun vertex =>
        retainVertex interior (innerIndex (Fin.cast collar.count_eq.symm vertex)))) :=
  mapInnerAt_boundary collar.count interior collar.count_eq filled.val.1.val

/-- The enlarged filling retains the same ordered raw signed internal representatives. -/
theorem inRefinement_internalEdges (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (interior : Nat) :
    (inRefinement polygon collar filled interior).internalEdges = filled.val.1.val.internalEdges.map
      (VertexSewing.OrientedEdge.map (fun vertex =>
        retainVertex interior (innerIndex (Fin.cast collar.count_eq.symm vertex)))) :=
  mapInnerAt_internalEdges collar.count interior collar.count_eq filled.val.1.val

/-- The same saved filling has exactly the opposite anchored retained inner boundary in the enlarged vertex bank. -/
theorem inRefinement_boundary_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat) :
    (inRefinement polygon collar filled interior).boundary =
      (retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior).reverse.map
        Stokes.OrientedEdge.reverse := by
  have forward : innerBoundary polygon collar = List.ofFn (fun index : Fin polygon.joinedReadings.length =>
      (⟨innerIndex index, innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos index)⟩ :
        Stokes.OrientedEdge (2 * polygon.joinedReadings.length))) :=
    (innerBoundary_eq polygon collar).trans (OfFn.Basic.ofFn_congr (fun index =>
      IndexedQuadrilaterals.cyclic_inner_edge polygon.joinedReadings_pos collar.mesh collar.faces_eq index))
  have opposite : filled.val.1.val.boundary.map (VertexSewing.OrientedEdge.map innerIndex) =
      (innerBoundary polygon collar).reverse.map Stokes.OrientedEdge.reverse :=
    (inCollar_boundary polygon collar filled).symm.trans (inCollar_boundary_eq polygon collar values word_eq filled)
  exact mapInnerAt_boundary_eq collar.count interior collar.count_eq polygon.joinedReadings_pos
    (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) filled.val.1.val
    (innerBoundary polygon collar) forward opposite

/-- Every same actual refined outer word is reduced by the original proper cyclic size. -/
private theorem refinedOuter_reduced {count : Nat} {positive : 0 < count} {interior : Nat} (large : 3 ≤ count)
    (outer : List (Stokes.OrientedEdge (refinedVertexCount count interior)))
    (outer_eq : outer = refinedOuterBoundary positive interior) :
    outer.Pairwise (fun left right => left ≠ right.reverse) := by
  apply EdgeCancellation.reduced_of_reverse_absent outer
  intro edge member reversed
  have original := Eq.mp (congrArg (fun edges => edge ∈ edges) outer_eq) member
  have backwards := Eq.mp (congrArg (fun edges => edge.reverse ∈ edges) outer_eq) reversed
  exact CyclicOuterRefinement.physical_reverse_absent large edge
    (Membership.mem_append.mpr (Or.inl original)) (Membership.mem_append.mpr (Or.inl backwards))

/-- The same actual saved row mesh and inner filling have exactly the two declared opposite inner words. -/
private theorem refinedAttachment_order (polygon : Polygon path) {directions : polygon.CornerDirections}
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
        interior) :
    Stokes.EdgeReordering (Stokes.Triangulation.append (Fin.Family.total collar.count (fun _ => interior + 2))
        (collar.count - 3 + 1) rows.mesh inward).boundary
      (outerEdges ++ innerEdges ++ innerEdges.reverse.map Stokes.OrientedEdge.reverse) := by
  have boundaryRead : cancelled.boundary = outerEdges ++ innerEdges :=
    ((congrArg EdgeCancellation.boundary cancelled_eq).trans
      (rows.closingCancellation_boundary ((Nat.le_trans (by decide : 3 ≤ 4)
          polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)).trans
        (congrArg₂ List.append outer_eq inner_eq).symm
  have rowOrder : Stokes.EdgeReordering rows.mesh.boundary (outerEdges ++ innerEdges) :=
    Eq.mp (congrArg (Stokes.EdgeReordering rows.mesh.boundary) boundaryRead)
      (rows.boundary_order ((Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq
          collar.count_eq.symm) cut same pair pair_eq cancelled cancelled_eq)
  have inwardRead : inward.boundary = innerEdges.reverse.map Stokes.OrientedEdge.reverse :=
    ((congrArg Stokes.Triangulation.boundary inward_eq).trans
      (inRefinement_boundary_eq polygon collar values word_eq filled interior)).trans
        (congrArg (fun edges => edges.reverse.map Stokes.OrientedEdge.reverse) inner_eq).symm
  have combined := EdgeCancellation.EdgeReordering.append_right rowOrder inward.boundary
  have target := Eq.mp (congrArg (fun edges =>
    Stokes.EdgeReordering (rows.mesh.boundary ++ inward.boundary) ((outerEdges ++ innerEdges) ++ edges))
      inwardRead) combined
  exact Eq.mpr (congrArg (fun edges => Stokes.EdgeReordering edges
    (outerEdges ++ innerEdges ++ innerEdges.reverse.map Stokes.OrientedEdge.reverse))
      (Stokes.Triangulation.append_boundary (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 +
          1) rows.mesh inward)) target

/-- Retain one original joined face vector and its same refined inner closure.

The saved row and inward meshes prepare their original appended vector
once. The declared original attachment closes that SAME joined mesh;
its structural source vector and scalar face readback remain returned
for a later vertex map or indexed realization.
-/
def prepareRefinedBoundary (polygon : Polygon path) {directions : polygon.CornerDirections}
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
        interior) :
    (sourceFaces : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior))
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1))) ×
      {closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
        ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)) //
        ∀ face, closed.faces face = sourceFaces face} :=
  let retained := Stokes.Triangulation.prepareAppend
    (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1) rows.mesh inward
  have joined_eq := Stokes.Triangulation.prepareAppend_mesh
    (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1) rows.mesh inward
  have ordering := Eq.mp (congrArg
    (fun mesh : Stokes.Triangulation (refinedVertexCount collar.count interior)
        ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)) =>
      Stokes.EdgeReordering mesh.boundary
        (outerEdges ++ innerEdges ++ innerEdges.reverse.map Stokes.OrientedEdge.reverse)) joined_eq.symm)
    (refinedAttachment_order polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
      cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
  let reduced := refinedOuter_reduced ((Nat.le_trans (by decide : 3 ≤ 4)
    polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) outerEdges outer_eq
  let closed := Stokes.Triangulation.attach retained.2.val outerEdges innerEdges ordering reduced
  ⟨retained.1, ⟨closed, fun face =>
    (Stokes.Triangulation.attach_faces retained.2.val outerEdges innerEdges ordering reduced face).trans
      (retained.2.property face)⟩⟩

/-- Attach the same saved original inner filling to the exact physical boundary of the same refined cyclic rows.

Both supplied words and the once-mapped actual filling are retained values
with their original scalar readbacks. The same saved cut, closing pair and
closing cancellation only contribute proofs of the input occurrence order.
The constructor appends the original face banks once and declares their
known opposite inner words paired, with no cancellation or filling search.
-/
def closeRefinedBoundary (polygon : Polygon path) {directions : polygon.CornerDirections}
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
        interior) :
    Stokes.Triangulation (refinedVertexCount collar.count interior) ((Fin.Family.total collar.count
        (fun _ => interior + 2)) + (collar.count - 3 + 1)) :=
  (prepareRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
      cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq).2.val

/-- The cache-returning preparation retains exactly the original default refined closure. -/
theorem prepareRefinedBoundary_mesh (polygon : Polygon path) {directions : polygon.CornerDirections}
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
        interior) :
    (prepareRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
      cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq).2.val =
      closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
      cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq := by
  rfl

/-- The cache-returning refined closure reads the same retained structural source vector. -/
theorem prepareRefinedBoundary_faces (polygon : Polygon path) {directions : polygon.CornerDirections}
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
    (face : Fin ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1))) :
    (prepareRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
      cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq).2.val.faces face =
      (prepareRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
      cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq).1 face :=
  (prepareRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
      cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq).2.property face

/-- Closing preserves every original supplied face in the same two consecutive blocks. -/
theorem closeRefinedBoundary_faces (polygon : Polygon path) {directions : polygon.CornerDirections}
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
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (face : Fin ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1))) :
    (closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq).faces face =
      (Stokes.Triangulation.append (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1)
          rows.mesh inward).faces face :=
  (congrArg
    (fun mesh : Stokes.Triangulation (refinedVertexCount collar.count interior)
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)) => mesh.faces face)
    (Stokes.Triangulation.attach_congr
      (Stokes.Triangulation.prepareAppend_mesh
        (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1) rows.mesh inward)
      outerEdges innerEdges
      (Eq.mp (congrArg
        (fun mesh : Stokes.Triangulation (refinedVertexCount collar.count interior)
            ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)) =>
          Stokes.EdgeReordering mesh.boundary
            (outerEdges ++ innerEdges ++ innerEdges.reverse.map Stokes.OrientedEdge.reverse))
        (Stokes.Triangulation.prepareAppend_mesh
          (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1)
          rows.mesh inward).symm)
      (refinedAttachment_order polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq))
      (refinedAttachment_order polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
      (refinedOuter_reduced ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) outerEdges outer_eq))).trans
    (Stokes.Triangulation.attach_faces
      (Stokes.Triangulation.append (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1)
      rows.mesh inward) outerEdges innerEdges
      (refinedAttachment_order polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
      (refinedOuter_reduced ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) outerEdges outer_eq) face)

/-- Closing stores precisely the same actual original fine outer occurrence word. -/
theorem closeRefinedBoundary_boundary (polygon : Polygon path) {directions : polygon.CornerDirections}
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
        interior) :
    (closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq).boundary = outerEdges :=
  (congrArg Stokes.Triangulation.boundary
    (Stokes.Triangulation.attach_congr
      (Stokes.Triangulation.prepareAppend_mesh
        (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1) rows.mesh inward)
      outerEdges innerEdges
      (Eq.mp (congrArg
        (fun mesh : Stokes.Triangulation (refinedVertexCount collar.count interior)
            ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)) =>
          Stokes.EdgeReordering mesh.boundary
            (outerEdges ++ innerEdges ++ innerEdges.reverse.map Stokes.OrientedEdge.reverse))
        (Stokes.Triangulation.prepareAppend_mesh
          (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1)
          rows.mesh inward).symm)
      (refinedAttachment_order polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq))
      (refinedAttachment_order polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
      (refinedOuter_reduced ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) outerEdges outer_eq))).trans
    (Stokes.Triangulation.attach_boundary
      (Stokes.Triangulation.append (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1)
      rows.mesh inward) outerEdges innerEdges
      (refinedAttachment_order polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
      (refinedOuter_reduced ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) outerEdges outer_eq))

/-- Closing retains the same inner representatives and both original complete signed internal banks. -/
theorem closeRefinedBoundary_internalEdges (polygon : Polygon path) {directions : polygon.CornerDirections}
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
        interior) :
    (closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq).internalEdges =
      innerEdges ++ (rows.mesh.internalEdges ++ inward.internalEdges) :=
  (congrArg Stokes.Triangulation.internalEdges
    (Stokes.Triangulation.attach_congr
      (Stokes.Triangulation.prepareAppend_mesh
        (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1) rows.mesh inward)
      outerEdges innerEdges
      (Eq.mp (congrArg
        (fun mesh : Stokes.Triangulation (refinedVertexCount collar.count interior)
            ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)) =>
          Stokes.EdgeReordering mesh.boundary
            (outerEdges ++ innerEdges ++ innerEdges.reverse.map Stokes.OrientedEdge.reverse))
        (Stokes.Triangulation.prepareAppend_mesh
          (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1)
          rows.mesh inward).symm)
      (refinedAttachment_order polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq))
      (refinedAttachment_order polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
      (refinedOuter_reduced ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) outerEdges outer_eq))).trans
    ((Stokes.Triangulation.attach_internalEdges
      (Stokes.Triangulation.append (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1)
      rows.mesh inward) outerEdges innerEdges
      (refinedAttachment_order polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
      (refinedOuter_reduced ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) outerEdges outer_eq)).trans
      (congrArg (List.append innerEdges)
        (Stokes.Triangulation.append_internalEdges
          (Fin.Family.total collar.count (fun _ => interior + 2)) (collar.count - 3 + 1) rows.mesh inward)))

end InnerFilling

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
