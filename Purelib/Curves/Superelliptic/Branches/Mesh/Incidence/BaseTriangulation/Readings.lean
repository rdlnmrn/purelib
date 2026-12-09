module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.BaseTriangulation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Superelliptic.Branches.Mesh.Sides
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Boundary
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Boundary readings of the same original triangulation before and after projection -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.RootIsolation
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

namespace PuncturedFaces.CellMeshes.Refinement

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

/-- The actual base boundary reads the sum on the original retained leaf boxes. -/
public theorem baseTriangulation_boundary_reading (refined : Refinement cells chosenDepth)
    (primitive : Canonical → PrimitivePoint) :
    let mesh := refined.baseTriangulation
    edgeListArea (fun vertex => primitive (mesh.coordinate vertex)) mesh.triangulation.boundary =
      PreparedBoxBoundary.sumBoxBoundaries primitive refined.baseLeafBoxes := by
  intro mesh
  refine (mesh.wedgeSum_eq_boundaryArea _).symm.trans ?_
  calc
    _ = sumFin (fun face : Fin refined.baseTriangles.length =>
        PreparedBoxBoundary.coordinateWedge primitive (refined.baseTriangles.get face)) := by
      apply sumFin_congr
      intro face
      unfold PreparedBoxBoundary.coordinateWedge
      have coordinates := mesh.face_coordinates face
      dsimp only
      rw [coordinates.1, coordinates.2.1, coordinates.2.2]
      rfl
    _ = PreparedBoxBoundary.sumCoordinateWedges primitive refined.baseTriangles :=
      (PreparedBoxBoundary.sumCoordinateWedges_eq_sumFin _ _).symm
    _ = _ := PreparedBoxBoundary.sumCoordinateWedges_boxTriangles _ _

/-- The genuine base residual has only nondegenerate sides of original retained triangles. -/
private theorem baseBoundary_nonloop (refined : Refinement cells chosenDepth)
    (edge : OrientedEdge refined.baseTriangulation.vertices.length)
    (present : edge ∈ refined.baseTriangulation.triangulation.boundary) : edge.start ≠ edge.finish := by
  let mesh := refined.baseTriangulation
  obtain ⟨face, side, original⟩ := mesh.triangulation.boundary_edge_occurs edge present
  let box := refined.baseLeafBoxes.get (PreparedBoxTriangulation.boxIndex refined.baseLeafBoxes face)
  have included : box ∈ refined.baseLeafBoxes := List.getElem_mem _
  obtain ⟨cell, leaf, same⟩ := refined.baseLeafBoxes_mem included
  have proper : box.Proper := same ▸ PreparedBoxPartitions.cells_proper _
    (faces.regularAt cell).cell.box_proper ((refined.mesh cell).leaves.get leaf).1.property
  have width : box.xLower ≠ box.xUpper := proper.1.ne
  have height : box.yLower ≠ box.yUpper := proper.2.ne
  have read := refined.baseTriangulation_face face
  change mesh.coordinate (mesh.triangulation.faces face).first = _ ∧
    mesh.coordinate (mesh.triangulation.faces face).second = _ ∧
    mesh.coordinate (mesh.triangulation.faces face).third = _ at read
  let triangle := mesh.triangulation.faces face
  have distinct : triangle.first ≠ triangle.second ∧ triangle.second ≠ triangle.third ∧
      triangle.third ≠ triangle.first := by
    have transfer (reading : Canonical → Rat.Fraction.Rational) {first last}
        {a b : Canonical} (leftEq : mesh.coordinate first = a) (rightEq : mesh.coordinate last = b)
        (different : reading a ≠ reading b) : first ≠ last := fun same =>
      different (congrArg reading (leftEq.symm.trans ((congrArg mesh.coordinate same).trans rightEq)))
    by_cases lower : face.val % 2 = 0
    · rw [ite_eq_left lower] at read
      exact ⟨transfer Gaussian.Basic.re read.1 read.2.1 width,
        transfer Gaussian.Basic.im read.2.1 read.2.2 height,
        transfer Gaussian.Basic.re read.2.2 read.1 (Ne.symm width)⟩
    · rw [ite_eq_right lower] at read
      exact ⟨transfer Gaussian.Basic.re read.1 read.2.1 width,
        transfer Gaussian.Basic.re read.2.1 read.2.2 (Ne.symm width),
        transfer Gaussian.Basic.im read.2.2 read.1 (Ne.symm height)⟩
  have kind : side = 0 ∨ side = 1 ∨ side = 2 := by
    have bound := side.isLt
    have value : side.val = 0 ∨ side.val = 1 ∨ side.val = 2 := by omega0
    rcases value with zero | one | two
    · exact .inl (Fin.ext zero)
    · exact .inr (.inl (Fin.ext one))
    · exact .inr (.inr (Fin.ext two))
  rw [← original]
  rcases kind with rfl | rfl | rfl
  · exact distinct.1
  · exact distinct.2.1
  · exact distinct.2.2

namespace VertexBank

/-- Read an original lifted vertex at its coordinate in the retained duplicate-free base bank. -/
private def baseIndex {refined : Refinement cells chosenDepth} (vertices : VertexBank refined)
    (index : Fin vertices.count) : Fin refined.baseTriangulation.vertices.length :=
  let original := vertices.decode index
  let base := refined.baseTriangulation
  have member : vertices.coordinate index ∈ refined.baseCoordinates :=
    (refined.mem_baseCoordinates_iff _).mpr
      ⟨original.1, (refined.mesh original.1).vertices.coordinate_mem original.2⟩
  (CoordinateTriangulation.lookupVertex _ base.vertices (refined.baseTriangulation_vertices.symm ▸ member)).index

/-- Base projection preserves the same original scalar coordinate of each lifted vertex. -/
private theorem baseIndex_coordinate {refined : Refinement cells chosenDepth} (vertices : VertexBank refined)
    (index : Fin vertices.count) :
    refined.baseTriangulation.coordinate (baseIndex vertices index) = vertices.coordinate index := by
  unfold baseIndex
  exact (CoordinateTriangulation.lookupVertex _ _ _).coordinate_eq

end VertexBank

namespace Exteriors.Sewing.Vertices.Meshes.Incidence

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- A constant sheet reading contributes once for each actual finite sheet label. -/
private theorem sumFin_reading (count : Nat) (value : Canonical) :
    sumFin (fun _ : Fin count => value) = (count : Canonical) * value := by
  induction count with
  | zero => exact (zero_mul value).symm
  | succ count retained =>
      rw [sumFin_succ, retained, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Multiplication of an exact reading commutes with the original finite list sum. -/
private theorem sumValues_reading {Entry : Type u} (factor : Canonical) (reading : Entry → Canonical) :
    ∀ entries : List Entry,
      CellBoundary.sumValues (fun entry => factor * reading entry) entries =
        factor * CellBoundary.sumValues reading entries
  | [] => (mul_zero _).symm
  | head :: tail => by
      change factor * reading head + CellBoundary.sumValues _ tail =
        factor * (reading head + CellBoundary.sumValues reading tail)
      rw [sumValues_reading factor reading tail, mul_add]

/-- Each original edge contributes its directed primitive value to the finite sum. -/
private theorem edgeListArea_sum {count : Nat} (points : Fin count → PrimitivePoint) :
    ∀ edges : List (OrientedEdge count), edgeListArea points edges =
      CellBoundary.sumValues (fun edge => edgeArea (points edge.start) (points edge.finish)) edges
  | [] => rfl
  | head :: rest => congrArg (edgeArea (points head.start) (points head.finish) + ·) (edgeListArea_sum points rest)

/-- An indexed boundary mapped into the common bank reads the same composed primitive values. -/
private theorem edgeListArea_vertexMap {source target : Nat} (map : Fin source → Fin target)
    (primitive : Fin target → PrimitivePoint) : ∀ edges : List (OrientedEdge source),
    edgeListArea primitive (edges.map (VertexSewing.OrientedEdge.map map)) =
      edgeListArea (fun index => primitive (map index)) edges
  | [] => rfl
  | edge :: edges => congrArg (fun rest => edgeArea (primitive (map edge.start)) (primitive (map edge.finish)) + rest)
      (edgeListArea_vertexMap map primitive edges)

/-- Locally equal readback functions give equal readings on the same indexed edge bank. -/
private theorem edgeListArea_reading {count : Nat} {first last : Fin count → PrimitivePoint}
    (same : ∀ index, first index = last index) : ∀ edges : List (OrientedEdge count),
    edgeListArea first edges = edgeListArea last edges
  | [] => rfl
  | edge :: edges => congrArg₂ (· + ·) (congrArg₂ edgeArea (same edge.start) (same edge.finish))
      (edgeListArea_reading same edges)

/-- A retained lifted leaf contributes its same original rectangle reading on every sheet. -/
private theorem leaf_reading (cell : Fin faces.regulars.length) (primitive : Canonical → PrimitivePoint)
    (leaf : Power.Frame.Preparation.Region.Budget.Faces.Leaf (refined.mesh cell).vertices) :
    let mesh := refined.mesh cell
    leaf.2.boundarySum (fun vertex => primitive (mesh.vertices.coordinate vertex)) =
      (degree.value : Canonical) * PreparedBoxBoundary.rectangleBoundary primitive 0 leaf.1.val := by
  intro mesh
  have sheetReading (sheet : Fin degree.value) :
      edgeListArea (fun vertex => primitive (mesh.vertices.coordinate vertex))
        (leaf.2.quadrilateralAt sheet).boundary = PreparedBoxBoundary.rectangleBoundary primitive 0 leaf.1.val := by
    let quad := leaf.2.quadrilateralAt sheet
    let read := fun vertex => primitive (mesh.vertices.coordinate vertex)
    have coordinates := mesh.vertices.quadrilateral_coordinates leaf.2.corners sheet
    have same := leaf.2.quadrilateralAt_eq sheet
    have first : read quad.first = primitive (Corners.lowerLeft leaf.1.val) :=
      congrArg primitive ((congrArg (fun q => mesh.vertices.coordinate q.first) same).trans coordinates.1)
    have second : read quad.second = primitive (Corners.lowerRight leaf.1.val) :=
      congrArg primitive ((congrArg (fun q => mesh.vertices.coordinate q.second) same).trans coordinates.2.1)
    have third : read quad.third = primitive (Corners.upperRight leaf.1.val) :=
      congrArg primitive ((congrArg (fun q => mesh.vertices.coordinate q.third) same).trans coordinates.2.2.1)
    have fourth : read quad.fourth = primitive (Corners.upperLeft leaf.1.val) :=
      congrArg primitive ((congrArg (fun q => mesh.vertices.coordinate q.fourth) same).trans coordinates.2.2.2)
    change edgeArea (read quad.first) (read quad.second) + (edgeArea (read quad.second) (read quad.third) +
      (edgeArea (read quad.third) (read quad.fourth) + (edgeArea (read quad.fourth) (read quad.first) + 0))) = _
    rw [first, second, third, fourth, add_zero]
    rw [edgeArea_reverse (primitive (Corners.upperLeft leaf.1.val)) (primitive (Corners.upperRight leaf.1.val)),
      edgeArea_reverse (primitive (Corners.lowerLeft leaf.1.val)) (primitive (Corners.upperLeft leaf.1.val))]
    change _ = edgeArea (primitive (Corners.lowerLeft leaf.1.val)) (primitive (Corners.lowerRight leaf.1.val)) +
      edgeArea (primitive (Corners.lowerRight leaf.1.val)) (primitive (Corners.upperRight leaf.1.val)) -
      edgeArea (primitive (Corners.upperLeft leaf.1.val)) (primitive (Corners.upperRight leaf.1.val)) -
      edgeArea (primitive (Corners.lowerLeft leaf.1.val)) (primitive (Corners.upperLeft leaf.1.val))
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_assoc]
  exact (sumFin_congr sheetReading).trans (sumFin_reading _ _)

/-- One retained ordinary cell sums the same original leaf boxes after forgetting sheet labels. -/
private theorem cell_reading (cell : Fin faces.regulars.length) (primitive : Canonical → PrimitivePoint) :
    let mesh := refined.mesh cell
    edgeListArea (fun vertex => primitive (mesh.vertices.coordinate vertex)) mesh.triangulation.boundary =
      (degree.value : Canonical) *
        CellBoundary.sumValues (PreparedBoxBoundary.rectangleBoundary primitive 0)
          (mesh.leaves.map fun leaf => leaf.1.val) := by
  intro mesh
  have original := mesh.boundary_eq_leaf_sums (fun vertex => primitive (mesh.vertices.coordinate vertex))
  exact original.trans ((CellBoundary.sumValues_congr _ _ _ (fun leaf _ => leaf_reading cell primitive leaf)).trans
    ((sumValues_reading _ _ mesh.leaves).trans (congrArg ((degree.value : Canonical) * ·)
      (CellBoundary.sumValues_map _ _ _).symm)))

/-- The original global lifted residual reads the base boundary once for every retained sheet. -/
public theorem boundary_reading_eq_base (assembly : Incidence meshes) (primitive : Canonical → PrimitivePoint) :
    let base := refined.baseTriangulation
    edgeListArea (fun vertex => primitive (vertices.coordinate vertex)) assembly.triangulation.boundary =
      (degree.value : Canonical) *
        edgeListArea (fun vertex => primitive (base.coordinate vertex)) base.triangulation.boundary := by
  intro base
  let read := fun vertex => primitive (vertices.coordinate vertex)
  have sameFace (index : Fin assembly.count) : assembly.triangulation.faces index = assembly.combined.faces index :=
    (congrArg (fun mesh : Triangulation vertices.count assembly.count => mesh.faces index)
      assembly.triangulation_eq).trans (assembly.combined.withBoundaryCancellation_faces assembly.cancellation index)
  have sameWedges := sumFin_congr (fun face =>
    congrArg (fun triangle : OrientedTriangle vertices.count =>
      triangleWedgeArea (read triangle.first) (read triangle.second) (read triangle.third)) (sameFace face))
  have final := (assembly.triangulation.wedgeSum_eq_boundaryArea read).symm.trans
    (sameWedges.trans (assembly.combined.wedgeSum_eq_boundaryArea read))
  calc
    _ = edgeListArea read assembly.combined.boundary := final
    _ = sumFin (fun cell : Fin faces.regulars.length =>
        edgeListArea read ((exteriors.get cell).edges.map (VertexSewing.OrientedEdge.map (identified.cellMap cell)))) :=
      (congrArg (edgeListArea read) assembly.combined_boundary).trans (edgeListArea_flatten_ofFn read _)
    _ = sumFin (fun cell : Fin faces.regulars.length =>
        (degree.value : Canonical) * CellBoundary.sumValues (PreparedBoxBoundary.rectangleBoundary primitive 0)
          ((refined.mesh cell).leaves.map fun leaf => leaf.1.val)) := by
      apply sumFin_congr
      intro cell
      let mesh := refined.mesh cell
      have localRead (vertex : Fin mesh.vertices.count) :
          read (identified.cellMap cell vertex) = primitive (mesh.vertices.coordinate vertex) :=
        congrArg primitive (identified.cellMap_coordinate cell vertex).symm
      exact (edgeListArea_vertexMap _ read _).trans ((edgeListArea_reading localRead _).trans
        (((exteriors.get cell).edges_area_eq_boundary _).trans (cell_reading cell primitive)))
    _ = _ := by
      rw [sumFin_mul_left, refined.baseTriangulation_boundary_reading primitive]
      apply congrArg ((degree.value : Canonical) * ·)
      rw [refined.baseLeafBoxes_eq]
      let boxes := fun cell : Fin faces.regulars.length => (refined.mesh cell).leaves.map fun leaf => leaf.1.val
      have retained := (CellBoundary.sumValues_flatMap (PreparedBoxBoundary.rectangleBoundary primitive 0) boxes
        (List.ofFn fun cell : Fin faces.regulars.length => cell)).trans (CellBoundary.sumValues_ofFn _)
      exact retained.symm.trans (by
        have sumBoxes (boxes : List Box) :
            CellBoundary.sumValues (PreparedBoxBoundary.rectangleBoundary primitive 0) boxes =
              PreparedBoxBoundary.sumBoxBoundaries primitive boxes := by
          induction boxes with
          | nil => rfl
          | cons box rest ih => exact congrArg (PreparedBoxBoundary.rectangleBoundary primitive 0 box + ·) ih
        exact sumBoxes _)

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}

/-- A surviving hole or frame occurrence has no reversal among any ordinary source's original keys. -/
private theorem source_reverse_absent {occurrence : exteriors.Occurrence}
    (classified : occurrence.Classification neighbors) (notRegular : classified.NotRegular)
    (other : exteriors.Occurrence) (reversed : other.key = occurrence.key.swap) : False := by
  have opposite : occurrence.key.swap ∈ PreparedBoxBoundary.boundaryEdges
      chosenDepth (faces.regularAt other.face).cell.box := reversed ▸ other.boundary_member
  have target := classified.target_boundary
  unfold Occurrence.Classification.NotRegular at notRegular
  unfold Occurrence.Classification.TargetBoundary at target
  generalize neighborEqual : classified.neighbor = neighbor at notRegular target
  clear neighborEqual
  cases neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent cell member matching =>
          cases location with
          | regular position equal => exact notRegular.elim
          | hole position equal =>
              have separated := faces.regular_hole_separated (faces.regularAt other.face)
                (List.getElem_mem other.face.isLt)
                (faces.holes[position.val]'position.isLt) (List.getElem_mem position.isLt)
              exact GridSide.boundaryEdges_disjoint chosenDepth chosenDepth
                (faces.holes[position.val]'position.isLt).cell.box_proper
                (faces.regularAt other.face).cell.box_proper
                (Box.interiorSeparated_symm separated) target opposite
      | exterior equal =>
          exact classified.side.frame_reverse_absent chosenDepth chosenDepth
            (faces.regularAt occurrence.face).cell.box_proper
            (faces.regularAt other.face).cell.box_proper
            (faces.regularAt other.face).cell.box_refines classified.side_member target opposite

namespace BoundaryPreparation

/-- Express the same original zero-sheet signed source word in the retained base vertex indices. -/
public def baseBoundaryWord (prepared : assembly.BoundaryPreparation sides) :
    List (OrientedEdge refined.baseTriangulation.vertices.length) :=
  prepared.baseBoundarySources.map fun position =>
    VertexSewing.OrientedEdge.map (VertexBank.baseIndex vertices)
      (assembly.triangulation.boundary[position.val]'position.isLt)

/-- A selected base edge retains the exact signed source coordinate pair at its original position. -/
private theorem source_edge_key (prepared : assembly.BoundaryPreparation sides)
    (position : Fin assembly.triangulation.boundary.length) :
    let base := refined.baseTriangulation
    let edge := VertexSewing.OrientedEdge.map (VertexBank.baseIndex vertices)
      (assembly.triangulation.boundary[position.val]'position.isLt)
    (base.coordinate edge.start, base.coordinate edge.finish) = (prepared.origins.get position).occurrence.key := by
  intro base edge
  exact (Prod.ext (VertexBank.baseIndex_coordinate vertices _) (VertexBank.baseIndex_coordinate vertices _)).trans
    (prepared.origins.get position).key_eq.symm

/-- The indexed base word reads the same signed coordinate keys in original source order. -/
public theorem baseBoundaryWord_keys (prepared : assembly.BoundaryPreparation sides) :
    let base := refined.baseTriangulation
    prepared.baseBoundaryWord.map (fun edge => (base.coordinate edge.start, base.coordinate edge.finish)) =
      prepared.baseBoundarySources.map (fun position => (prepared.origins.get position).occurrence.key) := by
  intro base
  unfold baseBoundaryWord
  rw [Map.map_map]
  exact Map.map_congr_left (fun position _ => prepared.source_edge_key position)

/-- Projection retains nonloop endpoint coordinates of every selected original occurrence. -/
private theorem baseBoundaryWord_nonloop (prepared : assembly.BoundaryPreparation sides)
    (edge : OrientedEdge refined.baseTriangulation.vertices.length)
    (member : edge ∈ prepared.baseBoundaryWord) : edge.start ≠ edge.finish := by
  obtain ⟨position, _, same⟩ := Map.mem_map.mp member
  let occurrence := (prepared.origins.get position).occurrence
  have key := prepared.source_edge_key position
  have nonloop := PreparedBoxBoundary.boundaryEdges_nonloop chosenDepth (faces.regularAt occurrence.face).cell.box
    (faces.regularAt occurrence.face).cell.box_proper occurrence.boundary_member
  intro loop
  exact nonloop ((congrArg Prod.fst key).symm.trans ((congrArg refined.baseTriangulation.coordinate
    ((congrArg OrientedEdge.start same).trans (loop.trans (congrArg OrientedEdge.finish same).symm))).trans
      (congrArg Prod.snd key)))

/-- No pair of original selected source keys becomes opposite under the same base indexing. -/
private theorem baseBoundaryWord_reduced (prepared : assembly.BoundaryPreparation sides) :
    prepared.baseBoundaryWord.Pairwise (fun first last => first ≠ last.reverse) := by
  have reduced (first last : OrientedEdge refined.baseTriangulation.vertices.length)
      (firstMem : first ∈ prepared.baseBoundaryWord) (lastMem : last ∈ prepared.baseBoundaryWord) :
      first ≠ last.reverse := by
    obtain ⟨firstPos, _, firstRead⟩ := Map.mem_map.mp firstMem
    obtain ⟨lastPos, _, lastRead⟩ := Map.mem_map.mp lastMem
    intro reverse
    let base := refined.baseTriangulation
    let key := fun edge : OrientedEdge base.vertices.length => (base.coordinate edge.start, base.coordinate edge.finish)
    have firstKey := (congrArg key firstRead).symm.trans (prepared.source_edge_key firstPos)
    have lastKey := (congrArg key lastRead).symm.trans (prepared.source_edge_key lastPos)
    have opposite := firstKey.symm.trans ((congrArg key reverse).trans (congrArg Prod.swap lastKey))
    let origin := prepared.origins.get lastPos
    exact source_reverse_absent (sides.get origin.occurrenceIndex)
      (origin.not_regular sides prepared.connections (List.getElem_mem lastPos.isLt)) _ opposite
  have pairwise (entries : List (OrientedEdge refined.baseTriangulation.vertices.length))
      (inside : ∀ edge ∈ entries, edge ∈ prepared.baseBoundaryWord) :
      entries.Pairwise (fun first last => first ≠ last.reverse) := by
    induction entries with
    | nil => exact .nil
    | cons head rest ih =>
        exact .cons (fun tail member => reduced head tail (inside head List.mem_cons_self)
          (inside tail (List.mem_cons_of_mem _ member)))
          (ih (fun edge member => inside edge (List.mem_cons_of_mem _ member)))
  exact pairwise _ (fun _ member => member)

/-- The exact block of an original signed source contributes the same reading at every retained sheet. -/
private theorem signed_block_reading (prepared : assembly.BoundaryPreparation sides)
    (primitive : Canonical → PrimitivePoint) (position : Fin assembly.triangulation.boundary.length) :
    let occurrence := (prepared.origins.get position).occurrence
    let read := fun vertex => primitive (vertices.coordinate vertex)
    let edge := assembly.triangulation.boundary[position.val]'position.isLt
    edgeListArea read (List.ofFn fun sheet : Fin degree.value => identified.occurrenceEdge occurrence sheet) =
      (degree.value : Canonical) * edgeArea (read edge.start) (read edge.finish) := by
  intro occurrence read edge
  have mapped : ((List.ofFn fun sheet : Fin degree.value => sheet).map (identified.occurrenceEdge occurrence)) =
      (List.ofFn fun sheet : Fin degree.value => identified.occurrenceEdge occurrence sheet) :=
    OfFn.Basic.map_ofFn
  rw [edgeListArea_sum, ← mapped, CellBoundary.sumValues_map, CellBoundary.sumValues_ofFn]
  refine (sumFin_congr fun sheet => ?_).trans (sumFin_reading _ _)
  exact congrArg (fun endpoints => edgeArea (primitive endpoints.1) (primitive endpoints.2))
    ((identified.occurrenceEdge_coordinates occurrence sheet).trans (prepared.origins.get position).key_eq)

/-- The returned stored zero-sheet sources reproduce the full lifted boundary reading after scaling. -/
private theorem boundary_reading_eq_sources (prepared : assembly.BoundaryPreparation sides)
    (primitive : Canonical → PrimitivePoint) :
    let base := refined.baseTriangulation
    edgeListArea (fun vertex => primitive (vertices.coordinate vertex)) assembly.triangulation.boundary =
      (degree.value : Canonical) *
        edgeListArea (fun vertex => primitive (base.coordinate vertex)) prepared.baseBoundaryWord := by
  intro base
  let read := fun vertex => primitive (vertices.coordinate vertex)
  let baseRead := fun vertex => primitive (base.coordinate vertex)
  let area := fun (edge : OrientedEdge vertices.count) => edgeArea (read edge.start) (read edge.finish)
  let original := fun position : Fin assembly.triangulation.boundary.length =>
    assembly.triangulation.boundary[position.val]'position.isLt
  calc
    _ = edgeListArea read (prepared.boundarySourceBlocks prepared.baseBoundarySources) :=
      edgeListArea_reordering read prepared.boundary_reordering_sourceBlocks
    _ = CellBoundary.sumValues (fun position => (degree.value : Canonical) * area (original position))
        prepared.baseBoundarySources := by
      rw [prepared.boundarySourceBlocks_eq]
      rw [edgeListArea_sum, CellBoundary.sumValues_flatMap]
      apply CellBoundary.sumValues_congr
      intro position _
      exact (edgeListArea_sum read _).symm.trans (prepared.signed_block_reading primitive position)
    _ = _ := by
      rw [sumValues_reading]
      apply congrArg ((degree.value : Canonical) * ·)
      have projected : prepared.baseBoundaryWord =
          (prepared.baseBoundarySources.map original).map
            (VertexSewing.OrientedEdge.map (VertexBank.baseIndex vertices)) := by
        unfold baseBoundaryWord
        rw [Map.map_map]
        rfl
      rw [projected, edgeListArea_vertexMap]
      have same (index : Fin vertices.count) : baseRead (VertexBank.baseIndex vertices index) = read index :=
        congrArg primitive (VertexBank.baseIndex_coordinate vertices index)
      exact (CellBoundary.sumValues_map _ original _).symm.trans
        ((edgeListArea_sum read _).symm.trans (edgeListArea_reading same _).symm)

/-- Extend arbitrary primitive assignments on the retained base bank to its actual coordinate values. -/
private def extendBaseReading (refined : Refinement cells chosenDepth)
    (points : Fin refined.baseTriangulation.vertices.length → PrimitivePoint) (point : Canonical) : PrimitivePoint :=
  if present : point ∈ refined.baseTriangulation.vertices then
    points (CoordinateTriangulation.lookupVertex point refined.baseTriangulation.vertices present).index
  else PrimitivePoint.zero

/-- The exact base coordinate index reads back its arbitrary original primitive value. -/
private theorem extendBaseReading_at (refined : Refinement cells chosenDepth)
    (points : Fin refined.baseTriangulation.vertices.length → PrimitivePoint)
    (index : Fin refined.baseTriangulation.vertices.length) :
    extendBaseReading refined points (refined.baseTriangulation.coordinate index) = points index := by
  let base := refined.baseTriangulation
  have member : base.coordinate index ∈ base.vertices := List.getElem_mem index.isLt
  let lookup := CoordinateTriangulation.lookupVertex (base.coordinate index) base.vertices member
  have unique : base.vertices.Nodup := refined.baseTriangulation_vertices.symm ▸ refined.baseCoordinates_nodup
  have same : lookup.index = index := Fin.ext
    (Nodup.getElem_index_injective unique lookup.index.isLt index.isLt lookup.coordinate_eq)
  unfold extendBaseReading
  rw [dite_eq_left member]
  exact congrArg points same

/-- The computed ordinary base boundary reorders to the original zero-sheet signed source word.

Both words retain the actual source occurrences in their own orders. Their
shared primitive readings agree after cancelling the positive number of
lifts. Nonloop and reduced-boundary laws recover the exact reordering.
-/
public theorem baseBoundary_reordering (prepared : assembly.BoundaryPreparation sides) :
    EdgeReordering refined.baseTriangulation.triangulation.boundary prepared.baseBoundaryWord := by
  let base := refined.baseTriangulation
  apply EdgeReordering.of_readings base.triangulation.boundary prepared.baseBoundaryWord
    (baseBoundary_nonloop refined) prepared.baseBoundaryWord_nonloop
    refined.baseTriangulation_boundary_reduced prepared.baseBoundaryWord_reduced
  intro points
  let primitive := extendBaseReading refined points
  have read := extendBaseReading_at refined points
  have same := (assembly.boundary_reading_eq_base primitive).symm.trans
    (prepared.boundary_reading_eq_sources primitive)
  have nonzero : (degree.value : Canonical) ≠ 0 := by
    intro zero
    have positive := (Rat.Fraction.Cast.Order.natCast_pos_direct degree.positive).ne'
    exact positive ((Gaussian.Cast.natCast_re _).symm.trans
      ((congrArg Gaussian.Basic.re zero).trans Gaussian.Basic.zero_re))
  have matched := Gaussian.Field.mul_right_cancel_of_ne nonzero
    ((mul_comm _ _).trans (same.trans (mul_comm _ _)))
  exact (edgeListArea_reading read _).symm.trans (matched.trans (edgeListArea_reading read _))

/-- The computed ordinary base boundary counts precisely the same original signed zero-sheet positions. -/
public theorem baseBoundary_length (prepared : assembly.BoundaryPreparation sides) :
    refined.baseTriangulation.triangulation.boundary.length = prepared.baseBoundarySources.length :=
  prepared.baseBoundary_reordering.length_eq.trans (Map.length_map _ _)

/-- The active lifted incidence Euler characteristic is the degree times its actual base Euler characteristic. -/
public theorem activeEuler_eq_base (prepared : assembly.BoundaryPreparation sides)
    (active : assembly.triangulation.ActiveVertices) :
    ((active.labels.length : Int) -
      ((assembly.triangulation.boundary.length + assembly.triangulation.internalEdges.length : Nat) : Int) +
      (assembly.count : Int)) =
      (degree.value : Int) * refined.baseTriangulation.triangulation.eulerCharacteristic := by
  let base := refined.baseTriangulation
  let degreeInt : Int := degree.value
  have baseCount := refined.twice_baseEulerCharacteristic
  change 2 * base.triangulation.eulerCharacteristic = _ at baseCount
  have baseBoundary := prepared.baseBoundary_length
  change base.triangulation.boundary.length = _ at baseBoundary
  rw [baseBoundary] at baseCount
  have matched := (assembly.twice_activeEuler_eq prepared active).trans
    (congrArg (degreeInt * ·) baseCount.symm)
  have scale : degreeInt * (2 * base.triangulation.eulerCharacteristic) =
      2 * (degreeInt * base.triangulation.eulerCharacteristic) :=
    (Int.Arithmetic.mul_assoc _ _ _).symm.trans ((congrArg (· * base.triangulation.eulerCharacteristic)
      (Int.Arithmetic.mul_comm degreeInt 2)).trans (Int.Arithmetic.mul_assoc _ _ _))
  have doubled := matched.trans scale
  exact Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) doubled

end BoundaryPreparation

end Exteriors.Sewing.Vertices.Meshes.Incidence
end PuncturedFaces.CellMeshes.Refinement
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
