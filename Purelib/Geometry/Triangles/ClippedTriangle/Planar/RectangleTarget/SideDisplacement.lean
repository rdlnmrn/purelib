module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SideAreaFlux
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarIncidence
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SelectedBoundary
import Purelib.Geometry.Triangles.BoxRefinement.LineReadback
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
public import Purelib.Geometry.Triangles.BoxRefinement
public import Purelib.Geometry.Polygons.SignedArea.IntervalFlux
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.RectangleTarget.SideCrossing
public import Purelib.Geometry.Polygons.SignedArea.IntervalFlux.Chambers
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Filter
import Purelib.Data.List.Fold
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! Exact side displacements of the original selected rectangle target. -/

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar.RectangleTarget

open Purelib.Data.List
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarIncidence
open Purelib.Geometry.Rectangle
open Purelib.Geometry.Rectangle.Partition
open PreparedAxisPartitions renaming Interval → SideInterval
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Geometry.Polygons.SignedArea

/-- Clear the proper source widths in the normalized diagonal equation. -/
private def diagonalLevel (source : Box) (query : Canonical) : Rational :=
  (query.re - source.xLower) * (source.yUpper - source.yLower) -
    (query.im - source.yLower) * (source.xUpper - source.xLower)

/-- A query on the original source diagonal gives zero in its exact affine reading. -/
private theorem diagonal_zero (source : Box) (proper : source.Proper) (query : Canonical)
    (same : (Rectangle.normalize source (point query)).x = (Rectangle.normalize source (point query)).y) :
    diagonalLevel source query = 0 := by
  let width := source.xUpper - source.xLower
  let height := source.yUpper - source.yLower
  let x := query.re - source.xLower
  let y := query.im - source.yLower
  change x / width = y / height at same
  have xCancel := Fraction.Field.div_mul_cancel_of_ne x width (Arithmetic.sub_pos_direct proper.1).ne'
  have yCancel := Fraction.Field.div_mul_cancel_of_ne y height (Arithmetic.sub_pos_direct proper.2).ne'
  change x * height - y * width = 0
  calc
    _ = (x / width * width) * height - (y / height * height) * width := by rw [xCancel, yCancel]
    _ = (x / width) * (width * height) - (y / height) * (width * height) := by ring1
    _ = _ := by rw [same]; ring1

/-- Compute the source diagonal reading at a scalar zero on the original target side. -/
private def diagonalOrigin (source target : Box) (boundary : Fin 4) : Rational :=
  diagonalLevel source (sidePoint target boundary 0)

/-- Compute the source diagonal velocity on the original target side. -/
private def diagonalVelocity (source target : Box) (boundary : Fin 4) : Rational :=
  diagonalLevel source (sidePoint target boundary 1) - diagonalOrigin source target boundary

/-- Each side scalar reads the same affine source diagonal function. -/
private theorem diagonal_scalar (source target : Box) (boundary : Fin 4) (value : Rational) :
    diagonalLevel source (sidePoint target boundary value) =
      diagonalOrigin source target boundary + value * diagonalVelocity source target boundary := by
  let x := source.xLower
  let y := source.yLower
  let w := source.xUpper - x
  let h := source.yUpper - y
  have horizontal (c : Rational) : (value - x) * h - (c - y) * w =
      ((0 - x) * h - (c - y) * w) +
        value * (((1 - x) * h - (c - y) * w) - ((0 - x) * h - (c - y) * w)) := by ring1
  have vertical (c : Rational) : (c - x) * h - (value - y) * w =
      ((c - x) * h - (0 - y) * w) +
        value * (((c - x) * h - (1 - y) * w) - ((c - x) * h - (0 - y) * w)) := by ring1
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · exact horizontal target.yLower
  · exact vertical target.xUpper
  · exact horizontal target.yUpper
  · exact vertical target.xLower

/-- The diagonal is transverse to every supporting line of the target rectangle. -/
private theorem diagonal_velocity_nonzero (source target : Box) (proper : source.Proper) (boundary : Fin 4) :
    diagonalVelocity source target boundary ≠ 0 := by
  have horizontal : source.xUpper - source.xLower ≠ 0 := (Arithmetic.sub_pos_direct proper.1).ne'
  have vertical : source.yUpper - source.yLower ≠ 0 := (Arithmetic.sub_pos_direct proper.2).ne'
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · have same : diagonalVelocity source target 0 = source.yUpper - source.yLower := by
      dsimp only [diagonalVelocity, diagonalOrigin, diagonalLevel]
      change (1 - source.xLower) * _ - (target.yLower - source.yLower) * _ -
        ((0 - source.xLower) * _ - (target.yLower - source.yLower) * _) = _
      ring1
    exact fun zero => vertical (same.symm.trans zero)
  · have same : diagonalVelocity source target 1 = -(source.xUpper - source.xLower) := by
      dsimp only [diagonalVelocity, diagonalOrigin, diagonalLevel]
      change (target.xUpper - source.xLower) * _ - (1 - source.yLower) * _ -
        ((target.xUpper - source.xLower) * _ - (0 - source.yLower) * _) = _
      ring1
    exact fun zero => horizontal (Purelib.Algebra.Group.eq_zero_of_neg_eq_zero (same.symm.trans zero))
  · have same : diagonalVelocity source target 2 = source.yUpper - source.yLower := by
      dsimp only [diagonalVelocity, diagonalOrigin, diagonalLevel]
      change (1 - source.xLower) * _ - (target.yUpper - source.yLower) * _ -
        ((0 - source.xLower) * _ - (target.yUpper - source.yLower) * _) = _
      ring1
    exact fun zero => vertical (same.symm.trans zero)
  · have same : diagonalVelocity source target 3 = -(source.xUpper - source.xLower) := by
      dsimp only [diagonalVelocity, diagonalOrigin, diagonalLevel]
      change (target.xLower - source.xLower) * _ - (1 - source.yLower) * _ -
        ((target.xLower - source.xLower) * _ - (0 - source.yLower) * _) = _
      ring1
    exact fun zero => horizontal (Purelib.Algebra.Group.eq_zero_of_neg_eq_zero (same.symm.trans zero))

/-- The target side is bounded by its own proper original scalar interval. -/
private theorem sideProper (target : Box) (proper : target.Proper) (boundary : Fin 4) :
    sideLower target boundary < sideUpper target boundary := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · exact proper.1
  · exact proper.2
  · exact proper.1
  · exact proper.2

/-- The closed box contains every strict scalar point on its original side. -/
private theorem side_closed (target : Box) (boundary : Fin 4) (scalar : Rational)
    (bounds : SideScalarInterior target boundary scalar) : target.Contains (sidePoint target boundary scalar) := by
  revert bounds
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · intro inside
    exact ⟨inside.1.le, inside.2.le, le_rfl, target.y_valid⟩
  · intro inside
    exact ⟨target.x_valid, le_rfl, inside.1.le, inside.2.le⟩
  · intro inside
    exact ⟨inside.1.le, inside.2.le, target.y_valid, le_rfl⟩
  · intro inside
    exact ⟨le_rfl, target.x_valid, inside.1.le, inside.2.le⟩

/-- The actual target-side events are the retained leaf coordinates and original source diagonal intersection. -/
private def chamberEvents (source target : Box) (boundary : Fin 4) : List Rational :=
  let upper := (boxLineSequence target (upperTriangle source)).leaves
  let lower := (boxLineSequence target (lowerTriangle source)).leaves
  ((CoordinateTriangulation.triangleVertices upper ++ CoordinateTriangulation.triangleVertices lower).map
    (sideScalar boundary)) ++
      PreparedSegmentCuts.crossings (diagonalOrigin source target boundary)
        (diagonalVelocity source target boundary) [0]

/-- Retain the increasing ordered chambers of the same original target side. -/
private def targetChambers (source target : Box) (proper : target.Proper) (boundary : Fin 4) :
    AxisPartition (sideLower target boundary) (sideUpper target boundary) (chamberEvents source target boundary) :=
  AxisPartition.build _ _ (sideProper target proper boundary) (chamberEvents source target boundary)

/-- A retained chamber midpoint avoids all original event scalars. -/
private theorem midpoint_avoids {source target : Box} {proper : target.Proper} {boundary : Fin 4}
    {interval : SideInterval} (member : interval ∈ (targetChambers source target proper boundary).intervals)
    {value : Rational} (event : value ∈ chamberEvents source target boundary) :
    (interval.lower + interval.upper) / 2 ≠ value := by
  intro same
  have midpoint := PreparedSegmentCuts.midpoint_bounds interval
  cases (targetChambers source target proper boundary).cut_outside member event with
  | inl below => exact midpoint.1.not_ge (same.le.trans below)
  | inr above => exact midpoint.2.not_ge (above.trans_eq same.symm)

/-- Every actual target-side chamber has the net signed crossing of the original two face occurrence banks. -/
private theorem rectangle_signed_chamber (source target : Box) (sourceProper : source.Proper)
    (targetProper : target.Proper) (nested : target.Refines source) (boundary : Fin 4)
    (interval : SideInterval) (member : interval ∈ (targetChambers source target targetProper boundary).intervals) :
    let cut := (interval.lower + interval.upper) / 2
    let upper := filteredIncidence target (upperTriangle source)
    let lower := filteredIncidence target (lowerTriangle source)
    supportedScalarCutSum target boundary cut (upper.boundarySides ++ upper.exposedSides) +
      supportedScalarCutSum target boundary cut (lower.boundarySides ++ lower.exposedSides) =
        if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1 := by
  let cut := (interval.lower + interval.upper) / 2
  let query := sidePoint target boundary cut
  have frame := (targetChambers source target targetProper boundary).interval_bounds member
  have middle := PreparedSegmentCuts.midpoint_bounds interval
  have inside : SideScalarInterior target boundary cut :=
    sideScalarInterior_of_bounds target boundary cut (frame.1.trans_lt middle.1) (middle.2.trans_le frame.2)
  have offDiagonal : (Rectangle.normalize source (point query)).x ≠ (Rectangle.normalize source (point query)).y := by
    intro same
    have zero := diagonal_zero source sourceProper query same
    change diagonalLevel source (sidePoint target boundary cut) = 0 at zero
    rw [diagonal_scalar] at zero
    have event := PreparedSegmentCuts.mem_crossings_of_zero
      (diagonalOrigin source target boundary) (diagonalVelocity source target boundary)
      (.inr (diagonal_velocity_nonzero source target sourceProper boundary)) cut zero
    exact midpoint_avoids member (List.mem_append_right _ event) rfl
  let upperLeaves := (boxLineSequence target (upperTriangle source)).leaves
  let lowerLeaves := (boxLineSequence target (lowerTriangle source)).leaves
  let vertices := CoordinateTriangulation.triangleVertices upperLeaves ++
    CoordinateTriangulation.triangleVertices lowerLeaves
  have avoids (v : Canonical) (vertex : v ∈ vertices) : query ≠ v := by
    intro same
    have event : sideScalar boundary v ∈ chamberEvents source target boundary :=
      List.mem_append_left _ (Map.mem_map_of_mem vertex)
    apply midpoint_avoids member event
    exact (sideScalar_sidePoint target boundary cut).symm.trans (congrArg (sideScalar boundary) same)
  have avoidUpper (face : CoordinateTriangle) (present : face ∈ upperLeaves) :
      query ≠ face.first ∧ query ≠ face.second ∧ query ≠ face.third := by
    have h := CoordinateTriangulation.triangleVertices_mem present
    exact ⟨avoids _ (List.mem_append_left _ h.1), avoids _ (List.mem_append_left _ h.2.1),
      avoids _ (List.mem_append_left _ h.2.2)⟩
  have avoidLower (face : CoordinateTriangle) (present : face ∈ lowerLeaves) :
      query ≠ face.first ∧ query ≠ face.second ∧ query ≠ face.third := by
    have h := CoordinateTriangulation.triangleVertices_mem present
    exact ⟨avoids _ (List.mem_append_right _ h.1), avoids _ (List.mem_append_right _ h.2.1),
      avoids _ (List.mem_append_right _ h.2.2)⟩
  have signed := signed_cut source target sourceProper targetProper nested boundary query
    (side_closed target boundary cut inside) (sidePoint_interior target boundary cut inside).1
    offDiagonal avoidUpper avoidLower
  dsimp only at signed ⊢
  rw [sideScalar_sidePoint] at signed
  exact signed

/-- Read the original selected incidence's boundary and exposed endpoint pairs in order. -/
@[expose] public def originalBoundaryPairs (target : Box) (original : CoordinateTriangle) :
    List (Canonical × Canonical) :=
  let leaves := (boxLineSequence target original).leaves
  let work := filteredIncidence target original
  (work.boundarySides ++ work.exposedSides).map fun side => sourceCoordinates leaves side.val

/-- The two actual source face boundaries stay in their original upper and lower order. -/
@[expose] public def boundaryPairs (source target : Box) : List (Canonical × Canonical) :=
  originalBoundaryPairs target (upperTriangle source) ++ originalBoundaryPairs target (lowerTriangle source)

/-- Both supplied coordinates are on the named original target side. -/
public abbrev Supports (target : Box) (boundary : Fin 4) (ends : Canonical × Canonical) : Prop :=
  sideDistance target boundary ends.1 = 0 ∧ sideDistance target boundary ends.2 = 0

/-- Retain the scalar projection of each actual pair supported by this target side. -/
@[expose] public def projectedBank (target : Box) (boundary : Fin 4) (pairs : List (Canonical × Canonical)) :
    List (Rational × Rational) :=
  (pairs.filter fun ends => decide (Supports target boundary ends)).map
    fun ends => (sideScalar boundary ends.1, sideScalar boundary ends.2)

/-- Project each half of the original occurrence list onto the same target side. -/
private theorem projected_append (target : Box) (boundary : Fin 4) (left right : List (Canonical × Canonical)) :
    projectedBank target boundary (left ++ right) =
      projectedBank target boundary left ++ projectedBank target boundary right := by
  unfold projectedBank
  rw [Filter.filter_append, Map.map_append]

/-- The projected bank reads the provided supported-cut fold of the same indexed sides. -/
private theorem projected_crossings (target : Box) (boundary : Fin 4) (cut : Rational)
    {faces : List CoordinateTriangle} (bank : List (IndexedSide faces)) :
    IntervalFlux.crossings (projectedBank target boundary
      (bank.map fun side => sourceCoordinates faces side.val)) cut =
        supportedScalarCutSum target boundary cut bank := by
  induction bank with
  | nil => rfl
  | cons side rest ih =>
      let ends := sourceCoordinates faces side.val
      let restPairs := rest.map fun side => sourceCoordinates faces side.val
      change IntervalFlux.crossings (projectedBank target boundary (ends :: restPairs)) cut =
        supportedScalarCut target boundary cut side + supportedScalarCutSum target boundary cut rest
      by_cases supports : Supports target boundary ends
      · have yes : decide (Supports target boundary ends) = true := decide_eq_true supports
        unfold projectedBank
        rw [Filter.filter_cons, yes]
        change ((if sideScalar boundary ends.1 ≤ cut then (1 : Rational) else 0) -
          (if sideScalar boundary ends.2 ≤ cut then 1 else 0)) +
          IntervalFlux.crossings (projectedBank target boundary restPairs) cut =
            supportedScalarCut target boundary cut side + supportedScalarCutSum target boundary cut rest
        rw [ih, supportedScalarCut, ite_eq_left supports]
      · have no : decide (Supports target boundary ends) = false := decide_eq_false supports
        unfold projectedBank
        rw [Filter.filter_cons, no]
        change IntervalFlux.crossings (projectedBank target boundary restPairs) cut = _
        rw [ih, supportedScalarCut_of_unsupported target boundary cut side supports]
        ring1

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- Every endpoint of any selected cyclic side lies in the same original target box. -/
private theorem selected_endpoints (target : Box) (original : CoordinateTriangle)
    (side : IndexedSide (boxLineSequence target original).leaves)
    (selected : selectedSide (filteredIncidence target original).selected.val side = true) :
    let ends := sourceCoordinates (boxLineSequence target original).leaves side.val
    target.Contains ends.1 ∧ target.Contains ends.2 := by
  let work := filteredIncidence target original
  have inside := (work.selectedIndex_contained side.val.source).mp selected
  dsimp only
  rw [side.coordinates]
  revert inside
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side.val.first
  · exact fun h => ⟨h.1, h.2.1⟩
  · exact fun h => ⟨h.2.1, h.2.2⟩
  · exact fun h => ⟨h.2.2, h.1⟩

/-- The original indexed endpoints occur in the same original face vertex bank. -/
private theorem indexed_vertices {faces : List CoordinateTriangle} (side : IndexedSide faces) :
    let ends := sourceCoordinates faces side.val
    ends.1 ∈ CoordinateTriangulation.triangleVertices faces ∧
      ends.2 ∈ CoordinateTriangulation.triangleVertices faces := by
  let leaf := faces.get side.val.source
  have vertices := CoordinateTriangulation.triangleVertices_mem (List.getElem_mem side.val.source.isLt)
  have vertex (v : Canonical) (atLeaf : VertexAt leaf v) : v ∈ CoordinateTriangulation.triangleVertices faces := by
    rcases atLeaf with same | same | same
    · rw [← same]; exact vertices.1
    · rw [← same]; exact vertices.2.1
    · rw [← same]; exact vertices.2.2
  let cycle := CyclicFace.coordinateSide leaf side.val.first
  dsimp only
  rw [side.coordinates]
  exact ⟨vertex _ (cycle.vertex.mpr (.inl rfl)), vertex _ (cycle.vertex.mpr (.inr (.inl rfl)))⟩

/-- A coordinate pair from the original incidence bank keeps its endpoint locations and original vertex indices. -/
public theorem pair_vertices (target : Box) (original : CoordinateTriangle) (ends : Canonical × Canonical)
    (retained : ends ∈ originalBoundaryPairs target original) :
    let vertices := CoordinateTriangulation.triangleVertices (boxLineSequence target original).leaves
    (target.Contains ends.1 ∧ target.Contains ends.2) ∧ (ends.1 ∈ vertices ∧ ends.2 ∈ vertices) := by
  let work := filteredIncidence target original
  obtain ⟨side, member, readback⟩ := Map.mem_map.mp retained
  rw [← readback]
  apply And.intro _ (indexed_vertices side)
  rcases Membership.mem_append.mp member with boundary | exposed
  · exact selected_endpoints target original side ((work.mem_boundarySides side).mp boundary).2
  · exact work.exposedSide_endpoints_inside side exposed

/-- The original side scalar of a target-box member is inside that side's closed scalar interval. -/
private theorem scalar_closed (target : Box) (boundary : Fin 4) (query : Canonical)
    (inside : target.Contains query) :
    sideLower target boundary ≤ sideScalar boundary query ∧
      sideScalar boundary query ≤ sideUpper target boundary := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · exact ⟨inside.1, inside.2.1⟩
  · exact ⟨inside.2.2.1, inside.2.2.2⟩
  · exact ⟨inside.1, inside.2.1⟩
  · exact ⟨inside.2.2.1, inside.2.2.2⟩

/-- Every actual projected side edge stays inside its frame and both endpoints are retained chamber events. -/
private theorem projected_bounds_events (source target : Box) (boundary : Fin 4) (edge : Rational × Rational)
    (member : edge ∈ projectedBank target boundary (boundaryPairs source target)) :
    (sideLower target boundary ≤ edge.1 ∧ edge.1 ≤ sideUpper target boundary ∧
      sideLower target boundary ≤ edge.2 ∧ edge.2 ≤ sideUpper target boundary) ∧
      edge.1 ∈ chamberEvents source target boundary ∧ edge.2 ∈ chamberEvents source target boundary := by
  obtain ⟨ends, retained, rfl⟩ := Map.mem_map.mp member
  have original := (Filter.mem_filter.mp retained).1
  let up := CoordinateTriangulation.triangleVertices (boxLineSequence target (upperTriangle source)).leaves
  let low := CoordinateTriangulation.triangleVertices (boxLineSequence target (lowerTriangle source)).leaves
  have both : (target.Contains ends.1 ∧ target.Contains ends.2) ∧
      (ends.1 ∈ up ++ low ∧ ends.2 ∈ up ++ low) := by
    rcases Membership.mem_append.mp original with upper | lower
    · have facts := pair_vertices target (upperTriangle source) ends upper
      exact ⟨facts.1, List.mem_append_left _ facts.2.1, List.mem_append_left _ facts.2.2⟩
    · have facts := pair_vertices target (lowerTriangle source) ends lower
      exact ⟨facts.1, List.mem_append_right _ facts.2.1, List.mem_append_right _ facts.2.2⟩
  have first := scalar_closed target boundary ends.1 both.1.1
  have last := scalar_closed target boundary ends.2 both.1.2
  exact ⟨⟨first.1, first.2, last.1, last.2⟩,
    List.mem_append_left _ (Map.mem_map_of_mem both.2.1),
    List.mem_append_left _ (Map.mem_map_of_mem both.2.2)⟩

/-- The actual retained target side crossing banks have the full signed side displacement. -/
public theorem side_displacement (source target : Box) (sourceProper : source.Proper)
    (targetProper : target.Proper) (nested : target.Refines source) (boundary : Fin 4) :
    IntervalFlux.displacement (projectedBank target boundary (boundaryPairs source target)) =
      (if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1) *
        (sideUpper target boundary - sideLower target boundary) := by
  let bank := projectedBank target boundary (boundaryPairs source target)
  apply IntervalFlux.displacement_of_constant_chambers bank (targetChambers source target targetProper boundary)
  · exact fun edge member => (projected_bounds_events source target boundary edge member).1
  · exact fun edge member => (projected_bounds_events source target boundary edge member).2
  · intro interval member
    let cut := (interval.lower + interval.upper) / 2
    have signed := rectangle_signed_chamber source target sourceProper targetProper nested boundary interval member
    change IntervalFlux.crossings bank cut = _
    unfold bank boundaryPairs
    rw [projected_append]
    unfold IntervalFlux.crossings
    rw [Map.map_append, Fold.sum_append (by intro; ring1) (by intros; ring1)]
    change IntervalFlux.crossings (projectedBank target boundary (originalBoundaryPairs target (upperTriangle source)))
      cut + IntervalFlux.crossings
        (projectedBank target boundary (originalBoundaryPairs target (lowerTriangle source))) cut = _
    unfold originalBoundaryPairs
    rw [projected_crossings, projected_crossings]
    exact signed

/-- Target-side event scalars come from every vertex of the original indexed cut leaves. -/
public def planarEvents {count : Nat} (target : Box) (faces : Fin count → CoordinateTriangle)
    (boundary : Fin 4) : List Rational :=
  (List.ofFn faces).flatMap fun original =>
    (CoordinateTriangulation.triangleVertices (boxLineSequence target original).leaves).map (sideScalar boundary)

/-- The actual ordered chambers of a target side for an original indexed planar face family.

The event bank uses the actual vertex coordinates of the cut leaves of
each original face, including leaves rejected by vertexwise box selection.
-/
public def planarChambers {count : Nat} (target : Box) (proper : target.Proper)
    (faces : Fin count → CoordinateTriangle) (boundary : Fin 4) :
    AxisPartition (sideLower target boundary) (sideUpper target boundary) (planarEvents target faces boundary) :=
  AxisPartition.build _ _ (sideProper target proper boundary) (planarEvents target faces boundary)

/-- The midpoint of a retained target chamber belongs to the closed original target box. -/
public theorem planarChamber_closed {count : Nat} (target : Box) (proper : target.Proper)
    (faces : Fin count → CoordinateTriangle) (boundary : Fin 4) (interval : SideInterval)
    (member : interval ∈ (planarChambers target proper faces boundary).intervals) :
    target.Contains (sidePoint target boundary ((interval.lower + interval.upper) / 2)) := by
  have frame := (planarChambers target proper faces boundary).interval_bounds member
  have middle := PreparedSegmentCuts.midpoint_bounds interval
  exact side_closed target boundary _ (sideScalarInterior_of_bounds _ _ _
    (frame.1.trans_lt middle.1) (middle.2.trans_le frame.2))

/-- Every retained chamber has precisely the signed occurrence selected by the original source cover.

The query is the midpoint of its actual scalar interval. Its readback uses
the independently located original source at the finite inward sample of
that same side point. Every other indexed face contributes zero.
-/
public theorem planar_signed_chamber {count : Nat} (target : Box) (proper : target.Proper)
    (faces : Fin count → CoordinateTriangle)
    (cover : ∀ p : Canonical, target.StrictContains p → {index : Fin count // FaceContains (faces index) (point p)})
    (positive : ∀ i : Fin count, 0 < coordinateTriangleArea (faces i).first (faces i).second (faces i).third)
    (separated : ∀ i j : Fin count, ∀ inside : FaceInterior (faces i), FaceContains (faces j) inside.point → i = j)
    (boundary : Fin 4) (interval : SideInterval)
    (member : interval ∈ (planarChambers target proper faces boundary).intervals) :
    let cut := (interval.lower + interval.upper) / 2
    let query := sidePoint target boundary cut
    let closed := planarChamber_closed target proper faces boundary interval member
    let index := inwardSourceIndex target proper faces query closed cover
    let contribution := fun i : Fin count => faceCutValue target (faces i) boundary cut
    let sign : Rational := if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1
    contribution index = sign ∧ (∀ i : Fin count, i ≠ index → contribution i = 0) ∧
      sumFin contribution = sign := by
  let cut := (interval.lower + interval.upper) / 2
  let query := sidePoint target boundary cut
  have frame := (planarChambers target proper faces boundary).interval_bounds member
  have middle := PreparedSegmentCuts.midpoint_bounds interval
  have inside : SideScalarInterior target boundary cut :=
    sideScalarInterior_of_bounds target boundary cut (frame.1.trans_lt middle.1) (middle.2.trans_le frame.2)
  have avoids (i : Fin count) (leaf : CoordinateTriangle)
      (present : leaf ∈ (boxLineSequence target (faces i)).leaves) :
      query ≠ leaf.first ∧ query ≠ leaf.second ∧ query ≠ leaf.third := by
    have avoid (v : Canonical)
        (vertex : v ∈ CoordinateTriangulation.triangleVertices (boxLineSequence target (faces i)).leaves) :
        query ≠ v := by
      intro same
      have event : sideScalar boundary v ∈ planarEvents target faces boundary :=
        Flatten.mem_flatMap.mpr ⟨faces i, OfFn.Basic.mem_ofFn.mpr ⟨i, rfl⟩, Map.mem_map_of_mem vertex⟩
      have scalar : cut = sideScalar boundary v :=
        (sideScalar_sidePoint target boundary cut).symm.trans (congrArg (sideScalar boundary) same)
      cases (planarChambers target proper faces boundary).cut_outside member event with
      | inl below => exact middle.1.not_ge (scalar.le.trans below)
      | inr above => exact middle.2.not_ge (above.trans_eq scalar.symm)
    have vertices := CoordinateTriangulation.triangleVertices_mem present
    exact ⟨avoid _ vertices.1, avoid _ vertices.2.1, avoid _ vertices.2.2⟩
  have signed := planar_signed_cut target proper faces cover positive separated boundary query
    (planarChamber_closed target proper faces boundary interval member)
    (sidePoint_interior target boundary cut inside).1 avoids
  dsimp only at signed ⊢
  rw [sideScalar_sidePoint] at signed
  exact signed

/-- The ordered combined incidence boundary of the original independently clipped faces. -/
public def planarBoundaryPairs {count : Nat} (target : Box)
    (faces : Fin count → CoordinateTriangle) : List (Canonical × Canonical) :=
  (List.ofFn faces).flatMap (originalBoundaryPairs target)

/-- The true projected crossing sums the independently clipped original occurrences in order. -/
private theorem planar_crossings {count : Nat} (target : Box) (faces : Fin count → CoordinateTriangle)
    (boundary : Fin 4) (cut : Rational) :
    IntervalFlux.crossings (projectedBank target boundary (planarBoundaryPairs target faces)) cut =
      sumFin (fun i : Fin count => faceCutValue target (faces i) boundary cut) := by
  induction count with
  | zero =>
      unfold planarBoundaryPairs
      rw [List.ofFn_zero]
      rfl
  | succ count ih =>
      unfold planarBoundaryPairs
      rw [OfFn.Basic.ofFn_succ, Flatten.flatMap_cons, projected_append]
      unfold IntervalFlux.crossings
      rw [Map.map_append, Fold.sum_append (by intro; ring1) (by intros; ring1)]
      change IntervalFlux.crossings (projectedBank target boundary (originalBoundaryPairs target (faces 0))) cut +
        IntervalFlux.crossings (projectedBank target boundary
          (planarBoundaryPairs target (fun i : Fin count => faces i.succ))) cut = _
      rw [ih, sumFin_succ]
      unfold originalBoundaryPairs faceCutValue
      rw [projected_crossings]

/-- Every target side has its exact signed displacement in the same original planar incidence bank.

The scalar chamber theorem determines all slopes. The endpoint domain and
events are read from the independently retained original selected sides.
-/
public theorem planar_side_displacement {count : Nat} (target : Box) (proper : target.Proper)
    (faces : Fin count → CoordinateTriangle)
    (cover : ∀ p : Canonical, target.StrictContains p → {index : Fin count // FaceContains (faces index) (point p)})
    (positive : ∀ i : Fin count, 0 < coordinateTriangleArea (faces i).first (faces i).second (faces i).third)
    (separated : ∀ i j : Fin count, ∀ inside : FaceInterior (faces i), FaceContains (faces j) inside.point → i = j)
    (boundary : Fin 4) :
    IntervalFlux.displacement (projectedBank target boundary (planarBoundaryPairs target faces)) =
      (if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1) *
        (sideUpper target boundary - sideLower target boundary) := by
  let bank := projectedBank target boundary (planarBoundaryPairs target faces)
  have endpoint (edge : Rational × Rational) (member : edge ∈ bank) :
      (sideLower target boundary ≤ edge.1 ∧ edge.1 ≤ sideUpper target boundary ∧
        sideLower target boundary ≤ edge.2 ∧ edge.2 ≤ sideUpper target boundary) ∧
        edge.1 ∈ planarEvents target faces boundary ∧ edge.2 ∈ planarEvents target faces boundary := by
    obtain ⟨ends, retained, rfl⟩ := Map.mem_map.mp member
    have original := (Filter.mem_filter.mp retained).1
    obtain ⟨face, faceMember, fromFace⟩ := Flatten.mem_flatMap.mp original
    have facts := pair_vertices target face ends fromFace
    have first := scalar_closed target boundary ends.1 facts.1.1
    have last := scalar_closed target boundary ends.2 facts.1.2
    exact ⟨⟨first.1, first.2, last.1, last.2⟩,
      Flatten.mem_flatMap.mpr ⟨face, faceMember, Map.mem_map_of_mem facts.2.1⟩,
      Flatten.mem_flatMap.mpr ⟨face, faceMember, Map.mem_map_of_mem facts.2.2⟩⟩
  apply IntervalFlux.displacement_of_constant_chambers bank (planarChambers target proper faces boundary)
  · exact fun edge member => (endpoint edge member).1
  · exact fun edge member => (endpoint edge member).2
  · intro interval member
    rw [planar_crossings target faces boundary]
    exact (planar_signed_chamber target proper faces cover positive separated boundary interval member).2.2

/-- The projected crossing is the supported signed cut of the same ordered coordinate pairs. -/
private theorem projected_pair_cut (target : Box) (boundary : Fin 4) (cut : Rational)
    (pairs : List (Canonical × Canonical)) :
    IntervalFlux.crossings (projectedBank target boundary pairs) cut =
      (pairs.map (pairCut target boundary cut)).sum := by
  induction pairs with
  | nil => rfl
  | cons ends rest ih =>
      unfold projectedBank
      rw [Filter.filter_cons]
      by_cases on : Supports target boundary ends
      · rw [ite_eq_left (decide_eq_true on)]
        change ((if sideScalar boundary ends.1 ≤ cut then (1 : Rational) else 0) -
          (if sideScalar boundary ends.2 ≤ cut then 1 else 0)) +
          IntervalFlux.crossings (projectedBank target boundary rest) cut =
            pairCut target boundary cut ends + (rest.map (pairCut target boundary cut)).sum
        rw [ih, pairCut, ite_eq_left on]
      · rw [ite_eq_right (by
          intro equal
          exact on (of_decide_eq_true equal))]
        change IntervalFlux.crossings (projectedBank target boundary rest) cut =
          pairCut target boundary cut ends + (rest.map (pairCut target boundary cut)).sum
        rw [ih, pairCut, ite_eq_right on]
        ring1

/-- The retained cyclic cut fold of one face reads its original boundary and exposed sides. -/
private theorem original_contained_cut (target : Box) (original : CoordinateTriangle)
    (boundary : Fin 4) (cut : Rational) :
    ((containedPairs target (boxLineSequence target original).leaves).map (pairCut target boundary cut)).sum =
      faceCutValue target original boundary cut := by
  let work := filteredIncidence target original
  have cutRead := work.faceSides_supportedScalarCut boundary cut
  rw [supportedScalarCutSum_eq_pairCut] at cutRead
  change _ = supportedScalarCutSum target boundary cut (work.boundarySides ++ work.exposedSides)
  rw [← cutRead]
  unfold containedPairs
  rw [work.faceSides_eq]
  rw [work.selected.property]
  rfl

/-- The exact global cyclic cut reads the same original signed cut of each independently clipped source. -/
private theorem global_contained_cut {count : Nat} (target : Box) (faces : Fin count → CoordinateTriangle)
    (boundary : Fin 4) (cut : Rational) :
    let work := LineSequence.build (boxLines target) (List.ofFn faces)
    ((containedPairs target work.leaves).map (pairCut target boundary cut)).sum =
      sumFin (fun i : Fin count => faceCutValue target (faces i) boundary cut) := by
  dsimp only
  rw [LineSequence.build_leaves_flatMap]
  induction count with
  | zero =>
      rw [List.ofFn_zero]
      rfl
  | succ count ih =>
      rw [OfFn.Basic.ofFn_succ, Flatten.flatMap_cons, containedPairs_append, Map.map_append,
        Fold.sum_append (by intro; ring1) (by intros; ring1), ih, sumFin_succ]
      rw [← boxLineSequence_eq, original_contained_cut]

/-- The projected cut of the transported surviving bank reads the original independent source contributions. -/
public theorem planar_surviving_cut {count : Nat} (target : Box) (faces : Fin count → CoordinateTriangle)
    (boundary : Fin 4) (cut : Rational) :
    let work := LineSequence.build (boxLines target) (List.ofFn faces)
    ∀ (outer : List (IndexedSide work.leaves)) (seams : List (IndexedSeamPair work.leaves))
      (loops : List (IndexedLoop work.leaves)),
      List.Perm (IncidenceBoundary.faceSides work.leaves) (outer ++ IndexedSeamPair.sideBank seams loops) →
      let bank := occurrencePairs (survivingSides outer seams (containedOccurrences target work.leaves))
      IntervalFlux.crossings (projectedBank target boundary bank) cut =
        sumFin (fun i : Fin count => faceCutValue target (faces i) boundary cut) := by
  dsimp only
  intro outer seams loops ordering
  rw [projected_pair_cut, ← contained_cut_eq_surviving target boundary cut outer seams loops ordering]
  exact global_contained_cut target faces boundary cut

/-- A global cut vertex contributes its scalar to the original planar event bank. -/
private theorem global_vertex_event {count : Nat} (target : Box) (faces : Fin count → CoordinateTriangle)
    (boundary : Fin 4) (value : Canonical)
    (member : value ∈ CoordinateTriangulation.triangleVertices
      (LineSequence.build (boxLines target) (List.ofFn faces)).leaves) :
    sideScalar boundary value ∈ planarEvents target faces boundary := by
  rw [LineSequence.build_leaves_flatMap] at member
  let leaves := (List.ofFn faces).flatMap (fun face => (LineSequence.build (boxLines target) [face]).leaves)
  obtain ⟨index, corner⟩ := CoordinateTriangulation.triangleVertices_cases leaves value member
  have leafMember : leaves.get index ∈ leaves := List.getElem_mem index.isLt
  obtain ⟨original, originalMember, actualLeaf⟩ := Flatten.mem_flatMap.mp leafMember
  have inCut : leaves.get index ∈ (boxLineSequence target original).leaves := by
    rw [boxLineSequence_eq]
    exact actualLeaf
  have vertices := CoordinateTriangulation.triangleVertices_mem inCut
  have vertex : value ∈ CoordinateTriangulation.triangleVertices (boxLineSequence target original).leaves := by
    rcases corner with same | same | same
    · exact same.symm ▸ vertices.1
    · exact same.symm ▸ vertices.2.1
    · exact same.symm ▸ vertices.2.2
  exact Flatten.mem_flatMap.mpr ⟨original, originalMember, Map.mem_map_of_mem vertex⟩

/-- The actual surviving transported bank gives the whole signed displacement of a target side.

The chamber events come from the independent cuts of the original indexed
source faces. Their signed unit readback applies to the same global cut
side after the retained seam cancellation.
-/
public theorem planar_surviving_displacement {count : Nat} (target : Box) (proper : target.Proper)
    (faces : Fin count → CoordinateTriangle)
    (cover : ∀ p : Canonical, target.StrictContains p → {index : Fin count // FaceContains (faces index) (point p)})
    (positive : ∀ i : Fin count, 0 < coordinateTriangleArea (faces i).first (faces i).second (faces i).third)
    (separated : ∀ i j : Fin count, ∀ inside : FaceInterior (faces i), FaceContains (faces j) inside.point → i = j)
    (boundary : Fin 4) :
    let work := LineSequence.build (boxLines target) (List.ofFn faces)
    ∀ (outer : List (IndexedSide work.leaves)) (seams : List (IndexedSeamPair work.leaves))
      (loops : List (IndexedLoop work.leaves)),
      List.Perm (IncidenceBoundary.faceSides work.leaves) (outer ++ IndexedSeamPair.sideBank seams loops) →
      let survivors := survivingSides outer seams (containedOccurrences target work.leaves)
      (∀ edge ∈ survivors, let ends := sourceCoordinates work.leaves edge.val
        target.Contains ends.1 ∧ target.Contains ends.2) →
      let bank := occurrencePairs survivors
      IntervalFlux.displacement (projectedBank target boundary bank) =
        (if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1) *
          (sideUpper target boundary - sideLower target boundary) := by
  dsimp only
  intro outer seams loops ordering inside
  let work := LineSequence.build (boxLines target) (List.ofFn faces)
  let survivors := survivingSides outer seams (containedOccurrences target work.leaves)
  let bank := occurrencePairs survivors
  have endpoint (edge : Rational × Rational) (member : edge ∈ projectedBank target boundary bank) :
      (sideLower target boundary ≤ edge.1 ∧ edge.1 ≤ sideUpper target boundary ∧
        sideLower target boundary ≤ edge.2 ∧ edge.2 ≤ sideUpper target boundary) ∧
        edge.1 ∈ planarEvents target faces boundary ∧ edge.2 ∈ planarEvents target faces boundary := by
    obtain ⟨ends, retained, rfl⟩ := Map.mem_map.mp member
    obtain ⟨indexed, actual, rfl⟩ := Map.mem_map.mp (Filter.mem_filter.mp retained).1
    have closed := inside indexed actual
    have first := scalar_closed target boundary _ closed.1
    have last := scalar_closed target boundary _ closed.2
    have verts := indexed_vertices indexed
    exact ⟨⟨first.1, first.2, last.1, last.2⟩, global_vertex_event target faces boundary _ verts.1,
      global_vertex_event target faces boundary _ verts.2⟩
  apply IntervalFlux.displacement_of_constant_chambers (projectedBank target boundary bank)
    (planarChambers target proper faces boundary)
  · exact fun edge member => (endpoint edge member).1
  · exact fun edge member => (endpoint edge member).2
  · intro interval member
    rw [planar_surviving_cut target faces boundary _ outer seams loops ordering]
    exact (planar_signed_chamber target proper faces cover positive separated boundary interval member).2.2

end Purelib.Geometry.Triangles.ClippedTriangle.Planar.RectangleTarget
