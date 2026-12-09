module

public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area
public import Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary.Balance
import Purelib.Geometry.Triangles.ClippedTriangle.Fan
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Triangles.SignedArea
import Purelib.Tactic.Ring

/-! # Exact signed alignment by further cuts and oriented boundary matching -/

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_succ)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.OfFn
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (areaSum_append)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Sum the exact signed area over the ordered finite groups of occurrences. -/
public theorem areaSum_flatten_ofFn :
    ∀ {size : Nat} (faces : Fin size → List CoordinateTriangle),
      CoordinateFan.areaSum (List.ofFn faces).flatten = sumFin (fun index => CoordinateFan.areaSum (faces index))
  | 0, _ => rfl
  | size + 1, faces => by
    rw [Basic.ofFn_succ, sumFin_succ]
    change CoordinateFan.areaSum (faces 0 ++ (List.ofFn fun index : Fin size => faces index.succ).flatten) = _
    rw [areaSum_append, areaSum_flatten_ofFn]

namespace HalfspaceClip

variable {lines : List (Canonical × Canonical)} {original : CoordinateTriangle}

/-- Retain a full selected triangle at this exact original leaf index, or omit its zero-dimensional area. -/
public def selectedLeafFaces (clip : HalfspaceClip lines original) (leaf : Fin clip.work.leaves.length) :
    List CoordinateTriangle :=
  if (clip.cells.get leaf).whole then [clip.work.leaves.get leaf] else []

/-- The selected group reads the same original whole flag and the same retained leaf. -/
public theorem selectedLeafFaces_eq (clip : HalfspaceClip lines original) (leaf : Fin clip.work.leaves.length) :
    clip.selectedLeafFaces leaf = if (clip.cells.get leaf).whole then [clip.work.leaves.get leaf] else [] := (rfl)

/-- Collect selected leaves linearly along the cell spine without `O(n²)` indexing. -/
private def collectSelectedFaces {lines : List (Canonical × Canonical)} :
    (leaves : List CoordinateTriangle) →
    DependentVector (fun child : Fin leaves.length => HalfspaceCell lines (leaves.get child)) →
    List CoordinateTriangle
  | [], .nil => []
  | triangle :: rest, .cons cell tail =>
      let remaining := collectSelectedFaces rest tail
      if cell.whole then triangle :: remaining else remaining

/-- Linear selected-face collection agrees with flattening `List.ofFn`. -/
private theorem collectSelectedFaces_eq {lines : List (Canonical × Canonical)} :
    (leaves : List CoordinateTriangle) →
    (cells : DependentVector (fun child : Fin leaves.length => HalfspaceCell lines (leaves.get child))) →
    collectSelectedFaces leaves cells =
      (List.ofFn fun leaf : Fin leaves.length =>
        if (cells.get leaf).whole then [leaves.get leaf] else []).flatten
  | [], .nil => by rw [List.ofFn_zero]; rfl
  | triangle :: rest, .cons cell tail => by
      rw [Basic.ofFn_succ]
      change (if cell.whole then triangle :: collectSelectedFaces rest tail else collectSelectedFaces rest tail) =
        (if cell.whole then [triangle] else []) ++
          (List.ofFn fun leaf : Fin rest.length => if (tail.get leaf).whole then [rest.get leaf] else []).flatten
      rw [collectSelectedFaces_eq rest tail]
      cases cell.whole <;> rfl

/-- Transporting the leaf list equality preserves linear selected-face collection. -/
private theorem collectSelectedFaces_transport {lines : List (Canonical × Canonical)}
    {fast orig : List CoordinateTriangle} (h : fast = orig)
    (cells : DependentVector (fun child : Fin orig.length => HalfspaceCell lines (orig.get child))) :
    collectSelectedFaces fast (h.symm ▸ cells) = collectSelectedFaces orig cells := by
  cases h
  rfl

/-- Transport the original selected face occurrences in their original leaf order. -/
public def selectedFaces (clip : HalfspaceClip lines original) : List CoordinateTriangle :=
  collectSelectedFaces clip.work.leavesFast (clip.work.leavesFast_eq.symm ▸ clip.cells)

/-- The selected triangle list has exactly the original signed clip area. -/
public theorem selectedFaces_area (clip : HalfspaceClip lines original) :
    CoordinateFan.areaSum clip.selectedFaces = clip.selectedArea := by
  unfold selectedFaces
  rw [collectSelectedFaces_transport clip.work.leavesFast_eq clip.cells, collectSelectedFaces_eq,
    areaSum_flatten_ofFn, clip.selectedArea_eq]
  apply sumFin_congr
  intro leaf
  rw [clip.selectedLeafArea_eq]
  by_cases whole : (clip.cells.get leaf).whole = true
  · rw [ite_eq_left whole, ite_eq_left whole]
    change coordinateTriangleArea _ _ _ + 0 = _
    ring1
  · rw [ite_eq_right whole, ite_eq_right whole]
    rfl

end HalfspaceClip

/-- Cut each selected original occurrence further, in its same original order. -/
public def refineFaces (cuts : List CoordinateBoundary.Edge) (faces : List CoordinateTriangle) :
    List CoordinateTriangle :=
  faces.flatMap (fun face => (LineSequence.build cuts [face]).leaves)

/-- Each actual further refinement contributes precisely the original signed area of its own input. -/
public theorem refineFaces_area (cuts : List CoordinateBoundary.Edge) (faces : List CoordinateTriangle) :
    CoordinateFan.areaSum (refineFaces cuts faces) = CoordinateFan.areaSum faces := by
  induction faces with
  | nil => rfl
  | cons first tail ih =>
    let work := LineSequence.build cuts [first]
    have initial : Refinement first ([] ++ [first] ++ []) := .original
    have refinement : Refinement first work.leaves := by
      simpa only [List.nil_append, List.append_nil] using work.refine [] [] initial
    change CoordinateFan.areaSum (work.leaves ++ refineFaces cuts tail) =
      coordinateTriangleArea first.first first.second first.third + CoordinateFan.areaSum tail
    rw [areaSum_append, refinement.area, ih]

set_option genInjectivity false in
/-- The two actual further refinements and their residual of exact directed coordinate occurrences.

An empty residual provides a signed area equality even when the interior
diagonals differ. A nonempty residual identifies the unpaired directed
segments of the attempted re-refinement.
-/
public structure AreaAlignment (cuts : List CoordinateBoundary.Edge) (first last : List CoordinateTriangle) where
  /-- First original list refined by the supplied ordered cuts. -/
  firstPieces : List CoordinateTriangle
  /-- The actual original source and supplied cuts fix that first output. -/
  first_eq : firstPieces = refineFaces cuts first
  /-- Second original list refined by the same ordered cuts. -/
  lastPieces : List CoordinateTriangle
  /-- The actual original source and supplied cuts fix that second output. -/
  last_eq : lastPieces = refineFaces cuts last
  /-- All unmatched directed edge occurrences in the exact two output lists. -/
  residual : List CoordinateBoundary.Edge
  /-- The retained residue uses those same actual refined occurrences. -/
  residual_eq : residual = CoordinateBoundary.residual firstPieces lastPieces

namespace AreaAlignment

variable {cuts : List CoordinateBoundary.Edge} {first last : List CoordinateTriangle}

/-- Compute both exact refinements once and match their oriented boundary occurrences. -/
public def build (cuts : List CoordinateBoundary.Edge) (first last : List CoordinateTriangle) :
    AreaAlignment cuts first last :=
  let left := refineFaces cuts first
  let right := refineFaces cuts last
  ⟨left, rfl, right, rfl, CoordinateBoundary.residual left right, rfl⟩

/-- A successful geometric match recovers both original signed areas exactly. -/
public theorem area_eq (saved : AreaAlignment cuts first last) (matched : saved.residual = []) :
    CoordinateFan.areaSum first = CoordinateFan.areaSum last := by
  have equal := CoordinateBoundary.areaSum_eq_of_residual_empty saved.firstPieces saved.lastPieces
    (saved.residual_eq.symm.trans matched)
  rw [saved.first_eq, saved.last_eq, refineFaces_area, refineFaces_area] at equal
  exact equal

/-- Check the actual residual and keep the complete original refinement data with the outcome. -/
public def inspect (cuts : List CoordinateBoundary.Edge) (first last : List CoordinateTriangle) :
    (saved : AreaAlignment cuts first last) × Decidable (saved.residual = []) :=
  let saved := build cuts first last
  ⟨saved, inferInstance⟩

/-- Match the actual face boundaries, with one finite synchronization using their original edge lines when needed.

Both lists are kept in the refinement receipt and failure retains the
exact unmatched directed endpoint occurrences. No input list is
extended by a guessed source face or numeric area.
-/
public def inspectBoundaries (firstFaces lastFaces : List CoordinateTriangle) :
    (cuts : List CoordinateBoundary.Edge) ×
      (retained : AreaAlignment cuts firstFaces lastFaces) × Decidable (retained.residual = []) :=
  let direct := AreaAlignment.inspect [] firstFaces lastFaces
  match direct.2 with
  | .isTrue matched => ⟨[], direct.1, .isTrue matched⟩
  | .isFalse _ =>
    let edges := CoordinateBoundary.directed firstFaces ++ CoordinateBoundary.directed lastFaces
    let cuts := edges.filter fun edge => decide (edge.1 ≠ edge.2)
    ⟨cuts, AreaAlignment.inspect cuts firstFaces lastFaces⟩

set_option genInjectivity false in
/-- Compare the original directed boundaries, with the full original face refinement available when needed.

A solved endpoint subdivision keeps its original directed segments.
Otherwise the checker retains both that subdivision and the usual
complete line-refinement receipt, including any unmatched boundary.
-/
public inductive BoundaryInspection (first last : List CoordinateTriangle) where
  /-- The original canceled boundaries match after exact collinear subdivision. -/
  | segments (saved : CoordinateBoundary.Subdivision first last) (matched : saved.remaining = [])
  /-- Keep the subdivided edges and the full exact further-triangulation outcome. -/
  | refined (subdivided : CoordinateBoundary.Subdivision first last) (cuts : List CoordinateBoundary.Edge)
      (saved : AreaAlignment cuts first last) (matched : Decidable (saved.residual = []))

namespace BoundaryInspection

variable {first last : List CoordinateTriangle}

/-- Recover the exact remaining unmatched directed segments of the selected checking route. -/
public def residual : BoundaryInspection first last → List CoordinateBoundary.Edge
  | .segments saved _ => saved.remaining
  | .refined _ _ saved _ => saved.residual

/-- Reuse the stored decision on whether the selected directed boundary matched. -/
public def checked (saved : BoundaryInspection first last) : Decidable (saved.residual = []) :=
  match saved with
  | .segments _ matched => .isTrue matched
  | .refined _ _ _ matched => matched

/-- The successful boundary check proves equality of the original signed area on either route. -/
public theorem area_eq (saved : BoundaryInspection first last) (matched : saved.residual = []) :
    CoordinateFan.areaSum first = CoordinateFan.areaSum last := by
  cases saved with
  | segments subdivided exactMatch => exact subdivided.area_eq exactMatch
  | refined _ _ refined _ => exact refined.area_eq matched

end BoundaryInspection

/-- First subdivide only the unmatched boundary segments and retain the original full fallback if needed. -/
public def inspectSegments (first last : List CoordinateTriangle) : BoundaryInspection first last :=
  let subdivided := CoordinateBoundary.subdivide first last
  if matched : subdivided.remaining = [] then
    .segments subdivided matched
  else
    let ⟨cuts, saved, checked⟩ := inspectBoundaries first last
    .refined subdivided cuts saved checked

end AreaAlignment
end Purelib.Geometry.Triangles.BoxRefinement
