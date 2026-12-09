module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle
public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint
public import Purelib.Geometry.Triangles.BoxRefinement.Incidence
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundaryExclusion
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarIncidence
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.RectangleTarget
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Geometry.Triangles.SignedArea

/-! Signed clipping marginals on an original indexed planar triangulation. -/

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarTarget

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Geometry.Triangles.ClippedTriangle.Planar
open PlanarIncidence

/-- The sum of the signed original source clipping areas over a properly interior target box.

The executable cover selects actual original source indices at every strict
target point, and source interiors are pairwise disjoint. The original outer
side, opposite seam and collapsed-loop occurrence banks exhaust the source
incidence without duplicating any side. Original outer segments avoid the
closed target box. All final incidence, selection and chambers are computed
from those original data.
-/
public theorem cellArea_sum {count : Nat} (target : Box) (proper : target.Proper)
    (faces : Fin count → CoordinateTriangle)
    (cover : ∀ p : Canonical, target.StrictContains p → {index : Fin count // FaceContains (faces index) (point p)})
    (positive : ∀ i : Fin count, 0 < coordinateTriangleArea (faces i).first (faces i).second (faces i).third)
    (separated : ∀ i j : Fin count, ∀ inside : FaceInterior (faces i), FaceContains (faces j) inside.point → i = j)
    (outer : List (IndexedSide (List.ofFn faces)))
    (seams : List (IndexedSeamPair (List.ofFn faces))) (loops : List (IndexedLoop (List.ofFn faces)))
    (outerDistinct : outer.Nodup) (pairedDistinct : (IndexedSeamPair.sideBank seams loops).Nodup)
    (seamSeparated : ∀ side ∈ outer, side ∉ IndexedSeamPair.sideBank seams loops)
    (exhaustive : ∀ side : IndexedSide (List.ofFn faces), side.CoveredBy outer seams loops)
    (distant : ∀ parent ∈ outer, ∀ p : Canonical,
      DiagonalCrossing.SegmentPosition p (sourceCoordinates (List.ofFn faces) parent.val).1
        (sourceCoordinates (List.ofFn faces) parent.val).2 → ¬ target.Contains p) :
    sumFin (fun i : Fin count => cellArea target (faces i)) =
      (target.xUpper - target.xLower) * (target.yUpper - target.yLower) := by
  let work := LineSequence.build (boxLines target) (List.ofFn faces)
  let boundary := work.sideDescendants outer
  let transport := work.transportSeamPairs (seams.map IndexedSeamPair.candidate) (loops.map IndexedLoop.candidate)
  let pairBank := (transport.indexedOutputs seams loops rfl rfl).val
  let survivors := survivingSides boundary pairBank.1
  let selected := containedOccurrences target work.leaves
  let edges := survivors selected
  let pairs := occurrencePairs edges
  have ordering : List.Perm (faceSides work.leaves) (boundary ++ IndexedSeamPair.sideBank pairBank.1 pairBank.2) := by
    change List.Perm _ (work.sideDescendants outer ++ _)
    rw [work.sideDescendants_eq_sources]
    exact faceSides_perm_transportedIncidence outer (work.transportSides outer) seams loops transport
      outerDistinct pairedDistinct seamSeparated exhaustive
  have supported (edge : IndexedSide work.leaves) (member : edge ∈ edges) :
      let ends := sourceCoordinates work.leaves edge.val
      (target.Contains ends.1 ∧ target.Contains ends.2) ∧ ∃ side : Fin 4, RectangleTarget.Supports target side ends :=
    survivingSides_support proper work outer pairBank.1 distant edge member
  have displacement (side : Fin 4) : IntervalFlux.displacement (RectangleTarget.projectedBank target side pairs) =
      (if side.val = 0 ∨ side.val = 1 then 1 else -1) *
        (sideUpper target side - sideLower target side) :=
    RectangleTarget.planar_surviving_displacement target proper faces cover positive separated side boundary
      pairBank.1 pairBank.2 ordering (fun edge member => (supported edge member).1)
  let anchor : Canonical := ⟨0, 0⟩
  have area : sumFin (fun i : Fin count => cellArea target (faces i)) =
      (pairs.map (RectangleTarget.pairArea anchor)).sum := by
    have areaRead := (cellArea_sum_eq_containedOccurrences target proper faces).trans
      (contained_area_eq_surviving target boundary pairBank.1 pairBank.2 ordering)
    refine areaRead.trans ?_
    apply Purelib.Data.List.Rat.Linear.sum_congr
    intro ends _
    exact RectangleTarget.pairArea_zero ends
  exact area.trans (RectangleTarget.area_of_side_displacements target proper anchor pairs
    (fun ends member => by
      obtain ⟨edge, retained, rfl⟩ := Map.mem_map.mp member
      exact .inl (supported edge retained).2) displacement)

end Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarTarget
