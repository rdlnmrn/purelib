module

public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary
import Purelib.Integration.Energy.AffineTriangle

/-! # Signed area of the retained pieces of an original closed clip -/

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {lines : List (Canonical × Canonical)} {original : CoordinateTriangle}

namespace HalfspaceCell

/-- All three original cyclic slots survive in this selected hull. -/
public def whole (cell : HalfspaceCell lines original) : Bool :=
  (cell.selected 0 && cell.selected 1) && cell.selected 2

/-- A true Boolean conjunction retains both original true tests. -/
private theorem both_true {first last : Bool} (accepted : (first && last) = true) :
    first = true ∧ last = true := by
  cases first with
  | false => cases accepted
  | true => exact ⟨rfl, accepted⟩

/-- A Boolean with a refuted false reading has its original true reading. -/
private theorem true_of_not_false (test : Bool) (notFalse : test ≠ false) : test = true := by
  cases test with
  | false => exact False.elim (notFalse rfl)
  | true => rfl

/-- A fully selected hull retains every original corner. -/
public theorem whole_selected_iff (cell : HalfspaceCell lines original) :
    cell.whole = true ↔ ∀ slot, cell.selected slot = true := by
  unfold whole
  constructor
  · intro whole slot
    have slots : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
    have selected := both_true whole
    rcases slots slot with rfl | rfl | rfl
    · exact (both_true selected.1).1
    · exact (both_true selected.1).2
    · exact selected.2
  · intro selected
    rw [selected 0, selected 1, selected 2]
    rfl

/-- Any point in a partially selected hull has zero weight on an original corner.

The selected hull is supported on at most two original vertices. Its
possible segment or point contacts contribute zero area.
-/
public theorem zeroCorner_of_not_whole (cell : HalfspaceCell lines original)
    (missing : cell.whole = false) {query : Point Rational} (inside : cell.Contains query) :
    ∃ row : ContactRow original query, ∃ slot, cell.selected slot = false ∧ row.weight slot = 0 := by
  obtain ⟨row, inactive⟩ := inside
  unfold whole at missing
  by_cases first : cell.selected 0 = false
  · exact ⟨row, 0, first, inactive 0 first⟩
  by_cases second : cell.selected 1 = false
  · exact ⟨row, 1, second, inactive 1 second⟩
  have firstTrue : cell.selected 0 = true := true_of_not_false _ first
  have secondTrue : cell.selected 1 = true := true_of_not_false _ second
  rw [firstTrue, secondTrue] at missing
  exact ⟨row, 2, missing, inactive 2 missing⟩

end HalfspaceCell

namespace HalfspaceClip

/-- The signed area of a fully selected original leaf, with zero for a lower-dimensional selection. -/
public def selectedLeafArea (clip : HalfspaceClip lines original) (leaf : Fin clip.work.leaves.length) : Rational :=
  let triangle := clip.work.leaves.get leaf
  if (clip.cells.get leaf).whole then coordinateTriangleArea triangle.first triangle.second triangle.third else 0

/-- Read exactly the original orientation tested by the selected leaf's whole flag. -/
public theorem selectedLeafArea_eq (clip : HalfspaceClip lines original) (leaf : Fin clip.work.leaves.length) :
    let triangle := clip.work.leaves.get leaf
    clip.selectedLeafArea leaf =
      if (clip.cells.get leaf).whole then coordinateTriangleArea triangle.first triangle.second triangle.third else 0 :=
  (rfl)

/-- Sum the selected signed leaf areas in their actual original clip order. -/
public def selectedArea (clip : HalfspaceClip lines original) : Rational :=
  sumFin clip.selectedLeafArea

/-- The selected area retains the original signed contribution at each original clip index. -/
public theorem selectedArea_eq (clip : HalfspaceClip lines original) :
    clip.selectedArea = sumFin clip.selectedLeafArea := (rfl)

/-- A fully selected clip keeps the exact signed area of the submitted original triangle. -/
public theorem selectedArea_eq_parent_of_whole (clip : HalfspaceClip lines original)
    (complete : ∀ leaf, (clip.cells.get leaf).whole = true) :
    clip.selectedArea = coordinateTriangleArea original.first original.second original.third := by
  have refinement : Refinement original clip.work.leaves := by
    have initial : Refinement original ([] ++ [original] ++ []) := .original
    simpa only [List.nil_append, List.append_nil] using clip.work.refine [] [] initial
  rw [clip.selectedArea_eq, ← refinement.area, CoordinateBoundary.areaSum_eq_sumFin]
  apply sumFin_congr
  intro leaf
  dsimp only [selectedLeafArea]
  rw [ite_eq_left (complete leaf)]
  rfl

end HalfspaceClip

end Purelib.Geometry.Triangles.BoxRefinement
