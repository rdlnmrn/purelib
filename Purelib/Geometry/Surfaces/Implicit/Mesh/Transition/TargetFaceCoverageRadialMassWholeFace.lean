module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFaceCoverageRadialMass
import Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary
import Purelib.Integration.Energy.AffineTriangle
import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Integration.Partition.Length
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin

/-! # Automatic exact mass conservation for an original whole-face radial cell -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFaceRows.Coverage.RadialMass

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational renaming Box → PlaneBox
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Triangles
open BoxRefinement (FaceContains HalfspaceClip Refinement coordinateCorner edgeSide)
open Crossing.Chain (point)
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (CurvatureObservation)
open FaceLift.CurvatureObservation (tag_eq)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {index : Fin mesh.flat.faceCount}
  {count : Nat} {children : Fin count → Fin 3 → Vector3 Rational}
  {rows : ∀ child, TargetFaceRows mesh index (children child)} {saved : Coverage rows}
  {weights : Fin 3 → Rational} {seed : FaceLift mesh index weights}
  {extra : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureObservation seed 0 extra quarter}

/-- The only retained input interval at depth zero is the original unit clock. -/
private theorem interval_eq (cell : Fin original.cells.length) :
    original.cells.get cell = (⟨0, 1⟩ : Cell) := by
  have cells : original.cells = [(⟨0, 1⟩ : Cell)] := original.cells_eq
  have bound : cell.val < 1 := Eq.mp (congrArg (fun items : List Cell => cell.val < items.length) cells) cell.isLt
  have slot : cell.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)
  exact (getElem_congr cells slot cell.isLt).trans rfl

/-- The actual original whole-face cell has the exact unit square parameter region. -/
private theorem parameterBox_eq (row column : Fin original.cells.length) :
    original.parameterBox row column = PlaneBox.unit := by
  have ends := original.parameterBox_endpoints row column
  have first := interval_eq (original := original) row
  have last := interval_eq (original := original) column
  exact PlaneBox.ext (ends.1.trans (congrArg Cell.start first)) (ends.2.1.trans (congrArg Cell.finish first))
    (ends.2.2.1.trans (congrArg Cell.start last)) (ends.2.2.2.trans (congrArg Cell.finish last))

/-- The exact original whole-face sample carries area one half. -/
private theorem weight_eq (row column : Fin original.cells.length) : original.spatialWeight row column = 1 / 2 := by
  rw [original.spatialWeight_eq, ((original.samples.get row).get column).parameter_eq, tag_eq,
    interval_eq (original := original) row, interval_eq (original := original) column]
  decide +kernel

/-- Original triangle containment is closed under another normalized triangle combination. -/
private theorem reference_closed : BoxRefinement.TriangleClosed (FaceContains TargetFaceRows.reference) :=
  fun _ _ _ _ first second last inside => LiesOnTriangle.trans inside first second last

/-- All three original reference vertices lie in their reference triangle. -/
private theorem reference_vertices :
    FaceContains TargetFaceRows.reference (point TargetFaceRows.reference.first) ∧
      FaceContains TargetFaceRows.reference (point TargetFaceRows.reference.second) ∧
      FaceContains TargetFaceRows.reference (point TargetFaceRows.reference.third) := by
  exact ⟨
    LiesOnTriangle.ofWeights _ _ _ _ 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
    LiesOnTriangle.ofWeights _ _ _ _ 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
    LiesOnTriangle.ofWeights _ _ _ _ 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)⟩

/-- A final clip of a retained native atom leaves its exact signed area in the whole-face case. -/
private theorem atomArea_eq (row column : Fin original.cells.length) (cell : CellMass saved original row column)
    (refinement : Refinement TargetFaceRows.reference saved.cover.work.leaves)
    (atom : Fin saved.cover.work.leaves.length) :
    cell.areas.get atom =
      coordinateTriangleArea (saved.cover.work.leaves.get atom).first
        (saved.cover.work.leaves.get atom).second (saved.cover.work.leaves.get atom).third := by
  let parent := saved.cover.work.leaves.get atom
  let clip := cell.clips.get atom
  have inherited := refinement.preserves (FaceContains TargetFaceRows.reference) reference_closed
    reference_vertices parent (List.get_mem _ atom)
  have current : Refinement parent clip.work.leaves := by
    have initial : Refinement parent ([] ++ [parent] ++ []) := .original
    simpa only [List.nil_append, List.append_nil] using clip.work.refine [] [] initial
  refine (cell.area_eq atom).trans (clip.selectedArea_eq_parent_of_whole ?_)
  intro leaf
  let triangle := clip.work.leaves.get leaf
  have covers := current.preserves (FaceContains TargetFaceRows.reference) reference_closed
    inherited triangle (List.get_mem _ leaf)
  apply ((clip.cells.get leaf).whole_selected_iff).mpr
  intro slot
  have query : FaceContains TargetFaceRows.reference (point (coordinateCorner triangle slot)) := by
    have cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
    rcases cases slot with rfl | rfl | rfl
    · exact covers.1
    · exact covers.2.1
    · exact covers.2.2
  apply ((clip.cells.get leaf).selected_spec slot).mpr
  intro edge member
  have reference := Radial.covers (point (coordinateCorner triangle slot)) query
  have lower : 0 ≤ (original.parameterBox row column).xLower := by
    rw [parameterBox_eq (original := original) row column]
    decide
  have forward := Radial.cellLines_image_iff _ lower (point (coordinateCorner triangle slot))
  have parameter : (original.parameterBox row column).Contains
      ⟨(Radial.coordinates (point (coordinateCorner triangle slot))).x,
        (Radial.coordinates (point (coordinateCorner triangle slot))).y⟩ := by
    rw [parameterBox_eq (original := original) row column]
    exact ⟨reference.1, reference.2.1, reference.2.2.1, reference.2.2.2.1⟩
  exact (forward.mpr ⟨_, parameter, reference.2.2.2.2⟩) edge member

/-- The original depth-zero clips are automatically mass-conserving.

This uses both actual line refinements, including the originally
retained overlay-owned cover. The entire original cell is within its
radial lines, so every clipped leaf keeps its signed parent area.
-/
public theorem conserved_depth_zero (bank : RadialMass saved original)
    (slot : Fin (original.cells.length * original.cells.length)) : bank.Conserved slot := by
  have refinement : Refinement TargetFaceRows.reference saved.cover.work.leaves := by
    have initial : Refinement TargetFaceRows.reference ([] ++ [TargetFaceRows.reference] ++ []) := .original
    simpa only [List.nil_append, List.append_nil] using saved.cover.work.refine [] [] initial
  let row := divNat slot
  let column := modNat slot
  let cell := bank.get slot
  unfold Conserved
  rw [weight_eq row column, cell.total_eq]
  calc
    _ = CoordinateFan.areaSum saved.cover.work.leaves :=
      (sumFin_congr (atomArea_eq row column cell refinement)).trans
        (CoordinateBoundary.areaSum_eq_sumFin _).symm
    _ = _ := refinement.area.trans (by decide +kernel)

/-- The original normalized whole-face reading regroups exactly without a numerical mass check. -/
public theorem value_eq_original_depth_zero (bank : RadialMass saved original) : bank.value = original.value :=
  bank.value_eq_original bank.conserved_depth_zero

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFaceRows.Coverage.RadialMass
