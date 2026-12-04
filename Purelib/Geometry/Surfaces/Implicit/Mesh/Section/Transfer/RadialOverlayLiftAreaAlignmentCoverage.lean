module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaAlignment
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Integration.Partition.Interval.Dyadic.Refinement
import Purelib.Tactic.Ring

/-! # The full original opposite radial inventory covers a placed common triangle -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (sum_cyclic)
open Purelib.Geometry.Triangles
open BoxRefinement (HalfspaceClip)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights CurvatureObservation)
open Projection (Placed)

/-- The original endpoints of a nonempty chain cover every retained clock between them. -/
private theorem chain_index_cover {start finish time : Rational} {cells : List Cell}
    (chain : Cell.Chain start finish cells) (nonempty : 0 < cells.length)
    (lower : start ≤ time) (upper : time ≤ finish) :
    ∃ slot : Fin cells.length, (cells.get slot).start ≤ time ∧ time ≤ (cells.get slot).finish := by
  induction chain with
  | nil => exact False.elim (Nat.not_lt_zero _ nonempty)
  | @cons start middle finish tail rest read =>
    by_cases before : time ≤ middle
    · exact ⟨0, lower, before⟩
    · have tailNonempty : 0 < tail.length := by
        cases tail with
        | nil => cases rest; exact False.elim (before upper)
        | cons => exact Nat.zero_lt_succ _
      obtain ⟨slot, left, right⟩ := read tailNonempty (lt_of_not_ge before).le upper
      exact ⟨slot.succ, left, right⟩

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {target : OverlapBoundary.Face mesh center} {index : Fin mesh.flat.faceCount}
  {weights : Fin 3 → Rational} {seed : FaceLift mesh index weights}
  {spatial extra : Nat} {quarter : QuarterPeriod.Quadrature}

/-- Every position on the original unit clock lies in an actual original stored sample interval. -/
private theorem originalClock_cover (saved : CurvatureObservation seed spatial extra quarter)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ∃ slot : Fin saved.cells.length, (saved.cells.get slot).start ≤ time ∧ time ≤ (saved.cells.get slot).finish := by
  have chain : Cell.Chain QuarterPeriod.span.lower QuarterPeriod.span.upper saved.cells :=
    saved.cells_eq.symm ▸ Cell.dyadic_chain QuarterPeriod.span spatial
  have nonempty : 0 < saved.cells.length := by
    rw [saved.cells_eq, Cell.dyadic_count]
    exact Nat.pow_pos (Nat.zero_lt_succ 1)
  exact chain_index_cover chain nonempty lower upper

/-- The original radial grid covers the exact native image of every common tag.

The representation uses the actual projective row weights and the
existing degenerate radial-vertex convention. Both indices come from
the retained grid of the supplied original observation.
-/
public theorem Projection.Placed.nativeCell_cover (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (saved : CurvatureObservation seed spatial extra quarter) (tag : ConvexWeights) :
    ∃ row column, placed.nativeCellContains rows saved row column tag := by
  let native := (placed.2.coordinateMap rows).eval ⟨tag.val 1, tag.val 2⟩
  let raw := (placed.2.faceCoordinates rows tag.val tag.property.1 tag.property.2).val
  have read : native = ⟨raw.val 1, raw.val 2⟩ :=
    placed.2.coordinateMap_eval rows tag.val tag.property.1 tag.property.2
  have inside : LiesOnTriangle native ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ := by
    apply LiesOnTriangle.ofWeights _ _ _ _ (raw.val 0) (raw.val 1) (raw.val 2)
      (raw.property.1 0) (raw.property.1 1) (raw.property.1 2)
    · exact sum_cyclic raw.val 0 ▸ raw.property.2
    · rw [read]
      apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree] <;> ring1
  let parameter := Radial.coordinates native
  have covered := Radial.covers native inside
  obtain ⟨row, rowLower, rowUpper⟩ := originalClock_cover saved parameter.x covered.1 covered.2.1
  obtain ⟨column, colLower, colUpper⟩ := originalClock_cover saved parameter.y covered.2.2.1 covered.2.2.2.1
  exact ⟨row, column, placed.nativeCellContains_of_image rows saved row column tag parameter
    ((saved.parameterBox_contains_iff row column _).mpr ⟨⟨rowLower, rowUpper⟩, ⟨colLower, colUpper⟩⟩)
    covered.2.2.2.2⟩

variable {firstInput lastInput : SectionInput box}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {firstTarget : OverlapBoundary.Face first center} {lastTarget : OverlapBoundary.Face last center}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational}
  {firstSeed : FaceLift first firstIndex firstWeights} {lastSeed : FaceLift last lastIndex lastWeights}
  {firstSpatial lastSpatial firstExtra lastExtra : Nat} {firstQuarter lastQuarter : QuarterPeriod.Quadrature}

/-- The original opposite row-major slots cover the first native cell on the common triangle.

Each witness is a leaf of the same original paired halfspace clip, at
its exact opposite row and column. Contacts are retained without
claiming disjointness of closed boundaries.
-/
public theorem pairedCellClips_cover (firstPlaced : Placed firstTarget points) (lastPlaced : Placed lastTarget points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (firstRow firstColumn : Fin firstRead.cells.length) (tag : ConvexWeights) :
    firstPlaced.nativeCellContains firstRows firstRead firstRow firstColumn tag ↔
      ∃ slot : Fin (lastRead.cells.length * lastRead.cells.length),
        let clip := pairedCellClip firstPlaced lastPlaced firstRows lastRows firstRead lastRead
          firstRow firstColumn (divNat slot) (modNat slot)
        ∃ leaf, (clip.cells.get leaf).Contains ⟨tag.val 1, tag.val 2⟩ := by
  constructor
  · intro within
    obtain ⟨row, column, opposite⟩ := lastPlaced.nativeCell_cover lastRows lastRead tag
    let slot := Fin.mkDivMod row column
    refine ⟨slot, ?_⟩
    change ∃ leaf, ((pairedCellClip firstPlaced lastPlaced firstRows lastRows firstRead lastRead
      firstRow firstColumn (divNat slot) (modNat slot)).cells.get leaf).Contains ⟨tag.val 1, tag.val 2⟩
    dsimp only [slot]
    rw [divNat_mkDivMod, modNat_mkDivMod]
    exact (pairedCellClip_cover firstPlaced lastPlaced firstRows lastRows firstRead lastRead
      firstRow firstColumn row column tag).mp ⟨within, opposite⟩
  · rintro ⟨slot, leaf, covered⟩
    exact ((pairedCellClip_cover firstPlaced lastPlaced firstRows lastRows firstRead lastRead
      firstRow firstColumn (divNat slot) (modNat slot) tag).mpr ⟨leaf, covered⟩).1

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
