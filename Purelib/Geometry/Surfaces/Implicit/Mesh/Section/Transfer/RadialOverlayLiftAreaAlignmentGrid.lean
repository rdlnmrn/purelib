module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaAlignmentCoverage
public import Purelib.Data.Vector.DependentMatrix
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftCellsCoordinates

/-! # One original paired radial clip for both sides of each common child -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentMatrix)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Triangles.BoxRefinement (HalfspaceClip areaSum_flatten_ofFn)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open FaceLift (ConvexWeights CurvatureObservation)
open Projection (Placed)

/-- The actual two-dimensional original radial grid's row-major index. -/
public abbrev RadialSlot {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
    {mesh : Prepared input equation} {index : Fin mesh.flat.faceCount} {weights : Fin 3 → Rational}
    {seed : FaceLift mesh index weights} {spatial extra : Nat} {quarter : QuarterPeriod.Quadrature}
    (read : CurvatureObservation seed spatial extra quarter) :=
  Fin (read.cells.length * read.cells.length)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}
  {points : Fin 3 → Vector3 Rational}
  {firstTarget : OverlapBoundary.Face first center} {lastTarget : OverlapBoundary.Face last center}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational}
  {firstSeed : FaceLift first firstIndex firstWeights} {lastSeed : FaceLift last lastIndex lastWeights}
  {firstSpatial lastSpatial firstExtra lastExtra : Nat} {firstQuarter lastQuarter : QuarterPeriod.Quadrature}
  {firstPlaced : Placed firstTarget points} {lastPlaced : Placed lastTarget points}
  {firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner}
  {lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner}
  {firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter}
  {lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter}

/-- Keep the original A-then-B clipping in a single dependent matrix at the two original native slots.

The same stored clip, leaf index and selection bit belong to both
native charts. Neither chart obtains a separately triangulated copy.
-/
public abbrev PairedCellGrid (firstPlaced : Placed firstTarget points) (lastPlaced : Placed lastTarget points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter) :=
  DependentMatrix fun firstSlot : RadialSlot firstRead => fun lastSlot : RadialSlot lastRead =>
    HalfspaceClip (firstPlaced.nativeCellLines firstRows firstRead (divNat firstSlot) (modNat firstSlot) ++
      lastPlaced.nativeCellLines lastRows lastRead (divNat lastSlot) (modNat lastSlot)) referenceTriangle

namespace PairedCellGrid

/-- Materialize each original first/last pair once in one row-major dependent matrix. -/
public def build (firstPlaced : Placed firstTarget points) (lastPlaced : Placed lastTarget points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter) :
    PairedCellGrid firstPlaced lastPlaced firstRows lastRows firstRead lastRead :=
  DependentMatrix.ofFn fun firstSlot lastSlot =>
    pairedCellClip firstPlaced lastPlaced firstRows lastRows firstRead lastRead
      (divNat firstSlot) (modNat firstSlot) (divNat lastSlot) (modNat lastSlot)

/-- Reading either dimension recovers the same original ordered clipping work at this exact pair. -/
public theorem build_get
    (firstPlaced : Placed firstTarget points) (lastPlaced : Placed lastTarget points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (firstSlot : RadialSlot firstRead) (lastSlot : RadialSlot lastRead) :
    (build firstPlaced lastPlaced firstRows lastRows firstRead lastRead).get firstSlot lastSlot =
      pairedCellClip firstPlaced lastPlaced firstRows lastRows firstRead lastRead
        (divNat firstSlot) (modNat firstSlot) (divNat lastSlot) (modNat lastSlot) := by
  unfold build
  exact DependentMatrix.ofFn_get _ _ _

variable {grid : PairedCellGrid firstPlaced lastPlaced firstRows lastRows firstRead lastRead}

/-- Within an exact pair, membership is the intersection of the two original native cell images. -/
public theorem cell_cover
    (built : grid = build firstPlaced lastPlaced firstRows lastRows firstRead lastRead)
    (firstSlot : RadialSlot firstRead) (lastSlot : RadialSlot lastRead) (tag : ConvexWeights) :
    (firstPlaced.nativeCellContains firstRows firstRead (divNat firstSlot) (modNat firstSlot) tag ∧
      lastPlaced.nativeCellContains lastRows lastRead (divNat lastSlot) (modNat lastSlot) tag) ↔
      ∃ leaf, ((grid.get firstSlot lastSlot).cells.get leaf).Contains ⟨tag.val 1, tag.val 2⟩ := by
  rw [built, build_get]
  exact pairedCellClip_cover firstPlaced lastPlaced firstRows lastRows firstRead lastRead
    (divNat firstSlot) (modNat firstSlot) (divNat lastSlot) (modNat lastSlot) tag

/-- The exact stored row covers the first original cell's closed image in this common child. -/
public theorem first_cover
    (built : grid = build firstPlaced lastPlaced firstRows lastRows firstRead lastRead)
    (firstSlot : RadialSlot firstRead) (tag : ConvexWeights) :
    firstPlaced.nativeCellContains firstRows firstRead (divNat firstSlot) (modNat firstSlot) tag ↔
      ∃ lastSlot : RadialSlot lastRead,
        ∃ leaf, ((grid.get firstSlot lastSlot).cells.get leaf).Contains ⟨tag.val 1, tag.val 2⟩ := by
  constructor
  · intro inside
    obtain ⟨row, column, opposite⟩ := lastPlaced.nativeCell_cover lastRows lastRead tag
    refine ⟨Fin.mkDivMod row column, (cell_cover built firstSlot _ tag).mp ⟨inside, ?_⟩⟩
    rw [divNat_mkDivMod, modNat_mkDivMod]
    exact opposite
  · rintro ⟨lastSlot, leaf, inside⟩
    exact ((cell_cover built firstSlot lastSlot tag).mpr ⟨leaf, inside⟩).1

/-- The exact stored column covers the last original cell's closed image in this common child. -/
public theorem last_cover
    (built : grid = build firstPlaced lastPlaced firstRows lastRows firstRead lastRead)
    (lastSlot : RadialSlot lastRead) (tag : ConvexWeights) :
    lastPlaced.nativeCellContains lastRows lastRead (divNat lastSlot) (modNat lastSlot) tag ↔
      ∃ firstSlot : RadialSlot firstRead,
        ∃ leaf, ((grid.get firstSlot lastSlot).cells.get leaf).Contains ⟨tag.val 1, tag.val 2⟩ := by
  constructor
  · intro inside
    obtain ⟨row, column, opposite⟩ := firstPlaced.nativeCell_cover firstRows firstRead tag
    refine ⟨Fin.mkDivMod row column, (cell_cover built _ lastSlot tag).mp ⟨?_, inside⟩⟩
    rw [divNat_mkDivMod, modNat_mkDivMod]
    exact opposite
  · rintro ⟨firstSlot, leaf, inside⟩
    exact ((cell_cover built firstSlot lastSlot tag).mpr ⟨leaf, inside⟩).2

/-- A tag of one selected stored leaf is admitted by both original radial cells at its actual row-major pair. -/
public theorem wholeTag_in_cells
    (built : grid = build firstPlaced lastPlaced firstRows lastRows firstRead lastRead)
    (firstSlot : RadialSlot firstRead) (lastSlot : RadialSlot lastRead)
    (leaf : Fin (grid.get firstSlot lastSlot).work.leaves.length)
    (whole : ((grid.get firstSlot lastSlot).cells.get leaf).whole = true) (localTag : ConvexWeights) :
    let tag := clipTag (grid.get firstSlot lastSlot) leaf localTag
    firstPlaced.nativeCellContains firstRows firstRead (divNat firstSlot) (modNat firstSlot) tag ∧
      lastPlaced.nativeCellContains lastRows lastRead (divNat lastSlot) (modNat lastSlot) tag :=
  (cell_cover built firstSlot lastSlot _).mpr
    ⟨leaf, clipTag_in_whole (grid.get firstSlot lastSlot) leaf whole localTag⟩

/-- Map the same fully selected common leaves of this row into the first native chart. -/
public def firstFaces (grid : PairedCellGrid firstPlaced lastPlaced firstRows lastRows firstRead lastRead)
    (firstSlot : RadialSlot firstRead) : List CoordinateTriangle :=
  (List.ofFn fun lastSlot => firstPlaced.nativeSelectedFaces firstRows (grid.get firstSlot lastSlot)).flatten

/-- Map the same fully selected common leaves of this column into the last native chart. -/
public def lastFaces (grid : PairedCellGrid firstPlaced lastPlaced firstRows lastRows firstRead lastRead)
    (lastSlot : RadialSlot lastRead) : List CoordinateTriangle :=
  (List.ofFn fun firstSlot => lastPlaced.nativeSelectedFaces lastRows (grid.get firstSlot lastSlot)).flatten

/-- The first native area fold uses the exact signed areas of the stored pair leaves. -/
public theorem firstFaces_area (grid : PairedCellGrid firstPlaced lastPlaced firstRows lastRows firstRead lastRead)
    (firstSlot : RadialSlot firstRead) :
    CoordinateFan.areaSum (grid.firstFaces firstSlot) =
      sumFin (fun lastSlot : RadialSlot lastRead =>
        let clip := grid.get firstSlot lastSlot
        sumFin fun leaf : Fin clip.work.leaves.length =>
          if (clip.cells.get leaf).whole then firstPlaced.nativeLeafDoubleArea firstRows leaf / 2 else 0) := by
  unfold firstFaces
  rw [areaSum_flatten_ofFn]
  exact sumFin_congr fun lastSlot => firstPlaced.nativeSelectedFaces_area firstRows (grid.get firstSlot lastSlot)

/-- The last native area fold uses the exact signed areas of those very same stored pair leaves. -/
public theorem lastFaces_area (grid : PairedCellGrid firstPlaced lastPlaced firstRows lastRows firstRead lastRead)
    (lastSlot : RadialSlot lastRead) :
    CoordinateFan.areaSum (grid.lastFaces lastSlot) =
      sumFin (fun firstSlot : RadialSlot firstRead =>
        let clip := grid.get firstSlot lastSlot
        sumFin fun leaf : Fin clip.work.leaves.length =>
          if (clip.cells.get leaf).whole then lastPlaced.nativeLeafDoubleArea lastRows leaf / 2 else 0) := by
  unfold lastFaces
  rw [areaSum_flatten_ofFn]
  exact sumFin_congr fun firstSlot => lastPlaced.nativeSelectedFaces_area lastRows (grid.get firstSlot lastSlot)

end PairedCellGrid
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
