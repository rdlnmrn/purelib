module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaAlignmentBank
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaAlignmentCoverage
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Field

/-! # Inspect exhaustive opposite-cell refinements at the original owned native area -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.List.OfFn
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Triangles.BoxRefinement (AreaAlignment)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights CurvatureObservation)
open Projection (Placed)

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
  {firstRow firstColumn : Fin firstRead.cells.length}

/-- The original opposite row-major grid, in order and with every indexed occurrence once. -/
public abbrev oppositeSlots (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter) :
    List (Fin (lastRead.cells.length * lastRead.cells.length)) :=
  List.ofFn fun slot => slot

/-- Read the precise original row-major ID from its slot in the complete opposite list. -/
public theorem oppositeSlots_get (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (occurrence : Fin (oppositeSlots lastRead).length) :
    (oppositeSlots lastRead).get occurrence =
      ⟨occurrence.val, Nat.lt_of_lt_of_eq occurrence.isLt Basic.length_ofFn⟩ :=
  Basic.getElem_ofFn (fun slot => slot)
    ⟨occurrence.val, Nat.lt_of_lt_of_eq occurrence.isLt Basic.length_ofFn⟩ occurrence.isLt

/-- The complete materialized opposite clip bank covers every first-cell tag on the common child.

Every leaf stays indexed by the original opposite occurrence and its
original cut work. The statement concerns closed containment, including
the original collapsed radial boundary.
-/
public theorem allCounterpartClips_cover (firstPlaced : Placed firstTarget points)
    (lastPlaced : Placed lastTarget points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (firstRow firstColumn : Fin firstRead.cells.length) (tag : ConvexWeights) :
    let slots := oppositeSlots lastRead
    let clips := buildCounterpartClips firstPlaced lastPlaced firstRows lastRows firstRead lastRead
      firstRow firstColumn slots
    firstPlaced.nativeCellContains firstRows firstRead firstRow firstColumn tag ↔
      ∃ occurrence : Fin slots.length,
        ∃ leaf, ((clips.get occurrence).cells.get leaf).Contains ⟨tag.val 1, tag.val 2⟩ := by
  intro slots clips
  have paired := pairedCellClips_cover firstPlaced lastPlaced firstRows lastRows firstRead lastRead
    firstRow firstColumn tag
  constructor
  · intro inside
    obtain ⟨slot, leaf, covered⟩ := paired.mp inside
    let occurrence : Fin slots.length := ⟨slot.val, Basic.length_ofFn.symm ▸ slot.isLt⟩
    have same : slots.get occurrence = slot := by
      refine (oppositeSlots_get lastRead occurrence).trans ?_
      apply Fin.ext
      rfl
    refine ⟨occurrence, ?_⟩
    dsimp only [clips]
    rw [buildCounterpartClips_get]
    rw [same]
    exact ⟨leaf, covered⟩
  · rintro ⟨occurrence, leaf, covered⟩
    apply paired.mpr
    refine ⟨slots.get occurrence, ?_⟩
    change (∃ cell,
      ((pairedCellClip firstPlaced lastPlaced firstRows lastRows firstRead lastRead firstRow firstColumn
        (divNat (slots.get occurrence)) (modNat (slots.get occurrence))).cells.get cell).Contains
          ⟨tag.val 1, tag.val 2⟩)
    rw [← buildCounterpartClips_get]
    exact ⟨leaf, covered⟩

variable {count : Nat} {children : Fin count → Fin 3 → Vector3 Rational}
  {coverRows : ∀ child, TargetFaceRows first firstIndex (children child)}
  {saved : TargetFaceRows.Coverage coverRows}
  {slots : List (Fin (lastRead.cells.length * lastRead.cells.length))}
  {cuts : List CoordinateBoundary.Edge}

/-- Distribute the original signed coefficient over the exact geometrically matched opposite leaf masses.

The coefficient can be the cached quarter reading at the original
native cell. Both areas remain signed and every retained original
opposite slot contributes its selected clip leaves exactly once.
-/
public theorem ownedCellWeightedArea_eq_of_match (native : saved.CellMass firstRead firstRow firstColumn)
    (child : Fin count) (image : ∀ corner, children child corner = firstPlaced.2.targetImage.corner corner)
    (clips : CounterpartClips firstPlaced lastPlaced
      (fun corner => image corner ▸ coverRows child corner) lastRows firstRead lastRead firstRow firstColumn slots)
    (retained : AreaAlignment cuts (native.ownerFaces child) clips.nativeFaces) (matched : retained.residual = [])
    (coefficient : Rational) :
    native.ownerArea child * coefficient =
      sumFin (fun occurrence : Fin slots.length =>
        let clip := clips.get occurrence
        sumFin fun leaf : Fin clip.work.leaves.length =>
          if (clip.cells.get leaf).whole then
            firstPlaced.nativeLeafDoubleArea (fun corner => image corner ▸ coverRows child corner) leaf /
              2 * coefficient
          else 0) := by
  rw [ownedCellArea_eq_of_match native child image clips retained matched, clips.nativeFaces_area,
    ← sumFin_mul_right]
  apply sumFin_congr
  intro occurrence
  dsimp only
  rw [← sumFin_mul_right]
  apply sumFin_congr
  intro leaf
  by_cases whole : ((clips.get occurrence).cells.get leaf).whole = true
  · rw [ite_eq_left whole, ite_eq_left whole]
  · rw [ite_eq_right whole, ite_eq_right whole]
    exact Purelib.Data.Rat.Fraction.Field.zero_mul_direct coefficient

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.RadialMassBank

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Stage)
open Purelib.Geometry.Triangles.BoxRefinement (AreaAlignment)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Polygon.Stokes (Triangulation)
open FaceLift (CurvatureObservation)
open Overlay (CounterpartClips buildCounterpartClips oppositeSlots)
open Overlay.Projection (Placed)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {owner : Triangulation vertices faces} {positions : Fin vertices → Vector3 Rational}
  {stage : Stage owner positions} {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {images : TargetImages stage first} {target : TargetBank images} {ready : ∀ child, target.Located child}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat} {firstQuarter lastQuarter : QuarterPeriod.Quadrature}
  {covers : target.CoverBank ready} {covered : ∀ face, covers.Covered face}
  {original : CurvatureReading first firstSpatial firstExtra firstQuarter} {lastIndex : Fin last.flat.faceCount}
  {lastWeights : Fin 3 → Rational} {lastSeed : FaceLift last lastIndex lastWeights}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {firstTarget : OverlapBoundary.Face first center} {lastTarget : OverlapBoundary.Face last center}

/-- Check the full opposite cell partition of one actual original radial cell at its original global child.

Every opposite slot is enumerated from the retained original grid.
A successful boundary match pays exact selected signed area.
An inconclusive result keeps both selected refinements, the lines
used, and each unmatched directed endpoint occurrence.
-/
public def inspectChildCellPartition (bank : RadialMassBank covers covered original)
    (face : Fin first.flat.faceCount) (child : Fin ((covers.get face).1.val.length))
    (slot : Fin ((original.faces.get face).2.cells.length * (original.faces.get face).2.cells.length))
    (firstPlaced : Placed firstTarget points) (lastPlaced : Placed lastTarget points)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (image : images.get ((covers.get face).1.val.get child) = firstPlaced.2.targetImage) :
    let selection := (covers.get face).1
    let same := fun corner => (selection.corners_read child corner).trans
      (congrArg (fun value => value.corner corner) image)
    let firstRows := fun corner => same corner ▸ selection.rows ready child corner
    let firstRead := (original.faces.get face).2
    let native := (bank.get face).1.get slot
    (clips : {bank : CounterpartClips firstPlaced lastPlaced firstRows lastRows firstRead lastRead
        (divNat slot) (modNat slot) (oppositeSlots lastRead) //
      bank = buildCounterpartClips firstPlaced lastPlaced firstRows lastRows firstRead lastRead
        (divNat slot) (modNat slot) (oppositeSlots lastRead)}) ×
      (cuts : List CoordinateBoundary.Edge) ×
      (retained : AreaAlignment cuts (native.ownerFaces child) clips.val.nativeFaces) ×
        Decidable (retained.residual = []) := by
  intro selection same firstRows firstRead native
  let clips := buildCounterpartClips firstPlaced lastPlaced firstRows lastRows firstRead lastRead
    (divNat slot) (modNat slot) (oppositeSlots lastRead)
  exact ⟨⟨clips, rfl⟩, AreaAlignment.inspectBoundaries (native.ownerFaces child) clips.nativeFaces⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.RadialMassBank
