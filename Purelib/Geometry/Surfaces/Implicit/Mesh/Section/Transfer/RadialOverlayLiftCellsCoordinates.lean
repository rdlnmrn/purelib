module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaVariation
public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area
import Purelib.Geometry.Triangles.Radial.Cell.Coordinates
import Purelib.Geometry.Triangles.BoxRefinement.StrictOverlap
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Tactic.Ring

/-! # The same selected common tag in both original radial parameter cells -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (sum_cyclic)
open Purelib.Geometry.Triangles
open BoxRefinement (FaceContains HalfspaceClip coordinateCorner)
open Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights CurvatureObservation)
open FaceLift.CurvatureObservation (radialWeights radialWeights_eq radialWeights_total)
open Projection (Placed)

variable {lines : List (Canonical × Canonical)}

/-- A convex tag of a fully selected leaf belongs to its original selected hull. -/
public theorem clipTag_in_whole (clip : HalfspaceClip lines referenceTriangle) (child : Fin clip.work.leaves.length)
    (whole : (clip.cells.get child).whole = true) (localTag : ConvexWeights) :
    let tag := clipTag clip child localTag
    (clip.cells.get child).Contains ⟨tag.val 1, tag.val 2⟩ := by
  intro tag
  let face := clip.work.leaves.get child
  have sum := (sum_cyclic localTag.val 0).symm.trans localTag.property.2
  have read := clipTag_read clip child localTag
  have pointIn : FaceContains face ⟨tag.val 1, tag.val 2⟩ := by
    refine LiesOnTriangle.ofWeights _ _ _ _ (localTag.val 0) (localTag.val 1) (localTag.val 2)
      (localTag.property.1 0) (localTag.property.1 1) (localTag.property.1 2) sum ?_
    have first : coordinateCorner face 0 = face.first := rfl
    have last : coordinateCorner face 1 = face.second := rfl
    have finish : coordinateCorner face 2 = face.third := rfl
    dsimp only at read
    rw [sum_cyclic _ 0, sum_cyclic _ 0] at read
    change (⟨tag.val 1, tag.val 2⟩ : Point Rational) =
      ⟨localTag.val 0 * (coordinateCorner face 0).re + localTag.val 1 * (coordinateCorner face 1).re +
          localTag.val 2 * (coordinateCorner face 2).re,
        localTag.val 0 * (coordinateCorner face 0).im + localTag.val 1 * (coordinateCorner face 1).im +
          localTag.val 2 * (coordinateCorner face 2).im⟩ at read
    rw [first, last, finish] at read
    exact read.symm
  exact ⟨BoxRefinement.StrictOverlap.memberWeights pointIn,
    fun slot excluded => (Bool.noConfusion (excluded.symm.trans
      (((clip.cells.get child).whole_selected_iff).mp whole slot)))⟩

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}
  {points : Fin 3 → Vector3 Rational}
  {firstTarget : OverlapBoundary.Face first center} {lastTarget : OverlapBoundary.Face last center}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational}
  {firstSeed : FaceLift first firstIndex firstWeights} {lastSeed : FaceLift last lastIndex lastWeights}
  {firstSpatial lastSpatial firstExtra lastExtra : Nat} {firstQuarter lastQuarter : QuarterPeriod.Quadrature}

/-- The one shared selected leaf tag belongs to both actually clipped original radial cells. -/
public theorem pairedCellClip_tag_nativeCells (firstPlaced : Placed firstTarget points)
    (lastPlaced : Placed lastTarget points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (firstRow firstColumn : Fin firstRead.cells.length) (lastRow lastColumn : Fin lastRead.cells.length) :
    let clip := pairedCellClip firstPlaced lastPlaced firstRows lastRows firstRead lastRead
      firstRow firstColumn lastRow lastColumn
    ∀ (child : Fin clip.work.leaves.length) (_ : (clip.cells.get child).whole = true) (localTag : ConvexWeights),
      let tag := clipTag clip child localTag
      firstPlaced.nativeCellContains firstRows firstRead firstRow firstColumn tag ∧
        lastPlaced.nativeCellContains lastRows lastRead lastRow lastColumn tag := by
  intro clip child whole localTag tag
  exact (pairedCellClip_cover firstPlaced lastPlaced firstRows lastRows firstRead lastRead
    firstRow firstColumn lastRow lastColumn tag).mpr ⟨child, clipTag_in_whole clip child whole localTag⟩

namespace Projection.Placed

/-- Recover an executable original radial parameter for a placed common tag in a retained original cell. -/
public def nativeCellParameter (placed : Placed firstTarget points)
    (rows : TargetFaceRows first firstIndex placed.2.targetImage.corner)
    (original : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (row column : Fin original.cells.length) (tag : ConvexWeights)
    (inside : placed.nativeCellContains rows original row column tag) :
    {parameter : Point Rational // (original.parameterBox row column).Contains ⟨parameter.x, parameter.y⟩ ∧
      Radial.map.eval parameter = (placed.2.coordinateMap rows).eval ⟨tag.val 1, tag.val 2⟩} :=
  let region := original.parameterBox row column
  let query := (placed.2.coordinateMap rows).eval ⟨tag.val 1, tag.val 2⟩
  ⟨Radial.cellParameter region query,
    Radial.cellParameter_read region query (placed.nativeCellContains_image rows original row column tag inside)⟩

/-- Both actual parameter readbacks give the same three barycentric weights of the original face.

The result is pointwise in the actual cyclic slots. The two displayed
coordinate reads fix the second and third coefficients, and the
original normalized sums fix the first.
-/
public theorem nativeCellParameter_weight (placed : Placed firstTarget points)
    (rows : TargetFaceRows first firstIndex placed.2.targetImage.corner)
    (original : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (row column : Fin original.cells.length) (tag : ConvexWeights)
    (inside : placed.nativeCellContains rows original row column tag) (slot : Fin 3) :
    let parameter := (placed.nativeCellParameter rows original row column tag inside).val
    (placed.2.faceCoordinates rows tag.val tag.property.1 tag.property.2).val.val slot =
      radialWeights parameter slot := by
  let parameter := placed.nativeCellParameter rows original row column tag inside
  let coords := placed.2.faceCoordinates rows tag.val tag.property.1 tag.property.2
  have native := placed.2.coordinateMap_eval rows tag.val tag.property.1 tag.property.2
  have pointRead : (⟨coords.val.val 1, coords.val.val 2⟩ : Point Rational) =
      Radial.map.eval parameter.val := native.symm.trans parameter.property.2.symm
  rw [Radial.eval] at pointRead
  have radial := radialWeights_eq parameter.val
  have second : coords.val.val 1 = radialWeights parameter.val 1 :=
    (congrArg Point.x pointRead).trans radial.2.1.symm
  have third : coords.val.val 2 = radialWeights parameter.val 2 :=
    (congrArg Point.y pointRead).trans radial.2.2.symm
  have slots : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases slots slot with rfl | rfl | rfl
  · have originalTotal : coords.val.val 0 + coords.val.val 1 + coords.val.val 2 = 1 :=
      (sum_cyclic coords.val.val 0).symm.trans coords.val.property.2
    have radialTotal : radialWeights parameter.val 0 + radialWeights parameter.val 1 +
        radialWeights parameter.val 2 = 1 :=
      (sum_cyclic (radialWeights parameter.val) 0).symm.trans (radialWeights_total parameter.val)
    change coords.val.val 0 = radialWeights parameter.val 0
    calc
      _ = (coords.val.val 0 + coords.val.val 1 + coords.val.val 2) - coords.val.val 1 - coords.val.val 2 :=
        by ring1
      _ = 1 - radialWeights parameter.val 1 - radialWeights parameter.val 2 := by rw [originalTotal, second, third]
      _ = _ := by
        apply (congrArg (fun total => total - radialWeights parameter.val 1 - radialWeights parameter.val 2)
          radialTotal.symm).trans
        ring1
  · exact second
  · exact third

end Projection.Placed

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
