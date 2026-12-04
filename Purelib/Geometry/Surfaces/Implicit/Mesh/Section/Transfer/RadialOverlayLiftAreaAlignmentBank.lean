module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaAlignment
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftMass
import Purelib.Data.Fin

/-! # Read exact selected area alignment in the original global child inventory -/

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
open Overlay (CounterpartClips buildCounterpartClips inspectOwnedCellAlignment)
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

/-- Refine the two actual area inputs at the original global child and native radial slot.

The first original side uses its exact cached mass bank. The second
supplies retained original counterpart cell occurrences. The result
keeps those exact paired clips and the attempted oriented area match.
-/
public def inspectChildCellAlignment (bank : RadialMassBank covers covered original)
    (face : Fin first.flat.faceCount) (child : Fin ((covers.get face).1.val.length))
    (slot : Fin ((original.faces.get face).2.cells.length * (original.faces.get face).2.cells.length))
    (firstPlaced : Placed firstTarget points) (lastPlaced : Placed lastTarget points)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (sites : List (Fin (lastRead.cells.length * lastRead.cells.length)))
    (image : images.get ((covers.get face).1.val.get child) = firstPlaced.2.targetImage)
    (cuts : List CoordinateBoundary.Edge) :
    let selection := (covers.get face).1
    let same := fun corner => (selection.corners_read child corner).trans
      (congrArg (fun value => value.corner corner) image)
    let firstRows := fun corner => same corner ▸ selection.rows ready child corner
    let firstRead := (original.faces.get face).2
    let native := (bank.get face).1.get slot
    (clips : CounterpartClips firstPlaced lastPlaced firstRows lastRows firstRead lastRead
      (divNat slot) (modNat slot) sites) ×
      (retained : AreaAlignment cuts (native.ownerFaces child) clips.nativeFaces) ×
        Decidable (retained.residual = []) := by
  intro selection same firstRows firstRead native
  let clips := buildCounterpartClips firstPlaced lastPlaced firstRows lastRows firstRead lastRead
    (divNat slot) (modNat slot) sites
  exact ⟨clips, inspectOwnedCellAlignment native child same clips cuts⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.RadialMassBank
