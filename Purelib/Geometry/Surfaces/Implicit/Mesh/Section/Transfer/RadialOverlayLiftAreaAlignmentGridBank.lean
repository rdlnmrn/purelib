module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaAlignmentGridMeasure
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftMass

/-! # Dual pair-grid inspection for one actual global common child -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.RadialMassBank

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Stage)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Overlay (PairedCellGrid)
open Overlay.Projection (Placed)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {owner : Triangulation vertices faces} {positions : Fin vertices → Vector3 Rational}
  {stage : Stage owner positions} {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {firstImages : TargetImages stage first} {lastImages : TargetImages stage last}
  {firstTargetBank : TargetBank firstImages} {lastTargetBank : TargetBank lastImages}
  {firstReady : ∀ child, firstTargetBank.Located child} {lastReady : ∀ child, lastTargetBank.Located child}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat} {firstQuarter lastQuarter : QuarterPeriod.Quadrature}
  {firstCovers : firstTargetBank.CoverBank firstReady} {lastCovers : lastTargetBank.CoverBank lastReady}
  {firstCovered : ∀ face, firstCovers.Covered face} {lastCovered : ∀ face, lastCovers.Covered face}
  {firstReading : CurvatureReading first firstSpatial firstExtra firstQuarter}
  {lastReading : CurvatureReading last lastSpatial lastExtra lastQuarter}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {firstTarget : OverlapBoundary.Face first center} {lastTarget : OverlapBoundary.Face last center}

/-- Match both original native areas on one pair grid belonging to the same global common child.

The two local child IDs are the actual occurrences of the indicated
global child in their original face inventories. Both original mass
caches and placement images determine the returned checks, including
any unmatched residual on either native side.
-/
public def inspectPairedChild (firstBank : RadialMassBank firstCovers firstCovered firstReading)
    (lastBank : RadialMassBank lastCovers lastCovered lastReading) (global : Fin stage.faceCount)
    (firstFace : Fin first.flat.faceCount) (lastFace : Fin last.flat.faceCount)
    (firstChild : Fin ((firstCovers.get firstFace).1.val.length))
    (lastChild : Fin ((lastCovers.get lastFace).1.val.length))
    (firstPlaced : Placed firstTarget points) (lastPlaced : Placed lastTarget points)
    (firstAssigned : (firstCovers.get firstFace).1.val.get firstChild = global)
    (lastAssigned : (lastCovers.get lastFace).1.val.get lastChild = global)
    (firstImage : firstImages.get global = firstPlaced.2.targetImage)
    (lastImage : lastImages.get global = lastPlaced.2.targetImage) :
    let firstSelection := (firstCovers.get firstFace).1
    let lastSelection := (lastCovers.get lastFace).1
    let firstRead := fun corner => (firstSelection.corners_read firstChild corner).trans
      (congrArg (fun target => target.corner corner)
        ((congrArg (fun index => firstImages.get index) firstAssigned).trans firstImage))
    let lastRead := fun corner => (lastSelection.corners_read lastChild corner).trans
      (congrArg (fun target => target.corner corner)
        ((congrArg (fun index => lastImages.get index) lastAssigned).trans lastImage))
    PairedCellGrid.Inspection (firstBank.get firstFace).1 (lastBank.get lastFace).1
      firstChild lastChild firstRead lastRead := by
  intro firstSelection lastSelection firstRead lastRead
  exact PairedCellGrid.inspect (firstBank.get firstFace).1 (lastBank.get lastFace).1
    firstChild lastChild firstRead lastRead

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.RadialMassBank
