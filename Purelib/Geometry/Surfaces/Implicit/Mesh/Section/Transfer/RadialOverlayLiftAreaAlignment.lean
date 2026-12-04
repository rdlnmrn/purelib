module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaVariation
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFaceCoverageRadialMass
public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area.Refinement
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin

/-! # Geometric signed area alignment on actual paired radial cell clips -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Triangles.BoxRefinement (AreaAlignment HalfspaceClip areaSum_flatten_ofFn)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open FaceLift (CurvatureObservation)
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

/-- Keep each paired clip at the exact counterpart radial index selected for this original cell and common child. -/
public abbrev CounterpartClips (firstPlaced : Placed firstTarget points) (lastPlaced : Placed lastTarget points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (firstRow firstColumn : Fin firstRead.cells.length)
    (slots : List (Fin (lastRead.cells.length * lastRead.cells.length))) :=
  DependentVector fun occurrence : Fin slots.length =>
    let slot := slots.get occurrence
    HalfspaceClip (firstPlaced.nativeCellLines firstRows firstRead firstRow firstColumn ++
      lastPlaced.nativeCellLines lastRows lastRead (divNat slot) (modNat slot)) referenceTriangle

/-- Build the actual paired clips once, in the supplied original counterpart occurrence order. -/
public def buildCounterpartClips (firstPlaced : Placed firstTarget points) (lastPlaced : Placed lastTarget points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (firstRow firstColumn : Fin firstRead.cells.length)
    (slots : List (Fin (lastRead.cells.length * lastRead.cells.length))) :
    CounterpartClips firstPlaced lastPlaced firstRows lastRows firstRead lastRead firstRow firstColumn slots :=
  DependentVector.ofFn fun occurrence =>
    let slot := slots.get occurrence
    pairedCellClip firstPlaced lastPlaced firstRows lastRows firstRead lastRead firstRow firstColumn
      (divNat slot) (modNat slot)

/-- Read the exact original pair clip at its supplied preserved counterpart occurrence. -/
public theorem buildCounterpartClips_get (firstPlaced : Placed firstTarget points)
    (lastPlaced : Placed lastTarget points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstRead : CurvatureObservation firstSeed firstSpatial firstExtra firstQuarter)
    (lastRead : CurvatureObservation lastSeed lastSpatial lastExtra lastQuarter)
    (firstRow firstColumn : Fin firstRead.cells.length)
    (slots : List (Fin (lastRead.cells.length * lastRead.cells.length))) (occurrence : Fin slots.length) :
    (buildCounterpartClips firstPlaced lastPlaced firstRows lastRows firstRead lastRead firstRow firstColumn
      slots).get occurrence =
      pairedCellClip firstPlaced lastPlaced firstRows lastRows firstRead lastRead firstRow firstColumn
        (divNat (slots.get occurrence)) (modNat (slots.get occurrence)) := by
  unfold buildCounterpartClips
  exact DependentVector.ofFn_get _ _

namespace CounterpartClips

variable {slots : List (Fin (lastRead.cells.length * lastRead.cells.length))}

/-- Read the selected paired faces in the first original native chart, without changing their occurrence order. -/
public def nativeFaces
    (clips : CounterpartClips firstPlaced lastPlaced firstRows lastRows firstRead lastRead firstRow firstColumn slots) :
    List CoordinateTriangle :=
  (List.ofFn fun occurrence => firstPlaced.nativeSelectedFaces firstRows (clips.get occurrence)).flatten

/-- The native mapped list retains the literal signed area of each original selected common leaf. -/
public theorem nativeFaces_area
    (clips : CounterpartClips firstPlaced lastPlaced firstRows lastRows firstRead lastRead firstRow firstColumn slots) :
    CoordinateFan.areaSum clips.nativeFaces =
      sumFin (fun occurrence : Fin slots.length =>
        let clip := clips.get occurrence
        sumFin fun leaf : Fin clip.work.leaves.length =>
          if (clip.cells.get leaf).whole then firstPlaced.nativeLeafDoubleArea firstRows leaf / 2 else 0) := by
  unfold nativeFaces
  rw [areaSum_flatten_ofFn]
  exact sumFin_congr fun occurrence => firstPlaced.nativeSelectedFaces_area firstRows (clips.get occurrence)

end CounterpartClips

variable {count : Nat} {children : Fin count → Fin 3 → Vector3 Rational}
  {coverRows : ∀ child, TargetFaceRows first firstIndex (children child)}
  {saved : TargetFaceRows.Coverage coverRows}
  {slots : List (Fin (lastRead.cells.length * lastRead.cells.length))}
  {cuts : List CoordinateBoundary.Edge}

/-- Match exact native owned pieces against actual paired clips on that very same original common child.

The first placed rows are the actual retained child rows, transported
only by the original corner equality. Candidate counterpart slots and
the two further refinements stay in the receipt. Rejection names the
unmatched directed endpoint occurrences of these actual pieces.
-/
public def inspectOwnedCellAlignment (native : saved.CellMass firstRead firstRow firstColumn) (child : Fin count)
    (image : ∀ slot, children child slot = firstPlaced.2.targetImage.corner slot)
    (clips : CounterpartClips firstPlaced lastPlaced
      (fun slot => image slot ▸ coverRows child slot) lastRows firstRead lastRead firstRow firstColumn slots)
    (cuts : List CoordinateBoundary.Edge) :
    (retained : AreaAlignment cuts (native.ownerFaces child) clips.nativeFaces) ×
      Decidable (retained.residual = []) :=
  AreaAlignment.inspect cuts (native.ownerFaces child) clips.nativeFaces

/-- A geometric match aligns the exact original native child's area with the retained paired selected leaf areas. -/
public theorem ownedCellArea_eq_of_match (native : saved.CellMass firstRead firstRow firstColumn) (child : Fin count)
    (image : ∀ slot, children child slot = firstPlaced.2.targetImage.corner slot)
    (clips : CounterpartClips firstPlaced lastPlaced
      (fun slot => image slot ▸ coverRows child slot) lastRows firstRead lastRead firstRow firstColumn slots)
    (retained : AreaAlignment cuts (native.ownerFaces child) clips.nativeFaces) (matched : retained.residual = []) :
    native.ownerArea child = CoordinateFan.areaSum clips.nativeFaces :=
  (native.ownerFaces_area child).symm.trans (retained.area_eq matched)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
