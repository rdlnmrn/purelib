module

public import Purelib.Topology.Surface.DiskClosure.Primitive.Bilinear
public import Purelib.Topology.Surface.Sewing.SewingConnected
public import Purelib.Topology.Surface.Sewing.Bilinear.Coverage
public import Purelib.Topology.Surface.Sewing.Bilinear.Samples.ClosedWord

/-! # Sewn paired area through the two original native attachments -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle PrimitivePoint Triangulation)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Cut.WordArea
open FamilyPreparation (pairedCornerArea)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (ContactBank)
open SewnPrimitiveFaces (Coordinate)
open SewnPrimitiveSamples (CachedSample)
open Bilinear (Samples)
open Bilinear.Requests (AreaRequest)

variable {original target sourceCount capCount diskCount : Nat}
  {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (OrientedEdge original))}
  {triangles : Fin capCount → List (OrientedTriangle target)}
  {words : Fin diskCount → List (OrientedEdge target)}

/-- The paid area request compares the original cut boundary with all three native face sums.

The bound uses the two original cached samples and their paid contact totals.
The reference area includes the ordinary faces, the retained finite caps
and the retained infinity disks in their respective native orders.
-/
public theorem pairedCornerArea_cut_error
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (ordinaryLeft ordinaryRight : Fin sourceCount → PrimitiveValues 3)
    (capLeft capRight : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskLeft diskRight : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3) :
    let leftValues := closed.2.val.cornerValues (finite.cornerValues ordinaryLeft capLeft) diskLeft
    let rightValues := closed.2.val.cornerValues (finite.cornerValues ordinaryRight capRight) diskRight
    ∀ {left : CachedSample polygon.patch leftValues} {right : CachedSample polygon.patch rightValues}
      (sample : Samples left right) (bank : ContactBank polygon.patch.assembly)
      {magnitude allowance : Coordinate} (request : AreaRequest polygon.patch magnitude allowance),
      bank.totalMismatch leftValues ≤ request.tolerance →
      bank.totalMismatch rightValues ≤ request.tolerance →
      (∀ face (index : Fin 3), PrimitivePoint.Bounded
        (⟨leftValues face index - leftValues face 0, rightValues face index - rightValues face 0⟩ :
          PrimitivePoint) magnitude) →
      normSq (sample.boundaryArea -
        (sumFin (fun face => pairedCornerArea (ordinaryLeft face) (ordinaryRight face)) +
          sumFin (fun row => sumFin (fun face => pairedCornerArea (capLeft row face) (capRight row face))) +
          sumFin (fun row => sumFin (fun face => pairedCornerArea (diskLeft row face) (diskRight row face))))) <
        allowance := by
  intro leftValues rightValues left right sample bank magnitude allowance request leftPaid rightPaid bounded
  have estimate := Bilinear.Coverage.AreaRequest.accurate_sources_of_contactTotals
    polygon request bank sample leftPaid rightPaid bounded
  change normSq (sample.boundaryArea -
    sumFin (fun face => pairedCornerArea (leftValues face) (rightValues face))) < allowance at estimate
  have native := pairedCornerArea_sum finite closed ordinaryLeft ordinaryRight capLeft capRight diskLeft diskRight
  rw [← native]
  exact estimate

/-- The paid paired-area request bounds the saved normal-form area with its original closed correction.

The two samples share the actual closed polygon. The evaluation uses the
same word and normal form as its original ordered cut, while the reference
sum reads all three native chart regions.
-/
public theorem pairedCornerArea_handles_error
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (ordinaryLeft ordinaryRight : Fin sourceCount → PrimitiveValues 3)
    (capLeft capRight : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskLeft diskRight : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3) :
    let leftValues := closed.2.val.cornerValues (finite.cornerValues ordinaryLeft capLeft) diskLeft
    let rightValues := closed.2.val.cornerValues (finite.cornerValues ordinaryRight capRight) diskRight
    ∀ {left : CachedSample polygon.patch leftValues} {right : CachedSample polygon.patch rightValues}
      (sample : Samples left right)
      {retained : ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
      (normal : retained.Normalization)
      (area : CutBoundaryWord.AreaSample retained.word sample.values (sample.values polygon.patch.cut.anchor))
      (evaluated : NormalFormArea normal.2.normal area.values)
      (bank : ContactBank polygon.patch.assembly)
      {magnitude allowance : Coordinate} (request : AreaRequest polygon.patch magnitude allowance),
      bank.totalMismatch leftValues ≤ request.tolerance →
      bank.totalMismatch rightValues ≤ request.tolerance →
      (∀ face (index : Fin 3), PrimitivePoint.Bounded
        (⟨leftValues face index - leftValues face 0, rightValues face index - rightValues face 0⟩ :
          PrimitivePoint) magnitude) →
      normSq ((2 * evaluated.area + area.closedCorrection) -
        (sumFin (fun face => pairedCornerArea (ordinaryLeft face) (ordinaryRight face)) +
          sumFin (fun row => sumFin (fun face => pairedCornerArea (capLeft row face) (capRight row face))) +
          sumFin (fun row => sumFin (fun face => pairedCornerArea (diskLeft row face) (diskRight row face))))) <
        allowance := by
  intro leftValues rightValues left right sample retained normal area evaluated bank magnitude allowance request
    leftPaid rightPaid bounded
  rw [← sample.boundary_eq_closed_handles normal area evaluated]
  exact pairedCornerArea_cut_error finite closed polygon ordinaryLeft ordinaryRight capLeft capRight
    diskLeft diskRight sample bank request leftPaid rightPaid bounded

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
