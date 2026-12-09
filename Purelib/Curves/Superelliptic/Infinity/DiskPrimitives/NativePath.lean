module

public import Purelib.Topology.Surface.DiskClosure.NativePaths
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Attachment
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Refinement
import Purelib.Data.List.Map

/-! # Fixed disk-edge refinements on the original ordered native cut word -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath

open Purelib.Curves.Superelliptic (Curve)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts (ComponentCoordinates)
open RootProducts.ComponentCoordinates (ReciprocalPreparation)
open RootProducts.ComponentCoordinates.ReciprocalPreparation (closedDiskNative_pathIntegral)
open RootProducts.ComponentCoordinates.ReciprocalPreparation.BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Map (map_congr_left map_map)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {actual : ComponentCoordinates products} {retained : ReciprocalPreparation actual rows start}
  {original faceCount count : Nat} {surface : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)} {closed : DiskClosure surface words}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest} {edges : List (OrientedEdge polygon.patch.cut.count)}
  {chart : Fin count → Fin products.components.components.length}
  {programs : (row : Fin count) → Fin (words row).length → ChartParameter retained (chart row)}
  {observationStage modelStage : Nat}

/-- Prepare one occurrence using its original finite or installed disk source. -/
private def sourceProgram (disks : DependentVector (fun row => retained.DiskRimPreparation (chart row)
      (closed.1.get row) (programs row) observationStage modelStage)) :
    closed.2.val.NativeSource → Sum (SourceEdge faceCount) RefinementProgram
  | .inl source => .inl source
  | .inr ⟨row, edge⟩ => .inr ((disks.get row).prepareSourceRefinement edge)

/-- Prepare the installed disk refinements in the order of the stored native word.

Each disk occurrence supplies its original ordered corners. A finite
occurrence keeps its bounded source and both corners for its own chart.
The original word is traversed once, preserving repeated occurrences.
-/
public def prepareSourcePrograms (path : NativePath closed polygon edges)
    (disks : DependentVector (fun row => retained.DiskRimPreparation (chart row)
      (closed.1.get row) (programs row) observationStage modelStage)) :
    List (Sum (SourceEdge faceCount) RefinementProgram) :=
  path.2.val.map (sourceProgram disks)

/-- The original finite increment or the disk program at the supplied stage. -/
private def paidValue (finite : Fin faceCount → PrimitiveValues 3) (stage : Nat) :
    Sum (SourceEdge faceCount) RefinementProgram → Canonical
  | .inl source => source.increment finite
  | .inr program => (program.model stage).integralSample

/-- The prepared native word reads the same ordered closed source increments at the paid stage.

The disk entries evaluate the actual fixed-side refinement at its original
model stage. The finite entries read their retained original corner table.
Each equality identifies the corresponding occurrence of the original cut.
-/
public theorem prepareSourcePrograms_paid (path : NativePath closed polygon edges)
    (disks : DependentVector (fun row => retained.DiskRimPreparation (chart row)
      (closed.1.get row) (programs row) observationStage modelStage))
    (finite : Fin faceCount → PrimitiveValues 3) :
    let values := FamilyPreparation.cornerValues closed.2.val finite (fun row face => (disks.get row).2.2.2.val face)
    (path.prepareSourcePrograms disks).map (fun program => match program with
      | .inl source => source.increment finite
      | .inr disk => (disk.model modelStage).integralSample) =
    path.1.sources.map (fun source => source.increment values) := by
  intro values
  let readAttached (source : SourceEdge closed.2.val.attachment.triangles.length) := source.increment values
  let embed := closed.2.val.embedSource
  have readNative (native : closed.2.val.NativeSource) :
      paidValue finite modelStage (sourceProgram disks native) = readAttached (embed native) := by
    cases native with
    | inl source =>
        exact (congrArg (fun corners : PrimitiveValues 3 =>
          (corners source.last - corners source.first : Canonical))
          (closed.2.val.cornerValues_ordinary finite
            (fun row face => (disks.get row).2.2.2.val face) source.source)).symm
    | inr entry =>
        let disk := disks.get entry.1
        exact (congrArg PathModel.integralSample (disk.prepareSourceRefinement_paid_model entry.2)).trans
          (closedDiskNative_pathIntegral closed chart programs observationStage modelStage disks finite entry.1 entry.2)
  change (path.2.val.map (sourceProgram disks)).map (paidValue finite modelStage) = path.1.sources.map readAttached
  calc
    _ = path.2.val.map (fun native => paidValue finite modelStage (sourceProgram disks native)) := map_map _ _ _
    _ = path.2.val.map (fun native => readAttached (embed native)) := map_congr_left (fun native _ => readNative native)
    _ = (path.2.val.map embed).map readAttached := (map_map readAttached embed path.2.val).symm
    _ = _ := congrArg (List.map readAttached) path.2.property.1

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath
