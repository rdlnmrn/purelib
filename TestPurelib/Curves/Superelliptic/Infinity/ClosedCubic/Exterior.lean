module

import Purelib.Curves.Superelliptic.Infinity.CapFrame.ExteriorRay.Images
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Selection.ExteriorRay
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Selection.Edges
import Purelib.Curves.Superelliptic.Branches.Closure.Child
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Topology.Surface.Sewing.VertexSewing
-- The original fixture bodies reduce the exact dependent owner identities checked here.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture

/-! # The actual signed exterior paths of the closed cubic -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic

open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Data.List
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

/-- Use the actual retained decomposition's original sheet position lookup. -/
private def signedPositions := perimeter.decomposition.preparePositions

/-- Match the original signed source with its rim word, opposite closed disk side and paid chart. -/
private theorem signedClosedSourceAttachment (fineIndex : Fin capped.2.1.positions.length) (sheet : Fin 3) :
    let located := perimeter.locateSource signedPositions fineIndex sheet
    let position := located.val
    let packet := perimeter.decomposition.components[position.1.val]'position.1.isLt
    let index := perimeter.componentSourcePosition packet position.2 fineIndex
    let original := VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
      (refined.2.2.identified.occurrenceEdge (capped.2.2.get fineIndex) sheet)
    (perimeter.componentWord packet).get index = original ∧
    (closed.2.val.attachment.indexed.triangulation.faces (closed.rimFace position.1 index)).edge 1 =
      (VertexSewing.OrientedEdge.map (Fin.castAdd perimeter.decomposition.components.length) original).reverse ∧
    (BoundaryGrid.SourcePayments.anchorPosition payments (perimeter.decomposition.read position)).1 =
      attachedMatch.val.forward position.1 := by
  let located := perimeter.locateSource signedPositions fineIndex sheet
  let position := located.val
  let packet := perimeter.decomposition.components[position.1.val]'position.1.isLt
  let index := perimeter.componentSourcePosition packet position.2 fineIndex
  let orient (edge : OrientedEdge (refined.2.2.vertices.count + caps.counts.total)) :=
    (VertexSewing.OrientedEdge.map (Fin.castAdd perimeter.decomposition.components.length) edge).reverse
  have edge := perimeter.sourcePosition_edge located
  exact ⟨edge, (closed.rimFace_side position.1 index).trans (congrArg orient edge),
    BoundaryGrid.SourcePayments.attached_source_component payments sameOwner perimeter located⟩

/-- The installed disk for an actual incoming cubic seed reads the same seed and paid chart. -/
private theorem signedSeedAttachment (fineIndex : Fin capped.2.1.positions.length) (seed : Fin 3) :
    let action := perimeter.2.2.2.2.2.1.values fineIndex
    let located := perimeter.locateSource signedPositions fineIndex (action.forward seed)
    perimeter.decomposition.read located.val = seed ∧
      (BoundaryGrid.SourcePayments.anchorPosition payments seed).1 = attachedMatch.val.forward located.val.1 := by
  let action := perimeter.2.2.2.2.2.1.values fineIndex
  let located := perimeter.locateSource signedPositions fineIndex (action.forward seed)
  exact ⟨perimeter.sourcePosition_seed seed located rfl,
    BoundaryGrid.SourcePayments.attached_seed_component payments sameOwner perimeter located seed rfl⟩

/-- An arbitrary exterior query reaches the original disk and chart of the supplied cubic seed. -/
private theorem exteriorSeedAttachment (query : Canonical)
    (outside : ¬ domains.val.bank.ambient.StrictContains query) (seed : Fin 3) :
    let hit := perimeter.locateExteriorSeed signedPositions seed query outside
    let located := hit.2.2.val
    perimeter.decomposition.read located.val = seed ∧
      (BoundaryGrid.SourcePayments.anchorPosition payments seed).1 = attachedMatch.val.forward located.val.1 := by
  let hit := perimeter.locateExteriorSeed signedPositions seed query outside
  let located := hit.2.2.val
  exact ⟨hit.2.2.property.1,
    BoundaryGrid.SourcePayments.attached_seed_component payments sameOwner perimeter located seed hit.2.2.property.2⟩

/-- Recover both actual affine names at the held capped ray of one original cubic seed. -/
private def cubicExteriorImages (query : Canonical)
    (outside : ¬ domains.val.bank.ambient.StrictContains query) (seed : Fin 3) :
    BoundaryGrid.SourcePayments.NamedExteriorAtSeed payments seed query :=
  BoundaryGrid.SourcePayments.prepareCappedExteriorImages
    (sheets := 3) (curve := cubicInput) (products := products) (charts := charts)
    (coefficients := coefficients) (rows := rows) (start := 3) (retained := reciprocal)
    (neighborhoods := neighborhoods) (higher := higher) (movementStart := 7)
    (initial := Nat.max 7 refined.2.1.1) (requested := 11)
    (source := source) (domains := domains) (prepared := ordinary.1) (realized := ordinary.2)
    (collarStart := 3) (collarRequest := (1 : Rational)) (collars := refined.1) (fine := refined.2.1)
    (fineRealized := refined.2.2) (caps := caps) (attached := capped)
    frame.1.val (BoundaryGrid.chartRealization_owner_eq frame.1.val domains frame.1.property) payments
    perimeter signedPositions seed query outside (Subdivision.dyadicEdges refined.2.1.1 .first .last) rfl

/-- The actual productive ray's chart is the original selected cubic seed's chart. -/
private theorem cubicExteriorImages_component (query : Canonical)
    (outside : ¬ domains.val.bank.ambient.StrictContains query) (seed : Fin 3) :
    (cubicExteriorImages query outside seed).component.val =
      (BoundaryGrid.SourcePayments.anchorPosition payments seed).1 :=
  (cubicExteriorImages query outside seed).component.property

/-- The two retained names are the actual chart image of the same certified radial parameter. -/
private theorem cubicExteriorImages_chartImage (query : Canonical)
    (outside : ¬ domains.val.bank.ambient.StrictContains query) (seed : Fin 3) :
    let result := cubicExteriorImages query outside seed
    result.names.val = charts.image result.component.val result.parameter.val
      result.samples.samples result.apart :=
  (cubicExteriorImages query outside seed).names.property

/-- Every original cubic chart yields both names at an arbitrary exterior query on its installed disk. -/
private theorem exteriorImagesForEveryChart (query : Canonical)
    (outside : ¬ domains.val.bank.ambient.StrictContains query)
    (component : Fin products.components.components.length) :
    let index := attachedMatch.val.backward component
    let packet := perimeter.decomposition.components[index.val]'index.isLt
    (cubicExteriorImages query outside packet.1).component.val = component := by
  let index := attachedMatch.val.backward component
  let packet := perimeter.decomposition.components[index.val]'index.isLt
  have member : packet.1 ∈ packet.2.labels :=
    Eq.mp (congrArg (fun label => label ∈ packet.2.labels) packet.2.first)
      (List.getElem_mem packet.2.labels_positive)
  have chart := ((attachedMatch.property index).2.1 packet.1).mp member
  exact (cubicExteriorImages_component query outside packet.1).trans
    (chart.trans (attachedMatch.val.forward_backward component))

end TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic
