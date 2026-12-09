module

public import Purelib.Curves.Superelliptic.Infinity.CapRim
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Vertices
import Purelib.Riemann.Branches.ClearSheetContinuation
public import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture

-- The original fixture bodies reduce the exact dependent owner identities checked here.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture

/-! # The original rim programs of the closed cubic -/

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

/-- The original bounded cubic disk rim retains its two paid native parameter programs. -/
public def cubicRimParameters (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length) :
    BoundaryGrid.SourcePayments.CappedRimParameters reciprocal perimeter component position
      (attachedMatch.val.forward component) :=
  BoundaryGrid.SourcePayments.cappedRimParameters
    (sheets := 3) (curve := cubicInput) (products := products) (charts := charts)
    (coefficients := coefficients) (rows := rows) (start := 3) (retained := reciprocal)
    (neighborhoods := neighborhoods) (higher := higher) (movementStart := 7)
    (grid := frame.1.val) (sourceFloor := 7) (frameRequest := 11)
    (source := source) (domains := domains) (prepared := ordinary.1) (realized := ordinary.2)
    (collarStart := 3) (collarRequest := (1 : Rational)) (collars := refined.1) (fine := refined.2.1)
    (fineRealized := refined.2.2) (caps := caps) (attached := capped)
    payments (BoundaryGrid.chartRealization_owner_eq frame.1.val domains frame.1.property) sameOwner
    perimeter component position (Subdivision.dyadicEdges refined.2.1.1 .first .last) rfl

/-- A physical start addresses just one original cubic disk rim position. -/
private theorem cubicDiskRimStartOwner {first last : Fin perimeter.decomposition.components.length}
    {before : Fin (perimeter.componentWordAt first).length}
    {after : Fin (perimeter.componentWordAt last).length}
    (same : ((perimeter.componentWordAt first).get before).start =
      ((perimeter.componentWordAt last).get after).start) : first = last ∧ before.val = after.val :=
  perimeter.componentWordAt_start_owner same

end TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic
