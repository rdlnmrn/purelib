module

import Purelib.Curves.Superelliptic.Infinity.CapRim.ChildJoin
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Rat.Fraction.Order.Basic
-- The original fixture bodies reduce the exact dependent owner identities checked here.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture

/-! # Consecutive rim contacts of the closed cubic -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic

open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

/-- The bounded successor agrees with itself in the same positive word. -/
private theorem cyclic_successor_eq_self {size : Nat} (positive : 0 < size) (position : Fin size) :
    cyclicSuccessor positive position = cyclicSuccessor positive position := rfl

/-- Each original cubic rim position joins its actual retained cyclic successor. -/
private def cubicCappedChildJoin (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length) :=
  let packet := perimeter.decomposition.components.get component
  let next := cyclicSuccessor
    (perimeter.componentWord_positive (perimeter.decomposition.components.get component)) position
  let left := perimeter.componentSourceAt packet position
  let right := perimeter.componentSourceAt packet next
  BoundaryGrid.SourcePayments.cappedChildParameters_join
    (sheets := 3) (curve := cubicInput) (products := products) (charts := charts)
    (coefficients := coefficients) (rows := rows) (start := 3) (retained := reciprocal)
    (neighborhoods := neighborhoods) (higher := higher) (movementStart := 7)
    (grid := frame.1.val) (sourceFloor := 7) (frameRequest := 11)
    (source := source) (domains := domains) (prepared := ordinary.1) (realized := ordinary.2)
    (collarStart := 3) (collarRequest := (1 : Rational)) (collars := refined.1) (fine := refined.2.1)
    (fineRealized := refined.2.2) (caps := caps) (attached := capped)
    payments (BoundaryGrid.chartRealization_owner_eq frame.1.val domains frame.1.property) sameOwner
    perimeter packet left right
    (cyclic_successor_eq_self (perimeter.componentWord_positive (perimeter.decomposition.components.get component))
      position)
    (Subdivision.dyadicEdges refined.2.1.1 .first .last) rfl

end TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic
