module

-- The original fixture bodies reduce the exact dependent owner identities checked here.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Fixture
import Purelib.Curves.Superelliptic.Infinity.CapFrame
import Purelib.Data.Fin.Bijection.Decomposition.Complete
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Curves.Superelliptic.Branches.Closure.Compact.InfinityVertices.Incidence
import TestPurelib.Curves.Superelliptic.Inputs

/-! # The original infinity return of the retained closed three-sheet quartic -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic

open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open TestPurelib.Curves.Superelliptic.Inputs (quarticCurve)

/-- The actual quartic orbit's sole infinity point retains three original sheets. -/
private theorem fineRamification (component : Fin perimeter.decomposition.components.length) :
    (perimeter.decomposition.components.get component).2.labels.length = 3 :=
  let matched := BoundaryGrid.SourcePayments.attachedComponentBijection capped.payments sameOwner perimeter
  let chart := matched.val.forward component
  have chartWidth := products.components.component_length chart
  have sameWidth := (matched.property component).1.trans chartWidth.symm
  sameWidth.trans (chartWidth.trans quarticCurve.infinityBasePower_eq)

/-- The sole original quartic infinity disk makes three rounds of the same signed perimeter. -/
private theorem closedDisk_faces (component : Fin perimeter.decomposition.components.length) :
    (closed.1.get component).1.length = 3 * capped.attachment.2.1.positions.length :=
  (infinityDisk_faces_length closed component).trans
    (congrArg (· * capped.attachment.2.1.positions.length) (fineRamification component))

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic
