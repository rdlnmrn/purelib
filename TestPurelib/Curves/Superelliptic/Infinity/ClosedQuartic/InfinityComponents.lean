module

-- The original fixture bodies reduce the exact dependent owner identities checked here.
import TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic.Fixture
import Purelib.Curves.Superelliptic.Infinity.CapFrame
import Purelib.Data.Fin.Bijection.Decomposition.Complete
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Curves.Superelliptic.Branches.Closure.Compact.InfinityVertices.Incidence
import TestPurelib.Curves.Superelliptic.Inputs

/-! # The original infinity components and compact disk incidence of the retained quartic -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic

open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open Purelib.Topology.Mesh
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open TestPurelib.Curves.Superelliptic.Inputs (quarticCurve)

/-- The original fine return has a single component at infinity. -/
private theorem fineComponents : perimeter.decomposition.components.length = 1 :=
  (BoundaryGrid.SourcePayments.attached_components_length capped.payments sameOwner perimeter).trans
    quarticCurve.ramificationDivisor_eq_one

/-- The original chart bank also has just one infinity component. -/
private theorem chartComponents : products.components.components.length = 1 :=
  products.components.components_length.trans quarticCurve.ramificationDivisor_eq_one

/-- Every compact face at the quartic infinity point is from its own retained disk. -/
private theorem closedDisk_incidence (component : Fin perimeter.decomposition.components.length)
    (face : Fin closed.2.val.attachment.triangles.length) :
    CornerWalks.OrientedTriangle.ContainsVertex ((compactClosure closed).faces face)
        (compactInfinityVertex closed component) ↔
      ∃ localFace : Fin (closed.1.get component).1.length, closed.diskIndex component localFace = face :=
  compactInfinityVertex_faces closed component face

end TestPurelib.Curves.Superelliptic.Infinity.ClosedQuartic
