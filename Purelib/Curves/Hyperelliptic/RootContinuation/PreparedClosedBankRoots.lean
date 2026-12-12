module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Integration.PreparedSwitchedRefinements

public import Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains
public import Purelib.Curves.Hyperelliptic.Integration.PreparedOwnerClosedSchedules
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryClosure
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathGluing
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements
import Purelib.Curves.Hyperelliptic.Topology.PreparedCycleModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains
import Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryGluing
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementProgramCore
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Data.Gaussian.Basic

@[expose] public section

/-!
# Root closure on the actual initial cycle-parent lists

The existing closed owner tour determines all root joins of the four banks
consumed by its period schedule.  The stationary sheet-label cells contribute
no parent and do not authorize a root change: actual handoffs are proved from
the retained sequential owners and the checked final monodromy return.
-/

namespace Purelib.Curves.Hyperelliptic.RootContinuation.PreparedClosedBankRoots

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain)
open Purelib.Roots.OwnerTraceReadings (ownerName)
open Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains (dyadicBankRootChain)
open Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryGluing (JoinedBoundaryDoublePath)
open Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryClosure (ClosedBoundaryDoublePath)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSwitchedRefinements

variable {genus : Nat} {curve : Purelib.Curves.Hyperelliptic.Basic.HyperellipticCurve genus}

namespace JoinedBoundaryDoublePath

open Purelib.Curves.Hyperelliptic in
open Purelib.Curves.Hyperelliptic.Integration in
open Purelib.Curves.Hyperelliptic.Topology in
/-- Join the retained boundary-bank root chains using their exact owner identities.

The original bank order and centered parent list are preserved. The endpoint root names remain those of the original
first and last owners. -/
def initialRootChain (tour : JoinedBoundaryDoublePath curve) (differential : Differentials.Basic.Differential genus) :
    RootChain (PreparedSwitchedRefinements.boundaryState curve differential tour.data).parents
      (ownerName tour.data.forwardOwner) (ownerName tour.finishOwner) := by
  let forward := dyadicBankRootChain curve differential 0 tour.data.forwardChecked
  let right := PreparedBankRootChains.RootChain.castNames
    (congrArg ownerName tour.rightOwner_eq) rfl (dyadicBankRootChain curve differential 0
      tour.data.rightBoundaryChecked)
  let backward := PreparedBankRootChains.RootChain.castNames
    (congrArg ownerName tour.backwardOwner_eq) rfl (dyadicBankRootChain curve differential 1 tour.data.backwardChecked)
  let left := PreparedBankRootChains.RootChain.castNames
    (congrArg ownerName tour.leftOwner_eq) (congrArg ownerName tour.finishOwner_eq.symm)
    (dyadicBankRootChain curve differential 1 tour.data.leftBoundaryChecked)
  exact PreparedBankRootChains.RootChain.castChildren
    (PreparedSwitchedRefinements.boundaryState_parents curve differential tour.data).symm
    (forward.append (right.append (backward.append left)))

end JoinedBoundaryDoublePath

namespace ClosedBoundaryDoublePath

open Purelib.Curves.Hyperelliptic in
open Purelib.Curves.Hyperelliptic.Integration in
open Purelib.Curves.Hyperelliptic.RootContinuation in
open Purelib.Curves.Hyperelliptic.Topology in
/-- Close the retained boundary-bank root chain using the supplied root-return equivalence.

The exact schedule parent list is unchanged; the final name is transported to the original initial root name. -/
def initialRootChain (tour : ClosedBoundaryDoublePath curve) (differential : Differentials.Basic.Differential genus) :
    RootChain (PreparedOwnerClosedSchedules.ClosedBoundaryDoublePath.schedule tour
      differential).toDifferential.initial.parents
      (ownerName tour.joined.data.forwardOwner) (ownerName tour.joined.data.forwardOwner) :=
  PreparedBankRootChains.RootChain.changeFinish
    (PreparedClosedBankRoots.JoinedBoundaryDoublePath.initialRootChain tour.joined differential) tour.rootEquivalent

end ClosedBoundaryDoublePath

end Purelib.Curves.Hyperelliptic.RootContinuation.PreparedClosedBankRoots
