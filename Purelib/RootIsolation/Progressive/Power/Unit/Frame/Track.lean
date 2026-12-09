module

public import Purelib.RootIsolation.Progressive.Power.Unit.Frame
public import Purelib.RootIsolation.Progressive.Power.Unit.Vertex
public import Purelib.RootIsolation.Power.Localization
public import Purelib.RootIsolation.Power.Track.Comparison
public import Purelib.RootIsolation.Owner.Local.Track
import Purelib.RootIsolation.Power.Unit.Box
import Purelib.RootIsolation.Power.Unit.Source
import Purelib.RootIsolation.Power.Unit.Radius
import Purelib.RootIsolation.Track.Newton.Build

/-! # Shrinking root tracks for robust unit-circle power frames and vertices -/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Frame

open Purelib
open Purelib.Data
open Purelib.RootIsolation
open Purelib.RootIsolation.Residual.Global.Assignment (Preparation)
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation

/-- Build the indexed original robust unit owner track with the retained power-isolation elimination.

The actual robust Newton owner supplies its original initial state. The
same complete preparation pays every refinement, preserving the displayed
power parameter, positive degree and original isolation index.
-/
@[expose] def track
    {parameter : Gaussian.Basic.Canonical} (nonzero : parameter ≠ 0)
    (unit : Gaussian.Norm.Basic.normSq parameter = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (index : Fin degree.value) :
    Power.Track parameter degree (Power.Unit.Box.unitRobustBox nonzero unit degree atLeastTwo index) :=
  let input := Power.Isolation.isolationInput nonzero degree atLeastTwo
  let owner := Progressive.Power.Unit.Owner.unitRobustOwner nonzero unit degree atLeastTwo index
  Track.Newton.Build.ofInitial input.degreeAtLeastTwo input.squarefree prepared.elimination owner.initialState

/-- The robust unit track starts in the exact original Newton owner box at its retained isolation index. -/
theorem track_initial_box
    {parameter : Gaussian.Basic.Canonical} (nonzero : parameter ≠ 0)
    (unit : Gaussian.Norm.Basic.normSq parameter = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (index : Fin degree.value) :
    (track nonzero unit degree atLeastTwo prepared index).initial.box =
      Power.Unit.Box.unitRobustBox nonzero unit degree atLeastTwo index := rfl

/-- The original robust unit owner program agrees with its same complete canonical isolation root program.

Both tracks retain the same original degree index. Their original small
source state refines both starting boxes, and a shared rebase preserves
its original refinement operation. The supplied complete preparation's
elimination and clearance provider pay both operational comparisons.
-/
def track_equivalent_isolation
    {parameter : Gaussian.Basic.Canonical} (nonzero : parameter ≠ 0)
    (unit : Gaussian.Norm.Basic.normSq parameter = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (index : Fin degree.value) :
    NamedEquivalent (CoherentRoot.named (track nonzero unit degree atLeastTwo prepared index)).name
      (CoherentRoot.named (Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo index)).name := by
  let input := Power.Isolation.isolationInput nonzero degree atLeastTwo
  let original := Power.Isolation.Track.isolatedTrack nonzero degree atLeastTwo index
  let source := Power.Unit.Source.unitRobustSourceState nonzero unit degree atLeastTwo index
  let common := original.startingAt source
  let robust := track nonzero unit degree atLeastTwo prepared index
  have originalRefines : common.initial.box.Refines original.initial.box :=
    original.nested original.initial (Power.Unit.Radius.unitRobustSourceRadius unit degree atLeastTwo)
      (Power.Unit.Radius.unitRobustSourceRadius_pos unit degree atLeastTwo)
  have robustRefines : common.initial.box.Refines robust.initial.box :=
    Power.Unit.Box.source_refines_robust nonzero unit degree atLeastTwo index
  let first := RootIsolation.Track.Comparison.namedEquivalent_of_initial_refines input prepared.elimination
    (.canonical prepared.elimination) robust common robustRefines
  let second := RootIsolation.Track.Comparison.namedEquivalent_of_initial_refines input prepared.elimination
    (.canonical prepared.elimination) original common originalRefines
  exact first.trans second.symm

end Purelib.RootIsolation.Progressive.Power.Unit.Frame

namespace Purelib.Geometry.Gaussian.UnitCircle.Basic.UnitVertex

open Purelib
open Purelib.Data
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Residual.Global.Assignment (Preparation)
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation

/-- Build an original robust unit-vertex owner track using the same retained isolation preparation.

The frame's original index is transported only through its retained degree
equation. The original unit vertex, robust owner box and prepared power
elimination supply the complete shrinking root program.
-/
@[expose] def track (vertex : UnitVertex) (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Preparation
      (Power.Isolation.isolationInput (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one vertex.unit) degree atLeastTwo))
    (index : (vertex.frame degree atLeastTwo).Index) :=
  Unit.Frame.track (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one vertex.unit) vertex.unit
    degree atLeastTwo prepared
    (Fin.cast (Unit.Frame.robustChamberFrame_degree
      (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree atLeastTwo) index)

/-- The unit-vertex root program retains the exact original chamber owner's initial box. -/
theorem track_initial_box (vertex : UnitVertex) (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Preparation
      (Power.Isolation.isolationInput (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one vertex.unit) degree atLeastTwo))
    (index : (vertex.frame degree atLeastTwo).Index) :
    (vertex.track degree atLeastTwo prepared index).initial.box = ((vertex.frame degree atLeastTwo).owner index).box :=
  (Unit.Frame.track_initial_box _ vertex.unit degree atLeastTwo prepared _).trans
    (Unit.Frame.robustChamberFrame_owner_box _ vertex.unit degree atLeastTwo index).symm

/-- The actual unit-vertex root program agrees with the same original complete isolation at its transported index. -/
def track_equivalent_isolation (vertex : UnitVertex) (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Preparation
      (Power.Isolation.isolationInput (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one vertex.unit) degree atLeastTwo))
    (index : (vertex.frame degree atLeastTwo).Index) :
    NamedEquivalent (CoherentRoot.named (vertex.track degree atLeastTwo prepared index)).name
      (CoherentRoot.named (Power.Isolation.Track.isolatedTrack
        (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one vertex.unit) degree atLeastTwo
        (Fin.cast (Unit.Frame.robustChamberFrame_degree
          (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree atLeastTwo) index))).name :=
  Unit.Frame.track_equivalent_isolation _ vertex.unit degree atLeastTwo prepared _

end Purelib.Geometry.Gaussian.UnitCircle.Basic.UnitVertex

end
