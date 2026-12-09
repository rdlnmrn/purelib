module

public import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Track.Linear.Owner
import Purelib.RootIsolation.Power.Track.Continuation
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive

/-! A degree-one move completes the actual positive-degree Rouche owner on
its same retained source box. Both endpoint frames and the original target
classification remain the complete Move parents and payload.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Move

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power

/-- Complete one original source occurrence's actual transported linear owner on the same source box.

The original finite Rouche operation supplies the target owner. Its same
box and clearance feed the linear track worker before the retained target
frame classifies that actual continued root program.
-/
private def degreeOneRow {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {sourceNonzero : source ≠ 0} {targetNonzero : target ≠ 0}
    (one : degree.value = 1) (first : Frame sourceNonzero degree) (last : Frame targetNonzero degree)
    (small : MoveSmall first target) (index : Fin degree.value) : MoveRow first last index := by
  let original := first.owners index
  let moved := Track.Continuation.transportedOwner original.2.initial (small index)
  have sameBox : moved.box = original.2.initial.box :=
    Track.Continuation.transportedRawState_box original.2.initial (small index)
  let saved := Track.prepareDegreeOneOwner target degree one moved moved.box (Box.refines_refl moved.box)
  let continued : Occurrence target degree := ⟨moved.box, saved.val⟩
  exact ⟨⟨original, rfl⟩, ⟨continued, saved.property.1.trans sameBox⟩, last.select continued⟩

/-- Materialize a degree-one move between the same supplied original endpoint frames.

Each original row retains its actual source, transported target track and
original target selection. The source displacement and separation remain
exactly the original Move conditions; no higher-degree input is fabricated.
-/
def ofDegreeOneFrames {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {sourceNonzero : source ≠ 0} {targetNonzero : target ≠ 0}
    (one : degree.value = 1) (first : Frame sourceNonzero degree) (last : Frame targetNonzero degree)
    (separated : InitialSeparated first) (small : MoveSmall first target) : Move first last :=
  let rows := Vector.DependentVector.ofFn (degreeOneRow one first last small)
  ⟨rows, small, separated⟩

/-- Materialize the original local move at every positive retained degree.

The higher branch invokes the unchanged original factory with its actual
bound. The linear branch consumes the same frames and displacement through
its actual transported owners, retaining the complete original Move data.
-/
def ofPositiveFrames {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {sourceNonzero : source ≠ 0} {targetNonzero : target ≠ 0}
    (first : Frame sourceNonzero degree) (last : Frame targetNonzero degree)
    (separated : InitialSeparated first) (small : MoveSmall first target) : Move first last :=
  if two : 2 ≤ degree.value then ofFrames two first last separated small
  else ofDegreeOneFrames
    (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge two)) degree.positive) first last separated small

/-- The positive-degree move factory retains the complete original higher-degree result. -/
theorem ofPositiveFrames_eq_of_two {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {sourceNonzero : source ≠ 0} {targetNonzero : target ≠ 0}
    (two : 2 ≤ degree.value) (first : Frame sourceNonzero degree) (last : Frame targetNonzero degree)
    (separated : InitialSeparated first) (small : MoveSmall first target) :
    ofPositiveFrames first last separated small = ofFrames two first last separated small := by
  unfold ofPositiveFrames
  rewrite [dite_eq_left two]
  rfl

end Purelib.RootIsolation.Power.Frame.Move
