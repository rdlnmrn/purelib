module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Riemann.Branches.PreparedPrimitiveSheets
import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Riemann.Topology.SquareRootContinuationChain
public import Purelib.Riemann.Transport.PreparedOwnerHandoffChecks
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Polynomial.Power.Gaussian
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
import Purelib.Riemann.RootContinuation.SquareRootDegree
import Purelib.Riemann.RootContinuation.SquareRootReconditioning
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.Track.Basic

open Purelib.Approximation.Gaussian

open Purelib.Data

open Purelib.Geometry.Rational

open Purelib

@[expose] public section

/-!
# Bounded handoff diagnostics on the original owners' actual tails

An inconclusive initial-box check can be retried at displayed finite depths.
Both owners are refined along their own retained tracks. Every outcome is
transported back to the original root names, so a negative certificate
rejects the original handoff, not merely a pair of newly chosen roots.

The result caches both depths and the actual inspected boxes with their exact
provenance. Inconclusivity retains all unresolved box tests at that depth;
this interface makes no unsupported claim that any chosen depth suffices.
-/

namespace Purelib.RootIsolation.SquareRoot.Preparation.Handoff.Refinement

namespace HandoffOutcome

/-- Reindex semantic conclusions without executing an operational comparison
just to decide a box test. Distinctness and inconclusivity remain exact. -/
def reindex {first last leftName rightName : Name.Basic.Named} {left right : Box}
    (outcome : Riemann.Transport.PreparedOwnerHandoffChecks.SquareRootTrace.HandoffOutcome leftName rightName left
      right)
    (firstEquivalent : Unit → Equivalence.NamedEquivalent first leftName)
    (lastEquivalent : Unit → Equivalence.NamedEquivalent last rightName) :
      Riemann.Transport.PreparedOwnerHandoffChecks.SquareRootTrace.HandoffOutcome first last left right :=
  match outcome with
  | .leftInside contained equivalent =>
      .leftInside contained fun _ => (firstEquivalent ()).trans ((equivalent ()).trans (lastEquivalent ()).symm)
  | .rightInside contained equivalent =>
      .rightInside contained fun _ => (firstEquivalent ()).trans ((equivalent ()).trans (lastEquivalent ()).symm)
  | .distinct gap notEquivalent =>
      .distinct gap fun equivalent =>
        notEquivalent ((firstEquivalent ()).symm.trans (equivalent.trans (lastEquivalent ())))
  | .inconclusive unresolved => .inconclusive unresolved

end HandoffOutcome

set_option genInjectivity false in
/-- The finite depth and cached inspected box for one side of a `HandoffAttempt`. -/
structure HandoffSide (boxAt : Nat → Box) where
  /-- The finite depth used to inspect the original owner. -/
  depth : Nat
  /-- The actual cached box inspected on the owner's tail. -/
  box : Box
  /-- The cached box comes from its original tail at the retained depth. -/
  box_eq : box = boxAt depth

set_option genInjectivity false in
/-- The depth and inspected boxes are executable data. Their specifications
remain abstract during record generation, avoiding elaboration of concrete
shrinking tracks in the generated dependent projections. -/
structure HandoffAttempt (first last : Name.Basic.Named) (leftAt rightAt : Nat → Box) where
  /-- The retained depth and cached inspected box for the first original owner. -/
  left : HandoffSide leftAt
  /-- The retained depth and cached inspected box for the second original owner. -/
  right : HandoffSide rightAt
  /-- The certified handoff, distinctness or inconclusive result on these exact cached boxes. -/
  outcome : Riemann.Transport.PreparedOwnerHandoffChecks.SquareRootTrace.HandoffOutcome first last left.box right.box

constructive_injectivity HandoffAttempt

namespace HandoffAttempt

/-- The finite depth used to inspect the first original owner. -/
abbrev leftDepth {first last : Name.Basic.Named} {leftAt rightAt : Nat → Box}
    (attempt : HandoffAttempt first last leftAt rightAt) : Nat :=
  attempt.left.depth

/-- The finite depth used to inspect the second original owner. -/
abbrev rightDepth {first last : Name.Basic.Named} {leftAt rightAt : Nat → Box}
    (attempt : HandoffAttempt first last leftAt rightAt) : Nat :=
  attempt.right.depth

/-- The actual cached box inspected on the first owner's tail. -/
abbrev leftBox {first last : Name.Basic.Named} {leftAt rightAt : Nat → Box}
    (attempt : HandoffAttempt first last leftAt rightAt) : Box :=
  attempt.left.box

/-- The actual cached box inspected on the second owner's tail. -/
abbrev rightBox {first last : Name.Basic.Named} {leftAt rightAt : Nat → Box}
    (attempt : HandoffAttempt first last leftAt rightAt) : Box :=
  attempt.right.box

/-- The cached first box comes from its original tail at the retained depth. -/
theorem leftBox_eq {first last : Name.Basic.Named} {leftAt rightAt : Nat → Box}
    (attempt : HandoffAttempt first last leftAt rightAt) :
    attempt.leftBox = leftAt attempt.leftDepth :=
  attempt.left.box_eq

/-- The cached second box comes from its original tail at the retained depth. -/
theorem rightBox_eq {first last : Name.Basic.Named} {leftAt rightAt : Nat → Box}
    (attempt : HandoffAttempt first last leftAt rightAt) :
    attempt.rightBox = rightAt attempt.rightDepth :=
  attempt.right.box_eq

end HandoffAttempt

open Purelib.RootIsolation in
/-- A checked handoff attempt indexed by the two original owners and their actual refinement tails.

The retained depths select each owner's inspected box, while the outcome concerns their original root names. -/
abbrev OwnerHandoffAttempt {parameter : Gaussian.Basic.Canonical} (left right :
  Riemann.Topology.SquareRootContinuationChain.Owner parameter) :=
  HandoffAttempt (Riemann.Paths.OwnerTraceReadings.ownerName left)
    (Riemann.Paths.OwnerTraceReadings.ownerName right)
    (fun index => (left.refineAt index).track.initial.box)
    (fun index => (right.refineAt index).track.initial.box)

namespace OwnerHandoffAttempt

open Purelib.RootIsolation
/-- Reuse already materialized tails across several unequal-depth checks.
The equalities tie them to the original owners; no preparation is replayed. -/
def ofOwners {parameter : Gaussian.Basic.Canonical} (left right : Riemann.Topology.SquareRootContinuationChain.Owner
  parameter) (leftDepth rightDepth : Nat)
    (leftRefined rightRefined : Riemann.Topology.SquareRootContinuationChain.Owner parameter)
    (left_eq : leftRefined = left.refineAt leftDepth)
    (right_eq : rightRefined = right.refineAt rightDepth) :
      OwnerHandoffAttempt left right :=
  let checked := Riemann.Transport.PreparedOwnerHandoffChecks.SquareRootTrace.OwnerHandoff.check leftRefined
    rightRefined
  let firstEquivalent := fun (_ : Unit) =>
    Riemann.Branches.PreparedPrimitiveSheets.rootEquivalent_of_initial_refines left.parameterNonzero
      left.track leftRefined.track (by rw [left_eq]; exact left.refineAt_initial_refines leftDepth)
  let lastEquivalent := fun (_ : Unit) =>
    Riemann.Branches.PreparedPrimitiveSheets.rootEquivalent_of_initial_refines right.parameterNonzero
      right.track rightRefined.track (by rw [right_eq]; exact right.refineAt_initial_refines rightDepth)
  ⟨⟨leftDepth, checked.leftBox, checked.leftBox_eq.trans (congrArg (fun owner => owner.track.initial.box) left_eq)⟩,
    ⟨rightDepth, checked.rightBox,
      checked.rightBox_eq.trans (congrArg (fun owner => owner.track.initial.box) right_eq)⟩,
    HandoffOutcome.reindex checked.outcome firstEquivalent lastEquivalent⟩

/-- Refine the two supplied occurrences once at the requested depths, then
check their retained boxes. No canonical owner assignment is performed. -/
def checkAt {parameter : Gaussian.Basic.Canonical} (left right : Riemann.Topology.SquareRootContinuationChain.Owner
  parameter) (leftDepth rightDepth : Nat) :
    OwnerHandoffAttempt left right :=
  ofOwners left right leftDepth rightDepth (left.refineAt
    leftDepth) (right.refineAt rightDepth) rfl rfl

/-- The checked attempt retains exactly the two requested refinement depths. -/
theorem checkAt_depths {parameter : Gaussian.Basic.Canonical} (left right :
  Riemann.Topology.SquareRootContinuationChain.Owner parameter) (leftDepth rightDepth : Nat) :
    (checkAt left right leftDepth rightDepth).leftDepth =
      leftDepth ∧
      (checkAt left right leftDepth rightDepth).rightDepth
        = rightDepth := ⟨rfl, rfl⟩

end OwnerHandoffAttempt

end Purelib.RootIsolation.SquareRoot.Preparation.Handoff.Refinement
