module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Word
public import Purelib.Data.Fin.Bijection.Decomposition
import Purelib.Data.Fin.Bijection.Search
import Purelib.Data.Vector.Dependent.Subtype

/-! # Closed components of an original implicit trim chart bank -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc

open Purelib.Data.Fin (Bijection Check)
open Purelib.Data.Fin.Bijection (Decomposition Orbit)
open Purelib.Data.Fin.Check (Reciprocal)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable (attempts : FaceAttempts bank)

set_option genInjectivity false in
/-- An oriented original chart bank whose cached face incidence is a permutation.

Every forward step is the uniquely reciprocal original shared face. Keeping
the permutation permits exhaustive disjoint closed components on the same
original indices, with the exact cached finite enclosure at each join.
-/
public structure ClosedBank where
  /-- Forward gives the next original arc, while backward gives its original predecessor. -/
  permutation : Bijection count count
  /-- Each successor is the actual reciprocal mate of its own original directed exit. -/
  successor_eq : ∀ before, (checkMate attempts before).mate = some (permutation.forward before)

namespace ClosedBank

variable {attempts} (closed : ClosedBank attempts)

/-- The next original arc shares the same checked face as this original exit. -/
public theorem forward_feasible (before : Fin count) :
    Feasible attempts before (closed.permutation.forward before) :=
  ((checkMate attempts before).mate_evidence _ (closed.successor_eq before)).1

/-- The previous original arc shares the same checked face as this original entry. -/
public theorem backward_feasible (after : Fin count) :
    Feasible attempts (closed.permutation.backward after) after := by
  have observed := closed.forward_feasible (closed.permutation.backward after)
  rw [closed.permutation.forward_backward after] at observed
  exact observed

/-- The retained permutation represents exactly the original feasible directed incidence relation. -/
public theorem feasible_iff (before after : Fin count) :
    Feasible attempts before after ↔ closed.permutation.forward before = after := by
  constructor
  · intro feasible
    have evidence := (checkMate attempts before).mate_evidence _ (closed.successor_eq before)
    exact (evidence.2.1 after feasible).symm
  · intro same
    exact same ▸ closed.forward_feasible before

/-- Recover the actual original same-face enclosure without checking the two endpoints again. -/
public def join (before : Fin count) :
    (bank before).exit.Join (bank (closed.permutation.forward before)).entry :=
  readJoin attempts before _ (closed.forward_feasible before)

/-- The selected join is the literal original observation in the directed cached face matrix. -/
public theorem join_readback (before : Fin count) :
    ((attempts.get before).get (closed.permutation.forward before)).available? = some (closed.join before) :=
  readJoin_eq attempts before _ (closed.forward_feasible before)

/-- Find all disjoint closed components in their original first-occurrence order.

The existing finite bijection decomposition follows the retained successors.
Every original chart occurs once across the resulting closed sequences.
-/
public def components : Decomposition closed.permutation (List.ofFn fun index : Fin count => index) :=
  Decomposition.ofPermutation closed.permutation

/-- Read the original exit-to-entry enclosure at an actual cyclic position.

The existing first-return orbit identifies the next original index, including
the final step back to the same start. Transport changes only the stated
index of the same retained face observation.
-/
public def cycleJoin {start : Fin count} (orbit : Orbit closed.permutation start)
    (position : Fin orbit.length) :
    (bank (orbit.node position)).exit.Join (bank (orbit.node (orbit.nextIndex position))).entry :=
  (orbit.node_nextIndex position).symm ▸ closed.join (orbit.node position)

/-- A cyclic join reads the literal cached observation at the original exit and successor indices. -/
public theorem cycleJoin_readback {start : Fin count} (orbit : Orbit closed.permutation start)
    (position : Fin orbit.length) :
    ((attempts.get (orbit.node position)).get (orbit.node (orbit.nextIndex position))).available? =
      some (closed.cycleJoin orbit position) := by
  have transport (after : Fin count) (same : closed.permutation.forward (orbit.node position) = after) :
      ((attempts.get (orbit.node position)).get after).available? =
        some (same ▸ closed.join (orbit.node position)) := by
    cases same
    exact closed.join_readback (orbit.node position)
  exact transport _ (orbit.node_nextIndex position).symm

end ClosedBank

/-- The original reciprocal checks are stored with their exact original exit indices. -/
public abbrev MateAttempts := DependentVector fun before : Fin count =>
  { observation : Reciprocal (Feasible attempts) before // observation = checkMate attempts before }

set_option genInjectivity false in
/-- A finite closed-bank request returns the original reciprocal obstruction or the original cyclic incidence. -/
public inductive ClosedOutcome
  /-- This actual exit has no mate or has an ambiguous forward or returning incidence. -/
  | unresolved (observed : MateAttempts attempts) (index : Fin count)
      (failed : (observed.get index).val.mate.isSome ≠ true)
  /-- Every original directed exit has its unique reciprocal successor. -/
  | ready (closed : ClosedBank attempts)

/-- Certify all original directed incidences before decomposing them into cycles.

Each reciprocal check is stored once and each successor is read from that
retained value. Two equal successors force the corresponding original
exits to agree by the original unique-return check. The resulting injective
endomap gives the existing explicit finite bijection.
-/
public def checkClosedFromFaces : ClosedOutcome attempts := by
  let observed := DependentVector.ofFnWithEq (checkMate attempts)
  match Check.check (fun before : Fin count => (observed.get before).val.mate.isSome = true) with
  | .invalid index failed =>
    exact .unresolved observed index failed
  | .valid paid =>
    let next (before : Fin count) := (observed.get before).val.mate.get (paid before)
    have read (before : Fin count) : (observed.get before).val.mate = some (next before) :=
      (Option.some_get (paid before)).symm
    have injective : Function.Injective next := by
      intro first last equal
      have firstPair := (observed.get first).val.mate_evidence (next first) (read first)
      have lastPair := (observed.get last).val.mate_evidence (next last) (read last)
      exact (firstPair.2.2 last (equal.symm ▸ lastPair.1)).symm
    exact .ready ⟨Bijection.ofInjectiveEndomap next injective, fun before =>
      (congrArg Reciprocal.mate (observed.get before).property).symm.trans (read before)⟩

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc
