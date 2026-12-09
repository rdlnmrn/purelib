module

public import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Track.Continuation
public import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
import Purelib.RootIsolation.Power.Track.Comparison
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Bijection.Search

/-!
# Local transport of retained power-root frames

A displacement below every retained source owner's boundary margin keeps
each actual original root box as a target winding-one owner. The target
frame classifies those same continued root programs. Positive separation
of the original boxes proves the resulting finite owner map is a bijection.
-/

public section

namespace Purelib.RootIsolation.Power.Frame

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation

variable {source target : Gaussian.Basic.Canonical} {sourceNonzero : source ≠ 0} {targetNonzero : target ≠ 0}
  {degree : Nat.Positive.RootDegree}

/-- The actual radicand displacement fits every retained source occurrence's original boundary clearance. -/
@[expose] def MoveSmall (first : Frame sourceNonzero degree) (target : Gaussian.Basic.Canonical) : Prop :=
  ∀ index, Gaussian.Norm.Basic.normSq (source - target) < (first.owners index).2.initial.clearance.bound

/-- The exact target-frame classification certificate for one retained continued root program. -/
@[expose] def MoveSelection (last : Frame targetNonzero degree) (continued : Occurrence target degree) : Type :=
  RootOwnerFrames.NameSelection
    (fun index => ((last.owners index).value targetNonzero).name) (continued.value targetNonzero).name

/-- One original source occurrence and its continued target program with the same retained root box.

The exact dependent view keeps the original source-frame index, source
identity, continued-box identity and actual target selection together.
-/
@[expose] def MoveRow (first : Frame sourceNonzero degree) (last : Frame targetNonzero degree)
    (index : Fin degree.value) : Type :=
  (original : {occurrence : Occurrence source degree // occurrence = first.owners index}) ×
    (continued : {occurrence : Occurrence target degree //
      occurrence.2.initial.box = original.val.2.initial.box}) × MoveSelection last continued.val

namespace MoveRow

variable {first : Frame sourceNonzero degree} {last : Frame targetNonzero degree} {index : Fin degree.value}

/-- Read the same original source occurrence retained by the transport row. -/
@[expose] def original (row : MoveRow first last index) : Occurrence source degree := row.1.val

/-- The retained source is the same original frame occurrence at its actual source index. -/
theorem original_eq (row : MoveRow first last index) : row.original = first.owners index := row.1.property

/-- Read the actual retained continued target occurrence. -/
@[expose] def continued (row : MoveRow first last index) : Occurrence target degree := row.2.1.val

/-- The continued target track retains the same original source initial box. -/
theorem initial_eq (row : MoveRow first last index) : row.continued.2.initial.box = row.original.2.initial.box :=
  row.2.1.property

/-- Read the retained actual target-frame classification of the continued root program. -/
@[expose] def selected (row : MoveRow first last index) : MoveSelection last row.continued := row.2.2

end MoveRow

/-- Materialized local owner transport with its original source separation and displacement certificates.

The exact view retains the dependent row bank together with both proved
conditions on the same original source frame and displayed radicands.
-/
@[expose] def Move (first : Frame sourceNonzero degree) (last : Frame targetNonzero degree) : Type 1 :=
  {_rows : Vector.DependentVector fun index => MoveRow first last index //
    MoveSmall first target ∧ InitialSeparated first}

namespace Move

open MoveRow
open Purelib.Riemann.RootContinuation.RootOwnerFrames.OccurrenceFrame (Comparison)

variable {first : Frame sourceNonzero degree} {last : Frame targetNonzero degree}

/-- Read the actual materialized local transport row bank. -/
@[expose] def rows (move : Move first last) : Vector.DependentVector fun index => MoveRow first last index := move.val

/-- The retained displacement fits the same original source-frame boundary margins. -/
theorem small (move : Move first last) : MoveSmall first target := move.property.1

/-- Different original source occurrences retain positive initial-box separation. -/
theorem separated (move : Move first last) : InitialSeparated first := move.property.2

/-- Read one retained original-source transport row without rerunning continuation or target classification. -/
@[expose] def row (move : Move first last) (index : Fin degree.value) : MoveRow first last index := move.rows.get index

/-- Read the target index selected by the actual retained continued root program. -/
@[expose] def targetIndex (move : Move first last) (index : Fin degree.value) : Fin degree.value :=
  (move.row index).selected.index

/-- Retained transported roots with different original source boxes have different selected target indices. -/
theorem targetIndex_injective (move : Move first last) : Function.Injective move.targetIndex := by
  intro firstIndex secondIndex sameTarget
  by_cases same : firstIndex = secondIndex
  · exact same
  · have sameName : NamedEquivalent
        ((last.owners (move.targetIndex firstIndex)).value targetNonzero).name
        ((last.owners (move.targetIndex secondIndex)).value targetNonzero).name := sameTarget ▸ NamedEquivalent.refl _
    have equivalent := (move.row firstIndex).selected.equivalent.trans
      (sameName.trans (move.row secondIndex).selected.equivalent.symm)
    have separated : (move.row firstIndex).continued.2.initial.box.Separated
        (move.row secondIndex).continued.2.initial.box := by
      rw [(move.row firstIndex).initial_eq, (move.row secondIndex).initial_eq,
        (move.row firstIndex).original_eq, (move.row secondIndex).original_eq]
      exact move.separated firstIndex secondIndex same
    exact (Track.root_not_equivalent_of_initial_separated targetNonzero _ _ separated equivalent).elim

/-- The actual retained forward owner map and its checked bounded inverse form a finite bijection. -/
@[expose] def matching (move : Move first last) : Fin.Bijection degree.value degree.value :=
  Fin.Bijection.ofInjectiveEndomap move.targetIndex move.targetIndex_injective

/-- The matching's forward map reads the actual stored target classification. -/
theorem matching_forward (move : Move first last) (index : Fin degree.value) :
    move.matching.forward index = move.targetIndex index := rfl

/-- An actual stationary move on the same original complete frame preserves every original sheet label.

The continued track retains the original initial box and the same power
polynomial. Finite same-box root comparison therefore agrees with the
original occurrence, and the stored target classification has its index.
-/
theorem stationary_targetIndex {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {frame : Frame nonzero degree} (atLeastTwo : 2 ≤ degree.value) (move : Move frame frame)
    (index : Fin degree.value) : move.targetIndex index = index := by
  let row := move.row index
  have sameBox : row.continued.2.initial.box = (frame.owners index).2.initial.box :=
    row.initial_eq.trans (congrArg (fun occurrence : Occurrence parameter degree => occurrence.2.initial.box)
      row.original_eq)
  have refines : row.continued.2.initial.box.Refines (frame.owners index).2.initial.box :=
    sameBox ▸ Box.refines_refl _
  have agreement := Power.Track.rootEquivalent_of_initial_refines nonzero atLeastTwo
    (frame.owners index).2 row.continued.2 refines
  exact frame.distinguish _ index (row.selected.equivalent.symm.trans agreement.symm)

/-- Continue one actual original source occurrence using the same retained target input and elimination.

Finite Rouché transport keeps the original initial box. Its target winding
track and the target frame's classification belong to that same continued
root program; the original source occurrence is stored unchanged.
-/
def ofOwner (first : Frame sourceNonzero degree) (last : Frame targetNonzero degree)
    (input : FTA.Squarefree.Input (Polynomial.Power.Gaussian.rootPolynomial target degree))
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Polynomial.Power.Gaussian.rootPolynomial target degree) degreeBound)
    (small : MoveSmall first target) (index : Fin degree.value) : MoveRow first last index :=
  let original := first.owners index
  let track := Track.Continuation.transportedTrack input elimination original.2.initial (small index)
  let continued : Occurrence target degree := ⟨original.2.initial.box, track⟩
  ⟨⟨original, rfl⟩, ⟨continued, Track.Continuation.transportedTrack_initial_box input elimination original.2.initial
    (small index)⟩, last.select continued⟩

/-- Two actual moves from the same original source commute with their retained target-frame comparison.

Their continued programs have the same retained source box at the same
target radicand. Finite same-owner comparison identifies those actual
programs, and the supplied target classification reads their original
selected indices without rebuilding either continuation.
-/
theorem targetIndex_comparison (atLeastTwo : 2 ≤ degree.value)
    {otherLast : Frame targetNonzero degree} (left : Move first last) (right : Move first otherLast)
    (comparison : Comparison last otherLast) (index : Fin degree.value) :
    comparison.target (left.targetIndex index) = right.targetIndex index := by
  let leftRow := left.row index
  let rightRow := right.row index
  have leftBox := leftRow.initial_eq.trans
    (congrArg (fun occurrence : Occurrence source degree => occurrence.2.initial.box) leftRow.original_eq)
  have rightBox := rightRow.initial_eq.trans
    (congrArg (fun occurrence : Occurrence source degree => occurrence.2.initial.box) rightRow.original_eq)
  have refines : rightRow.continued.2.initial.box.Refines leftRow.continued.2.initial.box := by
    rewrite [leftBox, rightBox]
    exact Box.refines_refl _
  let equivalent := Power.Track.rootEquivalent_of_initial_refines targetNonzero atLeastTwo
    leftRow.continued.2 rightRow.continued.2 refines
  exact otherLast.distinguish _ _ ((comparison.equivalent (left.targetIndex index)).symm.trans
    (leftRow.selected.equivalent.symm.trans (equivalent.trans rightRow.selected.equivalent)))

/-- Actual moves with the same retained source and target frames select the same original target labels. -/
theorem targetIndex_eq (atLeastTwo : 2 ≤ degree.value) (left right : Move first last)
    (index : Fin degree.value) : left.targetIndex index = right.targetIndex index := by
  let comparison := Comparison.ofFrames last last
  have fixed : comparison.target (left.targetIndex index) = left.targetIndex index :=
    (last.distinguish _ _ (comparison.equivalent (left.targetIndex index))).symm
  exact fixed.symm.trans (left.targetIndex_comparison atLeastTwo right comparison index)

/-- A stationary actual move reads the same retained classification between its original endpoint frames.

The source and target frames may have different original occurrence orders.
The stationary continuation retains the source box, so its selected target
label agrees with the supplied whole-program frame comparison.
-/
theorem stationary_targetIndex_comparison {parameter : Gaussian.Basic.Canonical} {nonzero : parameter ≠ 0}
    {first last : Frame nonzero degree} (atLeastTwo : 2 ≤ degree.value) (move : Move first last)
    (comparison : Comparison first last) (index : Fin degree.value) :
    move.targetIndex index = comparison.target index := by
  let row := move.row index
  have sameBox : row.continued.2.initial.box = (first.owners index).2.initial.box :=
    row.initial_eq.trans (congrArg (fun occurrence : Occurrence parameter degree => occurrence.2.initial.box)
      row.original_eq)
  have refines : row.continued.2.initial.box.Refines (first.owners index).2.initial.box :=
    sameBox ▸ Box.refines_refl _
  let equivalent := Power.Track.rootEquivalent_of_initial_refines nonzero atLeastTwo
    (first.owners index).2 row.continued.2 refines
  exact last.distinguish _ _
    (row.selected.equivalent.symm.trans (equivalent.symm.trans (comparison.equivalent index)))

/-- Materialize every original source owner's local continuation once with one retained target elimination.

The original source and target frames, positive box separation and proved
displacement remain attached to the result. Every stored row retains its
actual source occurrence, continued winding track and target selection.
-/
def ofFrames (atLeastTwo : 2 ≤ degree.value) (first : Frame sourceNonzero degree) (last : Frame targetNonzero degree)
    (separated : InitialSeparated first) (small : MoveSmall first target) : Move first last :=
  let input := Power.Isolation.isolationInput targetNonzero degree atLeastTwo
  let elimination := input.elimination
  let rows := Vector.DependentVector.ofFn (ofOwner first last input elimination small)
  ⟨rows, small, separated⟩

end Move

end Purelib.RootIsolation.Power.Frame
