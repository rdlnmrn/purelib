module

public import Purelib.RootIsolation.Track.Approximation.Coherence
public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Geometry.Rational.Box.Outside.Preparation
import Purelib.Approximation.Gaussian.Enclosure.Ball.Apart.Box
public import Purelib.Approximation.Gaussian.Name.Coherent.Based
import Purelib.RootIsolation.Track.Exclusion.Point
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Fraction.Order.Field

/-! Preparing winding-track denominators at a retained zero-separated box. -/

public section
namespace Purelib.RootIsolation.Track.Approximation.Process

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)

variable {p : CoefficientPolynomial} {ambient : Box}

/-- Keep a paid winding box, or take one original track refinement to fit the cached exclusion margin. -/
def separationState (track : WindingOneTrack p ambient) (state : (toRefiningProcess track).State)
    (margin : Fraction.Rational) (positive : 0 < margin) :
    {selected : (toRefiningProcess track).State // selected.source.box.Refines state.source.box ∧
      selected.source.box.diagonalSq ≤ margin} := by
  if small : state.source.box.diagonalSq ≤ margin then
    exact ⟨state, Box.refines_refl _, small⟩
  else
    let process := toRefiningProcess track
    let selected := process.refine state margin positive
    have nested : selected.source.box.Refines state.source.box :=
      Box.Refines.of_contains fun h => process.refine_persists state margin positive h
    exact ⟨selected, nested, (process.accurate state margin positive).le⟩

/-- An already paid gap retains the exact original winding state. -/
theorem separationState_of_paid (track : WindingOneTrack p ambient) (state : (toRefiningProcess track).State)
    (margin : Fraction.Rational) (positive : 0 < margin) (paid : state.source.box.diagonalSq ≤ margin) :
    (separationState track state margin positive).val = state := by
  unfold separationState
  dsimp only
  rw [dite_eq_left paid]

/-- Prepare division directly on a retained winding-track box with a cached exclusion of zero.

Later requests use the original track process based at the selected state. Every descendant ball
inherits the same strictly positive squared norm floor from the separated box. -/
def prepareWithFloor (track : WindingOneTrack p ambient) (input : FTA.Squarefree.Input p)
    (state : (toRefiningProcess track).State) (floor : Fraction.Rational) (positive : 0 < floor)
    (lower : ∀ {z}, state.source.box.Contains z → floor ≤ Purelib.Data.Gaussian.Norm.Basic.normSq z) :
    Division.Prepared (refiningName track input) := by
  let name := refiningName track input
  let margin := floor / 4
  have pos : 0 < margin := Fraction.Order.Field.div_pos_direct positive (by decide)
  let selected := separationState track state margin pos
  refine ⟨name.based selected.val, ⟨⟨margin, pos, ?_⟩⟩, name.basedEquivalent selected.val⟩
  intro child z inside
  have deep : child.source.source.box.Refines selected.val.source.box :=
    Box.Refines.of_contains fun contains => child.persists contains
  exact (Enclosure.Ball.Apart.ofBoxFloor (deep.trans selected.property.1) pos
    ((Purelib.Geometry.Rational.Box.diagonalSq_le_of_refines deep).trans selected.property.2) (by
      intro value member
      exact (mul_comm _ _).trans_le ((Fraction.Field.div_mul_cancel_of_ne floor 4 (by decide)).trans_le
        (lower member)))).lower inside

/-- The prepared denominator uses exactly the retained state chosen by the diagonal comparison. -/
theorem prepareWithFloor_denominator (track : WindingOneTrack p ambient) (input : FTA.Squarefree.Input p)
    (state : (toRefiningProcess track).State) (floor : Fraction.Rational) (positive : 0 < floor)
    (lower : ∀ {z}, state.source.box.Contains z → floor ≤ Purelib.Data.Gaussian.Norm.Basic.normSq z) :
    (prepareWithFloor track input state floor positive lower).denominator = (refiningName track input).based
      (separationState track state (floor / 4) (Fraction.Order.Field.div_pos_direct positive (by decide))).val := by
  unfold prepareWithFloor
  rfl

/-- Convert an original cached side and its squared coordinate margin directly into track denominator preparation. -/
def prepareSeparated (track : WindingOneTrack p ambient) (input : FTA.Squarefree.Input p)
    (state : (toRefiningProcess track).State) (gap : Box.OutsideSide.Prepared state.source.box 0) :
    Division.Prepared (refiningName track input) :=
  prepareWithFloor track input state gap.margin gap.positive fun inside => by
    simpa only [Purelib.Data.Gaussian.Basic.sub_zero] using gap.lower inside

/-- Prepare a denominator from any retained winding state when zero is a polynomial nonroot.
A box containing zero takes one point-exclusion refinement of that very state before using its side margin. -/
def prepareNonroot (track : WindingOneTrack p ambient) (input : FTA.Squarefree.Input p)
    (state : (toRefiningProcess track).State) (nonroot : p.eval 0 ≠ 0) :
    Division.Prepared (refiningName track input) :=
  match Box.inspectPoint state.source.box 0 with
  | .apart gap => prepareSeparated track input state gap
  | .inconclusive _ =>
    let child := Track.Exclusion.Point.refinePastPoint track state.source 0 nonroot
    have nested := Track.Exclusion.Point.refinePastPoint_refines track state.source 0 nonroot
    let next : (toRefiningProcess track).State := ⟨child, fun h => state.persists (nested.contains h)⟩
    have outside := Track.Exclusion.Point.refinePastPoint_excludes ((by decide : 0 < 2).trans_le input.degreeAtLeastTwo)
      track state.source 0 nonroot
    prepareSeparated track input next (Box.OutsideSide.prepare (Box.outsideSide outside))

/-- A side margin on the saved box is used directly, with the same denominator as explicit side preparation. -/
theorem prepareNonroot_of_apart (track : WindingOneTrack p ambient) (input : FTA.Squarefree.Input p)
    (state : (toRefiningProcess track).State) (nonroot : p.eval 0 ≠ 0)
    (gap : Box.OutsideSide.Prepared state.source.box 0)
    (found : Box.inspectPoint state.source.box 0 = .apart gap) :
    prepareNonroot track input state nonroot = prepareSeparated track input state gap := by
  unfold prepareNonroot
  rw [found]

end Purelib.RootIsolation.Track.Approximation.Process
