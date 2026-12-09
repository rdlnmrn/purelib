module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Table.Request
public import Purelib.Data.Gaussian.List.Proximity

import Init.Prelude
import Purelib.Approximation.Gaussian.Enclosure.Ball.Basic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Data.Gaussian.Basic (Canonical)

open Purelib

open Purelib.Approximation.Gaussian.Name.Coherent

open Purelib.Approximation.Gaussian.Table

open Purelib.Data.Gaussian.List

open Purelib.Data.Rat

section
@[expose] public section

/-!
# Finite error transport for progressive Taylor tables

The progressive higher-jet layer emits every displayed coefficient.  This
module transports those finitely many coefficient allowances through Horner
evaluation and through an explicit finite truncation.  The bounds are coarse
recursive rational expressions; no omitted infinite tail or formal power
series is introduced.
-/

namespace Purelib.Approximation.Gaussian.Table.Reading

/-! ## Connecting shared progressive requests to the finite relation -/

/-- Read the enclosure center of a channel after the request computed from the retained finite budget list. -/
def sharedCenter (budget : List CoherentNamed) (channel
  : CoherentNamed)
    (target : Fraction.Rational) (positive : 0 < target) : Canonical :=
  let named := Request.sharedName
    budget channel target positive
  (named.process.ball named.state).center

set_option backward.match.sparseCases false in
/-- Entrywise possibility of a finite reading list after one shared table request.

Each reading belongs to its original channel's refined state, and the recursive relation requires the channel and
reading lists to have the same length. -/
def SharedReadingsPossible (budget : List
  Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed) :
    (channels : List Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed) → (readings : List
      Canonical) →
      (target : Purelib.Data.Rat.Fraction.Rational) → 0 < target → Prop
  | [], [], _target, _positive => True
  | channel :: channels, reading :: readings, target, positive =>
      let named := Purelib.Approximation.Gaussian.Table.Request.sharedName
        budget channel target positive
      named.process.Possible named.state reading ∧
        SharedReadingsPossible budget channels readings target positive
  | _, _, _target, _positive => False

/-- Read each displayed channel's enclosure center after the same retained finite-table request. -/
def sharedCenters (budget channels : List
  CoherentNamed)
    (target : Fraction.Rational) (positive : 0 < target) : List Canonical :=
  channels.map (fun channel => sharedCenter budget channel target positive)

/-- Every possible finite shared reading list is entrywise close to its corresponding cached centers within the
displayed positive target. -/
theorem sharedReadings_close : ∀ (budget channels : List
  CoherentNamed)
    (readings : List Canonical) (target : Fraction.Rational)
    (positive : 0 < target),
    SharedReadingsPossible budget channels readings target positive →
      Proximity.EntriesClose readings (sharedCenters budget channels target
        positive)
        target
  | budget, [], [], target, positive, _possible => trivial
  | budget, [], _ :: _, target, positive, possible => by
      simp only [SharedReadingsPossible] at possible
  | budget, _ :: _, [], target, positive, possible => by
      simp only [SharedReadingsPossible] at possible
  | budget, channel :: channels, reading :: readings, target, positive,
      possible => by
      rcases possible with ⟨headPossible, tailPossible⟩
      constructor
      · let named := Request.sharedName
          budget channel target positive
        exact (named.process.possible_inside headPossible).trans
          (Request.sharedName_radius_lt
            budget channel positive).le
      · exact sharedReadings_close budget channels readings target positive
          tailPossible
end Purelib.Approximation.Gaussian.Table.Reading

end

namespace Purelib.Approximation.Gaussian.Table.Request.PreparedEntry

open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Name.Coherent

/-- Transfer a comparison at any original channel state to the centre of a paid shared-table request.

Both coherence allowances and the comparison with the supplied reading must fit the same squared
budget. The proof uses the witness of the retained ball and the original state of the second reading.
-/
public theorem center_close_of_possible {channels : List CoherentNamed} {channel : CoherentNamed}
    {target budget : Fraction.Rational} {positive : 0 < target}
    (prepared : PreparedEntry channels channel target positive) (member : channel ∈ channels) (small : target ≤ budget)
    {state : channel.name.process.State} {reading output : Canonical}
    (possible : channel.name.process.Possible state reading)
    (allowance : channel.coherent.allowance state ≤ budget) (close : Norm.Basic.normSq (reading - output) ≤ budget) :
    Norm.Basic.normSq (prepared.center - output) ≤ 38 * budget := by
  let named := sharedName channels channel target positive
  let witness := (named.process.witness named.state).val
  have first : Norm.Basic.normSq (prepared.center - witness) ≤ budget := by
    rw [Norm.Bounds.normSq_sub_symm]
    have inside := named.process.possible_inside (named.process.witness named.state).property
    have cached : prepared.ball.Contains witness := prepared.ball_readback.symm ▸ inside
    exact cached.trans (prepared.accurate.le.trans small)
  have semantic := channel.coherent.possible_close (named.process.witness named.state).property possible
  have refined := (sharedName_allowance_lt channels member positive).le.trans small
  have middle : Norm.Basic.normSq (witness - reading) ≤ 4 * (budget + budget) :=
    semantic.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct refined allowance)
      (by decide))
  exact (Norm.Bounds.normSq_sub_le_weighted_sum _ _ _ _ _ _ _ first middle close).trans_eq (by ring1)

end Purelib.Approximation.Gaussian.Table.Request.PreparedEntry
