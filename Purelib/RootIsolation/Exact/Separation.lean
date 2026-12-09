module

public import Purelib.RootIsolation.Exact.Basic
public import Purelib.Geometry.Rational.Box.Separation.Certificate
public import Purelib.Data.Rat.List.Minimum
import Purelib.Data.List.OfFn.Basic

/-!
# Common positive gaps of original finite isolation owners

The original ordered track list supplies every retained box gap. Two finite
minimum folds compute one positive squared-distance floor for distinct
owners, without changing the original boxes or their bounded indices.
-/

public section

namespace Purelib.RootIsolation.Exact.Basic.Output

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Box} {count : Nat}

/-- Distinct original list indices have separated initial owner boxes with their original length bounds. -/
theorem indexedSeparated (output : Output polynomial ambient count) (first second : Fin output.tracks.length)
    (different : first ≠ second) :
    (output.tracks.get first).initial.box.Separated (output.tracks.get second).initial.box := by
  let firstIndex : Fin count := Fin.cast output.tracks_length first
  let secondIndex : Fin count := Fin.cast output.tracks_length second
  have unequal : firstIndex ≠ secondIndex := by
    intro equal
    have values : first.val = second.val := congrArg (fun index : Fin count => index.val) equal
    exact different (Fin.ext values)
  exact output.trackAt_pairwiseSeparated firstIndex secondIndex unequal

/-- The squared original owner gap for distinct indices, with a unit entry on the diagonal. -/
@[expose] def pairGap (output : Output polynomial ambient count) (first second : Fin output.tracks.length) :
    Fraction.Rational :=
  if different : first ≠ second then
    (Box.separationCertificate (output.indexedSeparated first second different)).gap ^ 2
  else 1

/-- Every entry of the original owner-gap table is strictly positive. -/
theorem pairGap_positive (output : Output polynomial ambient count) (first second : Fin output.tracks.length) :
    0 < output.pairGap first second := by
  unfold pairGap
  by_cases different : first ≠ second
  · rw [dite_eq_left different]
    exact Fraction.Order.Arithmetic.pow_pos_direct (Box.separationCertificate
      (output.indexedSeparated first second different)).positive 2
  · rw [dite_eq_right different]
    decide

/-- The capped finite minimum of one original owner's squared gaps to every retained owner. -/
@[expose] def rowGap (output : Output polynomial ambient count) (first : Fin output.tracks.length) :
    Fraction.Rational :=
  Data.Rat.List.Minimum.positiveMinimum (List.ofFn fun second => output.pairGap first second)

/-- Each retained original owner has a strictly positive common row gap. -/
theorem rowGap_positive (output : Output polynomial ambient count) (first : Fin output.tracks.length) :
    0 < output.rowGap first := by
  apply Data.Rat.List.Minimum.positiveMinimum_pos
  intro value member
  rcases Data.List.OfFn.Basic.mem_ofFn.mp member with ⟨second, rfl⟩
  exact output.pairGap_positive first second

/-- One positive squared-distance gap for all distinct original isolation owners, capped at one. -/
@[expose] def separationGap (output : Output polynomial ambient count) : Fraction.Rational :=
  min 1 (Data.Rat.List.Minimum.positiveMinimum (List.ofFn fun first => output.rowGap first))

/-- The computed common original-owner gap is strictly positive, including an empty track list. -/
theorem separationGap_positive (output : Output polynomial ambient count) : 0 < output.separationGap := by
  apply Fraction.Order.Basic.lt_min (by decide)
  apply Data.Rat.List.Minimum.positiveMinimum_pos
  intro value member
  rcases Data.List.OfFn.Basic.mem_ofFn.mp member with ⟨first, rfl⟩
  exact output.rowGap_positive first

/-- The original common owner gap is at most the retained unit cap. -/
theorem separationGap_le_one (output : Output polynomial ambient count) : output.separationGap ≤ 1 :=
  Fraction.Order.Basic.min_le_left _ _

/-- Any two points in distinct original owner boxes have squared distance at least the computed common gap. -/
theorem separationGap_lower (output : Output polynomial ambient count) (first second : Fin output.tracks.length)
    (different : first ≠ second) {firstPoint secondPoint : Gaussian.Basic.Canonical}
    (firstInside : (output.tracks.get first).initial.box.Contains firstPoint)
    (secondInside : (output.tracks.get second).initial.box.Contains secondPoint) :
    output.separationGap ≤ Gaussian.Norm.Basic.normSq (firstPoint - secondPoint) := by
  have firstMember : output.rowGap first ∈ List.ofFn (fun index => output.rowGap index) :=
    Data.List.OfFn.Basic.mem_ofFn.mpr ⟨first, rfl⟩
  have pairMember : output.pairGap first second ∈ List.ofFn (fun index => output.pairGap first index) :=
    Data.List.OfFn.Basic.mem_ofFn.mpr ⟨second, rfl⟩
  have bounded : output.separationGap ≤ output.pairGap first second :=
    ((Fraction.Order.Basic.min_le_right _ _).trans
      (Data.Rat.List.Minimum.positiveMinimum_le_of_mem firstMember)).trans
        (Data.Rat.List.Minimum.positiveMinimum_le_of_mem pairMember)
  rw [pairGap, dite_eq_left different] at bounded
  exact bounded.trans ((Box.separationCertificate
    (output.indexedSeparated first second different)).lower firstInside secondInside)

end Purelib.RootIsolation.Exact.Basic.Output
