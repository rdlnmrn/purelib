module

public import Purelib.Data.CCL.Name.Boxed.Apart
public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Name.Apart.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Tactic.Ring

/-! # Positive separation for a refined boxed presentation of a prepared denominator -/

public section
namespace Purelib.Data.CCL.Name.Boxed.Apart

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)

/-- Refine the original boxed name to a state with whole-ball separation from zero, using any
apart coherent channel operationally equivalent to it.

The squared-norm floor on the target channel yields a four-times-sharper `lower / 16` diagonal
budget and whole-ball floor via one quadratic triangle bound. -/
def ofApart (name : Boxed.Process.ProgressiveName) {channel : Name.Coherent.CoherentNamed}
    (apart : Name.Basic.Named.Apart channel.name)
    (agrees : Equivalence.NamedEquivalent (Boxed.Approximation.ProgressiveName.toNamed name) channel.name) :
    Σ state : name.State, Apart (name.fromState state) := by
  let lower := apart.certificate.lowerSq
  let margin := lower / 16
  have positive : 0 < margin :=
    Fraction.Order.Field.div_pos_direct apart.certificate.positive (by decide +kernel)
  let index := firstQuarterBelow 1 0 margin
  let process := Boxed.Approximation.ProgressiveName.toProcess name
  let state := Approximation.Gaussian.Process.Sampling.stateAt process name.initial index
  let compare := agrees.compare index 0 margin positive
  let witness := Approximation.Gaussian.Process.Sampling.witnessAt process name.initial compare.leftIndex
  let anchor := (Name.Sampling.approximation channel.name).sample compare.rightIndex
  have possible : (name.certificate state).Possible witness :=
    Approximation.Gaussian.Process.Sampling.witnessAt_later_possible process name.initial compare.left_ge
  have small : (name.certificate state).box.diagonalSq ≤ margin :=
    ((Approximation.Gaussian.Process.Sampling.stateAt_accurate process name.initial index).trans
      (firstQuarterBelow_accurate 1 (by decide) 0 margin positive)).le
  have budget : 4 * (4 * margin) = lower := by
    calc
      _ = margin * 16 := by ring1
      _ = lower := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  have anchorLarge : 4 * (4 * margin) ≤ Norm.Basic.normSq anchor :=
    budget.trans_le (Name.Apart.Sampling.sampled_lower channel apart compare.rightIndex)
  have close : Norm.Basic.normSq (anchor - witness) ≤ margin := by
    rw [Norm.Bounds.normSq_sub_symm anchor witness]
    exact (compare.close (Nat.le_refl _) (Nat.le_refl _)).le
  refine ⟨state, ofBoxFloor (name.fromState state) positive small ?_⟩
  intro z inside
  have step := (name.certificate state).box.normSq_sub_le_diagonalSq
    ((name.certificate state).possible_inside possible) inside
  have total : Norm.Basic.normSq (anchor - z) ≤ 4 * margin := by
    have split : anchor - z = (anchor - witness) + (witness - z) := by ring1
    rw [split]
    exact (Norm.Bounds.normSq_add_le_two (anchor - witness) (witness - z)).trans
      ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Fraction.Order.Arithmetic.add_le_add_direct close (step.trans small)) (by decide)).trans_eq (by ring1))
  exact Norm.Bounds.lower_of_close anchorLarge total

/-- Refine the original boxed name to a state with whole-ball separation from zero using a
prepared denominator. -/
def ofDivisionPrepared (name : Boxed.Process.ProgressiveName) {channel : Name.Coherent.CoherentNamed}
    (prepared : Division.Prepared channel)
    (agrees : Equivalence.NamedEquivalent (Boxed.Approximation.ProgressiveName.toNamed name) channel.name) :
    Σ state : name.State, Apart (name.fromState state) :=
  ofApart name prepared.apart (agrees.trans prepared.equivalent)

end Purelib.Data.CCL.Name.Boxed.Apart
end
