module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Reverse
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement.Selection
import Purelib.Curves.Legendre.Paths.SafePath.Connection.Split
import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Refinement.Floor
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.Norm.Successive
import Purelib.Tactic.Ring

/-! # Ordinary whole-path reversal through the original count-matched return -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_zero)
open Purelib.Algebra.Recurrence
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Curves.Legendre.Paths.SafePath.ConnectionPreparation (refinementCharge)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (zipWith_apply)
open Purelib.LinearAlgebra.Gaussian

namespace ConnectionReturnTrace

/-- An ordinary forward cache and the actual paired forward trace obey the same path-scale bound.

Each matched forward axis uses its own original reverse coarse count as
a positive additional multiplier. The common positive floor therefore
pays both original grids on every axis.
-/
theorem ordinary_forward_le {start finish : Canonical} {path : SafePath start finish}
    {matchedRefinement ordinaryRefinement floor : Nat} {positive : 0 < ordinaryRefinement}
    {initial otherInitial returned : Vec Canonical 2}
    (ordinary : path.ConnectionPreparation ordinaryRefinement positive initial)
    (matched : path.ConnectionReturnTrace matchedRefinement otherInitial returned)
    (floorPositive : 0 < floor) (ordinaryFloor : floor ≤ ordinaryRefinement)
    (matchedFloor : floor ≤ matchedRefinement)
    (bound charge : Rational) (bounded : Norm.vector initial ≤ bound)
    (incoming : Norm.vector (zipWith (· - ·) initial otherInitial) ≤ 4 * charge / (floor : Rational)) :
    Norm.vector (zipWith (· - ·) ordinary.value matched.forwardValue) ≤
      4 * ordinary.refinementScale bound charge / (floor : Rational) := by
  induction path generalizing initial otherInitial returned bound charge with
  | nil _ =>
    rw [ordinary.nil_value, ConnectionPreparation.refinementScale_nil]
    exact incoming
  | cons segment safe remaining prior =>
    let first := ordinary.head
    let reverseCoarse := Euler.intervalCount 2 safe.reverse.connectionCoefficientCeiling
      safe.reverse.connectionCoefficientCeiling_nonnegative
    have headFloor : floor ≤ reverseCoarse * matchedRefinement :=
      matchedFloor.trans (Nat.le_mul_of_pos_left _ (Euler.intervalCount_positive 2 _ _))
    let nextBound := first.amplification * bound
    let nextCharge := refinementCharge first.coarse first.amplification
      safe.connectionRefinementDefectFactor nextBound charge
    have atJunction := first.value_difference_le_atFloor matched.forward floorPositive ordinaryFloor headFloor
      bound charge bounded incoming
    have nextNorm := first.prefix_norm_le positive first.count (Nat.le_refl _)
    rw [← first.value_eq] at nextNorm
    have nextBounded := nextNorm.trans (mul_le_mul_of_nonneg_left_direct bounded first.amplification_nonnegative)
    rw [ConnectionPreparation.cons_value ordinary, ConnectionPreparation.refinementScale_cons]
    exact prior ordinary.tail matched.inner nextBound nextCharge nextBounded atJunction

/-- An ordinary reverse cache compares to the actual count-matched return in literal reversed order.

The ordinary cache is split at the original reverse path's appended head
axis. Its first piece ends at the very value entering that axis, while
the matched reversed axis consumes the original inner path's return.
-/
theorem ordinary_backward_le {start finish : Canonical} {path : SafePath start finish}
    {matchedRefinement ordinaryRefinement floor : Nat} {positive : 0 < ordinaryRefinement}
    {initial otherInitial returned : Vec Canonical 2}
    (ordinary : path.reverse.ConnectionPreparation ordinaryRefinement positive otherInitial)
    (matched : path.ConnectionReturnTrace matchedRefinement initial returned)
    (floorPositive : 0 < floor) (ordinaryFloor : floor ≤ ordinaryRefinement)
    (matchedFloor : floor ≤ matchedRefinement)
    (bound charge : Rational) (bounded : Norm.vector otherInitial ≤ bound)
    (incoming : Norm.vector (zipWith (· - ·) otherInitial matched.forwardValue) ≤ 4 * charge / (floor : Rational)) :
    Norm.vector (zipWith (· - ·) ordinary.value returned) ≤
      4 * path.reverse.connectionRefinementScale bound charge / (floor : Rational) := by
  induction path generalizing initial otherInitial returned bound charge with
  | nil point =>
    have first := ConnectionPreparation.nil_value (point := point) ordinary
    have numerator := congrArg₂ (fun first last => Norm.vector (zipWith (· - ·) first last)) first matched.nil_value
    exact numerator.trans_le (incoming.trans_eq (congrArg
      (fun scale : Rational => 4 * scale / (floor : Rational))
      (connectionRefinementScale_nil point bound charge).symm))
  | cons segment safe remaining prior =>
    let lastPath := SafePath.cons segment.reverse safe.reverse (.nil _)
    let original := ordinary.split remaining.reverse lastPath
    let entered := original.1
    let finalAxis := original.2.head
    let lastMatched := matched.backward
    let leadingBound := remaining.reverse.connectionAmplification * bound
    let leadingCharge := remaining.reverse.connectionRefinementScale bound charge
    have atJunction := prior entered matched.inner bound charge bounded incoming
    have norm := entered.value_norm_le
    rw [entered.amplification_eq] at norm
    have atJunctionNorm : Norm.vector entered.value ≤ leadingBound :=
      norm.trans (mul_le_mul_of_nonneg_left_direct bounded remaining.reverse.connectionAmplification_nonnegative)
    let forwardCoarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling
      safe.connectionCoefficientCeiling_nonnegative
    have localFloor : floor ≤ forwardCoarse * matchedRefinement :=
      matchedFloor.trans (Nat.le_mul_of_pos_left _ (Euler.intervalCount_positive 2 _ _))
    have paid := finalAxis.value_difference_le_atFloor lastMatched floorPositive ordinaryFloor localFloor
      leadingBound leadingCharge atJunctionNorm atJunction
    let charged := fun coarse : Nat =>
      let growth := Affine.iterate (fun _ => (2 : Rational)) (fun _ => 0) 1 coarse
      refinementCharge coarse growth safe.reverse.connectionRefinementDefectFactor (growth * leadingBound) leadingCharge
    have tailScale : charged finalAxis.coarse = (remaining.reverse.append lastPath).connectionRefinementScale
        bound charge :=
      (congrArg charged finalAxis.coarse_eq).trans
        ((connectionRefinementScale_append remaining.reverse lastPath bound charge).trans
          (connectionRefinementScale_single safe.reverse leadingBound leadingCharge)).symm
    have value : ordinary.value = finalAxis.value :=
      (ordinary.split_value remaining.reverse lastPath).trans
        ((ConnectionPreparation.cons_value original.2).trans (ConnectionPreparation.nil_value original.2.tail))
    have reverseEnd : lastMatched.value = returned := matched.backward_value
    change Norm.vector (zipWith (· - ·) finalAxis.value lastMatched.value) ≤
      4 * charged finalAxis.coarse / (floor : Rational) at paid
    exact (congrArg₂ (fun first last => Norm.vector (zipWith (· - ·) first last)) value reverseEnd.symm).trans_le
      (paid.trans_eq (congrArg (fun scale : Rational => 4 * scale / (floor : Rational)) tailScale))

end ConnectionReturnTrace

namespace ConnectionReturn

/-- Compare an original ordinary round trip with the actual matched return on its own retained grids.

The ordinary backward cache starts at the literal ordinary forward
endpoint. The matched backward trace starts at its own actual turn.
The entering forward difference is propagated through the original
reverse path scale before the matched reversal error is added.
-/
theorem ordinary_difference_le {start finish : Canonical} {path : SafePath start finish}
    {matchedRefinement forwardRefinement backwardRefinement floor : Nat}
    {forwardPositive : 0 < forwardRefinement} {backwardPositive : 0 < backwardRefinement}
    {initial : Vec Canonical 2} (matched : path.ConnectionReturn matchedRefinement initial)
    (forward : path.ConnectionPreparation forwardRefinement forwardPositive initial)
    (backward : path.reverse.ConnectionPreparation backwardRefinement backwardPositive forward.value)
    (floorPositive : 0 < floor) (forwardFloor : floor ≤ forwardRefinement)
    (backwardFloor : floor ≤ backwardRefinement) (matchedFloor : floor ≤ matchedRefinement)
    (bound : Rational) (bounded : Norm.vector initial ≤ bound) :
    Norm.vector (zipWith (· - ·) initial backward.value) ≤
      2 * (path.connectionReturnScale bound / (matchedRefinement : Rational) +
        4 * path.reverse.connectionRefinementScale (path.connectionAmplification * bound)
          (path.connectionRefinementScale bound 0) / (floor : Rational)) := by
  have zero : Norm.vector (zipWith (· - ·) initial initial) = 0 := by
    unfold Norm.vector
    exact (sumFin_congr (fun row =>
      (congrArg _ ((zipWith_apply _ _ _ row).trans (Basic.sub_self _))).trans Norm.Basic.normSq_zero)).trans sumFin_zero
  have first := matched.2.ordinary_forward_le forward floorPositive forwardFloor matchedFloor bound 0
    bounded (zero.trans (by simp only [Field.div_eq_mul_inv_direct]; ring1)).le
  rw [forward.refinementScale_eq_path] at first
  have norm := forward.value_norm_le
  rw [forward.amplification_eq] at norm
  have reached := norm.trans (mul_le_mul_of_nonneg_left_direct bounded path.connectionAmplification_nonnegative)
  have last := matched.2.ordinary_backward_le backward floorPositive backwardFloor matchedFloor
    (path.connectionAmplification * bound) (path.connectionRefinementScale bound 0) reached first
  have returnPaid := matched.2.difference_le (floorPositive.trans_le matchedFloor) bound bounded
  exact (Norm.vector_sub_le_via initial matched.value backward.value).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct returnPaid
      ((Norm.vector_sub_swap matched.value backward.value).trans_le last)) (by decide +kernel))

end ConnectionReturn

/-- The two independently prepared ordinary whole paths have a quantitative round-trip estimate.

The actual reference pairs its original axes at the common positive
minimum. Both ordinary executions are retained on their own refinements.
The actual backward input is the ordinary forward ending vector.
-/
theorem ordinary_return_le {start finish : Canonical} {path : SafePath start finish}
    {forwardRefinement backwardRefinement : Nat} {forwardPositive : 0 < forwardRefinement}
    {backwardPositive : 0 < backwardRefinement} {initial : Vec Canonical 2}
    (forward : path.ConnectionPreparation forwardRefinement forwardPositive initial)
    (backward : path.reverse.ConnectionPreparation backwardRefinement backwardPositive forward.value)
    (bound : Rational) (bounded : Norm.vector initial ≤ bound) :
    let floor := min forwardRefinement backwardRefinement
    Norm.vector (zipWith (· - ·) initial backward.value) ≤
      2 * (path.connectionReturnScale bound / (floor : Rational) +
        4 * path.reverse.connectionRefinementScale (path.connectionAmplification * bound)
          (path.connectionRefinementScale bound 0) / (floor : Rational)) := by
  let floor := min forwardRefinement backwardRefinement
  have positive : 0 < floor := Nat.lt_min.mpr ⟨forwardPositive, backwardPositive⟩
  let matched := path.prepareConnectionReturn floor positive initial
  exact matched.ordinary_difference_le forward backward positive (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) (Nat.le_refl _) bound bounded

/-- The bound reads the literal two independently executed whole-path factories in opposing order. -/
theorem prepareConnection_return_le {start finish : Canonical} (path : SafePath start finish)
    (forwardRefinement backwardRefinement : Nat) (forwardPositive : 0 < forwardRefinement)
    (backwardPositive : 0 < backwardRefinement) (initial : Vec Canonical 2)
    (bound : Rational) (bounded : Norm.vector initial ≤ bound) :
    let forward := path.prepareConnection forwardRefinement forwardPositive initial
    let backward := path.reverse.prepareConnection backwardRefinement backwardPositive forward.value
    let floor := min forwardRefinement backwardRefinement
    Norm.vector (zipWith (· - ·) initial backward.value) ≤
      2 * (path.connectionReturnScale bound / (floor : Rational) +
        4 * path.reverse.connectionRefinementScale (path.connectionAmplification * bound)
          (path.connectionRefinementScale bound 0) / (floor : Rational)) :=
  ordinary_return_le _ _ bound bounded

end Purelib.Curves.Legendre.Paths.SafePath

end
