module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection
public import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Refinement
import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Reverse
import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Refinement.Multiple
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.Norm.Successive
import Purelib.Tactic.Ring

/-! # Integer-refined grid comparison on a finite safe Legendre path

Both executions retain their original axis endpoints. The tail propagates
the actual head discrepancies with finite initial-value stability.
-/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.ConnectionPreparation

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_zero)
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (vector_ext zipWith_apply)
open Purelib.LinearAlgebra.Gaussian

/-- The original single-axis update of an ordered path refinement charge.

The caller supplies the same axis coarse selection, growth and defect
factor and the running quadrance bound already propagated to its end.
-/
@[expose] def refinementCharge (coarse : Nat) (growth defect nextBound charge : Rational) : Rational :=
  2 * (growth * charge + Euler.endpointScale coarse (defect * nextBound))

/-- A nonnegative incoming charge and propagated bound give a nonnegative updated charge. -/
theorem refinementCharge_nonnegative (coarse : Nat) {growth defect nextBound charge : Rational}
    (growthNonnegative : 0 ≤ growth) (defectNonnegative : 0 ≤ defect)
    (boundNonnegative : 0 ≤ nextBound) (chargeNonnegative : 0 ≤ charge) :
    0 ≤ refinementCharge coarse growth defect nextBound charge :=
  mul_nonneg_direct (by decide +kernel) (add_le_add_direct
    (mul_nonneg_direct growthNonnegative chargeNonnegative)
    (Euler.endpointScale_nonnegative coarse _ (mul_nonneg_direct defectNonnegative boundNonnegative)))

/-- Propagate the running refinement charge through the original ordered path.

The retained coarse count pays the next initial quadrance ceiling, the local
finer-grid defect and the amplification of the incoming charge. A single
pass forwards those two bounds through all original axes.
-/
def refinementScale {refinement : Nat} {positive : 0 < refinement} :
    {start finish : Canonical} → {path : SafePath start finish} → {initial : Vec Canonical 2} →
    path.ConnectionPreparation refinement positive initial → Rational → Rational → Rational
  | _, _, .nil _, _, _, _, charge => charge
  | _, _, .cons _ safe rest, _, prepared, bound, charge =>
    let nextBound := prepared.head.amplification * bound
    let nextCharge := refinementCharge prepared.head.coarse prepared.head.amplification
      safe.connectionRefinementDefectFactor nextBound charge
    refinementScale (path := rest) prepared.tail nextBound nextCharge

/-- The empty preparation pays exactly its incoming refinement charge. -/
theorem refinementScale_nil {point : Canonical} {refinement : Nat} {positive : 0 < refinement}
    {initial : Vec Canonical 2} (prepared : (SafePath.nil point).ConnectionPreparation refinement positive initial)
    (bound charge : Rational) : prepared.refinementScale bound charge = charge := (rfl)

/-- The first actual coarse grid determines the next bound and charge on the original tail. -/
theorem refinementScale_cons {start middle finish : Canonical} {segment : AxisSegment start middle}
    {safe : segment.Safe} {remaining : SafePath middle finish} {refinement : Nat} {positive : 0 < refinement}
    {initial : Vec Canonical 2}
    (prepared : (SafePath.cons segment safe remaining).ConnectionPreparation refinement positive initial)
    (bound charge : Rational) :
    let nextBound := prepared.head.amplification * bound
    let localScale := Euler.endpointScale prepared.head.coarse (safe.connectionRefinementDefectFactor * nextBound)
    prepared.refinementScale bound charge =
      prepared.tail.refinementScale nextBound (2 * (prepared.head.amplification * charge + localScale)) := (rfl)

/-- Two original axes read the existing refinement charge at their exact ordered coarse selections. -/
theorem refinementScale_two {start middle finish : Canonical} {first : AxisSegment start middle}
    {last : AxisSegment middle finish} {firstSafe : first.Safe} {lastSafe : last.Safe}
    {refinement : Nat} {positive : 0 < refinement} {initial : Vec Canonical 2}
    (prepared : (SafePath.cons first firstSafe
      (SafePath.cons last lastSafe (SafePath.nil finish))).ConnectionPreparation refinement positive initial)
    (bound charge : Rational) :
    let firstBound := prepared.head.amplification * bound
    let lastBound := prepared.tail.head.amplification * firstBound
    let firstCharge := refinementCharge prepared.head.coarse prepared.head.amplification
      firstSafe.connectionRefinementDefectFactor firstBound charge
    prepared.refinementScale bound charge = refinementCharge prepared.tail.head.coarse prepared.tail.head.amplification
      lastSafe.connectionRefinementDefectFactor lastBound firstCharge := (rfl)

/-- The running charge uses only the original coarse selections of the ordered path.

Changing the initial cache or fine refinement preserves every coarse count.
For the same incoming bounds, both executions therefore give the same final
charge.
-/
theorem refinementScale_eq {start finish : Canonical} {path : SafePath start finish}
    {refinement otherRefinement : Nat} {positive : 0 < refinement} {otherPositive : 0 < otherRefinement}
    {initial otherInitial : Vec Canonical 2} (prepared : path.ConnectionPreparation refinement positive initial)
    (other : path.ConnectionPreparation otherRefinement otherPositive otherInitial)
    (bound charge : Rational) :
    prepared.refinementScale bound charge = other.refinementScale bound charge := by
  induction path generalizing initial otherInitial bound charge with
  | nil _ => rfl
  | cons segment safe remaining prior =>
    have sameCount : prepared.head.coarse = other.head.coarse :=
      prepared.head.coarse_eq.trans other.head.coarse_eq.symm
    have sameGrowth : prepared.head.amplification = other.head.amplification := by
      unfold Safe.ConnectionPreparation.amplification
      rw [sameCount]
    change prepared.tail.refinementScale (prepared.head.amplification * bound)
      (2 * (prepared.head.amplification * charge + Euler.endpointScale prepared.head.coarse
        (safe.connectionRefinementDefectFactor * (prepared.head.amplification * bound)))) =
      other.tail.refinementScale (other.head.amplification * bound)
        (2 * (other.head.amplification * charge + Euler.endpointScale other.head.coarse
          (safe.connectionRefinementDefectFactor * (other.head.amplification * bound))))
    rw [sameGrowth, sameCount]
    exact prior prepared.tail other.tail _ _

/-- Compare the original endpoints on an arbitrary positive integer refinement of the same ordered path.

The two initial vectors and both actual caches are retained. The theorem
propagates their initial discrepancy as an incoming charge at the given
refinement and adds the local finer-grid defects in path order.
-/
theorem multiple_value_le_of_initialBound {start finish : Canonical} {path : SafePath start finish}
    {refinement : Nat} {positive : 0 < refinement} {pieces : Nat} (piecesPositive : 0 < pieces)
    {finePositive : 0 < refinement * pieces}
    {initial otherInitial : Vec Canonical 2} (prepared : path.ConnectionPreparation refinement positive initial)
    (fine : path.ConnectionPreparation (refinement * pieces) finePositive otherInitial)
    (initialBound initialCharge : Rational) (bounded : Norm.vector initial ≤ initialBound)
    (paid : Norm.vector (zipWith (fun first last => first - last) otherInitial initial) ≤
      initialCharge / (refinement : Rational)) :
    Norm.vector (zipWith (fun first last => first - last) fine.value prepared.value) ≤
      prepared.refinementScale initialBound initialCharge / (refinement : Rational) := by
  induction path generalizing initial otherInitial initialBound initialCharge with
  | nil _ =>
    rw [nil_value prepared, nil_value fine]
    exact paid
  | cons segment safe remaining prior =>
    let comparison := safe.prepareConnection (refinement * pieces) finePositive initial
    let nextBound := prepared.head.amplification * initialBound
    let localScale := Euler.endpointScale prepared.head.coarse (safe.connectionRefinementDefectFactor * nextBound)
    have sameCoarse : fine.head.coarse = prepared.head.coarse :=
      fine.head.coarse_eq.trans prepared.head.coarse_eq.symm
    have sameGrowth : fine.head.amplification = prepared.head.amplification := by
      unfold Safe.ConnectionPreparation.amplification
      rw [sameCoarse]
    have stable := fine.head.difference_le_amplification finePositive comparison
    rw [sameGrowth] at stable
    have afterHead := prepared.head.prefix_norm_le positive prepared.head.count (Nat.le_refl _)
    rw [← prepared.head.value_eq] at afterHead
    have afterHeadBound : Norm.vector prepared.head.value ≤ nextBound :=
      afterHead.trans (mul_le_mul_of_nonneg_left_direct bounded prepared.head.amplification_nonnegative)
    have localPaid := prepared.head.multiple_value_le positive pieces piecesPositive comparison
    have factor_le : prepared.head.refinementFactor ≤ safe.connectionRefinementDefectFactor * nextBound :=
      mul_le_mul_of_nonneg_left_direct
        (mul_le_mul_of_nonneg_left_direct bounded prepared.head.amplification_nonnegative)
        safe.connectionRefinementDefectFactor_nonnegative
    have localBound : Norm.vector (zipWith (fun first last => first - last) comparison.value prepared.head.value) ≤
        localScale / (refinement : Rational) := by
      refine localPaid.trans ?_
      unfold Euler.endpointScale localScale
      rw [Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct]
      exact mul_le_mul_of_nonneg_right_direct
        (mul_le_mul_of_nonneg_left_direct factor_le
          (mul_nonneg_direct (by decide +kernel) (Euler.doublingResponse_nonnegative _)))
        (Order.Field.inv_pos_direct (Cast.Order.natCast_pos_direct positive)).le
    let inputChange := zipWith (fun first last => first - last) fine.head.value comparison.value
    let gridChange := zipWith (fun first last => first - last) comparison.value prepared.head.value
    have separated : zipWith (fun first last => first - last) fine.head.value prepared.head.value =
        zipWith (fun first last => first + last) inputChange gridChange := by
      apply vector_ext
      intro row
      simp only [inputChange, gridChange, zipWith_apply]
      ring1
    have joined := Norm.vector_add_le_parameter 1 (by decide +kernel) inputChange gridChange
    rw [show (1 : Rational) + 1 = 2 by decide +kernel, show (2 : Rational) / 1 = 2 by decide +kernel] at joined
    let nextCharge := 2 * (prepared.head.amplification * initialCharge + localScale)
    have inputPaid := stable.trans (mul_le_mul_of_nonneg_left_direct paid prepared.head.amplification_nonnegative)
    have atJunction : Norm.vector (zipWith (fun first last => first - last) fine.head.value prepared.head.value) ≤
        nextCharge / (refinement : Rational) := by
      rw [separated]
      refine joined.trans ((add_le_add_direct (mul_le_mul_of_nonneg_left_direct inputPaid (by decide +kernel))
        (mul_le_mul_of_nonneg_left_direct localBound (by decide +kernel))).trans_eq ?_)
      simp only [nextCharge, Field.div_eq_mul_inv_direct]
      ring1
    exact prior prepared.tail fine.tail nextBound nextCharge afterHeadBound atJunction

/-- The actual integer-refined path endpoint error decays from a common initial vector. -/
theorem multiple_value_le {start finish : Canonical} {path : SafePath start finish}
    {refinement : Nat} {positive : 0 < refinement} {pieces : Nat} (piecesPositive : 0 < pieces)
    {finePositive : 0 < refinement * pieces}
    {initial : Vec Canonical 2} (prepared : path.ConnectionPreparation refinement positive initial)
    (fine : path.ConnectionPreparation (refinement * pieces) finePositive initial) :
    Norm.vector (zipWith (fun first last => first - last) fine.value prepared.value) ≤
      prepared.refinementScale (Norm.vector initial) 0 / (refinement : Rational) := by
  have zero : Norm.vector (zipWith (fun first last => first - last) initial initial) = 0 := by
    unfold Norm.vector
    exact (sumFin_congr (fun row =>
      (congrArg Norm.Basic.normSq ((zipWith_apply _ _ _ row).trans (Basic.sub_self _))).trans
        Norm.Basic.normSq_zero)).trans sumFin_zero
  exact prepared.multiple_value_le_of_initialBound piecesPositive fine _ _ (Order.Basic.le_refl _)
    (zero.trans (Field.zero_div_direct _).symm).le

/-- Compare the original endpoints on doubled grids with a bounded initial discrepancy. -/
theorem double_value_le_of_initialBound {start finish : Canonical} {path : SafePath start finish}
    {refinement : Nat} {positive : 0 < refinement} {finePositive : 0 < refinement * 2}
    {initial otherInitial : Vec Canonical 2} (prepared : path.ConnectionPreparation refinement positive initial)
    (fine : path.ConnectionPreparation (refinement * 2) finePositive otherInitial)
    (initialBound initialCharge : Rational) (bounded : Norm.vector initial ≤ initialBound)
    (paid : Norm.vector (zipWith (fun first last => first - last) otherInitial initial) ≤
      initialCharge / (refinement : Rational)) :
    Norm.vector (zipWith (fun first last => first - last) fine.value prepared.value) ≤
      prepared.refinementScale initialBound initialCharge / (refinement : Rational) :=
  prepared.multiple_value_le_of_initialBound (by decide +kernel : 0 < (2 : Nat)) fine initialBound initialCharge
    bounded paid

/-- The actual doubled-grid path endpoint error decays from a common initial vector. -/
theorem double_value_le {start finish : Canonical} {path : SafePath start finish}
    {refinement : Nat} {positive : 0 < refinement} {finePositive : 0 < refinement * 2}
    {initial : Vec Canonical 2} (prepared : path.ConnectionPreparation refinement positive initial)
    (fine : path.ConnectionPreparation (refinement * 2) finePositive initial) :
    Norm.vector (zipWith (fun first last => first - last) fine.value prepared.value) ≤
      prepared.refinementScale (Norm.vector initial) 0 / (refinement : Rational) :=
  prepared.multiple_value_le (by decide +kernel : 0 < (2 : Nat)) fine

/-- Integer refinement depends only on the retained finer index, up to exact arithmetic equality. -/
private theorem multiple_value_le_of_eq {start finish : Canonical} {path : SafePath start finish}
    {refinement finer : Nat} {positive : 0 < refinement} {finerPositive : 0 < finer}
    {pieces : Nat} (piecesPositive : 0 < pieces) {initial : Vec Canonical 2}
    (prepared : path.ConnectionPreparation refinement positive initial)
    (fine : path.ConnectionPreparation finer finerPositive initial) (index : finer = refinement * pieces) :
    Norm.vector (zipWith (fun first last => first - last) fine.value prepared.value) ≤
      prepared.refinementScale (Norm.vector initial) 0 / (refinement : Rational) := by
  cases index
  exact prepared.multiple_value_le piecesPositive fine

/-- Independently chosen positive refinements of one safe path agree to a shared inverse-grid charge.

A single original preparation on the product refinement is common to both
actual endpoint caches. The fixed path scale reads the same coarse
selectors and the supplied initial vector. The two given preparations
can use any positive refinement, with no dyadic relation.
-/
theorem value_difference_le {start finish : Canonical} {path : SafePath start finish}
    {refinement otherRefinement : Nat} {positive : 0 < refinement} {otherPositive : 0 < otherRefinement}
    {initial : Vec Canonical 2} (prepared : path.ConnectionPreparation refinement positive initial)
    (other : path.ConnectionPreparation otherRefinement otherPositive initial) :
    Norm.vector (zipWith (· - ·) prepared.value other.value) ≤
      2 * (prepared.refinementScale (Norm.vector initial) 0 / (refinement : Rational) +
        prepared.refinementScale (Norm.vector initial) 0 / (otherRefinement : Rational)) := by
  let common := path.prepareConnection (refinement * otherRefinement) (Nat.mul_pos positive otherPositive) initial
  let firstDifference := zipWith (· - ·) prepared.value common.value
  let lastDifference := zipWith (· - ·) common.value other.value
  have firstPaid := (Norm.vector_sub_swap prepared.value common.value).trans_le
    (prepared.multiple_value_le otherPositive common)
  have lastPaid := other.multiple_value_le_of_eq positive common (Nat.mul_comm refinement otherRefinement)
  rw [other.refinementScale_eq prepared _ _] at lastPaid
  have split : Norm.vector (zipWith (· - ·) prepared.value other.value) =
      Norm.vector (zipWith (· + ·) firstDifference lastDifference) := by
    apply Norm.vector_congr
    intro row
    simp only [firstDifference, lastDifference, zipWith_apply]
    ring1
  have combined := Norm.vector_add_le_parameter 1 (by decide +kernel) firstDifference lastDifference
  rw [show (1 : Rational) + 1 = 2 by decide +kernel, show (2 : Rational) / 1 = 2 by decide +kernel] at combined
  exact split.trans_le (combined.trans ((add_le_add_direct
    (mul_le_mul_of_nonneg_left_direct firstPaid (by decide +kernel))
    (mul_le_mul_of_nonneg_left_direct lastPaid (by decide +kernel))).trans_eq (by ring1)))

end Purelib.Curves.Legendre.Paths.SafePath.ConnectionPreparation

end
