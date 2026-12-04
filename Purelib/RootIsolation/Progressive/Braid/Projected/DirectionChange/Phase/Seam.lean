module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.Sort
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.Map
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Rational cuts between successive classes of original phases -/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder

open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

universe u
variable {Item : Type u} {source : Item → GeometricApproximation}

set_option genInjectivity false in
/-- Two original classes have rational bounds separated at every later sample stage.

The bounds come from the original signed comparison and the actual named equality
for every class entry. Each side bounds all the original occurrences in its class. -/
public structure Seam (left right : Group source) where
  /-- A common stage paying both bounds and all the original named comparisons. -/
  stage : Nat
  /-- Rational upper bound for every occurrence in the left class. -/
  leftUpper : Rational
  /-- Rational lower bound for every occurrence in the right class. -/
  rightLower : Rational
  /-- The two bounds leave a nonempty rational interval. -/
  apart : leftUpper < rightLower
  /-- Every later sample of an original left occurrence lies below its bound. -/
  leftPaid : ∀ {item : Item}, item ∈ left.members → ∀ {index}, stage ≤ index →
    ((source item).sample index).re < leftUpper
  /-- Every later sample of an original right occurrence lies above its bound. -/
  rightPaid : ∀ {item : Item}, item ∈ right.members → ∀ {index}, stage ≤ index →
    rightLower < ((source item).sample index).re

namespace Group

/-- The exact occurrence and original named equality stored at a class entry. -/
private abbrev Entry (group : Group source) :=
  (item : Item) × NamedEquivalent (source item).toApproximation.toNamed
    (source group.representative).toApproximation.toNamed

/-- A bounded comparison of an original class entry and its retained representative. -/
private def comparison (group : Group source) (entry : group.Entry) (stage : Nat)
    (sqMargin : Rational) (positive : 0 < sqMargin) :=
  let equivalent := (Equivalent.toNamed_sampling (source entry.1).toApproximation).symm.trans
    (Equivalent.trans entry.2 (Equivalent.toNamed_sampling (source group.representative).toApproximation))
  equivalent.compare stage stage sqMargin positive

/-- The stage paying both sample indices of the retained member comparison. -/
private def comparisonStage (group : Group source) (entry : group.Entry) (stage : Nat)
    (sqMargin : Rational) (positive : 0 < sqMargin) : Nat :=
  let result := group.comparison entry stage sqMargin positive
  max result.leftIndex result.rightIndex

/-- Each original entry stage is bounded by the maximum found in the finite list. -/
private theorem stage_le_fold {EntryData : Type u} (needed : EntryData → Nat) {entry : EntryData}
    {entries : List EntryData} (base : Nat) (found : entry ∈ entries) :
    needed entry ≤ entries.foldr (fun current tailStage => max (needed current) tailStage) base := by
  induction found with
  | head tail => exact Data.Nat.Order.le_max_left _ _
  | tail head _ previous => exact previous.trans (Data.Nat.Order.le_max_right (needed head) _)

/-- Read both late-stage representative-relative real bounds for an exact member. -/
private theorem bounds (group : Group source) {item : Item} (member : item ∈ group.members)
    {stage : Nat} {margin : Rational} (positive : 0 < margin) (sqPositive : 0 < margin ^ 2)
    {floor : Nat} (computed : group.entries.foldr
      (fun entry tailStage => max (group.comparisonStage entry stage (margin ^ 2) sqPositive) tailStage) stage ≤ floor)
    {index : Nat} (later : floor ≤ index) :
    ((source group.representative).sample floor).re - margin < ((source item).sample index).re ∧
      ((source item).sample index).re < ((source group.representative).sample floor).re + margin := by
  obtain ⟨entry, found, same⟩ := Map.mem_map.mp member
  rw [← same]
  let checked := group.comparison entry stage (margin ^ 2) sqPositive
  have common := (stage_le_fold (group.comparisonStage · stage (margin ^ 2) sqPositive) stage found).trans computed
  have left := (Data.Nat.Order.le_max_left checked.leftIndex checked.rightIndex).trans common |>.trans later
  have right := (Data.Nat.Order.le_max_right checked.leftIndex checked.rightIndex).trans common
  have close := checked.close left right
  constructor
  · apply Arithmetic.lt_of_not_ge_direct
    intro bad
    have apart := Arithmetic.add_le_add_right_direct bad (-((source entry.1).sample index).re)
    have sameLeft : ((source entry.1).sample index).re + -((source entry.1).sample index).re = 0 := by ring1
    have sameRight : ((source group.representative).sample floor).re - margin +
        -((source entry.1).sample index).re =
        ((source group.representative).sample floor).re - ((source entry.1).sample index).re - margin := by ring1
    rw [sameLeft, sameRight] at apart
    have gap := Arithmetic.le_of_sub_nonneg_direct apart
    exact close.2 (Norm.Bounds.sq_le_normSq_sub_of_real_reverse positive.le gap)
  · apply Arithmetic.lt_of_not_ge_direct
    intro bad
    have apart := Arithmetic.add_le_add_right_direct bad (-((source group.representative).sample floor).re)
    have sameLeft : ((source group.representative).sample floor).re + margin +
        -((source group.representative).sample floor).re = margin := by ring1
    have sameRight : ((source entry.1).sample index).re + -((source group.representative).sample floor).re =
        ((source entry.1).sample index).re - ((source group.representative).sample floor).re := by ring1
    rw [sameLeft, sameRight] at apart
    exact close.2 (Norm.Bounds.sq_le_normSq_sub_of_real_forward positive.le apart)

end Group

/-- Pay disjoint bounds for the two original simultaneous classes.

One quarter of the retained representative gap pays each side's member comparisons.
Both sets of bounds use the same actual representative sampling stage. -/
public def Seam.prepare (left right : Group source)
    (ordered : Earlier (source left.representative) (source right.representative)) : Seam left right := by
  let quarter : Rational := 1 / 4
  let margin := quarter * ordered.gap
  have quarterPositive : 0 < quarter := by decide +kernel
  have positive : 0 < margin := Arithmetic.mul_pos_direct quarterPositive ordered.positive
  have sqPositive : 0 < margin ^ 2 := (Arithmetic.mul_pos_direct positive positive).trans_eq (by ring1)
  let leftStage := left.entries.foldr
    (fun entry tailStage => max (left.comparisonStage entry ordered.stage (margin ^ 2) sqPositive) tailStage)
    ordered.stage
  let rightStage := right.entries.foldr
    (fun entry tailStage => max (right.comparisonStage entry ordered.stage (margin ^ 2) sqPositive) tailStage)
    ordered.stage
  let stage := max ordered.stage (max leftStage rightStage)
  let a := ((source left.representative).sample stage).re
  let b := ((source right.representative).sample stage).re
  have leftPaid := (Data.Nat.Order.le_max_left leftStage rightStage).trans
    (Data.Nat.Order.le_max_right ordered.stage (max leftStage rightStage))
  have rightPaid := (Data.Nat.Order.le_max_right leftStage rightStage).trans
    (Data.Nat.Order.le_max_right ordered.stage (max leftStage rightStage))
  refine ⟨stage, a + margin, b - margin, ?_, ?_, ?_⟩
  · have marginLess : margin + margin < ordered.gap := by
      have small : quarter + quarter < 1 := by decide +kernel
      have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct small ordered.positive
      have leftSide : (quarter + quarter) * ordered.gap = margin + margin := by
        unfold margin
        ring1
      have rightSide : 1 * ordered.gap = ordered.gap := by ring1
      rw [leftSide, rightSide] at scaled
      exact scaled
    have gap := marginLess.trans_le
      (ordered.lower (Data.Nat.Order.le_max_left ordered.stage (max leftStage rightStage)))
    have residual := Arithmetic.sub_pos_direct gap
    apply Arithmetic.lt_of_sub_pos_direct
    exact residual.trans_eq (by change b - a - (margin + margin) = _; ring1)
  · intro item found index later
    exact (left.bounds found positive sqPositive leftPaid later).2
  · intro item found index later
    exact (right.bounds found positive sqPositive rightPaid later).1

/-- Cuts of adjacent seams are strictly ordered on the same exact middle class.

A common later sample of its original representative is strictly between
the two cuts, even when the separate seams paid different stages. -/
public theorem Seam.cut_lt_cut {left middle right : Group source}
    (first : Seam left middle) (last : Seam middle right) {firstCut lastCut : Rational}
    (firstPaid : firstCut < first.rightLower) (lastPaid : last.leftUpper < lastCut) : firstCut < lastCut :=
  let stage := max first.stage last.stage
  let afterFirst : first.stage ≤ stage := Data.Nat.Order.le_max_left first.stage last.stage
  let afterLast : last.stage ≤ stage := Data.Nat.Order.le_max_right first.stage last.stage
  (firstPaid.trans (first.rightPaid middle.present afterFirst)).trans
    ((last.leftPaid middle.present afterLast).trans lastPaid)

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder
