module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Seam.Schedule
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation

/-! # Read the original outer collars and all class occurrences -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
open PhaseOrder.WindowSchedule (left right shared)

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}
  {bounds : data.RootBounds} {budget : RootStepBudget bounds}
  {start middle finish : Rational} {count : Nat}
  {source : budget.Family start count} {startFibre : RootFibre data start}
  {middleFibre : RootFibre data middle} {middleInside : interval.Contains middle}
  {finishFibre : RootFibre data finish} {finishInside : interval.Contains finish}
  {firstStep : RootFamilyStep budget source middleFibre middleInside}
  {nextStep : RootFamilyStep budget firstStep.target finishFibre finishInside}
  {firstChart : Projection.Selection (fun index : Fin count => startFibre.track (source.atIndex index).val)}
  {nextChart : Projection.Selection (fun index : Fin count => middleFibre.track (firstStep.target.atIndex index).val)}
  {firstCell : ProjectionCell firstStep firstChart} {nextCell : ProjectionCell nextStep nextChart}

variable {change : Transition firstCell nextCell} {names : change.RootNames} {collar : change.Collar}

variable {classes : PhaseOrder.Sorted (fun item : change.Occurrence names collar => item.2.2.source)
    (change.occurrences names collar)}

namespace PhaseSchedule

open Purelib.Data.List

/-- Retrieve the first class collar from the paid first boundary of the original schedule. -/
public def firstCollar? (schedule : PhaseSchedule classes)
    (gap : Fin (classes.groups.length - 1)) (initial : gap.val = 0) :
    Option (ClassCollar classes (left gap)) := by
  match (schedule.get gap).paid? with
  | none => exact none
  | some checked =>
    refine some ⟨checked.val.left, ⟨le_rfl, checked.val.interior.2.le⟩, ?_⟩
    intro index item member
    constructor
    · intro inside
      cases Nat.eq_zero_or_pos index.val with
      | inl zero => exact Fin.eq_of_val_eq (zero.trans initial.symm)
      | inr positive =>
        have later : (right gap).val ≤ index.val := by
          change gap.val + 1 ≤ _
          rw [initial]
          exact positive
        exact (checked.val.disjoint item.2.1.property inside
          (PhaseBoundary.mem_right_of_representative checked.property.2 index later member)).elim
    · intro same
      exact PhaseBoundary.mem_left_of_representative checked.property.1 index
        ((congrArg Fin.val same).le) member

/-- Retrieve the last class collar from the paid last boundary of the original schedule. -/
public def lastCollar? (schedule : PhaseSchedule classes)
    (gap : Fin (classes.groups.length - 1)) (terminal : (gap.val + 1) + 1 = classes.groups.length) :
    Option (ClassCollar classes (right gap)) := by
  match (schedule.get gap).paid? with
  | none => exact none
  | some checked =>
    refine some ⟨checked.val.right, ⟨checked.val.interior.1.le, le_rfl⟩, ?_⟩
    intro index item member
    constructor
    · intro inside
      have atMost : index.val ≤ (right gap).val := by
        have bound : index.val < (gap.val + 1) + 1 :=
          Eq.mp (congrArg (fun limit => index.val < limit) terminal.symm) index.isLt
        exact Nat.le_of_lt_succ bound
      cases Nat.lt_or_eq_of_le atMost with
      | inr same => exact Fin.eq_of_val_eq same
      | inl earlier =>
        have before : index.val ≤ (left gap).val := Nat.le_of_lt_succ earlier
        exact (checked.val.disjoint item.2.1.property
          (PhaseBoundary.mem_left_of_representative checked.property.1 index before member) inside).elim
    · intro same
      exact PhaseBoundary.mem_right_of_representative checked.property.2 index
        ((congrArg Fin.val same.symm).le) member

/-- With one original class the parent collar itself isolates that class. -/
public def onlyCollar (only : classes.groups.length = 1) (center : Fin classes.groups.length) :
    ClassCollar classes center := by
  refine ⟨collar, ⟨le_rfl, le_rfl⟩, ?_⟩
  intro index item _
  have first (position : Fin classes.groups.length) : position.val = 0 := by
    have bound : position.val < 1 := Eq.mp (congrArg (fun limit => position.val < limit) only) position.isLt
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)
  exact ⟨fun _ => Fin.eq_of_val_eq ((first index).trans (first center).symm), fun _ => item.1.property⟩


/-- The original middle or edge collar enumerates precisely that class's indexed occurrences.

The original sort permutation transfers every parent index to a retained
class entry. The child's exact affine inclusion excludes all other
crossings of the original transition. -/
public theorem ClassCollar.mem_indices_iff {center : Fin classes.groups.length}
    (child : ClassCollar classes center) {pair : Fin (count * count)} :
    pair ∈ child.block.indices ↔
      ∃ item ∈ (classes.groups.get center).members, item.1.val = pair := by
  constructor
  · intro active
    obtain ⟨crossing, found⟩ := child.block.crossing_of_mem active
    have inside := (child.block.mem_indices found).mp active
    have parent := (collar.mem_indices found).mpr
      ⟨child.contained.1.trans_lt inside.1, inside.2.trans_le child.contained.2⟩
    let read := fun item : change.Occurrence names collar => item.1.val
    have original : pair ∈ (change.occurrences names collar).map read := by
      rw [change.occurrences_indices names collar]
      exact parent
    have permuted := Permutation.map read classes.permutation
    obtain ⟨item, grouped, readback⟩ := Map.mem_map.mp ((Permutation.mem_iff permuted pair).mp original)
    obtain ⟨group, retained, member⟩ := Flatten.mem_flatMap.mp grouped
    rw [← OfFn.Basic.ofFn_getElem classes.groups] at retained
    obtain ⟨index, exactGroup⟩ := OfFn.Basic.mem_ofFn.mp retained
    have selected : item ∈ (classes.groups.get index).members := by
      change classes.groups.get index = group at exactGroup
      rw [exactGroup]
      exact member
    change item.1.val = pair at readback
    have selectedPair : item.1.val ∈ child.block.indices := readback.symm ▸ active
    have same := (child.classifies index selected).mp selectedPair
    exact ⟨item, same ▸ selected, readback⟩
  · intro ⟨item, member, readback⟩
    exact readback ▸ (child.classifies center member).mpr rfl

end PhaseSchedule

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
