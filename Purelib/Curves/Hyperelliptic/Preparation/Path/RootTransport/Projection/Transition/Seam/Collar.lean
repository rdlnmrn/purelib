module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Seam

/-! # Original collars between consecutive paid phase cuts -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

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

namespace PhaseBoundary

variable {classes : PhaseOrder.Sorted (fun item : change.Occurrence names collar => item.2.2.source)
    (change.occurrences names collar)}
  {left center right : Fin classes.groups.length} {before after : collar.Split}

/-- The shared original crossing is strictly between both normalized cuts. -/
public theorem representative_cuts_ordered
    (firstCenter : (classes.groups.get center).representative.1.val ∈ before.right.indices)
    (lastCenter : (classes.groups.get center).representative.1.val ∈ after.left.indices) :
    before.cut < after.cut :=
  before.lt_of_common after (classes.groups.get center).representative.2.1.property firstCenter lastCenter

/-- The collar between two paid representations keeps the same original transition.

The shared representative's original crossing window orders the cuts even
if a canonical midpoint was selected outside the narrower named gap. -/
@[expose] public def middleCollarOfRepresentatives
    (firstCenter : (classes.groups.get center).representative.1.val ∈ before.right.indices)
    (lastCenter : (classes.groups.get center).representative.1.val ∈ after.left.indices) : change.Collar :=
  before.between after (representative_cuts_ordered firstCenter lastCenter)

/-- A collar between two paid representatives retains exactly its original middle class.

Both splits keep their original row-major event identities. The outer
representatives certify exclusion of every earlier and later class. -/
public theorem mem_middle_of_representatives
    (firstAdjacent : center.val = left.val + 1) (lastAdjacent : right.val = center.val + 1)
    (firstLeft : (classes.groups.get left).representative.1.val ∈ before.left.indices)
    (firstCenter : (classes.groups.get center).representative.1.val ∈ before.right.indices)
    (lastCenter : (classes.groups.get center).representative.1.val ∈ after.left.indices)
    (lastRight : (classes.groups.get right).representative.1.val ∈ after.right.indices)
    (index : Fin classes.groups.length) {item : change.Occurrence names collar}
    (member : item ∈ (classes.groups.get index).members) :
    item.1.val ∈ (middleCollarOfRepresentatives firstCenter lastCenter).indices ↔ index = center := by
  have sides := before.mem_between after (representative_cuts_ordered firstCenter lastCenter) item.2.1.property
  constructor
  · intro included
    have both := sides.mp included
    rcases Nat.lt_or_ge index.val center.val with earlier | fromCenter
    · have beforeLeft : index.val ≤ left.val := by
        rw [firstAdjacent] at earlier
        exact Nat.le_of_lt_succ earlier
      exact (before.disjoint item.2.1.property
        (mem_left_of_representative firstLeft index beforeLeft member) both.1).elim
    · rcases Nat.lt_or_eq_of_le fromCenter with later | same
      · have afterRight : right.val ≤ index.val := by
          rw [lastAdjacent]
          exact later
        exact (after.disjoint item.2.1.property both.2
          (mem_right_of_representative lastRight index afterRight member)).elim
      · exact (Fin.eq_of_val_eq same).symm
  · intro same
    have firstRight : center.val ≤ index.val := same ▸ Nat.le_refl center.val
    have lastLeft : index.val ≤ center.val := same ▸ Nat.le_refl center.val
    exact sides.mpr ⟨mem_right_of_representative firstCenter index firstRight member,
      mem_left_of_representative lastCenter index lastLeft member⟩

variable (first : PhaseBoundary classes left center) (last : PhaseBoundary classes center right)

/-- Consecutive paid cuts read the same middle representative and are strictly ordered. -/
public theorem cuts_ordered
    (firstPaid : first.named.leftUpper < before.cut ∧ before.cut < first.named.rightLower)
    (lastPaid : last.named.leftUpper < after.cut ∧ after.cut < last.named.rightLower) :
    before.cut < after.cut :=
  first.named.cut_lt_cut last.named firstPaid.2 lastPaid.1

/-- The collar between consecutive paid cuts belongs to the same original affine transition. -/
@[expose] public def middleCollar
    (firstPaid : first.named.leftUpper < before.cut ∧ before.cut < first.named.rightLower)
    (lastPaid : last.named.leftUpper < after.cut ∧ after.cut < last.named.rightLower) : change.Collar :=
  before.between after (first.cuts_ordered last firstPaid lastPaid)

/-- The middle collar keeps an original occurrence precisely when it belongs to the middle class.

No crossing is reclassified. An original crossing of any indexed class is
tested by its exact original occurrence and the same two quiet cut orders. -/
public theorem mem_middle
    (firstPaid : first.named.leftUpper < before.cut ∧ before.cut < first.named.rightLower)
    (lastPaid : last.named.leftUpper < after.cut ∧ after.cut < last.named.rightLower)
    (index : Fin classes.groups.length) {item : change.Occurrence names collar}
    (member : item ∈ (classes.groups.get index).members) :
    item.1.val ∈ (first.middleCollar last firstPaid lastPaid).indices ↔ index = center := by
  have firstLeft := first.mem_left firstPaid left (Nat.le_refl _) (classes.groups.get left).present
  have firstCenter := first.mem_right firstPaid center (Nat.le_refl _) (classes.groups.get center).present
  have lastCenter := last.mem_left lastPaid center (Nat.le_refl _) (classes.groups.get center).present
  have lastRight := last.mem_right lastPaid right (Nat.le_refl _) (classes.groups.get right).present
  exact mem_middle_of_representatives first.adjacent last.adjacent
    firstLeft firstCenter lastCenter lastRight index member

end PhaseBoundary

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
