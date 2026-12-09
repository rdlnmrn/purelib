module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Phase
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.Sort
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Exchange.Rank
import Purelib.Data.List.Attach
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation

/-! # Exact ordering of the actual crossing occurrences in a collar

Each occurrence is the literal row-major pair and already retained
algebraic phase on the original restarted owner frame. Sorting retains
every pair and the exact named comparisons at a common phase.
-/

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

/-- An original crossing occurrence is retained with its exact indexed phase in this collar. -/
public abbrev Occurrence (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) :=
  (pair : {index : Fin (count * count) // index ∈ collar.indices}) × change.Phase names pair.val

/-- The actual indexed phase exists at every listed original occurrence. -/
private def listOccurrence (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) (pair : {index : Fin (count * count) // index ∈ collar.indices}) :
    change.Occurrence names collar :=
  match selected : change.phaseAt? names pair.val with
  | some phase => ⟨pair, phase⟩
  | none => False.elim (change.phaseAt?_present names collar pair.property selected)

/-- Prepare each original phase once in the collar's retained pair order. -/
public def occurrences (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) : List (change.Occurrence names collar) :=
  collar.indices.attach.map (change.listOccurrence names collar)

/-- The occurrence bank has the exact ordered row-major indices of the original collar. -/
public theorem occurrences_indices (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) :
    (change.occurrences names collar).map (fun item => item.1.val) = collar.indices := by
  unfold occurrences
  rw [Purelib.Data.List.Map.map_map]
  have readback (pair : {index : Fin (count * count) // index ∈ collar.indices}) :
      (change.listOccurrence names collar pair).1.val = pair.val := by
    unfold listOccurrence
    split
    · rfl
    · rename_i absent
      exact (change.phaseAt?_present names collar pair.property absent).elim
  have unchanged : ∀ entries : List {index : Fin (count * count) // index ∈ collar.indices},
      entries.map ((fun item => item.1.val) ∘ change.listOccurrence names collar) =
        entries.map Subtype.val := by
    intro entries
    induction entries with
    | nil => rfl
    | cons pair tail proof =>
      exact congrArg₂ List.cons (readback pair) proof
  exact (unchanged collar.indices.attach).trans (Purelib.Data.List.attach_map_subtype_val _)

/-- Compute all simultaneous classes in exact affine phase order on the actual original collar. -/
public def orderPhases (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) :
    PhaseOrder.Sorted (fun item : change.Occurrence names collar => item.2.2.source)
      (change.occurrences names collar) :=
  PhaseOrder.sort (fun first second => (PhaseProducts.build first.2.2 second.2.2).order)
    (change.occurrences names collar)

/-- The sorted classes preserve every original indexed signed occurrence and its multiplicity. -/
public theorem orderPhases_indices (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) :
    List.Perm collar.indices (((change.orderPhases names collar).groups.flatMap PhaseOrder.Group.members).map
      (fun item => item.1.val)) := by
  have retained := Purelib.Data.List.Permutation.map (fun item => item.1.val)
    (change.orderPhases names collar).permutation
  rw [change.occurrences_indices names collar] at retained
  exact retained

/-- The sole original occurrence of a singleton collar induces its signed adjacent exchange. -/
public def occurrenceExchange (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) (occurrence : change.Occurrence names collar)
    (only : collar.indices = [occurrence.1.val]) : collar.SingletonExchange occurrence.1.val :=
  collar.singletonExchange change.orders occurrence.2.1 only

/-- The exchange reads the exact stored crossing of the original sorted occurrence. -/
public theorem occurrenceExchange_crossing (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) (occurrence : change.Occurrence names collar)
    (only : collar.indices = [occurrence.1.val]) :
    (change.occurrenceExchange names collar occurrence only).crossing = occurrence.2.1 := by
  unfold occurrenceExchange
  exact collar.singletonExchange_crossing change.orders occurrence.2.1 only

/-- Build the original singleton's Artin generator in the exact two endpoint rank charts. -/
public def rankedExchange (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) (occurrence : change.Occurrence names collar)
    (only : collar.indices = [occurrence.1.val]) :
    (change.occurrenceExchange names collar occurrence only).Ranked :=
  (change.occurrenceExchange names collar occurrence only).ranked change.orders

/-- The ordinal generator retains the sign of the exact phase occurrence in the original table. -/
public theorem rankedExchange_sign (change : Transition firstCell nextCell) (names : change.RootNames)
    (collar : change.Collar) (occurrence : change.Occurrence names collar)
    (only : collar.indices = [occurrence.1.val]) :
    (change.rankedExchange names collar occurrence only).generator.sign = occurrence.2.1.val.sign :=
  (change.rankedExchange names collar occurrence only).sign_eq.trans
    (congrArg (fun crossing => crossing.val.sign) (change.occurrenceExchange_crossing names collar occurrence only))

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
