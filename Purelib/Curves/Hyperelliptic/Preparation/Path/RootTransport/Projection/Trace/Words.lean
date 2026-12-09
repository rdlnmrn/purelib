module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Trace.Phases
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Phases.Words

/-! # Retained signed comparison at each actual cell of an affine root trace -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyTrace.Projected

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Integration
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track
open RootHinge (WordComparison appendWords)

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}
  {bounds : data.RootBounds} {budget : RootStepBudget bounds} {count : Nat}

section
variable {start middle finish : Rational} {parts : List Partition.Interval}
  {source : budget.Family start count} {startFibre : RootFibre data start}
  {middleFibre : RootFibre data middle} {middleInside : interval.Contains middle}
  {firstStep : RootFamilyStep budget source middleFibre middleInside}
  {firstChart : Projection.Selection (fun index : Fin count => startFibre.track (source.atIndex index).val)}
  (cell : RootFamilyStep.ProjectionCell firstStep firstChart) (paid : ∀ pair, cell.PairPaid pair)
  {route : RootFibreRoute budget middle finish parts}
  {rest : RootFamilyTrace budget count route firstStep.target}
  (remaining : Projected budget count rest middleFibre)

/-- Only an actual following chart contributes a bank of word attempts at this cell. -/
@[expose] public def Following.WordBank : Following cell paid remaining → Type 1 := by
  cases remaining with
  | nil _ => exact fun _ => PUnit
  | cons _ _ _ => exact fun saved => saved.phases.Words

/-- Attach words to the same original phase bank when a following chart exists. -/
public def Following.prepareWords : (saved : Following cell paid remaining) → WordBank cell paid remaining saved := by
  cases remaining with
  | nil _ => exact fun _ => PUnit.unit
  | cons _ _ _ => exact fun saved => saved.phases.prepareWords

/-- Read the certified original word pair for the switch at this cell. -/
public def Following.words? :
    (saved : Following cell paid remaining) → WordBank cell paid remaining saved → Option (WordComparison count) := by
  cases remaining with
  | nil _ => exact fun _ _ => some ⟨[], ⟨[], .refl []⟩⟩
  | cons _ _ _ => exact fun _ words => words.comparison?

end

section

variable
  {budget : RootStepBudget bounds} {count : Nat}
  {start middle finish : Rational} {parts : List Partition.Interval}
  {middleInside : interval.Contains middle} {targetFibre : RootFibre data middle}
  {tail : RootFibreRoute budget middle finish parts} {source : budget.Family start count}
  {step : RootFamilyStep budget source targetFibre middleInside}
  {rest : RootFamilyTrace budget count tail step.target} {sourceFibre : RootFibre data start}
  {chart : Projection.Selection (fun index : Fin count => sourceFibre.track (source.atIndex index).val)}

set_option genInjectivity false in
/-- One cell's finite word attempt paired with the word transport of all subsequent cells. -/
public structure PhaseTransport.WordStep
    (cell : RootFamilyStep.ProjectionCell step chart) (payment : ∀ pair, cell.PairPaid pair)
    (remaining : Projected budget count rest targetFibre) (here : Following cell payment remaining)
    (Later : Type 3) : Type 3 where
  /-- This original cell's finite word bank. -/
  bank : Following.WordBank cell payment remaining here
  /-- All subsequent original cells' word banks. -/
  later : Later

end

/-- All cell word attempts are indexed by their exact original affine phase trace.

An unavailable signed outcome remains at its original cell and class
index. The no-switch endpoint contributes an empty word.
-/
@[expose] public def PhaseTransport.WordTransport (budget : RootStepBudget bounds) (count : Nat) :
    {start finish : Rational} → {parts : List Partition.Interval} →
    {route : RootFibreRoute budget start finish parts} →
    {source : budget.Family start count} →
    {trace : RootFamilyTrace budget count route source} →
    {fibre : RootFibre data start} → {projected : Projected budget count trace fibre} →
    PhaseTransport budget count projected → Type 3
  | _, _, _, _, _, _, _, .nil _, _ => PUnit
  | _, _, _, _, _, _, _, .cons _ proj remaining, step =>
    PhaseTransport.WordStep proj.cell proj.payment remaining step.here (WordTransport budget count step.tail)

namespace PhaseTransport

/-- Prepare the complete finite word attempt in the original cell order. -/
public def prepareWords {start finish : Rational} {parts : List Partition.Interval}
    {route : RootFibreRoute budget start finish parts} {source : budget.Family start count}
    {trace : RootFamilyTrace budget count route source} {fibre : RootFibre data start} :
    {projected : Projected budget count trace fibre} →
    (phases : PhaseTransport budget count projected) → WordTransport budget count phases
  | .nil _, _ => PUnit.unit
  | .cons _ proj remaining, step =>
    ⟨Following.prepareWords proj.cell proj.payment remaining step.here, prepareWords step.tail⟩

/-- Compose paid words at each original cell by the same traversal-ordered Artin append. -/
public def WordTransport.words? {start finish : Rational} {parts : List Partition.Interval}
    {route : RootFibreRoute budget start finish parts} {source : budget.Family start count}
    {trace : RootFamilyTrace budget count route source} {fibre : RootFibre data start} :
    {projected : Projected budget count trace fibre} →
    {phases : PhaseTransport budget count projected} →
    (words : WordTransport budget count phases) → Option (WordComparison count)
  | .nil _, _, _ => some ⟨[], ⟨[], .refl []⟩⟩
  | .cons _ proj remaining, step, words =>
    appendWords [Following.words? proj.cell proj.payment remaining step.here words.bank,
      WordTransport.words? words.later]

end PhaseTransport

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyTrace.Projected
