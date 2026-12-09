module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Trace.Switch

/-! # Exact chart-switch phases along the original ordered affine root trace -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Integration
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval} {bounds : data.RootBounds}

namespace RootFamilyTrace.Projected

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
/-- One cell's outgoing phase switch paired with the phase transport of the remaining projected cells. -/
public structure PhaseStep
    (cell : RootFamilyStep.ProjectionCell step chart) (payment : ∀ pair, cell.PairPaid pair)
    (remaining : Projected budget count rest targetFibre) (Tail : Type 2) : Type 2 where
  /-- This exact cell's outgoing phase switch. -/
  here : Following cell payment remaining
  /-- All original remaining paid or unresolved phases. -/
  tail : Tail

end

/-- Retained phase switches follow the original paid projected trace spine.

An outgoing switch exists exactly when the original remaining trace has
another cell. Its input is the exact pair of consecutive chart payments. -/
@[expose] public def PhaseTransport (budget : RootStepBudget bounds) (count : Nat) :
    {start finish : Rational} → {parts : List Partition.Interval} →
    {route : RootFibreRoute budget start finish parts} →
    {source : budget.Family start count} →
    {trace : RootFamilyTrace budget count route source} →
    {fibre : RootFibre data start} → Projected budget count trace fibre → Type 2
  | _, _, _, _, _, _, _, .nil _ => PUnit
  | _, _, _, _, _, _, _, .cons _ proj remaining =>
    PhaseStep proj.cell proj.payment remaining (PhaseTransport budget count remaining)

variable {budget : RootStepBudget bounds} {count : Nat}

/-- Attach the original phase computations to every actual consecutive cell pair.

The recursion follows the exact existing projected trace. A switch uses
its own shared root names and consumes neither a new fibre nor another
projection selection. Its unresolved indices remain in its collar banks. -/
public def preparePhases {start finish : Rational} {parts : List Partition.Interval}
    {route : RootFibreRoute budget start finish parts} {source : budget.Family start count}
    {trace : RootFamilyTrace budget count route source} {fibre : RootFibre data start} :
    (projected : Projected budget count trace fibre) → PhaseTransport budget count projected
  | .nil _ => PUnit.unit
  | .cons _ proj remaining =>
    ⟨Following.prepare proj.cell proj.payment remaining, preparePhases remaining⟩

end RootFamilyTrace.Projected

/-- Prepare the existing ordered affine root transport, charts and their actual phase switches. -/
public def Regular.continueRootsWithPhaseTransport (regular : data.Regular)
    (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1) :
    (continuation : data.RootContinuation) ×
      (projected : RootFamilyTrace.Projected continuation.budget (data.polynomialAt interval.lower).natDegree
        continuation.trace continuation.initialFibre) ×
      RootFamilyTrace.Projected.PhaseTransport continuation.budget (data.polynomialAt interval.lower).natDegree
        projected :=
  let retained := regular.continueRootsWithProjections degreeAtLeastTwo
  ⟨retained.1, retained.2, retained.2.preparePhases⟩

/-- Reading back the root continuation and paid charts recovers the original producer's exact result. -/
public theorem Regular.phaseTransport_projection (regular : data.Regular)
    (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1) :
    let retained := regular.continueRootsWithPhaseTransport degreeAtLeastTwo
    (⟨retained.1, retained.2.1⟩ : (continuation : data.RootContinuation) ×
      RootFamilyTrace.Projected continuation.budget (data.polynomialAt interval.lower).natDegree
        continuation.trace continuation.initialFibre) =
      regular.continueRootsWithProjections degreeAtLeastTwo := by
  unfold continueRootsWithPhaseTransport
  rfl

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
