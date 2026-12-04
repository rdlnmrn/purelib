module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Trace.Switch
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Affine

/-! # Exact chart-switch phases along the original ordered affine root trace -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Integration
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval} {bounds : data.RootBounds}

namespace RootFamilyTrace.Projected

set_option genInjectivity false in
/-- Retained phase switches follow the original paid projected trace spine.

An outgoing switch exists exactly when the original remaining trace has
another cell. Its input is the exact pair of consecutive chart payments. -/
public inductive PhaseTransport (budget : RootStepBudget bounds) (count : Nat) :
    {start finish : Rational} → {parts : List Partition.Interval} →
    {route : RootFibreRoute budget start finish parts} →
    {source : budget.Family start count} →
    {trace : RootFamilyTrace budget count route source} →
    {fibre : RootFibre data start} → Projected budget count trace fibre → Type 2 where
  /-- The original empty projection trace has no chart switches. -/
  | nil {parameter : Rational} {source : budget.Family parameter count} (fibre : RootFibre data parameter) :
      PhaseTransport budget count (.nil (source := source) fibre)
  /-- Retain this exact cell's outgoing switch and all original remaining paid or unresolved phases. -/
  | cons {start middle finish : Rational} {parts : List Partition.Interval}
      {startInside : interval.Contains start} {middleInside : interval.Contains middle}
      {targetFibre : RootFibre data middle}
      {paid : budget.movement.cost * normSq (Affine.line origin direction middle -
        Affine.line origin direction start) < budget.floor}
      {route : RootFibreRoute budget middle finish parts}
      {source : budget.Family start count}
      {step : RootFamilyStep budget source targetFibre middleInside}
      {rest : RootFamilyTrace budget count route step.target}
      {sourceFibre : RootFibre data start}
      {chart : Projection.Selection (fun index : Fin count => sourceFibre.track (source.atIndex index).val)}
      {cell : RootFamilyStep.ProjectionCell step chart} {payment : ∀ pair, cell.PairPaid pair}
      {remaining : Projected budget count rest targetFibre}
      (here : Following cell payment remaining) (tail : PhaseTransport budget count remaining) :
      PhaseTransport budget count (Projected.cons (startInside := startInside) (paid := paid)
        sourceFibre chart cell payment remaining)

variable {budget : RootStepBudget bounds} {count : Nat}

/-- Attach the original phase computations to every actual consecutive cell pair.

The recursion follows the exact existing projected trace. A switch uses
its own shared root names and consumes neither a new fibre nor another
projection selection. Its unresolved indices remain in its collar banks. -/
public def preparePhases {start finish : Rational} {parts : List Partition.Interval}
    {route : RootFibreRoute budget start finish parts} {source : budget.Family start count}
    {trace : RootFamilyTrace budget count route source} {fibre : RootFibre data start}
    (projected : Projected budget count trace fibre) : PhaseTransport budget count projected :=
  match projected with
  | .nil fibre => .nil fibre
  | .cons _ _ cell payment remaining =>
    .cons (Following.prepare cell payment remaining) (preparePhases remaining)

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
