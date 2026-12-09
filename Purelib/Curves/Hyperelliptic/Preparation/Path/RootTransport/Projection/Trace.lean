module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Leg
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Paid
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Affine

/-! # Paid projection charts along an original narrow affine trace

Each retained moving cell receives its own separating chart. The exact
restarted owner family and its cached fibre are the inputs for the next
cell. The chart trace follows the original ordered occurrence list.
-/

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

namespace RootFamilyTrace

set_option genInjectivity false in
/-- A separating projection chart together with its cell readings and pair payments on one moving step. -/
public structure PaidProjection {budget : RootStepBudget bounds} {start middle : Rational} {count : Nat}
    {source : budget.Family start count} {middleInside : interval.Contains middle}
    {targetFibre : RootFibre data middle}
    (step : RootFamilyStep budget source targetFibre middleInside)
    (sourceFibre : RootFibre data start) where
  /-- Separating projection chart on the source fibre. -/
  chart : Projection.Selection (fun index : Fin count => sourceFibre.track (source.atIndex index).val)
  /-- Exact enclosing readings of the step in `chart`. -/
  cell : RootFamilyStep.ProjectionCell step chart
  /-- Pairwise payment proof for every ordered pair of distinct roots. -/
  payment : ∀ pair, cell.PairPaid pair

set_option genInjectivity false in
/-- A paid separating chart for each exact moving step of an original root trace.

Each constructor retains the chart, exact enclosing readings, and all
pair payments on the actual trace occurrence. The next chart starts from
the exact target family and cached fibre of that preceding occurrence.
-/
public inductive Projected (budget : RootStepBudget bounds) (count : Nat) :
    {start finish : Rational} → {parts : List Partition.Interval} →
    {route : RootFibreRoute budget start finish parts} →
    {source : budget.Family start count} →
    RootFamilyTrace budget count route source →
    RootFibre data start → Type 1 where
  /-- At the original terminal family there are no further moving-cell charts. -/
  | nil {parameter : Rational} {source : budget.Family parameter count}
      (fibre : RootFibre data parameter) :
      Projected budget count (RootFamilyTrace.nil source) fibre
  /-- Retain the paid chart on this exact step and continue at its original restarted owners. -/
  | cons {start middle finish : Rational} {parts : List Partition.Interval}
      {startInside : interval.Contains start} {middleInside : interval.Contains middle}
      {targetFibre : RootFibre data middle}
      {paid : budget.movement.cost * normSq (Affine.line origin direction middle -
        Affine.line origin direction start) < budget.floor}
      {tail : RootFibreRoute budget middle finish parts}
      {source : budget.Family start count}
      {step : RootFamilyStep budget source targetFibre middleInside}
      {rest : RootFamilyTrace budget count tail step.target}
      (sourceFibre : RootFibre data start)
      (projection : PaidProjection step sourceFibre)
      (remaining : Projected budget count rest targetFibre) :
      Projected budget count (RootFamilyTrace.cons (startInside := startInside) (paid := paid) step rest) sourceFibre

/-- Compute all paid charts of the original finite trace using its initial geometry and fibre.

The recursion reads the same original step and target fibre at each
ordered occurrence. Its computed target geometry pays the next call.
-/
public def project (baseline : RootStepBudget bounds) (count : Nat)
    {start finish : Rational} {parts : List Partition.Interval}
    {route : RootFibreRoute (baseline.forProjection count) start finish parts}
    {source : (baseline.forProjection count).Family start count}
    (trace : RootFamilyTrace (baseline.forProjection count) count route source)
    (sourceFibre : RootFibre data start) (geometry : source.ProjectionBounds baseline.radius) :
    Projected (baseline.forProjection count) count trace sourceFibre :=
  match trace with
  | .nil _ => .nil sourceFibre
  | .cons (fibre := targetFibre) step rest =>
    let prepared := step.prepareProjection baseline sourceFibre geometry
    .cons sourceFibre ⟨prepared.1, prepared.2.val, prepared.2.property⟩
      (project baseline count rest targetFibre (step.targetProjectionBounds baseline))

end RootFamilyTrace

/-- Isolate and continue the original fibre family and compute a paid chart for every retained affine cell.

The original regular interval computes the uniform larger uniqueness scale.
The prescribed smaller radius pays both finite root continuation and all
projected cell comparisons. The result keeps the actual original root trace
and the chart trace over those same occurrences and cached fibres.
-/
public def Regular.continueRootsWithProjections (regular : data.Regular)
    (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1) :
    (continuation : data.RootContinuation) ×
      RootFamilyTrace.Projected continuation.budget (data.polynomialAt interval.lower).natDegree
        continuation.trace continuation.initialFibre := by
  let degreePositive := (show 0 < (2 : Nat) by decide +kernel).trans_le degreeAtLeastTwo
  let bounds := regular.prepareRootBounds degreePositive
  let baseline := RootStepBudget.build bounds
  let count := (data.polynomialAt interval.lower).natDegree
  let budget := baseline.forProjection count
  let continuation := regular.continueRootsWithBudget degreeAtLeastTwo budget
  let geometry := continuation.seed.projectionBounds baseline continuation.initialFibre.input.degreePositive
  exact ⟨continuation, continuation.trace.project baseline count continuation.initialFibre geometry⟩

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
