module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Family
import Purelib.Data.Rat.Interval.Partition.Chain
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.RootIsolation.Exact.LargeSquare
meta import Purelib.Elab.ConstructiveInjectivity

/-! # A finite ordered transport of an original root owner across an affine leg

The retained paid dyadic chain supplies its actual target fibre data once
per edge. The root trace follows those same edges and preserves the exact
successive Rouché and Newton overlap witnesses.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Integration
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.RootIsolation

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval} {bounds : data.RootBounds}

set_option genInjectivity false in
/-- The target fibre inputs along one paid chain of original affine interval occurrences.

Each step retains the exact endpoint incidence and common movement payment.
Its target fibre data are computed once and are shared by every root trace
over the same ordered occurrences.
-/
public inductive RootFibreRoute (budget : RootStepBudget bounds) :
    Rational → Rational → List Partition.Interval → Type
  /-- The empty chain retains its original common endpoint. -/
  | nil (parameter : Rational) : RootFibreRoute budget parameter parameter []
  /-- The first piece retains both endpoints, its exact paid target fibre and the remaining original chain. -/
  | cons {start middle finish : Rational} {remaining : List Partition.Interval}
      (startInside : interval.Contains start) (middleInside : interval.Contains middle)
      (fibre : RootFibre data middle)
      (paid : budget.movement.cost * normSq (Affine.line origin direction middle -
        Affine.line origin direction start) < budget.floor)
      (tail : RootFibreRoute budget middle finish remaining) :
      RootFibreRoute budget start finish (⟨start, middle⟩ :: remaining)

namespace RootFibreRoute

variable {budget : RootStepBudget bounds}

/-- Prepare the literal retained occurrences without acquiring any new intervals or choosing replacement endpoints. -/
private def prepareParts (regular : data.Regular) (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1)
    (schedule : RootSchedule bounds budget.movement budget.floor) {start finish : Rational}
    (parts : List Partition.Interval) (chain : Partition.Interval.Chain start finish parts)
    (retained : ∀ part ∈ parts, part ∈ schedule.parts) : RootFibreRoute budget start finish parts := by
  match parts with
  | [] =>
      have equal : start = finish := by cases chain; rfl
      cases equal
      exact .nil start
  | part :: tail =>
      have initial : part.start = start := chain.first_start (Nat.zero_lt_succ _)
      have member := retained part (List.Mem.head _)
      have ordered := schedule.ordered member
      let firstInside := schedule.inside member ⟨le_rfl, ordered⟩
      let finInside := schedule.inside member ⟨ordered, le_rfl⟩
      let fibre := RootFibre.ofRegular regular degreeAtLeastTwo finInside
      let paid := schedule.endpointPaid budget.floorPositive member
      obtain ⟨left, right⟩ := part
      change left = start at initial
      cases initial
      exact .cons firstInside finInside fibre paid (prepareParts regular degreeAtLeastTwo schedule tail chain.tail
        (fun child memberTail => retained child (List.Mem.tail _ memberTail)))

/-- Cache the original specialized fibre input at every edge finish of the supplied paid schedule. -/
public def prepare (regular : data.Regular) (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1)
    (schedule : RootSchedule bounds budget.movement budget.floor) :
    RootFibreRoute budget interval.lower interval.upper schedule.parts :=
  prepareParts regular degreeAtLeastTwo schedule schedule.parts schedule.chain (fun _ member => member)

/-- Read the original retained terminal fibre without preparing any of its data again. -/
public def terminalFibre {start finish : Rational} {parts : List Partition.Interval}
    (route : RootFibreRoute budget start finish parts) (initial : RootFibre data start) :
    RootFibre data finish :=
  match route with
  | .nil _ => initial
  | .cons _ _ fibre _ tail => tail.terminalFibre fibre

end RootFibreRoute

set_option genInjectivity false in
/-- The exact ordered family trace through all original occurrences of a paid affine route.

Each child consumes the preceding family's actual restarted owners.
For each original finite root index it retains the exact individual step
and the common winding refinement linking its two target owners.
-/
public inductive RootFamilyTrace (budget : RootStepBudget bounds) (count : Nat) :
    {start finish : Rational} → {parts : List Partition.Interval} →
    RootFibreRoute budget start finish parts → budget.Family start count → Type 1
  /-- At the common endpoint the original source family is the terminal family. -/
  | nil {parameter : Rational} (source : budget.Family parameter count) :
      RootFamilyTrace budget count (.nil parameter) source
  /-- Advance the entire original family and then continue from its exact restarted target. -/
  | cons {start middle finish : Rational} {parts : List Partition.Interval}
      {startInside : interval.Contains start} {middleInside : interval.Contains middle}
      {fibre : RootFibre data middle}
      {paid : budget.movement.cost * normSq (Affine.line origin direction middle -
        Affine.line origin direction start) < budget.floor}
      {tail : RootFibreRoute budget middle finish parts}
      {source : budget.Family start count} (step : RootFamilyStep budget source fibre middleInside)
      (rest : RootFamilyTrace budget count tail step.target) :
      RootFamilyTrace budget count (.cons startInside middleInside fibre paid tail) source

namespace RootFamilyTrace

variable {budget : RootStepBudget bounds} {count : Nat}

/-- Carry the actual original isolated family through all its retained target fibres. -/
public def build (regular : data.Regular) {start finish : Rational} {parts : List Partition.Interval}
    (route : RootFibreRoute budget start finish parts) (source : budget.Family start count) :
    RootFamilyTrace budget count route source :=
  match route with
  | .nil _ => .nil source
  | .cons startInside middleInside fibre paid tail =>
    let step := RootFamilyStep.build budget regular source fibre startInside middleInside paid
    .cons step (build regular tail step.target)

/-- Read the terminal family directly from the retained trace, reusing all exact steps. -/
public def terminal {start finish : Rational} {parts : List Partition.Interval}
    {route : RootFibreRoute budget start finish parts} {source : budget.Family start count}
    (trace : RootFamilyTrace budget count route source) : budget.Family finish count :=
  match trace with
  | .nil source => source
  | .cons _ rest => rest.terminal

/-- The terminal reading of an empty trace is its exact source family. -/
public theorem terminal_nil {parameter : Rational} (source : budget.Family parameter count) :
    (RootFamilyTrace.nil source).terminal = source := by
  unfold terminal
  rfl

/-- A nonempty trace reads the terminal family of its exact retained tail. -/
public theorem terminal_cons {start middle finish : Rational} {parts : List Partition.Interval}
    {startInside : interval.Contains start} {middleInside : interval.Contains middle}
    {fibre : RootFibre data middle}
    {paid : budget.movement.cost * normSq (Affine.line origin direction middle -
      Affine.line origin direction start) < budget.floor}
    {tail : RootFibreRoute budget middle finish parts} {source : budget.Family start count}
    (step : RootFamilyStep budget source fibre middleInside) (rest : RootFamilyTrace budget count tail step.target) :
    (RootFamilyTrace.cons (startInside := startInside) (paid := paid) step rest).terminal = rest.terminal := by
  cases rest <;> rfl

end RootFamilyTrace

set_option genInjectivity false in
/-- Starting-fibre admission, cached fibre, degree-indexed isolation and initial root seed for `RootContinuation`. -/
public structure RootContinuationInitial {bounds : data.RootBounds} (budget : RootStepBudget bounds) where
  /-- The original starting parameter belongs to its own closed interval. -/
  startInside : interval.Contains interval.lower
  /-- The original starting fibre and its retained axis elimination cache. -/
  initialFibre : RootFibre data interval.lower
  /-- The complete original degree-indexed isolation at the starting fibre. -/
  initialIsolation : Exact.Basic.Output (data.polynomialAt interval.lower)
    (largeSquareBox (data.polynomialAt interval.lower)) (data.polynomialAt interval.lower).natDegree
  /-- The initialization consumes the exact retained starting fibre and its original elimination. -/
  initialIsolation_eq : initialIsolation = Exact.LargeSquare.isolateLargeSquare initialFibre.input.degreeAtLeastTwo
    initialFibre.input.squarefree initialFibre.elimination
  /-- One retained initial restart for each original isolated root track. -/
  seed : RootSeed budget startInside initialIsolation

set_option genInjectivity false in
/-- Original root continuation on a regular affine leg of degree at least two.

The root enclosure and exact dyadic route share one boundary budget. The
degree-sized initial isolation supplies all root indices and their original
tracks. The trace contains the whole ordered continuation of that same family.
-/
public structure RootContinuation (data : Prepared family origin direction interval) where
  /-- The exact regularity proof whose floors pay the original continuation. -/
  regular : data.Regular
  /-- The common parameter and fibre enclosure for the original affine leg. -/
  bounds : data.RootBounds
  /-- One movement and restart budget on those exact retained boxes. -/
  budget : RootStepBudget bounds
  /-- The selected finite original dyadic schedule. -/
  schedule : RootSchedule bounds budget.movement budget.floor
  /-- The whole original schedule with every target fibre acquired once. -/
  route : RootFibreRoute budget interval.lower interval.upper schedule.parts
  /-- The starting-fibre admission, cached fibre, isolation and initial root seed. -/
  initial : RootContinuationInitial budget
  /-- The exact trace of that same full root family through every retained part. -/
  trace : RootFamilyTrace budget (data.polynomialAt interval.lower).natDegree route initial.seed.owners

constructive_injectivity RootContinuation

/-- The original starting parameter belongs to its own closed interval. -/
public theorem RootContinuation.startInside (continuation : data.RootContinuation) :
    interval.Contains interval.lower :=
  continuation.initial.startInside

/-- The original starting fibre and its retained axis elimination cache. -/
public abbrev RootContinuation.initialFibre (continuation : data.RootContinuation) :
    RootFibre data interval.lower :=
  continuation.initial.initialFibre

/-- The complete original degree-indexed isolation at the starting fibre. -/
public abbrev RootContinuation.initialIsolation (continuation : data.RootContinuation) :
    Exact.Basic.Output (data.polynomialAt interval.lower)
      (largeSquareBox (data.polynomialAt interval.lower)) (data.polynomialAt interval.lower).natDegree :=
  continuation.initial.initialIsolation

/-- The initialization consumes the exact retained starting fibre and its original elimination. -/
public theorem RootContinuation.initialIsolation_eq (continuation : data.RootContinuation) :
    continuation.initialIsolation =
      Exact.LargeSquare.isolateLargeSquare continuation.initialFibre.input.degreeAtLeastTwo
        continuation.initialFibre.input.squarefree continuation.initialFibre.elimination :=
  continuation.initial.initialIsolation_eq

/-- One retained initial restart for each original isolated root track. -/
public abbrev RootContinuation.seed (continuation : data.RootContinuation) :
    RootSeed continuation.budget continuation.startInside continuation.initialIsolation :=
  continuation.initial.seed

/-- Isolate and continue the exact root family with a specified common radius and boundary budget.

The original two scalar floors and degree bound compute the whole paid
schedule. The construction isolates the starting fibre once and uses
each actual restarted owner as the next step's source. The budget index
is available for dependent consumers of the resulting original trace.
-/
@[expose] public def Regular.continueRootsWithBudget (regular : data.Regular)
    (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1) {bounds : data.RootBounds}
    (budget : RootStepBudget bounds) : data.RootContinuation :=
  let schedule := budget.schedule
  let route := RootFibreRoute.prepare regular degreeAtLeastTwo schedule
  have startInside : interval.Contains interval.lower := ⟨le_rfl, interval.valid⟩
  let fibre := RootFibre.ofRegular regular degreeAtLeastTwo startInside
  let output := Exact.LargeSquare.isolateLargeSquare fibre.input.degreeAtLeastTwo
    fibre.input.squarefree fibre.elimination
  let seed := RootSeed.build budget startInside output fibre.input.degreeAtLeastTwo
  let trace := RootFamilyTrace.build regular route seed.owners
  ⟨regular, bounds, budget, schedule, route, ⟨startInside, fibre, output, rfl, seed⟩, trace⟩

/-- Isolate and continue the exact degree-indexed root family along an original regular affine leg. -/
public def Regular.continueRoots (regular : data.Regular) (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1) :
    data.RootContinuation :=
  let bounds := regular.prepareRootBounds ((show 0 < (2 : Nat) by decide +kernel).trans_le degreeAtLeastTwo)
  regular.continueRootsWithBudget degreeAtLeastTwo (RootStepBudget.build bounds)

/-- Read the terminal root owners at their original starting degree indices. -/
public def RootContinuation.terminal (continuation : data.RootContinuation) :
    continuation.budget.Family interval.upper (data.polynomialAt interval.lower).natDegree :=
  continuation.trace.terminal

/-- The full-leg terminal reading is the actual trace's terminal family. -/
public theorem RootContinuation.terminal_trace (continuation : data.RootContinuation) :
    continuation.terminal = continuation.trace.terminal := by
  unfold terminal
  rfl

/-- Read the original cached input and elimination for the terminal fibre. -/
public def RootContinuation.terminalFibre (continuation : data.RootContinuation) : RootFibre data interval.upper :=
  continuation.route.terminalFibre continuation.initialFibre

/-- Starting and terminal fibres have the same exact original table degree. -/
public theorem RootContinuation.terminalDegree (continuation : data.RootContinuation) :
    (data.polynomialAt interval.lower).natDegree = (data.polynomialAt interval.upper).natDegree :=
  (continuation.regular.specializationLeading continuation.startInside).degree_eq.trans
    (continuation.regular.specializationLeading (parameter := interval.upper) ⟨interval.valid, le_rfl⟩).degree_eq.symm

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
