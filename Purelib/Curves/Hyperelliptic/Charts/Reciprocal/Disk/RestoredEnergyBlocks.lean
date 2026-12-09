module
import Purelib.Data.List.Membership
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Integration.Path.BoundaryRibbon
import Purelib.Integration.Path.IncrementArea
public import Purelib.Integration.Path.IncrementAreaReplacement
import Purelib.Riemann.Normalization.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EnergyBlocks
public import Purelib.Integration.Path.IncrementRestoration
import Mathlib.Tactic.Ring.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration

open Purelib.Riemann

public section

/-!
# Energy of the literal restored cap blocks

The boundary potential includes the chart-to-retained-endpoint edge. This
keeps the actual restored path, including its merged incoming correction,
while accounting for every source and endpoint detour.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RestoredEnergyBlocks

open Purelib.Riemann.Normalization.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Data.Gaussian.Basic.Canonical

open Purelib.Integration.Path.BoundaryRibbon (area)
open Purelib.Integration.Path.IncrementArea (Summary traceArea)

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {index : Nat} {box : Rational.Box} {sample : Cap.Primitives.Sample cap
    differential index box}
  {depth : Nat} {target energyTarget joining : Coordinate}

set_option genInjectivity false in
/-- Cached source reading, restored endpoint value and shifted radial potential at one block endpoint. -/
structure RestoredEndpoint where
  /-- The original source primitive reading. -/
  source : Gaussian
  /-- The retained restored endpoint value. -/
  value : Gaussian
  /-- The retained original radial potential including its endpoint correction. -/
  potential : Gaussian

set_option genInjectivity false in
/-- Source, chart, offset and shifted-potential laws at the initial endpoint of a restored block. -/
structure FirstEndpointLaws (raw : EnergyBlocks.EnergyBlock sample depth target energyTarget)
    (joining : Coordinate) (endpoint : RestoredEndpoint) : Prop where
  /-- The original initial source and restored value satisfy the joining squared-norm allowance. -/
  source : Gaussian.Norm.Basic.normSq (endpoint.source - endpoint.value) ≤ joining
  /-- The original initial chart-to-source discrepancy is at most four times the target. -/
  chart : Gaussian.Norm.Basic.normSq (raw.firstValue - endpoint.source) ≤ 4 * target
  /-- The original initial chart-to-restored endpoint discrepancy satisfies the target. -/
  offset : Gaussian.Norm.Basic.normSq (raw.firstValue - endpoint.value) ≤ target
  /-- The retained initial chart-to-endpoint squared discrepancy is at most one. -/
  small : Gaussian.Norm.Basic.normSq (raw.firstValue - endpoint.value) ≤ 1
  /-- The stored initial potential equals the exact original radial and chart-to-restored endpoint expression. -/
  potential : endpoint.potential =
    Path.IncrementRestoration.potential raw.firstRadial raw.firstValue endpoint.value

set_option genInjectivity false in
/-- Source, chart, offset and shifted-potential laws at the final endpoint of a restored block. -/
structure LastEndpointLaws (raw : EnergyBlocks.EnergyBlock sample depth target energyTarget)
    (joining : Coordinate) (endpoint : RestoredEndpoint) : Prop where
  /-- The original final restored value and source satisfy the joining squared-norm allowance. -/
  source : Gaussian.Norm.Basic.normSq (endpoint.value - endpoint.source) ≤ joining
  /-- The original final source-to-chart discrepancy is at most four times the target. -/
  chart : Gaussian.Norm.Basic.normSq (endpoint.source - raw.lastValue) ≤ 4 * target
  /-- The original final chart-to-restored endpoint discrepancy satisfies the target. -/
  offset : Gaussian.Norm.Basic.normSq (raw.lastValue - endpoint.value) ≤ target
  /-- The retained final chart-to-endpoint squared discrepancy is at most one. -/
  small : Gaussian.Norm.Basic.normSq (raw.lastValue - endpoint.value) ≤ 1
  /-- The stored final potential equals the exact original radial and chart-to-restored endpoint expression. -/
  potential : endpoint.potential =
    Path.IncrementRestoration.potential raw.lastRadial raw.lastValue endpoint.value

set_option genInjectivity false in
/-- An original cap energy block with retained source detours, restored endpoints and radial boundary potentials.

All source, chart and endpoint discrepancy bounds refer to the actual cached path and values. -/
structure RestoredEnergyBlock (sample : Cap.Primitives.Sample cap differential index
  box)
    (depth : Nat) (target energyTarget joining : Coordinate) where
  /-- The original cached chart energy block at the retained common depth. -/
  raw : EnergyBlocks.EnergyBlock sample depth target energyTarget
  /-- The retained initial source reading, restored endpoint value and radial potential. -/
  first : RestoredEndpoint
  /-- The retained final source reading, restored endpoint value and radial potential. -/
  last : RestoredEndpoint
  /-- Source, chart, offset and shifted-potential laws at the initial endpoint. -/
  firstLaws : FirstEndpointLaws raw joining first
  /-- Source, chart, offset and shifted-potential laws at the final endpoint. -/
  lastLaws : LastEndpointLaws raw joining last
  /-- The cached original chart path summary including both actual source detours. -/
  core : Summary ((raw.firstValue - first.source) :: (raw.path ++ [last.source - raw.lastValue]))

constructive_injectivity RestoredEnergyBlock

namespace RestoredEnergyBlock

/-- The original initial source primitive reading. -/
abbrev firstSource (block : RestoredEnergyBlock sample depth target energyTarget joining) : Gaussian :=
  block.first.source

/-- The original final source primitive reading. -/
abbrev lastSource (block : RestoredEnergyBlock sample depth target energyTarget joining) : Gaussian :=
  block.last.source

/-- The retained restored initial endpoint value. -/
abbrev firstValue (block : RestoredEnergyBlock sample depth target energyTarget joining) : Gaussian :=
  block.first.value

/-- The retained restored final endpoint value. -/
abbrev lastValue (block : RestoredEnergyBlock sample depth target energyTarget joining) : Gaussian :=
  block.last.value

/-- The retained original initial radial potential including its endpoint correction. -/
abbrev firstPotential (block : RestoredEnergyBlock sample depth target energyTarget joining) : Gaussian :=
  block.first.potential

/-- The retained original final radial potential including its endpoint correction. -/
abbrev lastPotential (block : RestoredEnergyBlock sample depth target energyTarget joining) : Gaussian :=
  block.last.potential

/-- The original initial source and restored value satisfy the joining squared-norm allowance. -/
theorem first_source (block : RestoredEnergyBlock sample depth target energyTarget joining) :
    Gaussian.Norm.Basic.normSq (block.firstSource - block.firstValue) ≤ joining :=
  block.firstLaws.source

/-- The original final restored value and source satisfy the joining squared-norm allowance. -/
theorem last_source (block : RestoredEnergyBlock sample depth target energyTarget joining) :
    Gaussian.Norm.Basic.normSq (block.lastValue - block.lastSource) ≤ joining :=
  block.lastLaws.source

/-- The original initial chart-to-source discrepancy is at most four times the target. -/
theorem first_chart (block : RestoredEnergyBlock sample depth target energyTarget joining) :
    Gaussian.Norm.Basic.normSq (block.raw.firstValue - block.firstSource) ≤ 4 * target :=
  block.firstLaws.chart

/-- The original final source-to-chart discrepancy is at most four times the target. -/
theorem last_chart (block : RestoredEnergyBlock sample depth target energyTarget joining) :
    Gaussian.Norm.Basic.normSq (block.lastSource - block.raw.lastValue) ≤ 4 * target :=
  block.lastLaws.chart

/-- The original initial chart-to-restored endpoint discrepancy satisfies the target. -/
theorem first_offset (block : RestoredEnergyBlock sample depth target energyTarget joining) :
    Gaussian.Norm.Basic.normSq (block.raw.firstValue - block.firstValue) ≤ target :=
  block.firstLaws.offset

/-- The original final chart-to-restored endpoint discrepancy satisfies the target. -/
theorem last_offset (block : RestoredEnergyBlock sample depth target energyTarget joining) :
    Gaussian.Norm.Basic.normSq (block.raw.lastValue - block.lastValue) ≤ target :=
  block.lastLaws.offset

/-- The retained initial chart-to-endpoint squared discrepancy is at most one. -/
theorem first_small (block : RestoredEnergyBlock sample depth target energyTarget joining) :
    Gaussian.Norm.Basic.normSq (block.raw.firstValue - block.firstValue) ≤ 1 :=
  block.firstLaws.small

/-- The retained final chart-to-endpoint squared discrepancy is at most one. -/
theorem last_small (block : RestoredEnergyBlock sample depth target energyTarget joining) :
    Gaussian.Norm.Basic.normSq (block.raw.lastValue - block.lastValue) ≤ 1 :=
  block.lastLaws.small

/-- The stored initial potential equals the exact original radial and chart-to-restored endpoint expression. -/
theorem first_potential (block : RestoredEnergyBlock sample depth target energyTarget joining) :
    block.firstPotential =
      Path.IncrementRestoration.potential block.raw.firstRadial block.raw.firstValue block.firstValue :=
  block.firstLaws.potential

/-- The stored final potential equals the exact original radial and chart-to-restored endpoint expression. -/
theorem last_potential (block : RestoredEnergyBlock sample depth target energyTarget joining) :
    block.lastPotential =
      Path.IncrementRestoration.potential block.raw.lastRadial block.raw.lastValue block.lastValue :=
  block.lastLaws.potential

/-- Read the actual restored original increment path, including its incoming source correction and final retained
endpoint correction. -/
@[expose] def path (block : RestoredEnergyBlock sample depth
  target energyTarget joining) (previous : Gaussian) : List Gaussian :=
  (block.firstSource - previous) :: (((block.raw.firstValue - block.firstSource) ::
    (block.raw.path ++ [block.lastSource - block.raw.lastValue])) ++ [block.lastValue - block.lastSource])

/-- Build the finite summary of the exact original restored path using the cached core summary. -/
@[expose] def summary (block : RestoredEnergyBlock sample
  depth target energyTarget joining) (previous : Gaussian) :
  Summary (block.path previous) :=
  Path.IncrementAreaReplacement.bracket block.core (block.firstSource - previous) (block.lastValue - block.lastSource)

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RestoredEnergyBlocks.RestoredEnergyBlock in
/-- The complete original restored path totals to its retained last value minus the supplied previous value. -/
theorem total (block : RestoredEnergyBlock sample depth target
  energyTarget joining) (previous : Gaussian) :
    (block.summary previous).total = block.lastValue - previous := by
  have coreTotal : block.core.total = block.lastSource - block.firstSource := by
    rw [block.core.total_eq]
    change block.raw.firstValue - block.firstSource + Gaussian.Norm.Sum.Basic.gaussianSum (block.raw.path ++
      [block.lastSource - block.raw.lastValue]) = _
    rw [Path.IncrementArea.sum_append, ← block.raw.summary.total_eq, block.raw.total_eq]
    change _ + (_ + (_ + 0)) = _
    ring1
  rw [summary, Path.IncrementAreaReplacement.bracket_total, coreTotal]
  ring1

/-- Read the original potential discrepancy and ribbon area at the incoming retained endpoint join. -/
@[expose] def joinError (block : RestoredEnergyBlock sample
  depth target energyTarget joining) (previous previousPotential : Gaussian) :
  Gaussian :=
  block.firstPotential - previousPotential - area previous block.firstValue

/-- Combine the original raw energy error and source detour with the exact retained incoming-join discrepancy. -/
@[expose] def localError (block : RestoredEnergyBlock sample
  depth target energyTarget joining) (previous previousPotential : Gaussian) :
  Gaussian :=
  block.raw.error + Path.IncrementRestoration.detour block.raw.firstValue block.raw.lastValue block.firstSource
    block.lastSource block.firstValue block.lastValue previous -
    block.joinError previous previousPotential

/-- The original energy-minus-restored-boundary expression equals the retained local error exactly. -/
theorem discrepancy (block : RestoredEnergyBlock sample depth
  target energyTarget joining) (previous previousPotential : Gaussian) :
    block.raw.energy - (-traceArea previous (block.path previous) + block.lastPotential -
      previousPotential) =
      block.localError previous previousPotential := by
  rw [path, block.last_potential,
    Path.IncrementRestoration.restored_discrepancy block.raw.summary
    block.raw.firstValue block.raw.lastValue block.firstSource block.lastSource block.firstValue block.lastValue
      previous
    block.raw.firstRadial block.raw.lastRadial previousPotential block.raw.energy block.raw.total_eq]
  rw [localError, block.raw.error_eq,
    joinError, block.first_potential]

/-- The original restored local error is bounded by 1024 times the sum of its target and joining allowance. -/
theorem local_bound (block : RestoredEnergyBlock sample depth
  target energyTarget joining) (previous previousPotential : Gaussian)
    (targetNonnegative : 0 ≤ target) (joinNonnegative : 0 ≤ joining) (joinSmall : joining ≤ 1)
    (gap : Gaussian.Norm.Basic.normSq (block.firstValue - previous) ≤ joining)
    (joined : Gaussian.Norm.Basic.normSq (block.joinError previous previousPotential) ≤ 80 * target + 2 *
      joining) :
    Gaussian.Norm.Basic.normSq (block.localError previous previousPotential) ≤ 1024 * (target + joining) :=
  Path.IncrementRestoration.combined_bound targetNonnegative joinNonnegative block.raw.bounded
    (Path.IncrementRestoration.detour_bound targetNonnegative joinSmall block.first_source block.last_source
      block.first_chart block.last_chart gap) joined

/-- The original ordered block joins satisfy their retained endpoint-gap and boundary-potential bounds. -/
@[expose] def JoinsBounded : List (RestoredEnergyBlock sample
  depth target energyTarget joining) → Gaussian →
  Gaussian → Prop
  | [], _, _ => True
  | head :: tail, previous, previousPotential => Gaussian.Norm.Basic.normSq (head.firstValue - previous) ≤
    joining ∧
      Gaussian.Norm.Basic.normSq (head.joinError previous previousPotential) ≤ 80 * target + 2 * joining ∧
      RestoredEnergyBlock.JoinsBounded tail
        head.lastValue head.lastPotential

/-- Read the original first retained value and potential, using zero for an empty block list. -/
@[expose] def initial : List (RestoredEnergyBlock sample depth
  target energyTarget joining) → Gaussian ×
  Gaussian
  | [] => (0, 0)
  | head :: _ => (head.firstValue, head.firstPotential)

/-- Read every original restored path while carrying its predecessor's exact retained terminal value. -/
@[expose] def paths : List (RestoredEnergyBlock sample depth
  target energyTarget joining) → Gaussian → List (List
  Gaussian)
  | [], _ => []
  | head :: tail, previous => head.path previous ::
    RestoredEnergyBlock.paths tail
    head.lastValue

/-- Read the original last retained endpoint value, preserving the supplied value for an empty list. -/
@[expose] def terminalValue : List (RestoredEnergyBlock sample
  depth target energyTarget joining) → Gaussian →
  Gaussian
  | [], previous => previous
  | head :: tail, _ =>
    RestoredEnergyBlock.terminalValue tail
    head.lastValue

/-- Read the original last retained radial potential, preserving the supplied potential for an empty list. -/
@[expose] def terminalPotential : List (RestoredEnergyBlock
  sample depth target energyTarget joining) → Gaussian →
  Gaussian
  | [], previous => previous
  | head :: tail, _ =>
    RestoredEnergyBlock.terminalPotential tail
    head.lastPotential

set_option genInjectivity false in
/-- Total, trace, energy, count, discrepancy and error-bound laws for a restored block connection. -/
structure ConnectionLaws (blocks : List (RestoredEnergyBlock sample depth target energyTarget joining))
    (previous previousPotential : Gaussian) (summary : Summary (paths blocks previous).flatten)
    (trace energy : Gaussian) (errors : List Gaussian) : Prop where
  /-- The retained complete path total is the original terminal value minus its supplied initial value. -/
  total_eq : summary.total = terminalValue blocks previous - previous
  /-- The cached trace equals the exact complete original increment trace at its supplied initial value. -/
  trace_eq : trace = traceArea previous (paths blocks previous).flatten
  /-- The stored energy equals the finite sum of the exact retained original raw energies. -/
  energy_eq : energy = Gaussian.Norm.Sum.Basic.gaussianSum (blocks.map (fun block => block.raw.energy))
  /-- The retained imaginary energy divided by four is bounded below by minus the block count times the target. -/
  lower : -((blocks.length : Coordinate) * energyTarget) ≤ energy.im / 4
  /-- There is exactly one retained original local error for each block. -/
  count_eq : errors.length = blocks.length
  /-- The full original energy-minus-boundary potential expression equals the sum of the retained local errors. -/
  discrepancy : energy - (-trace + terminalPotential blocks previousPotential - previousPotential) =
    Gaussian.Norm.Sum.Basic.gaussianSum errors
  /-- Every original retained local error satisfies the same 1024-scaled target-plus-joining allowance. -/
  bounded : ∀ error ∈ errors, Gaussian.Norm.Basic.normSq error ≤ 1024 * (target + joining)

set_option genInjectivity false in
/-- The complete original restored block connection with exact total, trace, energy and paid local-error list. -/
structure Connection (blocks : List (RestoredEnergyBlock
  sample depth target energyTarget joining)) (previous previousPotential : Gaussian)
  where
  /-- The finite summary of the complete original restored path concatenation. -/
  summary : Summary (paths blocks previous).flatten
  /-- The retained signed trace area of the complete original restored path. -/
  trace : Gaussian
  /-- The retained sum of all actual original block energies. -/
  energy : Gaussian
  /-- The ordered retained original local energy-boundary errors. -/
  errors : List Gaussian
  /-- Total, trace, energy, count, discrepancy and error-bound laws for the restored connection. -/
  laws : ConnectionLaws blocks previous previousPotential summary trace energy errors

constructive_injectivity Connection

namespace Connection

/-- The retained complete path total is the original terminal value minus its supplied initial value. -/
theorem total_eq {blocks : List (RestoredEnergyBlock sample depth target energyTarget joining)}
    {previous previousPotential : Gaussian}
    (connection : Connection blocks previous previousPotential) :
    connection.summary.total = terminalValue blocks previous - previous :=
  connection.laws.total_eq

/-- The cached trace equals the exact complete original increment trace at its supplied initial value. -/
theorem trace_eq {blocks : List (RestoredEnergyBlock sample depth target energyTarget joining)}
    {previous previousPotential : Gaussian}
    (connection : Connection blocks previous previousPotential) :
    connection.trace = traceArea previous (paths blocks previous).flatten :=
  connection.laws.trace_eq

/-- The stored energy equals the finite sum of the exact retained original raw energies. -/
theorem energy_eq {blocks : List (RestoredEnergyBlock sample depth target energyTarget joining)}
    {previous previousPotential : Gaussian}
    (connection : Connection blocks previous previousPotential) :
    connection.energy =
      Gaussian.Norm.Sum.Basic.gaussianSum (blocks.map (fun block => block.raw.energy)) :=
  connection.laws.energy_eq

/-- The retained imaginary energy divided by four is bounded below by minus the block count times the target. -/
theorem lower {blocks : List (RestoredEnergyBlock sample depth target energyTarget joining)}
    {previous previousPotential : Gaussian}
    (connection : Connection blocks previous previousPotential) :
    -((blocks.length : Coordinate) * energyTarget) ≤ connection.energy.im / 4 :=
  connection.laws.lower

/-- There is exactly one retained original local error for each block. -/
theorem count_eq {blocks : List (RestoredEnergyBlock sample depth target energyTarget joining)}
    {previous previousPotential : Gaussian}
    (connection : Connection blocks previous previousPotential) :
    connection.errors.length = blocks.length :=
  connection.laws.count_eq

/-- The full original energy-minus-boundary potential expression equals the sum of the retained local errors. -/
theorem discrepancy {blocks : List (RestoredEnergyBlock sample depth target energyTarget joining)}
    {previous previousPotential : Gaussian}
    (connection : Connection blocks previous previousPotential) :
    connection.energy - (-connection.trace +
      terminalPotential blocks previousPotential - previousPotential) =
      Gaussian.Norm.Sum.Basic.gaussianSum connection.errors :=
  connection.laws.discrepancy

/-- Every original retained local error satisfies the same 1024-scaled target-plus-joining allowance. -/
theorem bounded {blocks : List (RestoredEnergyBlock sample depth target energyTarget joining)}
    {previous previousPotential : Gaussian}
    (connection : Connection blocks previous previousPotential) :
    ∀ error ∈ connection.errors, Gaussian.Norm.Basic.normSq error ≤ 1024 * (target + joining) :=
  connection.laws.bounded

/-- Combine the original restored blocks recursively, retaining actual predecessor values, radial potentials and every
paid local error. -/
@[expose] def build (targetNonnegative : 0 ≤ target) (joinNonnegative : 0 ≤ joining) (joinSmall : joining ≤ 1) :
    (blocks : List (RestoredEnergyBlock sample depth target
      energyTarget joining)) → (previous previousPotential : Gaussian) →
    JoinsBounded blocks previous
      previousPotential → Connection
      blocks previous previousPotential
  | [], previous, previousPotential, _ => by
      refine ⟨Summary.build [], 0, 0, [], ⟨?_, rfl, rfl, ?_, rfl, ?_, ?_⟩⟩
      · change (0 : Gaussian) = previous - previous; ring1
      · change -((0 : Coordinate) * energyTarget) ≤ 0 / 4
        rw [show -((0 : Coordinate) * energyTarget) = 0 by ring1]; decide
      · change (0 : Gaussian) - (-0 + previousPotential - previousPotential) = 0;
          ring1
      · intro _ member; exact False.elim (List.not_mem_nil member)
  | head :: tail, previous, previousPotential, joins => by
      let rest :=
        Connection.build
        targetNonnegative joinNonnegative joinSmall tail head.lastValue head.lastPotential joins.2.2
      let summary := (head.summary previous).append rest.summary
      let headTrace := (head.summary previous).area + area previous (head.summary previous).total
      have headTraceEq : headTrace = traceArea previous (head.path previous) := by
        rw [Path.IncrementArea.traceArea_eq, ← (head.summary previous).area_eq, ← (head.summary previous).total_eq]
      refine ⟨summary, headTrace + rest.trace, head.raw.energy + rest.energy,
        head.localError previous previousPotential :: rest.errors,
        ⟨?_, ?_, ?_, ?_, congrArg Nat.succ rest.count_eq, ?_, ?_⟩⟩
      · change (head.summary previous).total + rest.summary.total =
          terminalValue tail head.lastValue
          - previous
        rw [head.total, rest.total_eq]; ring1
      · change _ = traceArea previous (head.path previous ++
          (paths tail
          head.lastValue).flatten)
        rw [Path.IncrementArea.traceArea_append, ← (head.summary previous).total_eq, head.total,
          show previous + (head.lastValue - previous) = head.lastValue by ring1, ← headTraceEq, ← rest.trace_eq]
      · change head.raw.energy + rest.energy = head.raw.energy + Gaussian.Norm.Sum.Basic.gaussianSum (tail.map (fun
          block => block.raw.energy))
        rw [rest.energy_eq]
      · have bound := Fraction.Order.Arithmetic.add_le_add_direct head.raw.lower rest.lower
        simp only [List.length_cons, Nat.cast_succ, Gaussian.Basic.add_im]
        exact (by ring1 : -(((tail.length : Coordinate) + 1) * energyTarget) =
          -energyTarget + -((tail.length : Coordinate) * energyTarget)).trans_le
          (bound.trans_eq (by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1))
      · change head.raw.energy + rest.energy - (-(headTrace + rest.trace) +
          terminalPotential tail
          head.lastPotential - previousPotential) =
          head.localError previous previousPotential + Gaussian.Norm.Sum.Basic.gaussianSum rest.errors
        rw [← head.discrepancy, ← rest.discrepancy, ← headTraceEq]
        ring1
      · intro error member
        rcases Data.List.Membership.mem_cons.mp member with equal | member
        · subst error; exact head.local_bound previous previousPotential targetNonnegative joinNonnegative joinSmall
            joins.1 joins.2.1
        · exact rest.bounded error member

variable {blocks : List (RestoredEnergyBlock
  sample depth target energyTarget joining)} {previous previousPotential : Gaussian}

/-- The complete original energy-boundary discrepancy is bounded by the block count squared times the retained local
allowance. -/
theorem boundary_error (connection :
  Connection blocks previous
  previousPotential) :
    Gaussian.Norm.Basic.normSq (connection.energy - (-connection.trace +
      terminalPotential blocks
      previousPotential - previousPotential)) ≤
      (blocks.length : Coordinate) ^ 2 * (1024 * (target + joining)) := by
  rw [connection.discrepancy]
  have estimate := Gaussian.Norm.Sum.Bounds.normSq_sum_le connection.errors _ connection.bounded
  rw [connection.count_eq] at estimate
  exact estimate.trans_eq (by ring1)

end Connection
end RestoredEnergyBlock
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RestoredEnergyBlocks
