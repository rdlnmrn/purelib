module
import Purelib.Roots.PreparedSheetContinuation.Congruence

import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.Continuation.RootPathTransport
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Roots.Continuation.PreparedTraceBudget
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Roots.PreparedSheetContinuation
import Purelib.Polynomial.ClearSheetContinuation
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.Continuation.UniformSquareRootPreparation
import Purelib.Approximation.Rational.SquareRoot.Radius.Dyadic
public import Purelib.Geometry.Path.Gaussian.Lifted.Basic

import Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment.Fixture
import Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment.LineFrames
import Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment.Adaptive

open Purelib.Polynomial
open Purelib.Roots

open Purelib.Roots.Continuation
open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Observed edge rows and diagnostic inspection entrypoints for PhysicalPayment -/

namespace Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Legendre
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus
open Purelib.Curves.Legendre.Periods
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel
open Steps.Acquisition.Quarter.Circuit
open Steps.Acquisition.Quarter
open Radial.Clearance.Envelope
open Purelib.Curves.Hyperelliptic.Meshes

open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Paths (PreparedTraceBudget) in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Roots in
open Purelib.Roots.SquareRoot.Preparation.Terminal in
open Purelib.Approximation.Rational in
/-- Prepare one original traced segment while retaining its selected acquisition. -/
private def observedSegment {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Geometry.Rational.Box}
    {start finish : Canonical} (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (owner : Owner (polynomial.eval start))
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint) (label : String) :
    IO (TracedSegment segment within owner) := do
  progress s!"using retained trace budget {label}"
  let initial := ownerAtStart segment owner
  have safe : quarterRadius
      (ClearSheetContinuation.variationBound segment zeroEndpoint.parameter oneEndpoint.parameter) budget.depth <
      min budget.clearanceFloor budget.movementBudget := by
    have safe := budget.leafSmall
    rw [budget.leafVariation_eq, budget.variation_eq] at safe
    exact safe
  let report (current : Nat) (message : String) : IO Unit := do
    if current < 3 || current % 128 == 0 then
      progress s!"adaptive {label}, step {current}: {message}"
  let variationScale := Bounds.Box.denseLipschitzBound
    (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient
  let retained ← gridTrace segment within budget variationScale rfl report safe
    (2 ^ budget.depth) 0 zeroEndpoint initial 0
  let prepared : CompleteSegment segment within owner :=
    ⟨retained.subdivision, by rw [retained.endpointEq]; exact retained.endpointOne⟩
  have finishEq : segment.pointAt retained.endpoint.parameter = finish := by
    rw [retained.endpointOne, Geometry.ClearPath.ClearSegment.pointAt_one]
  let terminal := Roots.SquareRoot.Owner.Transport.castOwnerParameter
    (congrArg polynomial.eval finishEq) retained.terminalOwner
  have terminalEq : terminal = prepared.finishOwner := by
    apply eq_of_heq
    exact (Roots.SquareRoot.Owner.Transport.castOwnerParameter_heq _ _).trans
      (retained.terminalOwnerHeq.trans prepared.finishOwner_heq_terminalOwner.symm)
  progress s!"adaptive trace accepted {label}"
  return TracedSegment.ofPrepared budget prepared retained.fits retained.subdivision.requests rfl terminal terminalEq

open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.Curves.Hyperelliptic.RootContinuation in
open Purelib.Curves.Hyperelliptic.Paths (PreparedTraceBudget) in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace in
/-- Trace and classify one original edge-transport row, retaining both results. -/
private def observedTransportRow {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Geometry.Rational.Box}
    {start finish : Canonical} (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (first : RootOwnerFrames.OwnerFrame (polynomial.eval start))
    (last : RootOwnerFrames.OwnerFrame (polynomial.eval finish)) (sheet : Fin 2)
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint) (label : String) :
    IO (RootPathTransport.TransportRow (.cons segment (.nil finish)) first last sheet) := do
  progress s!"tracing {label}"
  let part ← observedSegment segment within (first.owners sheet) budget label
  let traced := TracedPath.cons part (TracedPath.build (.nil finish) (.nil finish) part.finishOwner)
  let digit := traced.finishOwner.track.initial.box.xLower.num % 10
  progress s!"traced {label}, finish numerator remainder {digit}"
  progress s!"classifying {label}"
  let row := RootPathTransport.TransportRow.ofTraced last traced
  progress s!"classified {label}, target {row.target.val}"
  return row

open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.Roots.SquareRoot.Grid in
open Purelib.Curves.Hyperelliptic.RootContinuation in
open Purelib.Curves.Hyperelliptic.Paths (PreparedTraceBudget) in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
/-- Construct one actual reversible edge from its four retained transport rows. -/
private def observedEdge {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Geometry.Rational.Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} (frames : RootFrames grid)
    {start finish : Canonical} (edge : Geometry.Grid.Walks.Edge grid start finish) (index : Nat) :
    IO { entry : RootEdgeBank.RootEdgeEntry frames // entry.key = (start, finish) } := do
  let segment := edge.segment
  let reverse := BranchCutLifts.ClearSegment.reverse segment
  let first := frames.frameAt start edge.vertices.1
  let last := frames.frameAt finish edge.vertices.2
  let forwardBudget := PreparedTraceBudget.build segment zeroEndpoint oneEndpoint
  let reverseBudget := PreparedTraceBudget.build reverse zeroEndpoint oneEndpoint
  let f0 ← observedTransportRow segment edge.withinAmbient first last 0 forwardBudget s!"edge {index} forward 0"
  let f1 ← observedTransportRow segment edge.withinAmbient first last 1 forwardBudget s!"edge {index} forward 1"
  let reverseWithin := BranchCutLifts.ClearSegment.reverse_withinAmbient segment edge.withinAmbient
  let b0 ← observedTransportRow reverse reverseWithin last first 0 reverseBudget s!"edge {index} backward 0"
  let b1 ← observedTransportRow reverse reverseWithin last first 1 reverseBudget s!"edge {index} backward 1"
  let connection : RootEdges.RootEdge first last := ⟨segment, reverse, ⟨f0, f1⟩, ⟨b0, b1⟩⟩
  return ⟨⟨start, finish, edge.vertices.1, edge.vertices.2, connection⟩, rfl⟩

open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.Roots.SquareRoot.Grid in
/-- Retain an ordered row of actual edge transports and inspect both directions. -/
private def edgeRow {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} {frames : RootFrames grid}
    {α : Type} (key : α → Canonical × Canonical)
    (observe : (item : α) → Nat → IO { entry : RootEdgeBank.RootEdgeEntry frames //
      entry.key = key item }) :
    (items : List α) → Nat → IO { entries : List (RootEdgeBank.RootEdgeEntry frames) //
      entries.map RootEdgeBank.RootEdgeEntry.key = items.map key }
  | [], _ => pure ⟨[], rfl⟩
  | item :: tail, index => do
      progress s!"preparing root edge {index}"
      let result ← observe item index
      let entry := result.val
      let forward := entry.connection.forward.target (0 : Fin 2)
      let backward := entry.connection.backward.target (0 : Fin 2)
      progress s!"retained root edge {index}, forward {forward.val}, backward {backward.val}"
      let rest ← edgeRow key observe tail (index + 1)
      return ⟨entry :: rest.val, by
        change entry.key :: rest.val.map RootEdgeBank.RootEdgeEntry.key = _
        rw [result.property, rest.property]
        rfl⟩

open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.Roots.SquareRoot.Grid in
/-- Retain edge rows in the original interval and line order. -/
private def edgeRows {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} {frames : RootFrames grid}
    {α β : Type} (key : α → β → Canonical × Canonical)
    (observe : (interval : α) → (line : β) → Nat → IO { entry : RootEdgeBank.RootEdgeEntry frames //
      entry.key = key interval line })
    (lines : List β) :
    (intervals : List α) → Nat → IO { entries : List (RootEdgeBank.RootEdgeEntry frames) //
      entries.map RootEdgeBank.RootEdgeEntry.key =
        intervals.flatMap fun interval => lines.map (key interval) }
  | [], _ => pure ⟨[], rfl⟩
  | interval :: tail, index => do
      let row ← edgeRow (key interval) (observe interval) lines index
      let rest ← edgeRows key observe lines tail (index + lines.length)
      return ⟨row.val ++ rest.val, by
        rw [Data.List.Map.map_append, row.property, rest.property]
        rfl⟩

open Purelib.Data.Gaussian in
open Purelib.Data.List in
open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.Roots.SquareRoot.Grid in
/-- Materialize the original positive edge bank on the given retained frame bank.

Read the coordinate keys from the original intervals and lines. Construct
each transport once, with both coverage proofs using that retained entry. -/
public def lineEdges {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    {grid : Geometry.Grid.ClearGrid polynomial ambient} (frames : RootFrames grid) :
    IO (RootEdgeBank frames) := do
  let horizontal ← edgeRows
    (fun (interval : {item // item ∈ grid.xIntervals}) (line : {item // item ∈ grid.horizontal}) =>
      (Components.Basic.point interval.val.lower.coordinate line.val.coordinate,
        Components.Basic.point interval.val.upper.coordinate line.val.coordinate))
    (fun interval line => observedEdge frames (.horizontal interval.val interval.property line.val line.property))
    grid.horizontal.attach grid.xIntervals.attach 0
  let vertical ← edgeRows
    (fun (interval : {item // item ∈ grid.yIntervals}) (line : {item // item ∈ grid.vertical}) =>
      (Components.Basic.point line.val.coordinate interval.val.lower.coordinate,
        Components.Basic.point line.val.coordinate interval.val.upper.coordinate))
    (fun interval line => observedEdge frames (.vertical interval.val interval.property line.val line.property))
    grid.vertical.attach grid.yIntervals.attach horizontal.val.length
  let entries := horizontal.val ++ vertical.val
  have horizontalCoverage : ∀ interval ∈ grid.xIntervals, ∀ line ∈ grid.horizontal,
      (Components.Basic.point interval.lower.coordinate line.coordinate,
       Components.Basic.point interval.upper.coordinate line.coordinate) ∈
        entries.map RootEdgeBank.RootEdgeEntry.key := by
    dsimp only [entries]
    rw [Map.map_append, horizontal.property]
    intro interval adjacent line member
    apply Membership.mem_append.mpr
    apply Or.inl
    exact Flatten.mem_flatMap.mpr ⟨⟨interval, adjacent⟩, Attach.mem_attach _ _,
      Map.mem_map.mpr ⟨⟨line, member⟩, Attach.mem_attach _ _, rfl⟩⟩
  have verticalCoverage : ∀ interval ∈ grid.yIntervals, ∀ line ∈ grid.vertical,
      (Components.Basic.point line.coordinate interval.lower.coordinate,
       Components.Basic.point line.coordinate interval.upper.coordinate) ∈
        entries.map RootEdgeBank.RootEdgeEntry.key := by
    dsimp only [entries]
    rw [Map.map_append, vertical.property]
    intro interval adjacent line member
    apply Membership.mem_append.mpr
    apply Or.inr
    exact Flatten.mem_flatMap.mpr ⟨⟨interval, adjacent⟩, Attach.mem_attach _ _,
      Map.mem_map.mpr ⟨⟨line, member⟩, Attach.mem_attach _ _, rfl⟩⟩
  return ⟨entries, horizontalCoverage, verticalCoverage⟩

/-- Construct and inspect the third original vertical row of site-zero frames.

The returned row retains the original horizontal line order and the checked
root owner at each intersection. The readout consumes the same row entries. -/
public def inspectThirdRow : IO Unit := do
  let site : Fin 2 := 0
  let curve := Fibre.frameCurve (frame site)
  let base := FramedPuncturedGrid.ofData curve (selectedBranches site) (higher site)
  match base.bank.grid.vertical.drop 2 with
  | [] => throw (IO.userError "the original grid has no third vertical line")
  | vertical :: _ =>
    let row ← lineRow vertical base.bank.grid.horizontal 12
    have _ordered := row.property
    if row.val.length != 6 then
      throw (IO.userError "the original third frame row does not contain six entries")
    let checksum := row.val.foldl (fun (sum : Int) entry =>
      sum + (entry.frame.owners (0 : Fin 2)).track.initial.box.xLower.num % 10) 0
    progress s!"retained third frame row: {row.val.length}, owner checksum {checksum}"

open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Approximation.Rational in
/-- Compute the first endpoint of an ordered dyadic subdivision without constructing its remaining targets. -/
private def firstDyadicTarget : Nat → Endpoint → Endpoint → Endpoint
  | 0, _left, right => right
  | depth + 1, left, right =>
    let middle : Endpoint := ⟨ClearSheetContinuation.midpoint left.parameter right.parameter,
      ClearSheetContinuation.midpoint_inside left.inside right.inside⟩
    firstDyadicTarget depth left middle

open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Approximation.Rational in
/-- The first directly computed dyadic endpoint is the head of the original ordered target list. -/
private theorem firstDyadicTarget_head (depth : Nat) (left right : Endpoint) :
    ∃ tail, ClearSheetContinuation.Subdivision.dyadicTargets depth left right =
      firstDyadicTarget depth left right :: tail := by
  induction depth generalizing left right with
  | zero => exact ⟨[], rfl⟩
  | succ depth inductionHypothesis =>
    let middle : Endpoint := ⟨ClearSheetContinuation.midpoint left.parameter right.parameter,
      ClearSheetContinuation.midpoint_inside left.inside right.inside⟩
    obtain ⟨tail, equality⟩ := inductionHypothesis left middle
    refine ⟨tail ++ ClearSheetContinuation.Subdivision.dyadicTargets depth middle right, ?_⟩
    change ClearSheetContinuation.Subdivision.dyadicTargets depth left middle ++
      ClearSheetContinuation.Subdivision.dyadicTargets depth middle right =
        firstDyadicTarget depth left middle :: _
    rw [equality]
    rfl

open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Curves.Hyperelliptic.Branches in
/-- The first two dyadic targets can be obtained without constructing the remaining mesh.

For a positive subdivision depth, both targets are the first two occurrences
of the original ordered dyadic target list. -/
private theorem firstTwoDyadicTargets (depth : Nat) (left right : Endpoint) :
    ∃ tail, ClearSheetContinuation.Subdivision.dyadicTargets (depth + 1) left right =
      firstDyadicTarget (depth + 1) left right :: firstDyadicTarget depth left right :: tail := by
  induction depth generalizing left right with
  | zero => exact ⟨[], rfl⟩
  | succ depth ih =>
    let middle : Endpoint := ⟨ClearSheetContinuation.midpoint left.parameter right.parameter,
      ClearSheetContinuation.midpoint_inside left.inside right.inside⟩
    obtain ⟨tail, equality⟩ := ih left middle
    refine ⟨tail ++ ClearSheetContinuation.Subdivision.dyadicTargets (depth + 1) middle right, ?_⟩
    change ClearSheetContinuation.Subdivision.dyadicTargets (depth + 1) left middle ++
      ClearSheetContinuation.Subdivision.dyadicTargets (depth + 1) middle right =
        firstDyadicTarget (depth + 1) left middle :: firstDyadicTarget depth left middle :: _
    rw [equality]
    rfl

open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Approximation.Rational in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Check the coarser dyadic movement condition on the first original grid edge.

The budget is constructed from the same positive horizontal edge used by
the retained edge bank. The scalar readbacks distinguish the movement and
prepared-clearance floors and the caps of the actual preparation radius before
any subdivision is acquired. -/
public def inspectFirstEdgeFit : IO Unit := do
  let site : Fin 2 := 0
  let curve := Fibre.frameCurve (frame site)
  let base := FramedPuncturedGrid.ofData curve (selectedBranches site) (higher site)
  let grid := base.bank.grid
  match grid.xIntervals.attach, grid.horizontal.attach with
  | interval :: _, line :: _ =>
    let edge := Geometry.Grid.Walks.Edge.horizontal interval.val interval.property line.val line.property
    let budget := PreparedTraceBudget.build edge.segment zeroEndpoint oneEndpoint
    let preferred := Geometric.Search.firstQuarterBelow budget.variation 0 budget.movementBudget
    let clearanceDepth := Geometric.Search.firstQuarterBelow budget.variation 0 budget.clearanceFloor
    let margin := ClearSheetContinuation.squareRootDerivativeMargin edge.segment
    let derivativeCap := SquareRoot.Radius.Dyadic.Geometric.dyadicSquareRadius (margin / (72 * 8))
    let diameterCap := SquareRoot.Radius.Dyadic.Geometric.dyadicSquareRadius (budget.rootDiameter / 8)
    let radius := UniformSquareRootPreparation.preparationRadius edge.segment budget.rootDiameter
    progress s!"first edge preferred depth: {preferred}"
    progress s!"first edge clearance depth: {clearanceDepth}"
    progress s!"first edge combined depth: {budget.depth}"
    if floor : budget.clearanceFloor ≤ budget.movementBudget then
      have _floor := floor
      progress "prepared clearance floor is no greater than movement budget"
    else
      progress "movement budget is below prepared clearance floor"
    if same : radius = derivativeCap then
      have _same := same
      progress "derivative radius cap is active"
    if same : radius = diameterCap then
      have _same := same
      progress "diameter radius cap is active"
    if same : radius = (1 / 8 : Rational) then
      have _same := same
      progress "one-eighth radius cap is active"
    if fits : quarterRadius budget.variation 22 ≤ budget.movementBudget then
      have _proof := fits
      progress "first edge depth 22 satisfies the dyadic movement condition"
    else
      have _proof := fits
      progress "first edge depth 22 does not satisfy the dyadic movement condition"
  | _, _ => throw (IO.userError "the original grid has no first horizontal edge")

open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Approximation.Rational in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Advance the first dyadic child using the given segment's retained full trace budget. -/
private def observeSafeFirstChild {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Geometry.Rational.Box}
    {start finish : Canonical} (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (source : Owner (polynomial.eval (segment.pointAt zeroEndpoint.parameter)))
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint) :
    IO (Σ target : Endpoint, Σ transported : Owner (polynomial.eval (segment.pointAt target.parameter)),
      Σ advanced : Owner (polynomial.eval (segment.pointAt target.parameter)),
        PreparedSheetContinuation.NamedEquivalent
          (SquareRootTrackEquivalence.ownerRootName transported.parameterNonzero transported)
          (SquareRootTrackEquivalence.ownerRootName transported.parameterNonzero advanced)) := do
  let target := firstDyadicTarget budget.depth zeroEndpoint oneEndpoint
  let request : PreparedSheetContinuation.StepRequest :=
    ⟨target, budget.rootDiameter, budget.rootDiameter_positive⟩
  have small : ClearSheetContinuation.variationBound segment zeroEndpoint.parameter target.parameter <
      (PreparedSheetContinuation.prepared segment zeroEndpoint source request).track.initial.clearance.bound := by
    have safe := budget.meshSafe source (by decide)
    obtain ⟨tail, equality⟩ := firstDyadicTarget_head budget.depth zeroEndpoint oneEndpoint
    unfold PreparedSheetContinuation.Subdivision.DyadicMeshSafe
      PreparedSheetContinuation.Subdivision.dyadicRequests at safe
    rw [equality] at safe
    exact safe.2.1
  progress "preparing the certified first child"
  let cached := PreparedSheetContinuation.CachedSource.canonical segment zeroEndpoint source request
  let digit := cached.preparedOwner.track.initial.box.xLower.num % 10
  progress s!"prepared first child source, numerator remainder {digit}"
  let cachedSmall : ClearSheetContinuation.variationBound segment zeroEndpoint.parameter
      target.parameter < cached.preparedOwner.track.initial.clearance.bound := small
  let transported := Roots.SquareRoot.Clearance.ExactQuadraticOwnerClearance.reservedTransport
    cached.preparedOwner
    (segment.pointAt_eval_ne_zero target.parameter target.inside)
    ((ClearSheetContinuation.evaluation_variation_le segment within zeroEndpoint.parameter target.parameter
      zeroEndpoint.inside target.inside).trans_lt cachedSmall)
    (PreparedSheetContinuation.transportReserve segment zeroEndpoint request)
  let reserve := PreparedSheetContinuation.preparedClearanceLower segment zeroEndpoint request
  let advanced := PreparedSheetContinuation.retainedAtReserve transported reserve
  let advancedDigit := advanced.track.initial.box.xLower.num % 10
  progress s!"advanced certified first child, numerator remainder {advancedDigit}"
  let comparison := (PreparedSheetContinuation.sourceRootEquivalent segment zeroEndpoint source request).compare
    0 0 1 (by decide)
  progress s!"prepared source root comparison: {comparison.leftIndex}, {comparison.rightIndex}"
  let targetComparison := PreparedSheetContinuation.retainedAtReserveRootEquivalent transported reserve
  return ⟨target, transported, advanced, targetComparison⟩

open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Approximation.Rational in
/-- Retain the first two original dyadic steps and their trace-budget fit.

The full budget supplies the first prepared-owner clearance and the second
owner-independent clearance floor. Each step retains its own preparation,
and the second starts from the actual cached advancement of the first. -/
private def observeSafeFirstTwo {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (source : Owner (polynomial.eval (segment.pointAt zeroEndpoint.parameter)))
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint) (depth : Nat)
    (depthEq : budget.depth = depth + 1) :
    IO { steps : PreparedSheetContinuation.Subdivision segment within zeroEndpoint source //
      budget.RequestsFit zeroEndpoint steps.requests } := do
  let first := firstDyadicTarget (depth + 1) zeroEndpoint oneEndpoint
  let second := firstDyadicTarget depth zeroEndpoint oneEndpoint
  let firstRequest : PreparedSheetContinuation.StepRequest :=
    ⟨first, budget.rootDiameter, budget.rootDiameter_positive⟩
  let secondRequest : PreparedSheetContinuation.StepRequest :=
    ⟨second, budget.rootDiameter, budget.rootDiameter_positive⟩
  have stepEvidence : ∃ remaining,
      PreparedSheetContinuation.MeshSafe segment zeroEndpoint source (firstRequest :: secondRequest :: remaining) ∧
      budget.RequestsFit zeroEndpoint (firstRequest :: secondRequest :: remaining) := by
    obtain ⟨tail, targetsEq⟩ := firstTwoDyadicTargets depth zeroEndpoint oneEndpoint
    refine ⟨PreparedSheetContinuation.Subdivision.requestsAtDiameter budget.rootDiameter
      budget.rootDiameter_positive tail, ?_, ?_⟩
    · have safe := budget.meshSafe source (by decide)
      unfold PreparedSheetContinuation.Subdivision.DyadicMeshSafe
        PreparedSheetContinuation.Subdivision.dyadicRequests at safe
      rw [depthEq, targetsEq] at safe
      exact safe
    · have fits := budget.dyadicRequests_fit (by decide)
      unfold PreparedSheetContinuation.Subdivision.dyadicRequests at fits
      rw [depthEq, targetsEq] at fits
      exact fits
  have firstOrdered : zeroEndpoint.parameter ≤ first.parameter := by
    obtain ⟨_, safe, _⟩ := stepEvidence
    exact safe.1
  have firstSmall : ClearSheetContinuation.variationBound segment zeroEndpoint.parameter first.parameter <
      (PreparedSheetContinuation.prepared segment zeroEndpoint source firstRequest).track.initial.clearance.bound := by
    obtain ⟨_, safe, _⟩ := stepEvidence
    exact safe.2.1
  let firstCache := PreparedSheetContinuation.CachedSource.canonical segment zeroEndpoint source firstRequest
  have firstCachedSmall : ClearSheetContinuation.variationBound segment zeroEndpoint.parameter first.parameter <
      firstCache.preparedOwner.track.initial.clearance.bound := firstSmall
  let firstOwner := PreparedSheetContinuation.advanceCached segment within zeroEndpoint source
    firstRequest firstCache firstCachedSmall
  progress "advanced the first retained subdivision step"
  let firstDigit := firstOwner.track.initial.box.xLower.num % 10
  progress s!"first retained owner numerator remainder {firstDigit}"
  have secondOrdered : first.parameter ≤ second.parameter := by
    obtain ⟨_, safe, _⟩ := stepEvidence
    exact safe.2.2.1
  have secondSmall : ClearSheetContinuation.variationBound segment first.parameter second.parameter <
      (PreparedSheetContinuation.prepared segment first firstOwner secondRequest).track.initial.clearance.bound := by
    obtain ⟨_, safe, _⟩ := stepEvidence
    exact safe.2.2.2.1.trans_le
      (PreparedSheetContinuation.canonicalPredictedClearanceFloor_le_prepared segment first firstOwner secondRequest)
  let secondCache := PreparedSheetContinuation.CachedSource.canonical segment first firstOwner secondRequest
  have secondCachedSmall : ClearSheetContinuation.variationBound segment first.parameter second.parameter <
      secondCache.preparedOwner.track.initial.clearance.bound := secondSmall
  let secondOwner := PreparedSheetContinuation.advanceCached segment within first firstOwner
    secondRequest secondCache secondCachedSmall
  let secondDigit := secondOwner.track.initial.box.xLower.num % 10
  progress s!"second retained owner numerator remainder {secondDigit}"
  let tail := PreparedSheetContinuation.Subdivision.nextCached segment within first firstOwner
    secondRequest secondCache secondOrdered secondCachedSmall secondSmall (.stop second secondOwner)
  let steps := PreparedSheetContinuation.Subdivision.nextCached segment within zeroEndpoint source
    firstRequest firstCache firstOrdered firstCachedSmall firstSmall tail
  have fits : budget.RequestsFit zeroEndpoint steps.requests := by
    obtain ⟨_, _, fullFits⟩ := stepEvidence
    change budget.RequestsFit zeroEndpoint
      (PreparedSheetContinuation.Subdivision.nextCached segment within zeroEndpoint source
        firstRequest firstCache firstOrdered firstCachedSmall firstSmall tail).requests
    rw [PreparedSheetContinuation.Subdivision.nextCached_requests]
    change budget.RequestsFit zeroEndpoint (firstRequest ::
      (PreparedSheetContinuation.Subdivision.nextCached segment within first firstOwner
        secondRequest secondCache secondOrdered secondCachedSmall secondSmall (.stop second secondOwner)).requests)
    rw [PreparedSheetContinuation.Subdivision.nextCached_requests,
      PreparedSheetContinuation.Subdivision.requests_stop]
    exact ⟨fullFits.1, fullFits.2.1, fullFits.2.2.1, fullFits.2.2.2.1, trivial⟩
  return ⟨steps, fits⟩

open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Approximation.Rational in
/-- Advance the first child of the original edge at the retained full safety depth.

The child endpoint is computed directly; the full ordered mesh is used only in the safety proof. -/
public def inspectFirstSafeChild : IO Unit := do
  let curve := Fibre.frameCurve (frame 0)
  let base := FramedPuncturedGrid.ofData curve (selectedBranches 0) (higher 0)
  let grid := base.bank.grid
  match grid.xIntervals.attach, grid.horizontal.attach with
  | interval :: _, line :: _ =>
    let edge := Geometry.Grid.Walks.Edge.horizontal interval.val interval.property line.val line.property
    let budget := PreparedTraceBudget.build edge.segment zeroEndpoint oneEndpoint
    progress s!"safe first child depth: {budget.depth}"
    let first := lineFrame interval.val.lower line.val
    let source := ownerAtStart edge.segment (first.frame.owners (0 : Fin 2))
    let child ← observeSafeFirstChild edge.segment edge.withinAmbient source budget
    let comparison := child.2.2.2.compare 0 0 1 (by decide)
    progress s!"advanced owner root comparison: {comparison.leftIndex}, {comparison.rightIndex}"
  | _, _ => throw (IO.userError "the original grid has no first horizontal edge")

open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Approximation.Rational in
/-- Retain two consecutive certified steps on the original first horizontal edge.

The final scalar depth pays both the second owner's actual clearance and the
original movement budget against the whole-edge variation. -/
public def inspectFirstTwoSafeChildren : IO Unit := do
  let curve := Fibre.frameCurve (frame 0)
  let base := FramedPuncturedGrid.ofData curve (selectedBranches 0) (higher 0)
  let grid := base.bank.grid
  match grid.xIntervals.attach, grid.horizontal.attach with
  | interval :: _, line :: _ =>
    let edge := Geometry.Grid.Walks.Edge.horizontal interval.val interval.property line.val line.property
    let budget := PreparedTraceBudget.build edge.segment zeroEndpoint oneEndpoint
    match depthEq : budget.depth with
    | 0 => throw (IO.userError "the original edge has fewer than two dyadic children")
    | depth + 1 =>
      let first := lineFrame interval.val.lower line.val
      let source := ownerAtStart edge.segment (first.frame.owners (0 : Fin 2))
      let steps ← observeSafeFirstTwo edge.segment edge.withinAmbient source budget depth depthEq
      progress s!"retained subdivision step count: {steps.val.stepCount}"
      if steps.val.stepCount != 2 then
        throw (IO.userError "the retained subdivision does not have two steps")
      let digit := steps.val.terminalOwner.track.initial.box.xLower.num % 10
      progress s!"retained subdivision terminal numerator remainder {digit}"
      let actualDepth := Geometric.Search.firstQuarterBelow budget.variation 0
        (min steps.val.terminalOwner.track.initial.clearance.bound budget.movementBudget)
      progress s!"second owner clearance and movement depth: {actualDepth}"
  | _, _ => throw (IO.userError "the original grid has no first horizontal edge")

open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.Approximation.Rational in
/-- Check a movement-budgeted coarse request from the two-step original-edge continuation.

The request targets the first endpoint of the original movement-depth mesh.
Ordering, movement fit and actual prepared-owner clearance are checked for the
retained second owner before that request can be advanced. -/
public def inspectFirstCoarseAfterTwo : IO Unit := do
  let curve := Fibre.frameCurve (frame 0)
  let base := FramedPuncturedGrid.ofData curve (selectedBranches 0) (higher 0)
  let grid := base.bank.grid
  match grid.xIntervals.attach, grid.horizontal.attach with
  | interval :: _, line :: _ =>
    let edge := Geometry.Grid.Walks.Edge.horizontal interval.val interval.property line.val line.property
    let budget := PreparedTraceBudget.build edge.segment zeroEndpoint oneEndpoint
    match depthEq : budget.depth with
    | 0 => throw (IO.userError "the original edge has fewer than two dyadic children")
    | depth + 1 =>
      let first := lineFrame interval.val.lower line.val
      let source := ownerAtStart edge.segment (first.frame.owners (0 : Fin 2))
      let steps ← observeSafeFirstTwo edge.segment edge.withinAmbient source budget depth depthEq
      let current := steps.val.endpoint
      let owner := steps.val.terminalOwner
      let preferred := Geometric.Search.firstQuarterBelow budget.variation 0 budget.movementBudget
      let target := firstDyadicTarget preferred zeroEndpoint oneEndpoint
      let request : PreparedSheetContinuation.StepRequest :=
        ⟨target, budget.rootDiameter, budget.rootDiameter_positive⟩
      progress s!"coarse continuation depth: {preferred}"
      if ordered : current.parameter ≤ target.parameter then
        have _ordered := ordered
        progress "coarse continuation ordering accepted"
      else
        throw (IO.userError "coarse continuation ordering failed for the actual second endpoint")
      if fits : ClearSheetContinuation.variationBound edge.segment current.parameter target.parameter ≤
          budget.movementBudget then
        have _fits := fits
        progress "coarse continuation movement budget accepted"
      else
        throw (IO.userError "coarse continuation movement budget failed for the actual second endpoint")
      if ready : PreparedSheetContinuation.AlreadyPrepared edge.segment current owner request then
        have _ready := ready
        progress "actual second owner is ready for the coarse request"
      else
        progress "actual second owner is not ready for the coarse request"
      if carries : ClearSheetContinuation.variationBound edge.segment current.parameter target.parameter <
          owner.track.initial.clearance.bound then
        have _carries := carries
        progress "actual second owner carries the coarse request"
      else
        progress "actual second owner does not carry the coarse request"
      progress "preparing the coarse request from the actual second owner"
      let cached := PreparedSheetContinuation.CachedSource.canonical edge.segment current owner request
      if small : ClearSheetContinuation.variationBound edge.segment current.parameter target.parameter <
          cached.preparedOwner.track.initial.clearance.bound then
        let advanced := PreparedSheetContinuation.advanceCached edge.segment edge.withinAmbient current owner
          request cached small
        let digit := advanced.track.initial.box.xLower.num % 10
        progress s!"coarse request advanced; owner numerator remainder {digit}"
      else
        throw (IO.userError "coarse request exceeds the actual prepared-owner clearance")
  | _, _ => throw (IO.userError "the original grid has no first horizontal edge")

open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels in
open Purelib.Approximation.Rational in
/-- Attempt the first original edge using its retained whole-line clearance.

The original frame bank is acquired only when the movement-based request
schedule is small enough for this bounded execution. The safe fallback depth
also includes the separate prepared-clearance floor. -/
public def inspectFirstEdgeRow : IO Unit := do
  let curve := Fibre.frameCurve (frame 0)
  let base := FramedPuncturedGrid.ofData curve (selectedBranches 0) (higher 0)
  let grid := base.bank.grid
  match grid.xIntervals.attach, grid.horizontal.attach with
  | interval :: _, line :: _ =>
    let edge := Geometry.Grid.Walks.Edge.horizontal interval.val interval.property line.val line.property
    let budget := PreparedTraceBudget.build edge.segment zeroEndpoint oneEndpoint
    let depth := Geometric.Search.firstQuarterBelow budget.variation 0 budget.movementBudget
    progress s!"first edge preferred depth: {depth}"
    progress s!"first edge safe fallback depth: {budget.depth}"
    if depth ≤ 14 then
      let first := (lineFrame interval.val.lower line.val).frame
      let last := (lineFrame interval.val.upper line.val).frame
      let row ← observedTransportRow edge.segment edge.withinAmbient first last 0 budget "first edge forward 0"
      progress s!"retained first edge target: {row.target.val}"
    else
      progress "first edge exceeds the bounded request schedule"
  | _, _ => throw (IO.userError "the original grid has no first horizontal edge")

end Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment
