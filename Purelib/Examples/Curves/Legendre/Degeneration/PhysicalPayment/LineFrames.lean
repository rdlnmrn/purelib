module

import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
public import Purelib.Data.Gaussian.Components.Basic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.System.IO
public import Purelib.RootIsolation.SquareRoot.Grid.RootFrames
public import Purelib.Riemann.Paths.PreparedPathTrace
public import Purelib.Riemann.Paths.PreparedTraceBudget
public import Purelib.Riemann.Paths.PreparedClearPathModels
public import Purelib.Riemann.Branches.PreparedSheetContinuation
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.SquareRoot.Preparation.Terminal
public import Purelib.Riemann.RootContinuation.RootOwnerFrames
import Purelib.Riemann.RootContinuation.CheckedSquareRootPreparation
import Purelib.Riemann.RootContinuation.UniformSquareRootPreparation
public import Purelib.Geometry.Path.Gaussian.Lifted.Basic

import Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment.Fixture

/-! # Checked line-intersection root frames and observed attempt helpers -/

namespace Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Legendre
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel
open Steps.Acquisition.Quarter.Circuit
open Steps.Acquisition.Quarter
open Radial.Clearance.Envelope
open Purelib.Riemann.Meshes


open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.RootIsolation.SquareRoot.Grid in
/-- Build one root frame from the two original clear line occurrences. -/
@[expose] public def lineFrame {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    (vertical : Geometry.Grid.ClearGrid.VerticalLine polynomial ambient)
    (horizontal : Geometry.Grid.ClearGrid.HorizontalLine polynomial ambient) :
    RootFrames.RootFrameEntry polynomial :=
  let point := Data.Gaussian.Components.Basic.point vertical.coordinate horizontal.coordinate
  let segment : Geometry.ClearPath.ClearSegment polynomial ambient point point :=
    .horizontal vertical.coordinate vertical.coordinate horizontal.coordinate
      vertical.inside.1 vertical.inside.2 vertical.inside.1 vertical.inside.2 horizontal.clearance
  let nonzero := segment.start_eval_ne_zero
  let boxes := Riemann.RootContinuation.RootOwnerFrames.OwnerFrame.quadraticBoxes nonzero
  let frame := Riemann.RootContinuation.RootOwnerFrames.OwnerFrame.ofBoxesDyadic nonzero boxes
    (Riemann.RootContinuation.RootOwnerFrames.OwnerFrame.quadraticBoxes_support nonzero)
  ⟨point, frame.withDyadicQueries⟩

/-- Flush a marker when a retained construction stage starts or finishes. -/
public def progress (message : String) : IO Unit := do
  System.IO.println message
  (← IO.getStdout).flush

open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.RootIsolation.SquareRoot.Grid in
/-- Construct and retain one ordered row of checked line-intersection frames. -/
public def lineRow {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    (vertical : Geometry.Grid.ClearGrid.VerticalLine polynomial ambient) :
    (horizontal : List (Geometry.Grid.ClearGrid.HorizontalLine polynomial ambient)) →
      Nat → IO { entries : List (RootFrames.RootFrameEntry polynomial) //
        entries = horizontal.map (lineFrame vertical) }
  | [], _ => pure ⟨[], rfl⟩
  | horizontal :: tail, index => do
      progress s!"preparing line frame {index}"
      let entry := lineFrame vertical horizontal
      let first := entry.frame.owners (0 : Fin 2)
      let digit := first.track.initial.box.xLower.num % 10
      progress s!"retained line frame {index}, first numerator remainder {digit}"
      let rest ← lineRow vertical tail (index + 1)
      return ⟨entry :: rest.val, by rw [rest.property]; rfl⟩

open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.RootIsolation.SquareRoot.Grid in
/-- Construct the original frame rows concurrently and join them in grid order.

Each original vertical line supplies one finite independent row, and every
task is joined before the resulting entries are returned. -/
public def joinedLineRows {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    (horizontal : List (Geometry.Grid.ClearGrid.HorizontalLine polynomial ambient))
    (vertical : List (Geometry.Grid.ClearGrid.VerticalLine polynomial ambient)) :
    List (RootFrames.RootFrameEntry polynomial) :=
  let pending := vertical.map fun line =>
    Task.spawn (fun _ => horizontal.map (lineFrame line)) (prio := .dedicated)
  pending.flatMap fun row => row.get

open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.RootIsolation.SquareRoot.Grid in
/-- Joined frame rows preserve the original ordered line-intersection enumeration. -/
private theorem joinedLineRows_eq {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    (horizontal : List (Geometry.Grid.ClearGrid.HorizontalLine polynomial ambient))
    (vertical : List (Geometry.Grid.ClearGrid.VerticalLine polynomial ambient)) :
    joinedLineRows horizontal vertical = vertical.flatMap fun line => horizontal.map (lineFrame line) := by
  unfold joinedLineRows
  induction vertical with
  | nil => rfl
  | cons head tail ih =>
    change horizontal.map (lineFrame head) ++
      (tail.map fun line => Task.spawn (fun _ => horizontal.map (lineFrame line))
        (prio := .dedicated)).flatMap (fun row => row.get) =
      horizontal.map (lineFrame head) ++ tail.flatMap (fun line => horizontal.map (lineFrame line))
    rw [ih]

open Purelib.Data.List in
open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.RootIsolation.SquareRoot.Grid in
/-- Retain every original grid intersection and its independently checked root frame. -/
public def lineFrames {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    (grid : Geometry.Grid.ClearGrid polynomial ambient) : IO (RootFrames grid) := do
  let entries := joinedLineRows grid.horizontal grid.vertical
  progress s!"joined line-frame entries: {entries.length}"
  have covered : ∀ base, Geometry.Grid.FromStates.ContainsVertex grid base →
      base ∈ entries.map RootFrames.RootFrameEntry.point := by
    dsimp only [entries]
    rw [joinedLineRows_eq]
    intro base member
    rcases Map.mem_map.mp member.1 with ⟨vertical, verticalMember, verticalEq⟩
    rcases Map.mem_map.mp member.2 with ⟨horizontal, horizontalMember, horizontalEq⟩
    apply Map.mem_map.mpr
    refine ⟨lineFrame vertical horizontal, ?_, ?_⟩
    · exact Flatten.mem_flatMap.mpr ⟨vertical, verticalMember,
        Map.mem_map.mpr ⟨horizontal, horizontalMember, rfl⟩⟩
    · exact Data.Gaussian.Basic.ext verticalEq horizontalEq
  return ⟨entries, covered⟩

open Purelib.Polynomial in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
open Purelib.Riemann.Branches.PreparedSheetContinuation (StepRequest CachedSource prepared Subdivision advanceCached) in
/-- Prepending a cached step retains the exact terminal owner of its existing tail. -/
public theorem prepend_terminal_heq {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : StepRequest) (cached : CachedSource segment left owner request)
    (ordered : left.parameter ≤ request.endpoint.parameter)
    (cachedSmall : ClearSheetContinuation.variationBound segment left.parameter request.endpoint.parameter <
      cached.preparedOwner.track.initial.clearance.bound)
    (small : ClearSheetContinuation.variationBound segment left.parameter request.endpoint.parameter <
      (prepared segment left owner request).track.initial.clearance.bound)
    (remaining : Subdivision segment within request.endpoint
      (advanceCached segment within left owner request cached cachedSmall)) :
    HEq remaining.terminalOwner
      (Subdivision.nextCached segment within left owner request cached ordered cachedSmall small remaining
        ).terminalOwner := by
  cases cached with
  | mk retained same =>
      cases same
      rfl

open Purelib.Polynomial in
open Purelib.Geometry.Rational in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Paths.PreparedPathTrace in
open Purelib.Riemann.Branches in
open Purelib.RootIsolation in
open Purelib.RootIsolation.SquareRoot.Preparation.Terminal in
open Purelib.Approximation.Rational in
/-- Observe the first request while retaining its actual cache in the returned attempt. -/
public def observedAttempt {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (left : Endpoint)
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (requests : List PreparedSheetContinuation.StepRequest) (label : String) :
    IO (TerminalAcquisition.Attempt segment within left owner requests) :=
  match (motive := (rs : List PreparedSheetContinuation.StepRequest) →
    IO (TerminalAcquisition.Attempt segment within left owner rs)) requests with
  | [] => pure (.accepted ⟨.stop left owner, rfl, left, rfl, owner, HEq.rfl⟩)
  | request :: remaining => do
    progress s!"preparing first cached source {label}"
    let cached : PreparedSheetContinuation.CachedSource segment left owner request ←
      if ready : PreparedSheetContinuation.AlreadyPrepared segment left owner request then do
        progress s!"first source already prepared {label}"
        if carries : ClearSheetContinuation.variationBound segment left.parameter request.endpoint.parameter <
            owner.track.initial.clearance.bound then
          progress s!"first original owner carries {label}"
          pure ⟨owner, (PreparedSheetContinuation.prepared_eq_self_of_ready segment left owner request
            ready carries).symm⟩
        else
          progress s!"first ready owner needs strengthening {label}"
          pure (PreparedSheetContinuation.CachedSource.canonical segment left owner request)
      else do
        progress s!"first source not ready; checking candidate {label}"
        match found : (Riemann.RootContinuation.CheckedSquareRootPreparation.attempt segment left.parameter
            owner request.rootDiameter).value with
        | some candidate =>
          progress s!"first checked candidate returned {label}"
          if carries : ClearSheetContinuation.variationBound segment left.parameter request.endpoint.parameter <
              candidate.value.track.initial.clearance.bound then
            progress s!"first checked candidate carries {label}"
            pure ⟨candidate.value, (PreparedSheetContinuation.prepared_eq_checked_of_not_ready
              segment left owner request ready candidate found carries).symm⟩
          else
            progress s!"first checked candidate needs fallback {label}"
            pure (PreparedSheetContinuation.CachedSource.canonical segment left owner request)
        | none =>
          progress s!"first checked candidate absent; preparing uniform owner {label}"
          let uniform := PreparedSheetContinuation.uniformPrepared segment left owner request
          let uniformDigit := uniform.track.initial.box.xLower.num % 10
          progress s!"first uniform owner prepared {label}, numerator remainder {uniformDigit}"
          have baselineEq : PreparedSheetContinuation.baselinePrepared segment left owner request = uniform := by
            unfold PreparedSheetContinuation.baselinePrepared
              PreparedSheetContinuation.baselinePreparedWithThresholds
              PreparedSheetContinuation.baselinePreparedWithCandidates
            dsimp only [PreparedSheetContinuation.OwnerCandidates.build, Thunk.get]
            rw [ite_eq_right ready, found]
          if carries : ClearSheetContinuation.variationBound segment left.parameter request.endpoint.parameter <
              uniform.track.initial.clearance.bound then
            progress s!"first uniform owner carries {label}"
            have preparedEq : PreparedSheetContinuation.prepared segment left owner request = uniform := by
              unfold PreparedSheetContinuation.prepared
              rw [show PreparedSheetContinuation.preparationRetryCount = 33 by rfl,
                PreparedSheetContinuation.preparedWithRetries_succ]
              dsimp only
              rw [baselineEq, ite_eq_left carries]
            pure ⟨uniform, preparedEq.symm⟩
          else
            progress s!"first uniform owner needs retry {label}"
            have preparedEq : PreparedSheetContinuation.prepared segment left owner request =
                PreparedSheetContinuation.preparedWithRetries segment left
                  (PreparedSheetContinuation.recentered owner) request 32 := by
              unfold PreparedSheetContinuation.prepared
              rw [show PreparedSheetContinuation.preparationRetryCount = 33 by rfl,
                PreparedSheetContinuation.preparedWithRetries_succ]
              dsimp only
              rw [baselineEq, ite_eq_right carries]
              have quick : 32 + 1 = PreparedSheetContinuation.preparationRetryCount ∧
                  ¬ PreparedSheetContinuation.AlreadyPrepared segment left owner request := ⟨rfl, ready⟩
              rw [ite_eq_left quick]
              change (if ClearSheetContinuation.variationBound segment left.parameter request.endpoint.parameter <
                uniform.track.initial.clearance.bound then uniform else _) = _
              rw [ite_eq_right carries]
            progress s!"attempting first moving recenter {label}"
            let movedWithReset :
                { selected : Owner (polynomial.eval (segment.pointAt left.parameter)) //
                  selected = PreparedSheetContinuation.recentered owner } ×
                  Option (RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance.MovingRecenter
                    (polynomial.eval (segment.pointAt left.parameter)) owner) ←
              match movedFound :
                  RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance.movingRecenter? owner with
              | none => do
                progress s!"first moving recenter absent {label}"
                pure (⟨owner, by unfold PreparedSheetContinuation.recentered; rw [movedFound]⟩, none)
              | some reset => do
                progress s!"first moving recenter returned {label}"
                pure (⟨reset.owner,
                  (PreparedSheetContinuation.recentered_eq_of_movingRecenter_eq_some owner reset movedFound).symm⟩,
                  some reset)
            let moved := movedWithReset.1
            let movedDigit := moved.val.track.initial.box.xLower.num % 10
            progress s!"first recentered owner retained {label}, numerator remainder {movedDigit}"
            let diameterOk := decide (moved.val.track.initial.box.diagonalSq < request.rootDiameter)
            let predictedOk := decide (Riemann.RootContinuation.UniformSquareRootPreparation.predictedClearance
              segment request.rootDiameter ≤ moved.val.track.initial.clearance.bound)
            let ambientOk := decide (moved.val.track.initial.box.Refines
              (Riemann.RootContinuation.UniformSquareRootPreparation.rootAmbient segment))
            let carriesOk := decide (ClearSheetContinuation.variationBound segment left.parameter
              request.endpoint.parameter < moved.val.track.initial.clearance.bound)
            progress s!"recentered conditions {label}: diameter {diameterOk}, predicted {predictedOk}"
            progress s!"recentered conditions {label}: ambient {ambientOk}, carries {carriesOk}"
            if movedReady : PreparedSheetContinuation.AlreadyPrepared segment left moved.val request then
              progress s!"first recentered owner ready {label}"
              if movedCarries : ClearSheetContinuation.variationBound segment left.parameter
                  request.endpoint.parameter < moved.val.track.initial.clearance.bound then
                progress s!"first recentered owner carries {label}"
                have retryEq : PreparedSheetContinuation.preparedWithRetries segment left
                    (PreparedSheetContinuation.recentered owner) request 32 = moved.val := by
                  have selected : PreparedSheetContinuation.preparedWithRetries segment left moved.val request 32 =
                      moved.val := by
                    rw [show 32 = 31 + 1 by rfl, PreparedSheetContinuation.preparedWithRetries_succ]
                    have movedBaseline : PreparedSheetContinuation.baselinePrepared segment left moved.val request =
                        moved.val := by
                      unfold PreparedSheetContinuation.baselinePrepared
                        PreparedSheetContinuation.baselinePreparedWithThresholds
                        PreparedSheetContinuation.baselinePreparedWithCandidates
                      dsimp only [PreparedSheetContinuation.OwnerCandidates.build, Thunk.get]
                      rw [ite_eq_left movedReady, ite_eq_left movedCarries]
                    dsimp only
                    rw [movedBaseline, ite_eq_left movedCarries]
                  exact (congrArg (fun selected => PreparedSheetContinuation.preparedWithRetries segment left
                    selected request 32) moved.property).symm.trans selected
                pure ⟨moved.val, (preparedEq.trans retryEq).symm⟩
              else
                progress s!"first recentered owner does not carry {label}"
                let retry := PreparedSheetContinuation.preparedWithRetries segment left moved.val request 32
                have retryEq : retry = PreparedSheetContinuation.preparedWithRetries segment left
                    (PreparedSheetContinuation.recentered owner) request 32 := by
                  exact congrArg (fun selected => PreparedSheetContinuation.preparedWithRetries segment left
                    selected request 32) moved.property
                pure ⟨retry, (preparedEq.trans retryEq.symm).symm⟩
            else
              progress s!"first recentered owner not ready; checking candidate {label}"
              have finishBaseline (baseline : Owner (polynomial.eval (segment.pointAt left.parameter)))
                  (baselineEq : PreparedSheetContinuation.baselinePrepared segment left moved.val request = baseline)
                  (carries : ClearSheetContinuation.variationBound segment left.parameter
                    request.endpoint.parameter < baseline.track.initial.clearance.bound) :
                  PreparedSheetContinuation.CachedSource segment left owner request := by
                have selected : PreparedSheetContinuation.preparedWithRetries segment left moved.val request 32 =
                    baseline := by
                  rw [show 32 = 31 + 1 by rfl, PreparedSheetContinuation.preparedWithRetries_succ]
                  dsimp only
                  rw [baselineEq, ite_eq_left carries]
                have retryEq : PreparedSheetContinuation.preparedWithRetries segment left
                    (PreparedSheetContinuation.recentered owner) request 32 = baseline :=
                  (congrArg (fun selected => PreparedSheetContinuation.preparedWithRetries segment left
                    selected request 32) moved.property).symm.trans selected
                exact ⟨baseline, (preparedEq.trans retryEq).symm⟩
              match movedFound : (Riemann.RootContinuation.CheckedSquareRootPreparation.attempt segment
                  left.parameter moved.val request.rootDiameter).value with
              | some candidate =>
                progress s!"recentered checked candidate returned {label}"
                have movedBaseline : PreparedSheetContinuation.baselinePrepared segment left moved.val request =
                    candidate.value := by
                  unfold PreparedSheetContinuation.baselinePrepared
                    PreparedSheetContinuation.baselinePreparedWithThresholds
                    PreparedSheetContinuation.baselinePreparedWithCandidates
                  dsimp only [PreparedSheetContinuation.OwnerCandidates.build, Thunk.get]
                  rw [ite_eq_right movedReady, movedFound]
                if candidateCarries : ClearSheetContinuation.variationBound segment left.parameter
                    request.endpoint.parameter < candidate.value.track.initial.clearance.bound then
                  progress s!"recentered checked candidate carries {label}"
                  pure (finishBaseline candidate.value movedBaseline candidateCarries)
                else
                  throw (IO.userError s!"recentered checked candidate does not carry {label}")
              | none =>
                progress s!"recentered checked candidate absent; preparing uniform owner {label}"
                let uniform := PreparedSheetContinuation.uniformPrepared segment left moved.val request
                let uniformDigit := uniform.track.initial.box.xLower.num % 10
                progress s!"recentered uniform owner returned {label}, numerator remainder {uniformDigit}"
                have movedBaseline : PreparedSheetContinuation.baselinePrepared segment left moved.val request =
                    uniform := by
                  unfold PreparedSheetContinuation.baselinePrepared
                    PreparedSheetContinuation.baselinePreparedWithThresholds
                    PreparedSheetContinuation.baselinePreparedWithCandidates
                  dsimp only [PreparedSheetContinuation.OwnerCandidates.build, Thunk.get]
                  rw [ite_eq_right movedReady, movedFound]
                if uniformCarries : ClearSheetContinuation.variationBound segment left.parameter
                    request.endpoint.parameter < uniform.track.initial.clearance.bound then
                  progress s!"recentered uniform owner carries {label}"
                  pure (finishBaseline uniform movedBaseline uniformCarries)
                else
                  progress s!"attempting second moving recenter {label}"
                  let secondWithReset :
                      { selected : Owner (polynomial.eval (segment.pointAt left.parameter)) //
                        selected = PreparedSheetContinuation.recentered moved.val } ×
                        Option (RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance.MovingRecenter
                          (polynomial.eval (segment.pointAt left.parameter)) moved.val) ←
                    match secondFound :
                        RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance.movingRecenter? moved.val with
                    | none => do
                      progress s!"second moving recenter absent {label}"
                      pure (⟨moved.val, by unfold PreparedSheetContinuation.recentered; rw [secondFound]⟩, none)
                    | some reset => do
                      progress s!"second moving recenter returned {label}"
                      pure (⟨reset.owner,
                        (PreparedSheetContinuation.recentered_eq_of_movingRecenter_eq_some
                          moved.val reset secondFound).symm⟩, some reset)
                  let second := secondWithReset.1
                  let diameterOk := decide (second.val.track.initial.box.diagonalSq < request.rootDiameter)
                  let predicted := Riemann.RootContinuation.UniformSquareRootPreparation.predictedClearance
                    segment request.rootDiameter
                  let predictedOk := decide (predicted ≤ second.val.track.initial.clearance.bound)
                  let ambientOk := decide (second.val.track.initial.box.Refines
                    (Riemann.RootContinuation.UniformSquareRootPreparation.rootAmbient segment))
                  let variation := ClearSheetContinuation.variationBound segment left.parameter
                    request.endpoint.parameter
                  let clearance := second.val.track.initial.clearance.bound
                  let carriesOk := decide (variation < clearance)
                  progress s!"second conditions {label}: diameter {diameterOk}, predicted {predictedOk}"
                  progress s!"second conditions {label}: ambient {ambientOk}, carries {carriesOk}"
                  progress s!"second predicted bound {label}: {predicted.num}/{predicted.den}"
                  progress s!"second movement bound {label}: {variation.num}/{variation.den}"
                  progress s!"second clearance bound {label}: {clearance.num}/{clearance.den}"
                  match movedWithReset.2 with
                  | none => progress s!"first recenter retained original owner {label}"
                  | some reset =>
                    let comparison := (PreparedSheetContinuation.movingRecenterRootEquivalent owner reset).compare
                      0 0 1 (by decide)
                    progress s!"first reset root comparison {label}: {comparison.leftIndex}, {comparison.rightIndex}"
                  match secondWithReset.2 with
                  | none => progress s!"second recenter retained previous owner {label}"
                  | some reset =>
                    let comparison := (PreparedSheetContinuation.movingRecenterRootEquivalent moved.val reset).compare
                      0 0 1 (by decide)
                    progress s!"second reset root comparison {label}: {comparison.leftIndex}, {comparison.rightIndex}"
                  if secondReady : PreparedSheetContinuation.AlreadyPrepared segment left second.val request then
                    if secondCarries : variation < second.val.track.initial.clearance.bound then
                      have firstRetry :
                          PreparedSheetContinuation.preparedWithRetries segment left moved.val request 32 =
                          PreparedSheetContinuation.preparedWithRetries segment left
                            (PreparedSheetContinuation.recentered moved.val) request 31 := by
                        rw [show 32 = 31 + 1 by rfl, PreparedSheetContinuation.preparedWithRetries_succ]
                        dsimp only
                        rw [movedBaseline, ite_eq_right uniformCarries]
                        have notQuick : ¬ (31 + 1 = PreparedSheetContinuation.preparationRetryCount ∧
                            ¬ PreparedSheetContinuation.AlreadyPrepared segment left moved.val request) := by
                          intro impossible
                          have unequal : 31 + 1 ≠ PreparedSheetContinuation.preparationRetryCount := by decide
                          exact unequal impossible.1
                        rw [ite_eq_right notQuick]
                        have noCoefficient : PreparedSheetContinuation.coefficientRetry? segment left moved.val
                            request (PreparedSheetContinuation.recentered moved.val) = none := by
                           rw [PreparedSheetContinuation.coefficientRetry?,
                             PreparedSheetContinuation.coefficientRetryWithThresholds?,
                             PreparedSheetContinuation.coefficientRetryWithCandidates?, dite_eq_right movedReady]
                        rw [noCoefficient]
                      have secondRetry : PreparedSheetContinuation.preparedWithRetries segment left second.val
                          request 31 = second.val := by
                        rw [show 31 = 30 + 1 by rfl, PreparedSheetContinuation.preparedWithRetries_succ]
                        have secondBaseline : PreparedSheetContinuation.baselinePrepared segment left second.val
                            request = second.val := by
                          unfold PreparedSheetContinuation.baselinePrepared
                            PreparedSheetContinuation.baselinePreparedWithThresholds
                            PreparedSheetContinuation.baselinePreparedWithCandidates
                          dsimp only [PreparedSheetContinuation.OwnerCandidates.build, Thunk.get]
                          rw [ite_eq_left secondReady, ite_eq_left secondCarries]
                        dsimp only
                        rw [secondBaseline, ite_eq_left secondCarries]
                      have retryEq : PreparedSheetContinuation.preparedWithRetries segment left
                          (PreparedSheetContinuation.recentered owner) request 32 = second.val := by
                        exact (congrArg (fun selected => PreparedSheetContinuation.preparedWithRetries segment left
                          selected request 32) moved.property).symm.trans
                          (firstRetry.trans ((congrArg (fun selected =>
                            PreparedSheetContinuation.preparedWithRetries segment left selected request 31)
                            second.property).symm.trans secondRetry))
                      progress s!"second recentered owner carries {label}"
                      pure ⟨second.val, (preparedEq.trans retryEq).symm⟩
                    else
                      throw (IO.userError s!"second recentered owner does not carry {label}")
                  else
                    throw (IO.userError s!"second recentered owner is not ready {label}")
    let digit := cached.preparedOwner.track.initial.box.xLower.num % 10
    progress s!"prepared first cached source {label}, numerator remainder {digit}"
    if ordered : left.parameter ≤ request.endpoint.parameter then
      progress s!"checking first variation and clearance {label}"
      if cachedSmall : ClearSheetContinuation.variationBound segment left.parameter
          request.endpoint.parameter < cached.preparedOwner.track.initial.clearance.bound then
        progress s!"first variation and clearance accepted {label}"
        have small : ClearSheetContinuation.variationBound segment left.parameter
            request.endpoint.parameter < (PreparedSheetContinuation.prepared segment left owner
              request).track.initial.clearance.bound := by
          rw [cached.preparedOwner_eq] at cachedSmall
          exact cachedSmall
        let nextOwner := PreparedSheetContinuation.advanceCached segment within left owner request cached cachedSmall
        let nextDigit := nextOwner.track.initial.box.xLower.num % 10
        progress s!"advanced first cached owner {label}, numerator remainder {nextDigit}"
        match TerminalAcquisition.attempt segment within request.endpoint nextOwner remaining with
        | .declined failure =>
          progress s!"preferred tail declined {label}"
          pure (.declined (by
            cases PreparedSheetContinuation.CachedSource.eq_canonical cached
            rw [PreparedSheetContinuation.Subdivision.trySteps, dite_eq_left ordered, dite_eq_left cachedSmall]
            dsimp only
            rw [failure]))
        | .accepted tail =>
          progress s!"preferred tail accepted {label}"
          pure (.accepted
            { subdivision := PreparedSheetContinuation.Subdivision.nextCached segment within left
                owner request cached ordered cachedSmall small tail.subdivision
              success := by
                cases PreparedSheetContinuation.CachedSource.eq_canonical cached
                rw [PreparedSheetContinuation.Subdivision.trySteps, dite_eq_left ordered, dite_eq_left cachedSmall]
                dsimp only
                rw [tail.success]
              endpoint := tail.endpoint
              endpoint_eq := (PreparedSheetContinuation.Subdivision.nextCached_endpoint ..).trans tail.endpoint_eq
              terminalOwner := tail.terminalOwner
              terminalOwner_heq := tail.terminalOwner_heq.trans
                (prepend_terminal_heq segment within left owner request cached ordered cachedSmall small
                  tail.subdivision) })
      else
        progress s!"first variation and clearance declined {label}"
        pure (.declined (by
          cases PreparedSheetContinuation.CachedSource.eq_canonical cached
          rw [PreparedSheetContinuation.Subdivision.trySteps, dite_eq_left ordered, dite_eq_right cachedSmall]))
    else
      progress s!"first request ordering declined {label}"
      pure (.declined (by rw [PreparedSheetContinuation.Subdivision.trySteps, dite_eq_right ordered]))


end Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment
