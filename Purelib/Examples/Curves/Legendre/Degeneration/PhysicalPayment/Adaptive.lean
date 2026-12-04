module

public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Riemann.Paths.PreparedPathTrace
public import Purelib.Riemann.Paths.PreparedTraceBudget
public import Purelib.Riemann.Paths.PreparedClearPathModels
public import Purelib.Riemann.Branches.PreparedSheetContinuation
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Riemann.RootContinuation.CheckedSquareRootPreparation
import Purelib.Riemann.RootContinuation.UniformSquareRootPreparation
import Purelib.Tactic.Ring
public import Purelib.Geometry.Path.Gaussian.Lifted.Basic

import Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment.LineFrames

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Adaptive subdivision and grid-trace acquisition for PhysicalPayment -/

namespace Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
set_option genInjectivity false in
/-- A completed adaptive subdivision with its actual terminal owner retained. -/
public structure AdaptiveResult {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (left : Endpoint) (owner : Owner (polynomial.eval (segment.pointAt left.parameter))) where
  /-- The ordered accepted requests and their original cached owners. -/
  subdivision : PreparedSheetContinuation.Subdivision segment within left owner
  /-- The cached final endpoint. -/
  endpoint : Endpoint
  /-- The final endpoint is the requested end of the edge. -/
  endpointOne : endpoint.parameter = 1
  /-- The cached endpoint agrees with the stored subdivision. -/
  endpointEq : subdivision.endpoint = endpoint
  /-- The owner computed at the final endpoint, retained without replay. -/
  terminalOwner : Owner (polynomial.eval (segment.pointAt endpoint.parameter))
  /-- The cached owner is the subdivision's actual terminal owner. -/
  terminalOwnerHeq : HEq terminalOwner subdivision.terminalOwner
  /-- All original requests fit the retained trace budget. -/
  fits : budget.RequestsFit left subdivision.requests

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
open Purelib.RootIsolation.SquareRoot.Preparation.Terminal in
/-- Prepend one paid cached step while preserving the actual terminal-owner cache. -/
private def adaptivePrepend {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (left : Endpoint) (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (request : PreparedSheetContinuation.StepRequest)
    (cached : PreparedSheetContinuation.CachedSource segment left owner request)
    (ordered : left.parameter ≤ request.endpoint.parameter)
    (movement : ClearSheetContinuation.variationBound segment left.parameter request.endpoint.parameter ≤
      budget.movementBudget)
    (diameter : request.rootDiameter ≤ budget.rootDiameter)
    (cachedSmall : ClearSheetContinuation.variationBound segment left.parameter request.endpoint.parameter <
      cached.preparedOwner.track.initial.clearance.bound)
    (canonicalSmall : ClearSheetContinuation.variationBound segment left.parameter request.endpoint.parameter <
      (PreparedSheetContinuation.prepared segment left owner request).track.initial.clearance.bound)
    (tail : AdaptiveResult segment within budget request.endpoint
      (PreparedSheetContinuation.advanceCached segment within left owner request cached cachedSmall)) :
    AdaptiveResult segment within budget left owner :=
  { subdivision := PreparedSheetContinuation.Subdivision.nextCached segment within left owner request cached
      ordered cachedSmall canonicalSmall tail.subdivision
    endpoint := tail.endpoint
    endpointOne := tail.endpointOne
    endpointEq := (PreparedSheetContinuation.Subdivision.nextCached_endpoint ..).trans tail.endpointEq
    terminalOwner := tail.terminalOwner
    terminalOwnerHeq := tail.terminalOwnerHeq.trans
      (prepend_terminal_heq segment within left owner request cached ordered cachedSmall canonicalSmall
        tail.subdivision)
    fits := by
      rw [PreparedSheetContinuation.Subdivision.nextCached_requests]
      exact ⟨diameter, movement, tail.fits⟩ }

open Purelib.Algebra in
open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
/-- Quartering a variation advances its geometric radius by one depth. -/
private theorem adaptiveQuarter_div_four (scale : Rational) (index : Nat) :
    quarterRadius (scale / 4) index = quarterRadius scale (index + 1) := by
  have scaleDiv : scale / 4 = scale * (1 / 4 : Rational) := by
    rw [Field.ExplicitField.div_eq_mul_inv, Field.ExplicitField.div_eq_mul_inv, Fraction.Field.one_mul]
  rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, scaleDiv, pow_succ]
  ring1

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
/-- Advance a leaf using its actual canonical prepared owner and the retained safe-depth bound. -/
private def adaptiveLeaf {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient)
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (report : Nat → String → IO Unit)
    (left right : Endpoint) (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (count : Nat)
    (ordered : left.parameter ≤ right.parameter)
    (movement : ClearSheetContinuation.variationBound segment left.parameter right.parameter ≤ budget.movementBudget)
    (small : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
      (PreparedSheetContinuation.prepared segment left owner
        ⟨right, budget.rootDiameter, budget.rootDiameter_positive⟩).track.initial.clearance.bound)
    (continuation : (next : Owner (polynomial.eval (segment.pointAt right.parameter))) →
      Nat → IO (AdaptiveResult segment within budget right next)) :
    IO (AdaptiveResult segment within budget left owner) := do
  report count "preparing canonical leaf"
  let request : PreparedSheetContinuation.StepRequest := ⟨right, budget.rootDiameter, budget.rootDiameter_positive⟩
  let cached := PreparedSheetContinuation.CachedSource.canonical segment left owner request
  if count < 3 || count % 128 == 0 then
    let preparedDigit := cached.preparedOwner.track.initial.box.xLower.num % 10
    report count s!"prepared canonical leaf, numerator remainder {preparedDigit}"
  let next := PreparedSheetContinuation.advanceCached segment within left owner request cached small
  if count < 3 || count % 128 == 0 then
    let nextDigit := next.track.initial.box.xLower.num % 10
    report count s!"advanced canonical leaf, numerator remainder {nextDigit}"
  let tail ← continuation next (count + 1)
  return adaptivePrepend segment within budget left owner request cached ordered movement le_rfl small small tail

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
/-- Attempt a whole interval with its actual already-prepared owner. -/
@[nospecialize] private def adaptiveDirectWithVariation {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (variationScale : Rational)
    (report : Nat → String → IO Unit)
    (left right : Endpoint) (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (readyCache : Decidable (PreparedSheetContinuation.AlreadyPrepared segment left owner
      ⟨left, budget.rootDiameter, budget.rootDiameter_positive⟩))
    (variation : Rational)
    (variationEq : ClearSheetContinuation.variationBound segment left.parameter right.parameter = variation)
    (count : Nat)
    (continuation : (next : Owner (polynomial.eval (segment.pointAt right.parameter))) →
      Nat → IO (AdaptiveResult segment within budget right next)) :
    IO (Option (AdaptiveResult segment within budget left owner)) := do
  let request : PreparedSheetContinuation.StepRequest := ⟨right, budget.rootDiameter, budget.rootDiameter_positive⟩
  let _ : Decidable (PreparedSheetContinuation.AlreadyPrepared segment left owner request) := readyCache
  if count == 128 then
    let ordering := decide (left.parameter ≤ right.parameter)
    let movementOk := decide (variation ≤ budget.movementBudget)
    let readyOk := match readyCache with
      | .isTrue _ => true
      | .isFalse _ => false
    let clearanceOk := decide (variation < owner.track.initial.clearance.bound)
    let interval := s!"{left.parameter.num}/{left.parameter.den} to {right.parameter.num}/{right.parameter.den}"
    report count (s!"interval {interval}: ordered={ordering} movement={movementOk} " ++
      s!"ready={readyOk} clearance={clearanceOk}")
    for factor in ([2, 4, 16, 256] : List Rational) do
      let widerEnd := left.parameter + factor * (right.parameter - left.parameter)
      let widerVariation := variationScale * (left.parameter - widerEnd) ^ 2
      let widerMovement := decide (widerVariation ≤ budget.movementBudget)
      let widerClearance := decide (widerVariation < owner.track.initial.clearance.bound)
      report count (s!"factor {factor.num}/{factor.den}, end {widerEnd.num}/{widerEnd.den}: " ++
        s!"movement={widerMovement} clearance={widerClearance}")
  if ordered : left.parameter ≤ right.parameter then
    if movementCache : variation ≤ budget.movementBudget then
      have movement : ClearSheetContinuation.variationBound segment left.parameter right.parameter ≤
          budget.movementBudget := by rw [variationEq]; exact movementCache
      if ready : PreparedSheetContinuation.AlreadyPrepared segment left owner request then
        if carriesCache : variation < owner.track.initial.clearance.bound then
          have carries : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
              owner.track.initial.clearance.bound := by rw [variationEq]; exact carriesCache
          let preparedEq := PreparedSheetContinuation.prepared_eq_self_of_ready segment left owner request ready carries
          let cached : PreparedSheetContinuation.CachedSource segment left owner request := ⟨owner, preparedEq.symm⟩
          have cachedSmall : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
              cached.preparedOwner.track.initial.clearance.bound := carries
          have canonicalSmall : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
              (PreparedSheetContinuation.prepared segment left owner request).track.initial.clearance.bound := by
            rw [preparedEq]
            exact carries
          report count "advancing ready owner"
          let next := PreparedSheetContinuation.advanceCached segment within left owner request cached cachedSmall
          if count < 3 || count % 128 == 0 then
            let nextDigit := next.track.initial.box.xLower.num % 10
            report count s!"advanced ready owner, numerator remainder {nextDigit}"
          let tail ← continuation next (count + 1)
          return some (adaptivePrepend segment within budget left owner request cached ordered movement
            le_rfl cachedSmall canonicalSmall tail)
        else return none
      else return none
    else return none
  else return none

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
/-- Attempt a direct move, computing its endpoint variation once. -/
private def adaptiveDirect {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (variationScale : Rational)
    (scaleEq : variationScale = Bounds.Box.denseLipschitzBound
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient)
    (report : Nat → String → IO Unit)
    (left right : Endpoint) (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (count : Nat)
    (continuation : (next : Owner (polynomial.eval (segment.pointAt right.parameter))) →
      Nat → IO (AdaptiveResult segment within budget right next)) :
    IO (Option (AdaptiveResult segment within budget left owner)) :=
  let variation := variationScale * (left.parameter - right.parameter) ^ 2
  have variationEq : ClearSheetContinuation.variationBound segment left.parameter right.parameter = variation := by
    dsimp [variation]
    rw [ClearSheetContinuation.variationBound_eq_denseLipschitz, scaleEq]
  adaptiveDirectWithVariation segment within budget variationScale report left right owner
    (inferInstance) variation variationEq count continuation

open Purelib.Polynomial in
open Purelib.Riemann.Branches in
open Purelib.Riemann.RootContinuation in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.RootIsolation.SquareRoot.Clearance in
set_option genInjectivity false in
/-- Hold the owner preparations shared by the candidate endpoints at a single adaptive step.

Each delayed preparation has the original source, current parameter and diameter. The readiness decisions
use those same owners and are independent of the requested endpoint. -/
private structure AdaptiveSource {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (left : Endpoint) (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (diameter : Rational) (diameterPositive : 0 < diameter) where
  /-- The original coefficient-strengthened source owner. -/
  strengthened : Thunk { candidate : Owner (polynomial.eval (segment.pointAt left.parameter)) //
    candidate = ExactQuadraticOwnerClearance.strengthenQuadraticOwner owner }
  /-- The original recentered source owner. -/
  moved : Thunk { candidate : Owner (polynomial.eval (segment.pointAt left.parameter)) //
    candidate = PreparedSheetContinuation.recentered owner }
  /-- The source's original independent diameter and clearance decision. -/
  ready : Decidable (PreparedSheetContinuation.AlreadyPrepared segment left owner
    ⟨left, diameter, diameterPositive⟩)
  /-- The original readiness decision for the retained recentered owner. -/
  movedReady : Thunk (Decidable (PreparedSheetContinuation.AlreadyPrepared segment left moved.get.val
    ⟨left, diameter, diameterPositive⟩))
  /-- The original checked preparation report for the source and diameter. -/
  checked : Thunk { report : CheckedSquareRootPreparation.Report segment left.parameter owner diameter //
    report = CheckedSquareRootPreparation.attempt segment left.parameter owner diameter }
  /-- The original uniform preparation of the same source. -/
  uniform : Thunk { candidate : Owner (polynomial.eval (segment.pointAt left.parameter)) //
    candidate = PreparedSheetContinuation.uniformPrepared segment left owner ⟨left, diameter, diameterPositive⟩ }

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Attempt a direct move using a carrying preparation of the given owner.

The checked candidate is retained only when it is the actual canonical preparation.
A noncarrying candidate is declined without evaluating the remaining retries. -/
private def adaptivePrepared {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (report : Nat → String → IO Unit)
    (left right : Endpoint) (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (source : AdaptiveSource segment left owner budget.rootDiameter budget.rootDiameter_positive)
    (variation : Rational)
    (variationEq : ClearSheetContinuation.variationBound segment left.parameter right.parameter = variation)
    (count : Nat)
    (continuation : (next : Owner (polynomial.eval (segment.pointAt right.parameter))) →
      Nat → IO (AdaptiveResult segment within budget right next)) :
    IO (Option (AdaptiveResult segment within budget left owner)) := do
  let request : PreparedSheetContinuation.StepRequest := ⟨right, budget.rootDiameter, budget.rootDiameter_positive⟩
  let _ : Decidable (PreparedSheetContinuation.AlreadyPrepared segment left owner request) := source.ready
  if ordered : left.parameter ≤ right.parameter then
    if movementCache : variation ≤ budget.movementBudget then
      have movement : ClearSheetContinuation.variationBound segment left.parameter right.parameter ≤
          budget.movementBudget := by rw [variationEq]; exact movementCache
      report count s!"preparing candidate {right.parameter.num}/{right.parameter.den}"
      let selected : Option { cached : PreparedSheetContinuation.CachedSource segment left owner request //
          ClearSheetContinuation.variationBound segment left.parameter right.parameter <
            cached.preparedOwner.track.initial.clearance.bound } ←
        if ready : PreparedSheetContinuation.AlreadyPrepared segment left owner request then do
          if carriesCache : variation < owner.track.initial.clearance.bound then
            have carries : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
                owner.track.initial.clearance.bound := by rw [variationEq]; exact carriesCache
            pure (some ⟨⟨owner, (PreparedSheetContinuation.prepared_eq_self_of_ready
              segment left owner request ready carries).symm⟩, carries⟩)
          else
            have carries : ¬ ClearSheetContinuation.variationBound segment left.parameter right.parameter <
                owner.track.initial.clearance.bound := by
              intro h
              apply carriesCache
              rw [← variationEq]
              exact h
            report count "checking strengthened ready owner"
            let strengthened := source.strengthened.get.val
            have strengthenedEq : strengthened = ExactQuadraticOwnerClearance.strengthenQuadraticOwner owner :=
              source.strengthened.get.property
            if strongCarriesCache : variation < strengthened.track.initial.clearance.bound then
              have strongCarries : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
                  strengthened.track.initial.clearance.bound := by rw [variationEq]; exact strongCarriesCache
              have originalCarries : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
                  (ExactQuadraticOwnerClearance.strengthenQuadraticOwner owner).track.initial.clearance.bound := by
                rw [← strengthenedEq]
                exact strongCarries
              pure (some ⟨⟨strengthened,
                strengthenedEq.trans (PreparedSheetContinuation.prepared_eq_strengthenQuadraticOwner_of_ready
                  segment left owner request ready carries originalCarries).symm⟩, strongCarries⟩)
            else
              have strongCarries : ¬ ClearSheetContinuation.variationBound segment left.parameter right.parameter <
                  strengthened.track.initial.clearance.bound := by
                intro h
                apply strongCarriesCache
                rw [← variationEq]
                exact h
              report count "strengthened candidate clearance declined"
              report count "checking first recentered owner"
              have originalMiss : ¬ ClearSheetContinuation.variationBound segment left.parameter right.parameter <
                  (ExactQuadraticOwnerClearance.strengthenQuadraticOwner owner).track.initial.clearance.bound := by
                rw [← strengthenedEq]
                exact strongCarries
              let moved := source.moved.get.val
              have movedEq : moved = PreparedSheetContinuation.recentered owner := source.moved.get.property
              let _ : Decidable (PreparedSheetContinuation.AlreadyPrepared segment left moved request) :=
                source.movedReady.get
              if movedReady : PreparedSheetContinuation.AlreadyPrepared segment left moved request then
                if movedCarriesCache : variation < moved.track.initial.clearance.bound then
                  have movedCarries : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
                      moved.track.initial.clearance.bound := by rw [variationEq]; exact movedCarriesCache
                  report count "recentered owner carries"
                  have originalReady : PreparedSheetContinuation.AlreadyPrepared segment left
                      (PreparedSheetContinuation.recentered owner) request := by
                    rw [← movedEq]
                    exact movedReady
                  have originalCarries : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
                      (PreparedSheetContinuation.recentered owner).track.initial.clearance.bound := by
                    rw [← movedEq]
                    exact movedCarries
                  pure (some ⟨⟨moved, movedEq.trans (PreparedSheetContinuation.prepared_eq_recentered_of_ready
                    segment left owner request ready carries originalMiss originalReady originalCarries).symm⟩,
                    movedCarries⟩)
                else
                  report count "recentered owner ready but clearance declined"
                  match found : PreparedSheetContinuation.coefficientRetry? segment left owner request moved with
                  | some candidate =>
                    report count "coefficient retry carries"
                    have selectedEq : PreparedSheetContinuation.prepared segment left owner request =
                        candidate.value := by
                      unfold PreparedSheetContinuation.prepared
                      rw [show PreparedSheetContinuation.preparationRetryCount = 33 by rfl,
                        PreparedSheetContinuation.preparedWithRetries_succ]
                      have baselineEq : PreparedSheetContinuation.baselinePrepared segment left owner request =
                          strengthened := by
                        unfold PreparedSheetContinuation.baselinePrepared
                          PreparedSheetContinuation.baselinePreparedWithThresholds
                          PreparedSheetContinuation.baselinePreparedWithCandidates
                        dsimp only [PreparedSheetContinuation.OwnerCandidates.build, Thunk.get]
                        rw [ite_eq_left ready, ite_eq_right carries]
                        exact strengthenedEq.symm
                      dsimp only
                      rw [baselineEq, ite_eq_right strongCarries]
                      rw [ite_eq_right (fun failed => failed.2 ready)]
                      rw [← movedEq]
                      rw [found]
                    pure (some ⟨⟨candidate.value, selectedEq.symm⟩, candidate.carries⟩)
                  | none =>
                    report count "coefficient retry declined"
                    pure none
              else
                report count "recentered owner not ready"
                match found : PreparedSheetContinuation.coefficientRetry? segment left owner request moved with
                | some candidate =>
                  report count "coefficient retry carries"
                  have selectedEq : PreparedSheetContinuation.prepared segment left owner request =
                      candidate.value := by
                    unfold PreparedSheetContinuation.prepared
                    rw [show PreparedSheetContinuation.preparationRetryCount = 33 by rfl,
                      PreparedSheetContinuation.preparedWithRetries_succ]
                    have baselineEq : PreparedSheetContinuation.baselinePrepared segment left owner request =
                        strengthened := by
                      unfold PreparedSheetContinuation.baselinePrepared
                        PreparedSheetContinuation.baselinePreparedWithThresholds
                        PreparedSheetContinuation.baselinePreparedWithCandidates
                      dsimp only [PreparedSheetContinuation.OwnerCandidates.build, Thunk.get]
                      rw [ite_eq_left ready, ite_eq_right carries]
                      exact strengthenedEq.symm
                    dsimp only
                    rw [baselineEq, ite_eq_right strongCarries]
                    rw [ite_eq_right (fun failed => failed.2 ready)]
                    rw [← movedEq]
                    rw [found]
                  pure (some ⟨⟨candidate.value, selectedEq.symm⟩, candidate.carries⟩)
                | none =>
                  report count "coefficient retry declined"
                  pure none
        else do
          report count "checking source candidate"
          let checked := source.checked.get
          match found : checked.val.value with
          | some candidate =>
            have foundOriginal := (congrArg (fun report => report.value) checked.property).symm.trans found
            if carriesCache : variation < candidate.value.track.initial.clearance.bound then
              have carries : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
                  candidate.value.track.initial.clearance.bound := by rw [variationEq]; exact carriesCache
              pure (some ⟨⟨candidate.value, (PreparedSheetContinuation.prepared_eq_checked_of_not_ready
                segment left owner request ready candidate foundOriginal carries).symm⟩, carries⟩)
            else
              report count "checked candidate clearance declined"
              pure none
          | none =>
            report count "checking uniform candidate"
            have foundOriginal := (congrArg (fun report => report.value) checked.property).symm.trans found
            let retained := source.uniform.get
            let uniform := retained.val
            if carriesCache : variation < uniform.track.initial.clearance.bound then
              have carries : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
                  uniform.track.initial.clearance.bound := by rw [variationEq]; exact carriesCache
              have baselineEq : PreparedSheetContinuation.baselinePrepared segment left owner request = uniform := by
                unfold PreparedSheetContinuation.baselinePrepared
                  PreparedSheetContinuation.baselinePreparedWithThresholds
                  PreparedSheetContinuation.baselinePreparedWithCandidates
                dsimp only [PreparedSheetContinuation.OwnerCandidates.build, Thunk.get]
                rw [ite_eq_right ready, foundOriginal]
                exact retained.property.symm
              have preparedEq : PreparedSheetContinuation.prepared segment left owner request = uniform := by
                unfold PreparedSheetContinuation.prepared
                rw [show PreparedSheetContinuation.preparationRetryCount = 33 by rfl,
                  PreparedSheetContinuation.preparedWithRetries_succ]
                dsimp only
                rw [baselineEq, ite_eq_left carries]
              pure (some ⟨⟨uniform, preparedEq.symm⟩, carries⟩)
            else
              report count "uniform candidate clearance declined"
              pure none
      match selected with
      | some ⟨cached, small⟩ =>
        have canonicalSmall : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
            (PreparedSheetContinuation.prepared segment left owner request).track.initial.clearance.bound := by
          rw [cached.preparedOwner_eq] at small
          exact small
        report count "advancing canonically prepared candidate"
        let next := PreparedSheetContinuation.advanceCached segment within left owner request cached small
        let tail ← continuation next (count + 1)
        return some (adaptivePrepend segment within budget left owner request cached ordered movement
          le_rfl small canonicalSmall tail)
      | none =>
        report count "prepared candidate clearance declined"
        return none
    else return none
  else return none

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
open Purelib.Approximation.Rational in
/-- Construct an adaptive interval on the retained safe dyadic depth.

A locally accepted move retains its actual owner and cache. A rejected move
is bisected, and the original clearance floor pays every terminal leaf. -/
private def adaptiveInterval {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (variationScale : Rational)
    (scaleEq : variationScale = Bounds.Box.denseLipschitzBound
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient)
    (report : Nat → String → IO Unit) :
    (depth : Nat) → (left right : Endpoint) →
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter))) →
    (count : Nat) →
    (ordered : left.parameter ≤ right.parameter) →
    (small : quarterRadius
      (ClearSheetContinuation.variationBound segment left.parameter right.parameter) depth <
      min budget.clearanceFloor budget.movementBudget) →
    ((next : Owner (polynomial.eval (segment.pointAt right.parameter))) →
      Nat → IO (AdaptiveResult segment within budget right next)) →
    IO (AdaptiveResult segment within budget left owner)
  | 0, left, right, owner, count, ordered, small, continuation => by
    have bound : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
        min budget.clearanceFloor budget.movementBudget := by
      rw [quarterRadius_eq_mul_pow, pow_zero,
        Data.Rat.Fraction.Field.mul_one_direct] at small
      exact small
    have movement := (bound.trans_le (Data.Rat.Fraction.Order.Basic.min_le_right _ _)).le
    let request : PreparedSheetContinuation.StepRequest := ⟨right, budget.rootDiameter, budget.rootDiameter_positive⟩
    have floorLe : budget.clearanceFloor ≤
        (PreparedSheetContinuation.prepared segment left owner request).track.initial.clearance.bound := by
      rw [budget.clearanceFloor_eq]
      exact (PreparedSheetContinuation.uniformPreparedClearanceFloor_le_predicted segment budget.rootDiameter).trans
        (PreparedSheetContinuation.preparedClearanceLower_le segment left owner request)
    have clearance : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
        (PreparedSheetContinuation.prepared segment left owner request).track.initial.clearance.bound :=
      (bound.trans_le (Data.Rat.Fraction.Order.Basic.min_le_left _ _)).trans_le floorLe
    exact adaptiveLeaf segment within budget report left right owner count ordered movement clearance continuation
  | depth + 1, left, right, owner, count, ordered, small, continuation => do
    match ← adaptiveDirect segment within budget variationScale scaleEq report left right owner count continuation with
    | some result => return result
    | none =>
      let middle : Endpoint := ⟨ClearSheetContinuation.midpoint left.parameter right.parameter,
        ClearSheetContinuation.midpoint_inside left.inside right.inside⟩
      have leftSmall : quarterRadius
          (ClearSheetContinuation.variationBound segment left.parameter middle.parameter) depth <
            min budget.clearanceFloor budget.movementBudget := by
        change quarterRadius
          (ClearSheetContinuation.variationBound segment left.parameter
            (ClearSheetContinuation.midpoint left.parameter right.parameter)) depth < _
        rw [ClearSheetContinuation.variationBound_left_midpoint, adaptiveQuarter_div_four]
        exact small
      have rightSmall : quarterRadius
          (ClearSheetContinuation.variationBound segment middle.parameter right.parameter) depth <
            min budget.clearanceFloor budget.movementBudget := by
        change quarterRadius
          (ClearSheetContinuation.variationBound segment
            (ClearSheetContinuation.midpoint left.parameter right.parameter) right.parameter) depth < _
        rw [ClearSheetContinuation.variationBound_midpoint_right, adaptiveQuarter_div_four]
        exact small
      adaptiveInterval segment within budget variationScale scaleEq report depth left middle owner count
        (ClearSheetContinuation.left_le_midpoint ordered) leftSmall (fun middleOwner nextCount =>
        adaptiveInterval segment within budget variationScale scaleEq report depth middle right middleOwner nextCount
          (ClearSheetContinuation.midpoint_le_right ordered) rightSmall continuation)

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
open Purelib.Approximation.Rational in
/-- Select the first safe move toward an endpoint, retaining its actual advanced owner. -/
private def adaptiveFirst {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (variationScale : Rational)
    (scaleEq : variationScale = Bounds.Box.denseLipschitzBound
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient)
    (report : Nat → String → IO Unit) :
    (depth : Nat) → (left right : Endpoint) →
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter))) →
    (count : Nat) →
    (ordered : left.parameter ≤ right.parameter) →
    (small : quarterRadius
      (ClearSheetContinuation.variationBound segment left.parameter right.parameter) depth <
      min budget.clearanceFloor budget.movementBudget) →
    ((endpoint : Endpoint) → (next : Owner (polynomial.eval (segment.pointAt endpoint.parameter))) →
      Nat → IO (AdaptiveResult segment within budget endpoint next)) →
    IO (AdaptiveResult segment within budget left owner)
  | 0, left, right, owner, count, ordered, small, continuation => by
    have bound : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
        min budget.clearanceFloor budget.movementBudget := by
      rw [quarterRadius_eq_mul_pow, pow_zero,
        Data.Rat.Fraction.Field.mul_one_direct] at small
      exact small
    have movement := (bound.trans_le (Data.Rat.Fraction.Order.Basic.min_le_right _ _)).le
    let request : PreparedSheetContinuation.StepRequest := ⟨right, budget.rootDiameter, budget.rootDiameter_positive⟩
    have floorLe : budget.clearanceFloor ≤
        (PreparedSheetContinuation.prepared segment left owner request).track.initial.clearance.bound := by
      rw [budget.clearanceFloor_eq]
      exact (PreparedSheetContinuation.uniformPreparedClearanceFloor_le_predicted segment budget.rootDiameter).trans
        (PreparedSheetContinuation.preparedClearanceLower_le segment left owner request)
    have clearance : ClearSheetContinuation.variationBound segment left.parameter right.parameter <
        (PreparedSheetContinuation.prepared segment left owner request).track.initial.clearance.bound :=
      (bound.trans_le (Data.Rat.Fraction.Order.Basic.min_le_left _ _)).trans_le floorLe
    exact adaptiveLeaf segment within budget report left right owner count ordered movement clearance
      (continuation right)
  | depth + 1, left, right, owner, count, ordered, small, continuation => do
    match ← adaptiveDirect segment within budget variationScale scaleEq report left right owner count
        (continuation right) with
    | some result => return result
    | none =>
      let middle : Endpoint := ⟨ClearSheetContinuation.midpoint left.parameter right.parameter,
        ClearSheetContinuation.midpoint_inside left.inside right.inside⟩
      have leftSmall : quarterRadius
          (ClearSheetContinuation.variationBound segment left.parameter middle.parameter) depth <
            min budget.clearanceFloor budget.movementBudget := by
        change quarterRadius
          (ClearSheetContinuation.variationBound segment left.parameter
            (ClearSheetContinuation.midpoint left.parameter right.parameter)) depth < _
        rw [ClearSheetContinuation.variationBound_left_midpoint, adaptiveQuarter_div_four]
        exact small
      adaptiveFirst segment within budget variationScale scaleEq report depth left middle owner count
        (ClearSheetContinuation.left_le_midpoint ordered) leftSmall continuation

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
open Purelib.Approximation.Rational in
/-- Restart a bounded wide-step search at each retained owner, with a total safe fallback. -/
private def wideTrace {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (variationScale : Rational)
    (scaleEq : variationScale = Bounds.Box.denseLipschitzBound
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient)
    (report : Nat → String → IO Unit)
    (safe : quarterRadius
      (ClearSheetContinuation.variationBound segment zeroEndpoint.parameter oneEndpoint.parameter) budget.depth <
        min budget.clearanceFloor budget.movementBudget) :
    Nat → (left : Endpoint) →
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter))) → Nat →
    IO (AdaptiveResult segment within budget left owner)
  | fuel, left, owner, count => do
    if done : left.parameter = 1 then
      return ⟨.stop left owner, left, done, rfl, owner, HEq.rfl, trivial⟩
    let fallback : IO (AdaptiveResult segment within budget left owner) := by
      have span : ClearSheetContinuation.variationBound segment left.parameter oneEndpoint.parameter ≤
          ClearSheetContinuation.variationBound segment zeroEndpoint.parameter oneEndpoint.parameter := by
        apply ClearSheetContinuation.variationBound_le_of_subinterval segment
        · exact left.inside.1
        · exact left.inside.2
        · exact le_rfl
      have small := (quarterRadius_scale_mono span budget.depth).trans_lt safe
      exact adaptiveInterval segment within budget variationScale scaleEq report budget.depth left oneEndpoint
        owner count left.inside.2 small (fun terminal _ => pure
          { subdivision := .stop oneEndpoint terminal
            endpoint := oneEndpoint
            endpointOne := rfl
            endpointEq := rfl
            terminalOwner := terminal
            terminalOwnerHeq := HEq.rfl
            fits := trivial })
    match fuel with
    | 0 => fallback
    | nextFuel + 1 =>
      have span : ClearSheetContinuation.variationBound segment left.parameter oneEndpoint.parameter ≤
          ClearSheetContinuation.variationBound segment zeroEndpoint.parameter oneEndpoint.parameter := by
        apply ClearSheetContinuation.variationBound_le_of_subinterval segment
        · exact left.inside.1
        · exact left.inside.2
        · exact le_rfl
      have small := (quarterRadius_scale_mono span budget.depth).trans_lt safe
      adaptiveFirst segment within budget variationScale scaleEq report budget.depth left oneEndpoint
        owner count left.inside.2 small (fun endpoint next nextCount =>
          wideTrace segment within budget variationScale scaleEq report safe nextFuel endpoint next nextCount)

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Search bounded indexed dyadic endpoints from the actual current owner. -/
private def gridFirst {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (variationScale : Rational)
    (scaleEq : variationScale = Bounds.Box.denseLipschitzBound
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient)
    (report : Nat → String → IO Unit)
    (left : Endpoint) (owner : Owner (polynomial.eval (segment.pointAt left.parameter)))
    (source : AdaptiveSource segment left owner budget.rootDiameter budget.rootDiameter_positive)
    (cursor count : Nat)
    (continuation : (nextCursor : Nat) → (endpoint : Endpoint) →
      (next : Owner (polynomial.eval (segment.pointAt endpoint.parameter))) → Nat →
      IO (AdaptiveResult segment within budget endpoint next)) :
    Nat → IO (Option (AdaptiveResult segment within budget left owner))
  | 0 => pure none
  | level + 1 => do
    let candidate := min (cursor + 2 ^ level - 1) (2 ^ budget.depth - 1)
    if bound : candidate < 2 ^ budget.depth then
      let endpoint := (ClearSheetContinuation.Subdivision.dyadicEdgeAt budget.depth
        zeroEndpoint oneEndpoint ⟨candidate, bound⟩).right
      if _forward : left.parameter < endpoint.parameter then
        let next := continuation (candidate + 1) endpoint
        let variation := variationScale * (left.parameter - endpoint.parameter) ^ 2
        have variationEq : ClearSheetContinuation.variationBound segment left.parameter endpoint.parameter =
            variation := by
          dsimp [variation]
          rw [ClearSheetContinuation.variationBound_eq_denseLipschitz, scaleEq]
        match ← adaptiveDirectWithVariation segment within budget variationScale report left endpoint owner
            source.ready variation variationEq count next with
        | some result => return some result
        | none =>
          match ← adaptivePrepared segment within budget report left endpoint owner source
              variation variationEq count next with
          | some result => return some result
          | none =>
            return ← gridFirst segment within budget variationScale scaleEq report left owner source
              cursor count continuation level
      else
        return ← gridFirst segment within budget variationScale scaleEq report left owner source
          cursor count continuation level
    else
      return ← gridFirst segment within budget variationScale scaleEq report left owner source
        cursor count continuation level

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
open Purelib.Approximation.Rational in
/-- Select a forward dyadic endpoint within retained movement and clearance bounds.

The depth is selected from the whole-segment variation and the given bounds. An intermediate larger stride is
tried first, with both candidates checked against the actual endpoint bounds. The selected endpoint still requires
its own prepared-owner acceptance before it can be advanced. -/
private def clearanceEndpoint {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (variationScale clearance : Rational) (left : Endpoint) (cursor : Nat) :
    Option { result : Fin (2 ^ budget.depth) × Rational //
      result.2 = variationScale * (left.parameter -
        (ClearSheetContinuation.Subdivision.dyadicEdgeAt budget.depth
          zeroEndpoint oneEndpoint result.1).right.parameter) ^ 2 } :=
    let depth := Geometric.Search.firstQuarterBelow budget.variation 0 (min budget.movementBudget clearance)
    let stride := 2 ^ (budget.depth - depth)
    let tryStride (length : Nat) : Option { result : Fin (2 ^ budget.depth) × Rational //
        result.2 = variationScale * (left.parameter -
          (ClearSheetContinuation.Subdivision.dyadicEdgeAt budget.depth
            zeroEndpoint oneEndpoint result.1).right.parameter) ^ 2 } :=
      let candidate := min (cursor + length - 1) (2 ^ budget.depth - 1)
      if bound : candidate < 2 ^ budget.depth then
        let index : Fin (2 ^ budget.depth) := ⟨candidate, bound⟩
        let endpoint := (ClearSheetContinuation.Subdivision.dyadicEdgeAt budget.depth
          zeroEndpoint oneEndpoint index).right
        let variation := variationScale * (left.parameter - endpoint.parameter) ^ 2
        if left.parameter < endpoint.parameter ∧ variation ≤ budget.movementBudget ∧ variation < clearance then
          some ⟨(index, variation), rfl⟩
        else none
      else none
    match tryStride (stride + stride / 2) with
    | some result => some result
    | none => tryStride stride

open Purelib.Polynomial in
open Purelib.Riemann.Paths in
open Purelib.Riemann.Paths.PreparedClearPathModels in
open Purelib.Riemann.Branches in
open Purelib.Approximation.Rational in
open Purelib.RootIsolation.SquareRoot.Clearance in
/-- Restart a finite indexed-grid search at each actual owner, retaining the original safe fallback. -/
public def gridTrace {polynomial : Geometry.ClearPath.GaussianPolynomial}
    {ambient : Geometry.Rational.Box} {start finish : Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (budget : PreparedTraceBudget segment zeroEndpoint oneEndpoint)
    (variationScale : Rational)
    (scaleEq : variationScale = Bounds.Box.denseLipschitzBound
      (ClearSheetContinuation.segmentPolynomial segment) ClearSheetContinuation.parameterAmbient)
    (report : Nat → String → IO Unit)
    (safe : quarterRadius
      (ClearSheetContinuation.variationBound segment zeroEndpoint.parameter oneEndpoint.parameter) budget.depth <
        min budget.clearanceFloor budget.movementBudget) :
    Nat → Nat → (left : Endpoint) →
    (owner : Owner (polynomial.eval (segment.pointAt left.parameter))) → Nat →
    IO (AdaptiveResult segment within budget left owner)
  | 0, _, left, owner, count =>
    wideTrace segment within budget variationScale scaleEq report safe 0 left owner count
  | fuel + 1, cursor, left, owner, count => do
    if done : left.parameter = 1 then
      return ⟨.stop left owner, left, done, rfl, owner, HEq.rfl, trivial⟩
    let request : PreparedSheetContinuation.StepRequest := ⟨left, budget.rootDiameter, budget.rootDiameter_positive⟩
    let moved : Thunk { candidate : Owner (polynomial.eval (segment.pointAt left.parameter)) //
        candidate = PreparedSheetContinuation.recentered owner } :=
      Thunk.mk fun _ => ⟨PreparedSheetContinuation.recentered owner, rfl⟩
    let source : AdaptiveSource segment left owner budget.rootDiameter budget.rootDiameter_positive :=
      { strengthened := Thunk.mk fun _ => ⟨ExactQuadraticOwnerClearance.strengthenQuadraticOwner owner, rfl⟩
        moved
        ready := inferInstance
        movedReady := Thunk.mk fun _ => inferInstance
        checked := Thunk.mk fun _ =>
          ⟨Riemann.RootContinuation.CheckedSquareRootPreparation.attempt segment left.parameter
            owner budget.rootDiameter, rfl⟩
        uniform := Thunk.mk fun _ => ⟨PreparedSheetContinuation.uniformPrepared segment left owner request, rfl⟩ }
    let next : (nextCursor : Nat) → (endpoint : Endpoint) →
        (nextOwner : Owner (polynomial.eval (segment.pointAt endpoint.parameter))) → Nat →
        IO (AdaptiveResult segment within budget endpoint nextOwner) :=
      fun nextCursor endpoint nextOwner nextCount =>
        gridTrace segment within budget variationScale scaleEq report safe fuel nextCursor endpoint nextOwner nextCount
    let fallback := gridFirst segment within budget variationScale scaleEq report left owner source
      cursor count next (budget.depth + 1)
    let _ : Decidable (PreparedSheetContinuation.AlreadyPrepared segment left owner request) := source.ready
    let selected ← if PreparedSheetContinuation.AlreadyPrepared segment left owner request then do
      let strengthened := source.strengthened.get.val
      let moved := source.moved.get.val
      let _ : Decidable (PreparedSheetContinuation.AlreadyPrepared segment left moved request) :=
        source.movedReady.get
      let clearance := if PreparedSheetContinuation.AlreadyPrepared segment left moved request then
        max strengthened.track.initial.clearance.bound moved.track.initial.clearance.bound
      else strengthened.track.initial.clearance.bound
      match clearanceEndpoint segment budget variationScale clearance left cursor with
      | none => fallback
      | some selected =>
        let index := selected.val.1
        let endpoint := (ClearSheetContinuation.Subdivision.dyadicEdgeAt budget.depth
          zeroEndpoint oneEndpoint index).right
        let advance := next (index.val + 1) endpoint
        have variationEq : ClearSheetContinuation.variationBound segment left.parameter endpoint.parameter =
            selected.val.2 := by
          calc
            _ = Bounds.Box.denseLipschitzBound (ClearSheetContinuation.segmentPolynomial segment)
                ClearSheetContinuation.parameterAmbient * (left.parameter - endpoint.parameter) ^ 2 := by
                  rw [ClearSheetContinuation.variationBound_eq_denseLipschitz]
            _ = variationScale * (left.parameter - endpoint.parameter) ^ 2 :=
              congrArg (fun scale => scale * (left.parameter - endpoint.parameter) ^ 2) scaleEq.symm
            _ = selected.val.2 := selected.property.symm
        match ← adaptiveDirectWithVariation segment within budget variationScale report left endpoint owner
            source.ready selected.val.2 variationEq count advance with
        | some result => pure (some result)
        | none =>
          match ← adaptivePrepared segment within budget report left endpoint owner source
              selected.val.2 variationEq count advance with
          | some result => pure (some result)
          | none => fallback
    else fallback
    match selected with
    | some result => return result
    | none => wideTrace segment within budget variationScale scaleEq report safe 0 left owner count


end Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment
