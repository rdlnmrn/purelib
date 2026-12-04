module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootCell
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootFamily
public import TestPurelib.LinearAlgebra.Matrix.RootCellCheck.Base
import Purelib.LinearAlgebra.SpectralFlow.Clusters.QuadraticEvent
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventZeroFactor
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Source
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Reading
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation.Scan
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation.Synthetic
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Tensor
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Tensor.Bounds
import Purelib.System.IO
import Purelib.RootIsolation.Newton.Extraction.Source
public import Purelib.RootIsolation.Newton.Extraction.Source.Replay
import Purelib.RootIsolation.Newton.Extraction.Geometry
public import Purelib.RootIsolation.Newton.Band.State
import Purelib.RootIsolation.State.WindingOne.Raw
import Purelib.RootIsolation.Subdivision.Raw.Grid.Elimination
import Purelib.RootIsolation.Subdivision.Raw.Selection
import Purelib.RootIsolation.Newton.Search.Dyadic

/-! Bounded execution of classified interior cell preparations. -/

public section

namespace TestPurelib.LinearAlgebra.Matrix.RootCellCheck

open Purelib.Geometry
open Purelib.LinearAlgebra renaming Matrix → MatrixOwner
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.SpectralFlow.Clusters
open Purelib.Riemann.RootContinuation.CoherentRoot
open Purelib.RootIsolation
open Purelib.RootIsolation.Newton.Extraction.Source
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Provenance
open Dense.Gaussian.Squarefree
open Purelib.RootIsolation.FTA.Positive
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_pos)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (pow_pos_direct)
open Dense.Gaussian.Bounds.Box.Exclusion

universe u

/-- Classify original candidates at one retained higher-factor event. -/
@[noinline] def checkConjugateCandidates (piece : RawPiece 2) (inventory : PieceDeterminantInventory piece)
    {preprocessing : Decomposition.Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (wanted : RootIndex factors) (bounded : Bool := false) (refine : Bool := false)
    (phase : Bool := false) (complete : Bool := false) : IO Unit := by
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  cases branch : (factors.get wanted.factor).result with
  | linear _ _ => exact throw (IO.userError "expected an algebraic event factor")
  | higher boxes degree =>
    let root := FactorRootCaches.higherRoot (roots.get wanted.factor) boxes degree branch wanted.root
    let cache := prepareCoefficients piece
    let view := prepareNormalized cache
    let source := prepareEventCandidateSource root view (FactorRootCaches.input (factors.get wanted.factor))
    let table := progressiveTail view root.value
    let numerical : Option {owner : Provenance.Algebraic.Sidecar root.value //
        owner.polynomial = (factors.get wanted.factor).entry.part.polynomial} :=
      if refine && !phase then
        let nonlinear : FTA.Squarefree.Input (factors.get wanted.factor).entry.part.polynomial :=
          ⟨(factors.get wanted.factor).entry.factor.squarefree, degree⟩
        let elimination := boxes.elimination (factors.get wanted.factor).entry.factor.degreePositive
        some (source.acceleratedEventOwner nonlinear elimination)
      else none
    exact do
      let box := (root.stateAt 0).box
      unless decide (piece.start < box.xLower ∧ box.xUpper < piece.stop) do
        throw (IO.userError "initial event owner is not certified inside the original piece")
      Purelib.System.IO.println s!"stage: conjugate candidate owners={source.indices.length}"
      let mut genuine := 0
      let mut apart := 0
      let mut unresolved := 0
      let mut nonmonomial := 0
      let mut retries := 0
      let mut position := 0
      for index in source.indices do
        Purelib.System.IO.println s!"stage: classifying conjugate candidate {position}"
        if bounded then
          let candidate := match numerical with
            | some owner => source.inspectCandidateWith index owner.val owner.property table rfl 1
            | none => source.inspectCandidate index table rfl 1
          let exhausted := source.inspectCandidate index table rfl 0
          unless candidate.attempt.spent == 1 && (candidate.evaluation.attempt 0).spent == 0 &&
              exhausted.complete.isNone do
            throw (IO.userError "candidate inspection spent an incorrect number of passes")
          if complete && position == 0 then
            let one : AlgebraicReading := ⟨Reading.exact 1,
              Provenance.Algebraic.Sidecar.ofRational (Provenance.Rational.Basic.RationalSidecar.exact 1)⟩
            let zero : AlgebraicReading := ⟨Reading.exact 0,
              Provenance.Algebraic.Sidecar.ofRational (Provenance.Rational.Basic.RationalSidecar.exact 0)⟩
            let bounded := TranslatedScan.prepare [zero, one] 1
            unless bounded.count == 1 && bounded.spent == 1 && bounded.firstApart.isNone do
              throw (IO.userError "translated coefficient scan lost its bounded zero prefix")
            let successful := TranslatedScan.prepare [zero, one] 2
            match successful.firstApart with
            | none => throw (IO.userError "translated coefficient scan did not certify the first apart coefficient")
            | some found =>
              unless found.1.val == 1 && successful.count == 1 && successful.spent == 2 do
                throw (IO.userError "translated coefficient scan changed its original coefficient order")
              if atOne : found.1.val = 1 then
                have higher : found.1.val < 2 := by rw [atOne]; decide
                let _excluded := successful.noHigherFinitePolynomial found 2 [one.1] higher
                pure ()
              else throw (IO.userError "positive-order scan did not retain its original position")
            match successful.coefficientOrder with
            | none => throw (IO.userError "successful translated scan lost its coefficient order")
            | some order =>
              unless order.result.1.val == 1 do
                throw (IO.userError "computed coefficient order changed its original index")
            match successful.polynomialOrder with
            | none => throw (IO.userError "positive-order scan lost finite-polynomial maximality")
            | some order =>
              unless order.order.result.1.val == 1 do
                throw (IO.userError "finite-polynomial order changed its original index")
            let headScan := TranslatedScan.prepare [one] 1
            match headScan.firstApart with
            | none => throw (IO.userError "apart constant was not retained")
            | some found =>
              if atHead : found.1.val = 0 then
                let prepared := headScan.preparedAtHead found atHead
                let _ := translated_noPositivePower one [] prepared
                pure ()
              else throw (IO.userError "apart constant changed its original index")
            let tiny := translateCoefficients one [one, one]
            match tiny with
            | [] => throw (IO.userError "affine translation lost the constant coefficient")
            | first :: _ =>
              unless first.2.residual.source.sample 0 == first.1.source.sample 0 &&
                  first.2.polynomial.natDegree > 0 do
                throw (IO.userError "affine translation lost its algebraic coefficient cache")
            let evaluation := candidate.evaluation
            let coordinate := Reading.exact 1
            let translated := evaluation.translated
            let exhausted := TranslatedScan.prepare translated 0
            unless exhausted.spent == 0 && exhausted.firstApart.isNone do
              throw (IO.userError "zero-budget translated scan did not retain its unresolved coefficients")
            Purelib.System.IO.println "stage: inspecting actual translated coefficient with one pass"
            match shape : translated with
            | [] => throw (IO.userError "actual translated characteristic has no coefficients")
            | first :: rest =>
              let inspected := TranslatedScan.prepare (first :: rest) 1
              match inspected with
              | .zero .. => throw (IO.userError "one-pass translated coefficient unexpectedly resolved to zero")
              | .reusedZero .. => throw (IO.userError "fresh translated scan unexpectedly reused a zero")
              | .apart .. => throw (IO.userError "one-pass translated coefficient unexpectedly resolved apart")
              | .reusedApart .. => throw (IO.userError "fresh scan unexpectedly reused apartness")
              | .unresolved _ _ _ observation _ _ =>
                match observation with
                | .coefficient _ _ _ inspection _ =>
                  match inspection.outcome with
                  | .inconclusive _ _ =>
                    let nextIndex := inspection.initial.state.nextIndex
                    let degree := first.2.polynomial.natDegree
                    Purelib.System.IO.println
                      (s!"stage: translated coefficient 0 unresolved nextIndex={nextIndex} " ++
                        s!"remaining={rest.length + 1} degree={degree}")
                  | _ => throw (IO.userError "unresolved translated scan lost its inconclusive observation")
                | _ => throw (IO.userError "unresolved translated scan lost its coefficient inspection")
                let original := shape.symm ▸ inspected
                match candidate.resumeTranslated original 1 with
                | some resumed =>
                    unless resumed.count == 1 && resumed.spent == 2 && resumed.firstApart.isNone do
                      throw (IO.userError "resumed scan lost its zero prefix or inspection accounting")
                    unless (candidate.translatedCoefficientOrder resumed).isNone do
                      throw (IO.userError "an unresolved candidate produced a coefficient order")
                    unless (candidate.evaluation.polynomialOrder resumed).isNone do
                      throw (IO.userError "an unresolved candidate produced a polynomial order")
                    match resumed.unresolvedObservation with
                    | none => throw (IO.userError "resumed scan lost its next unresolved observation")
                    | some ⟨next, nextObservation⟩ =>
                        match nextObservation with
                        | .coefficient _ _ _ nextInspection _ =>
                          match nextInspection.outcome with
                          | .inconclusive _ _ =>
                            let nextIndex := nextInspection.initial.state.nextIndex
                            Purelib.System.IO.println
                              (s!"stage: translated coefficient 1 unresolved nextIndex={nextIndex} " ++
                                s!"remaining={resumed.remaining.length} degree={next.2.polynomial.natDegree}")
                          | _ => throw (IO.userError "suffix lost its inconclusive coefficient observation")
                        | _ => throw (IO.userError "suffix lost its coefficient inspection")
                    let refined := resumed.resumeApart fun _ observation =>
                      match observation with
                      | .coefficient initial preparation attempt inspection inspectionEq =>
                        let retry := inspection.retry 1
                        match resultEq : retry.prepared? with
                        | none => none
                        | some prepared => some (.retried initial preparation attempt inspection inspectionEq
                            1 retry rfl prepared resultEq)
                      | _ => none
                    unless refined.count == resumed.count && refined.spent == resumed.spent do
                      throw (IO.userError "apartness refinement changed the retained prefix or scan work")
                    unless refined.retainedRetry == some (1, 1) do
                      throw (IO.userError "refined scan lost its bounded retry history")
                    match refined.firstApart with
                    | none => throw (IO.userError "one-retry original candidate remained unresolved")
                    | some found =>
                      unless found.1.val == 1 do
                        throw (IO.userError "refined original candidate lost its positive polynomial order")
                      match evaluation.polynomialOrder refined with
                      | none => throw (IO.userError "refined original candidate lost its polynomial order")
                      | some order =>
                        have same := evaluation.polynomialOrder_unique evaluation refined refined order order
                          (Equivalence.NamedEquivalent.refl _)
                        let _ := same
                        Purelib.System.IO.println "stage: one-retry original candidate has positive polynomial order"
                    let _ := resumed.factor coordinate
                | none => throw (IO.userError "candidate could not resume its genuine translated scan")
              unless inspected.spent == 1 do
                throw (IO.userError "actual translated scan lost its one-pass accounting")
            let factor := evaluation.scanTranslated_factor exhausted coordinate
            let _ := factor
            let readback := evaluation.translated_readback coordinate
            let _ := readback
            let actual := evaluateTranslated coordinate translated
            let direct := characteristicReadingAt view root.value root.geometric root.geometric_agrees table rfl
              (evaluation.candidate.reading.add coordinate)
            unless actual.source.sample 0 == direct.source.sample 0 do
              throw (IO.userError "translated candidate coefficients changed the original characteristic")
            Purelib.System.IO.println s!"stage: translated original candidate coefficients={translated.length}"
          match candidate.attempt with
          | .inspected _ observation _ =>
            match observation with
            | .geometric _ _ _ _ => apart := apart + 1
            | .monomial _ _ _ _ _ _ => genuine := genuine + 1
            | .coefficient _ _ test inspection _ =>
              match test with
              | .zero _ _ _ _ => pure ()
              | .noPower _ => nonmonomial := nonmonomial + 1
              | .nonconstant _ _ => nonmonomial := nonmonomial + 1
              match inspection.outcome with
              | .zero _ _ _ _ _ _ => genuine := genuine + 1
              | .prepared _ _ _ => apart := apart + 1
              | .inconclusive _ _ =>
                if phase && position == 1 then
                  Purelib.System.IO.println "stage: advance start"
                  let advanced := inspection.initial.state.advance
                  let stage : Nat := advanced.source
                  Purelib.System.IO.println s!"stage: advance complete source={stage}"
                  unless stage == 10 do
                    throw (IO.userError "diagnostic expected the original stage-10 request")
                  let track := boxes.isolation.trackAt wanted.root
                  let current := (root.stateAt 4).raw
                  let factor := (factors.get wanted.factor).entry.factor
                  let squarefree := factor.squarefree
                  let elimination := boxes.elimination (factors.get wanted.factor).entry.factor.degreePositive
                  let radius := Purelib.Data.Rat.Bounds.AccuracyRadius.accuracyRadius (stepTarget track 4)
                  let positive : 0 < radius := Purelib.Data.Rat.Bounds.AccuracyRadius.accuracyRadius_pos
                    (stepTarget_positive track 4)
                  Purelib.System.IO.println "stage: retained predecessor start"
                  let _ ← markObservation "stage: retained predecessor returned" current.box.anchor
                  Purelib.System.IO.println "stage: factor start"
                  let _ ← markObservation "stage: factor returned" factor
                  Purelib.System.IO.println "stage: elimination start"
                  let _ ← markObservation "stage: elimination returned" elimination
                  Purelib.System.IO.println "stage: accuracy start"
                  let _ ← markObservation "stage: accuracy returned" radius
                  let initial := Subdivision.Raw.Rebase.initial current
                  let threshold := Replay.threshold squarefree current radius
                  Purelib.System.IO.println "stage: extraction threshold start"
                  let _ ← markObservation "stage: extraction threshold returned" threshold
                  let depth := Subdivision.Raw.Request.refinementDepth initial threshold
                  Purelib.System.IO.println "stage: extraction depth start"
                  let _ ← markObservation "stage: extraction depth returned" depth
                  Purelib.System.IO.println s!"stage: extraction depth value={depth}"
                  Purelib.System.IO.println "stage: dyadic proposal start"
                  let proposal ← markObservation "stage: dyadic proposal returned"
                    (Newton.Search.Dyadic.attempt elimination current radius)
                  match proposal with
                  | some _ => Purelib.System.IO.println "stage: dyadic proposal accepted"
                  | none => Purelib.System.IO.println "stage: dyadic proposal unresolved"
                  if depth != 0 then
                    Purelib.System.IO.println "stage: first grid start"
                    let grid ← markObservation "stage: first grid returned"
                      (Subdivision.Raw.Grid.Elimination.safeRawFourGrid elimination initial)
                    Purelib.System.IO.println "stage: first winding selection start"
                    let child ← markObservation "stage: first winding selection returned"
                      (Subdivision.Raw.Selection.firstNonzeroChild grid)
                    let _ ← markObservation "stage: first child anchor returned" child.box.anchor
                  Purelib.System.IO.println "stage: extraction subdivision start"
                  let refined ← markObservation "stage: extraction subdivision returned"
                    (⟨Subdivision.Raw.Iteration.Forward.refineForwardN elimination depth initial, rfl⟩ :
                      Replay.Refined squarefree elimination current radius)
                  let extracted := Replay.source squarefree elimination current radius
                    positive refined
                  let _ ← markObservation "stage: extraction source anchor returned" extracted.source.box.anchor
                  Purelib.System.IO.println "stage: extraction geometry start"
                  let geometry := Newton.Extraction.Geometry.fromSource degree squarefree current positive extracted
                  let _ ← markObservation "stage: extraction geometry returned" (geometry.newton.point, geometry.radius)
                  Purelib.System.IO.println "stage: extraction band start"
                  let band := Newton.Band.Prepare.fromGeometry degree squarefree elimination current geometry
                  have replayEq := originalHigherTrackReplay (factors.get wanted.factor)
                    (inventory.isolation.positive_factor_origin observed wanted.factor) boxes degree branch wanted.root
                    (root.stateAt 4) radius positive refined
                  let _ := replayEq
                  let _ ← markObservation "stage: extraction band returned" band.band.box.anchor
                  Purelib.System.IO.println "stage: parameter sample start"
                  let parameter ← markObservation "stage: parameter sample returned" (root.geometric.sample stage)
                  Purelib.System.IO.println "stage: spectral sample start"
                  let spectral ← markObservation "stage: spectral sample returned"
                    (candidate.evaluation.candidate.reading.source.sample stage)
                  Purelib.System.IO.println "stage: bivariate evaluation start"
                  let combined ← markObservation "stage: bivariate evaluation returned"
                    (Dense.Bivariate.Basic.eval view.table spectral parameter)
                  Purelib.System.IO.println "stage: characteristic sample start"
                  let characteristic ← markObservation "stage: characteristic sample returned"
                    (candidate.evaluation.evaluation.source.sample stage)
                  unless characteristic == combined do
                    throw (IO.userError "diagnostic sample differs from the retained characteristic")
                  Purelib.System.IO.println "stage: ball start"
                  let ball ← markObservation "stage: ball returned"
                    ((Geometric.Preparation.sampledChannel candidate.evaluation.evaluation.source).name.process.ball
                      advanced.source)
                  Purelib.System.IO.println "stage: observation start"
                  let observation := Geometric.Preparation.inspectAt candidate.evaluation.evaluation.source _
                    candidate.evaluation.evaluation.equivalent advanced
                  let prepared ← markInspection observation fun current =>
                    match current.outcome with
                    | .prepared .. => true
                    | .inconclusive .. => false
                  let centerZero := observation.ball.center.re == 0
                  Purelib.System.IO.println s!"stage: observation center checked zero={centerZero}"
                  unless ball.radiusSq == observation.ball.radiusSq do
                    throw (IO.userError "diagnostic ball does not match the retained observation")
                  Purelib.System.IO.println s!"stage: observation prepared={prepared}"
                  return ()
                else if refine then
                  match candidate.retry 1 with
                  | none => throw (IO.userError "inconclusive candidate lost its retained inspection")
                  | some retry =>
                    unless retry.2.spent == 1 do
                      throw (IO.userError "candidate retry spent an incorrect number of observations")
                    retries := retries + 1
                    match retry.2.prepared? with
                    | some _ => apart := apart + 1
                    | none =>
                      if complete then
                        match candidate.complete with
                        | none => throw (IO.userError "retained candidate inspection was not completed")
                        | some completed =>
                          match completed.decision with
                          | .excluded identity =>
                            let comparison := identity.compare 0 0 1 (by decide)
                            Purelib.System.IO.println
                              s!"stage: completed zero compared at {comparison.leftIndex},{comparison.rightIndex}"
                            genuine := genuine + 1
                          | .prepared _ => apart := apart + 1
                      else unresolved := unresolved + 1
                else unresolved := unresolved + 1
        else
          let classification := source.classifyCandidate index table rfl
          match classification.resolution.decision with
          | .excluded _ => genuine := genuine + 1
          | .prepared _ => apart := apart + 1
        Purelib.System.IO.println s!"stage: conjugate candidate {position} classified"
        position := position + 1
      unless position == source.indices.length && genuine + apart + unresolved == position do
        throw (IO.userError "conjugate-event candidate inspection lost an original owner")
      unless bounded || (genuine == 2 && apart == 1) do
        throw (IO.userError "conjugate-event candidate classification did not retain two roots and one exclusion")
      unless !bounded || refine || (genuine == 1 && apart == 0 && unresolved == 2 && nonmonomial == 2) do
        throw (IO.userError "finite conjugate inspection changed its unresolved coefficient outcomes")
      unless !refine || complete || (retries == 2 && genuine == 1 && apart == 1 && unresolved == 1) do
        throw (IO.userError "candidate refinement lost an original owner or its checked outcome")
      unless !complete || (retries == 2 && genuine == 2 && apart == 1 && unresolved == 0) do
        throw (IO.userError "completed candidate inventory lost an original owner or its checked decision")
      Purelib.System.IO.println
        s!"stage: conjugate inventory genuine={genuine} apart={apart} unresolved={unresolved}"
      Purelib.System.IO.println s!"stage: nonmonomial={nonmonomial} retries={retries}"

end TestPurelib.LinearAlgebra.Matrix.RootCellCheck
