module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootCell
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootFamily
public import TestPurelib.LinearAlgebra.Matrix.RootCellCheck.Base
public import TestPurelib.LinearAlgebra.Matrix.RootCellCheck.Conjugate
public import TestPurelib.LinearAlgebra.Matrix.RootCellCheck.Family
import Purelib.LinearAlgebra.SpectralFlow.Clusters.QuadraticEvent
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventZeroScan
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventZeroFibre
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventZeroFactor
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCluster
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Source
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Cofactor
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Deflation
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Fibre
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Reading
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation.Scan
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation.Synthetic
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation.AlgebraicSynthetic
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Residual
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Tensor
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Tensor.Bounds
import Purelib.Approximation.Gaussian.Enclosure.Residual
import Purelib.System.IO
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Arithmetic
public import Purelib.RootIsolation.Newton.Extraction.Source.Replay
public import Purelib.RootIsolation.Newton.Band.State

open Purelib.Data.Rat.Geometric.QuarterRadius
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

/-- Exercise the original trailing-coefficient scan at a retained algebraic event. -/
@[noinline] def checkTrackedZeros {n : Nat} (piece : RawPiece n) (inventory : PieceDeterminantInventory piece)
    {preprocessing : Decomposition.Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (wanted : RootIndex factors) (chain : Chain [piece]) (expected : Nat) : IO Unit := by
  have ordered : piece.start ≤ piece.stop := by
    cases chain with
    | single order _ => exact order.le
  let cell : ParameterCell piece := ⟨piece.start, piece.stop, ordered, le_rfl, le_rfl⟩
  let meshes : PieceMeshes [piece] := .cons (.single cell) .nil
  let pieceIndex : Fin [piece].length := ⟨0, Nat.zero_lt_succ _⟩
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  cases branch : (factors.get wanted.factor).result with
  | linear _ _ => exact throw (IO.userError "expected a higher determinant factor")
  | higher boxes degree =>
    let root := FactorRootCaches.higherRoot (roots.get wanted.factor) boxes degree branch wanted.root
    let cache := prepareCoefficients piece
    let view := prepareNormalized cache
    let exhausted := meshes.locateRoot root pieceIndex 0 0
    let attempt := meshes.locateRoot root pieceIndex 0 1
    let emptyResult := trackedFactor_zeroScan meshes pieceIndex inventory observed wanted.factor
      boxes degree branch wanted.root cache view exhausted
    let result := trackedFactor_zeroScan meshes pieceIndex inventory observed wanted.factor
      boxes degree branch wanted.root cache view attempt
    exact do
      unless emptyResult.2.2.1.isNone && emptyResult.1.spent root pieceIndex (meshes.atIndex pieceIndex) == 0 do
        throw (IO.userError "coefficient scan lost its exhausted event attempt")
      match selected : result.2.2.1 with
      | none => throw (IO.userError "coefficient scan did not locate its original cell")
      | some located =>
        let payload : {occurrence : Purelib.Data.List.Search.Occurrence
              (cellFits (root.stateAt located.stage).box) (meshes.atIndex pieceIndex).cells //
                occurrence.entry = located.cell} ×'
            (scan : EventZeroScan root view.table.coeffs.reverse) ×'
            (scan = EventZeroScan.prepare root view.table.coeffs.reverse) := by
          have retained := result.2.2.2.2
          rw [selected] at retained
          exact retained
        let scan := payload.2.1
        unless payload.1.val.index.val == 0 && located.stage == 0 &&
            result.1.spent root pieceIndex (meshes.atIndex pieceIndex) == 1 &&
            scan.count == expected && scan.unresolvedCoefficients.length == n + 1 - expected do
          throw (IO.userError "coefficient scan lost its original count, suffix or cell")
        for index in List.ofFn (fun index : Fin scan.count => index) do
          let comparison := (scan.zeroAt index).compare 0 0 1 (by decide)
          Purelib.System.IO.println
            s!"stage: coefficient {index.val} at tracked root compared at {comparison.leftIndex}"
        let table := progressiveTail view root.value
        match residualEq : scan.residualReading with
        | none => throw (IO.userError "expected an unresolved residual coefficient")
        | some reading =>
          let state := Name.Coherent.Refinement.State.initial (Geometric.Preparation.sampledChannel reading.source)
          let fibreAttempt : (state : Geometric.Preparation.State reading.source) →
              (observation : Geometric.Preparation.Observation
                reading.source reading.channel reading.agreement state) ×'
                match observation.outcome with
                | .inconclusive _ => PUnit
                | .prepared _ _ _ =>
                  Division.Prepared (eventPolynomial root
                    (Reading.exact 0)
                    scan.unresolvedCoefficients).channel ×'
                  scan.CharacteristicDivisibility root view table rfl := by
            have candidate := scan.attemptZeroFibre root view table rfl
            rw [residualEq] at candidate
            exact candidate
          let result := fibreAttempt state
          match outcomeEq : result.1.outcome with
          | .prepared separated _ _ =>
            let evidence : Division.Prepared (eventPolynomial root
                (Reading.exact 0)
                scan.unresolvedCoefficients).channel ×'
                scan.CharacteristicDivisibility root view table rfl := by
              have candidate := result.2
              rw [outcomeEq] at candidate
              exact candidate
            let order := evidence.2.order
            unless order.position.val == expected do
              throw (IO.userError "characteristic coefficient order lost its original position")
            let shift := evidence.2.coefficientShift scan.count
            let shiftComparison := shift.compare 0 0 1 (by decide)
            Purelib.System.IO.println s!"stage: cached residual coefficient compared at {shiftComparison.leftIndex}"
            let factor := order.factor (Reading.exact 1)
            let factorComparison := factor.compare 0 0 1 (by decide)
            Purelib.System.IO.println s!"stage: factor comparison {factorComparison.leftIndex}"
            let slice := prepareSpectralSlice cache 0
            let zeroSlot := trackedFactor_zeroSlot inventory observed wanted.factor boxes degree branch wanted.root
              cache view slice table rfl scan evidence.1
            let zeroComparison := zeroSlot.2.compare 0 0 1 (by decide)
            Purelib.System.IO.println s!"stage: zero comparison {zeroComparison.leftIndex}"
            let direct : (state : Geometric.Preparation.State reading.source) → (ball : Enclosure.Ball) →
                Geometric.Preparation.Readback reading.source state ball → (separated : ball.Separated) →
                (start : Nat) →
                let lower := (Enclosure.Residual.apartOfCenter ball separated).lowerSq / 4
                (stage : Nat) ×' (start ≤ stage) ×' (0 < lower) ×'
                  (∀ index, stage ≤ index → lower ≤ normSq
                    ((eventPolynomial root (Reading.exact 0) scan.unresolvedCoefficients).source.sample index)) := by
              have candidate := scan.directResidualTail
              rw [residualEq] at candidate
              exact candidate
            let tail := direct result.1.state result.1.ball result.1.readback separated 0
            Purelib.System.IO.println s!"stage: residual tail index {tail.1}"
            let rootSample := root.geometric.sample tail.1
            Purelib.System.IO.println
              s!"stage: root sample zero coordinates {rootSample.re == 0},{rootSample.im == 0}"
            match scan.unresolvedCoefficients with
            | [] => throw (IO.userError "prepared residual has no original coefficient")
            | coefficient :: _ =>
              let value := coefficient.eval rootSample
              Purelib.System.IO.println s!"stage: coefficient zero coordinates {value.re == 0},{value.im == 0}"
            let sample := (eventPolynomial root (Reading.exact 0) scan.unresolvedCoefficients).source.sample
              tail.1
            Purelib.System.IO.println s!"stage: original sample zero coordinates {sample.re == 0},{sample.im == 0}"
            unless (Enclosure.Residual.apartOfCenter result.1.ball separated).lowerSq / 4 ≤ normSq sample do
              throw (IO.userError "original residual sample lost its certified lower bound")
            unless zeroSlot.1.val == 0 do
              throw (IO.userError "zero slot did not retain its first certified prefix index")
            Purelib.System.IO.println
              s!"stage: residual separated; comparisons {factorComparison.leftIndex},\
                {zeroComparison.leftIndex},{tail.1}"
          | .inconclusive _ => throw (IO.userError "residual coefficient separation was inconclusive")
        Purelib.System.IO.println s!"stage: dimension {n} certified trailing coefficients={scan.count}"

/-- Check the located original candidate and its finite characteristic classification. -/
@[noinline] private def checkLocatedCandidate {piece : RawPiece 2} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Rational.Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index)
    (table : Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable)
    (tableEq : table = progressiveTail view root.value) : IO Unit := do
  let exactZero := Residual.exact 0
  let zeroResolution := Residual.Origin.resolveMonomial exactZero
  match zeroResolution with
  | .monomial .. => Purelib.System.IO.println "stage: exact linear zero certified"
  | _ => throw (IO.userError "exact linear zero did not use its checked monomial")
  let exactOne := Residual.exact 1
  let oneResolution := Residual.Origin.resolveMonomial exactOne
  match oneResolution with
  | .geometric .. => Purelib.System.IO.println "stage: exact nonzero separated before coefficients"
  | _ => throw (IO.userError "exact nonzero missed its original separated observation")
  let zeroInitial := Geometric.Preparation.inspectInitial exactZero.source _ exactZero.equivalent
  let zeroInspection := Residual.Origin.inspect exactZero zeroInitial
  let zeroRetry := zeroInspection.retry 1
  unless zeroRetry.spent == 1 && zeroRetry.prepared?.isNone do
    throw (IO.userError "exact zero retry did not retain its exhausted observation")
  let oneInitial := Geometric.Preparation.inspectInitial exactOne.source _ exactOne.equivalent
  let oneInspection := Residual.Origin.inspect exactOne oneInitial
  let oneRetry := oneInspection.retry 1
  unless oneRetry.spent == 0 && oneRetry.prepared?.isSome do
    throw (IO.userError "separated exact retry did not retain its prepared observation")
  Purelib.System.IO.println "stage: exact retries retained exhausted and prepared outcomes"
  let oneOrigin := Residual.Origin.prepare exactOne
  match Residual.Origin.inspectMonomial exactOne oneOrigin.origin with
  | .noPower _ => Purelib.System.IO.println "stage: non-monomial zero test retained its mismatch"
  | _ => throw (IO.userError "nonzero linear polynomial was incorrectly classified as a zero monomial")
  Purelib.System.IO.println "stage: preparing candidate evaluation"
  let prepared := candidate.prepareEvaluation table tableEq
  let evaluationDegree := prepared.bounds.pencil.polynomial.natDegree
  Purelib.System.IO.println s!"stage: candidate evaluation degree={evaluationDegree}"
  let resolved := prepared.resolve
  match resolved with
  | .monomial .. => Purelib.System.IO.println "stage: candidate zero monomial checked"
  | _ => throw (IO.userError "candidate evaluator did not retain its checked monomial branch")
  match resolved.decision with
  | .prepared _ => throw (IO.userError "the located original candidate was classified as apart")
  | .excluded identity =>
    let comparison := identity.compare 0 0 1 (by decide)
    Purelib.System.IO.println
      s!"stage: located original candidate certified at {comparison.leftIndex},{comparison.rightIndex}"
  Purelib.System.IO.println "stage: classifying original candidate indices"
  let classifications := source.classifyCandidates table tableEq
  let mut genuine := 0
  let mut apart := 0
  for entry in classifications do
    match entry.2.resolution.decision with
    | .excluded _ => genuine := genuine + 1
    | .prepared _ => apart := apart + 1
  unless classifications.length == source.indices.length && genuine == 2 && apart == 0 do
    throw (IO.userError "candidate inventory lost an index or misclassified a genuine fibre root")
  Purelib.System.IO.println s!"stage: candidate inventory genuine={genuine} apart={apart}"

/-- Exercise a requested observation and its own computed child payment. -/
@[noinline] private def checkRequestedResidual {q : GaussianPolynomial} {ambient : Rational.Box}
    {track : WindingOneTrack q ambient} (root : CertifiedName track)
    {coefficients : List GaussianPolynomial} (scan : EventZeroScan root coefficients)
    (checkSample : Bool) : IO Unit := by
  if sourceBound : 0 < scan.unresolvedCoefficients.reverse.tail.length then
    exact do
      let coefficient := scan.unresolvedCoefficients.reverse.tail[0]
      let requested := scan.requestedResidual 1 (by decide)
      have requestedBound : 0 < requested.1.entries.length := by
        change 0 < (scan.requestedResidual 1 (by decide)).1.entries.length
        rw [scan.requestedResidual_length]
        exact sourceBound
      have _requestedProof := scan.requestedResidual_sample_le 1 (by decide) 0 sourceBound
      Purelib.System.IO.println s!"stage: requested event sample index={requested.2}"
      have observedPositive : 0 < requested.1.degree := requestedBound
      for entry in requested.1.entries do
        let value ← markObservation "stage: requested coefficient witness returned" entry.value
        let isZero := value == 0
        Purelib.System.IO.println s!"stage: requested coefficient read, zero={isZero}"
      let radius := Dense.Gaussian.Bounds.RootRadius.denseLargeSquareRadius requested.1.polynomial
      let radiusPositive := decide (0 < radius)
      Purelib.System.IO.println s!"stage: requested radius read, positive={radiusPositive}"
      Purelib.System.IO.println "stage: computing requested initial region"
      let requestedInitial := initialObservedRegion requested.1 observedPositive
      let lowerNonpositive := decide (requestedInitial.box.xLower ≤ 0)
      Purelib.System.IO.println s!"stage: requested initial region read, lowerNonpositive={lowerNonpositive}"
      let requestedChild := refineObservedRegion requested.1 _ observedPositive requestedInitial
        (initialObservedRegion_positive requested.1 observedPositive)
      let clearance := requestedChild.val.clearance.bound
      let target := requested.1.stabilityTarget requestedChild.val.box requestedChild.val.clearance
      let allowance := requested.1.entries[0].allowance
      Purelib.System.IO.println
        (s!"stage: requested child clearance={clearance.num}/{clearance.den}, " ++
          s!"target={target.num}/{target.den}, allowance={allowance.num}/{allowance.den}")
      match payObservedChild requested.1 requestedChild.val with
      | .paid step =>
        let transported := transportObservedChild requested.1 requestedChild.val step
        unless transported.box.xLower == requestedChild.val.box.xLower &&
            transported.box.xUpper == requestedChild.val.box.xUpper &&
            transported.box.yLower == requestedChild.val.box.yLower &&
            transported.box.yUpper == requestedChild.val.box.yUpper do
          throw (IO.userError "requested child transport changed its retained box")
        Purelib.System.IO.println "stage: requested child paid and transported"
      | .unresolved _ =>
        Purelib.System.IO.println "stage: requested child retains unresolved allowance"
      if checkSample then
        let eventSample := coefficient.eval (root.geometric.sample requested.2)
        let sampleZero := eventSample == 0
        Purelib.System.IO.println s!"stage: requested original sample computed, zero={sampleZero}"
        let requestedValue := requested.1.entries[0].value
        let witnessZero := requestedValue == 0
        Purelib.System.IO.println s!"stage: requested coefficient witness computed, zero={witnessZero}"
        unless decide (Purelib.Data.Gaussian.Norm.Basic.normSq
            (requestedValue - eventSample) ≤ (1 : Rational)) do
          throw (IO.userError "requested residual observation missed its original event sample bound")
        Purelib.System.IO.println "stage: requested residual observation meets squared-error target"
  else
    exact throw (IO.userError "requested residual had no original coefficient occurrence")

/-- Exercise both indexed characteristic roots from the retained quadratic event constructor. -/
@[noinline] def checkTrackedQuadratic (piece : RawPiece 2) (inventory : PieceDeterminantInventory piece)
    {preprocessing : Decomposition.Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (wanted : RootIndex factors) (chain : Chain [piece]) (checkCandidate : Bool := false)
    (checkSource : Bool := false) (checkEvaluation : Bool := false)
    (checkResidual : Bool := false) (checkIndexedResidual : Bool := false)
    (checkExactCandidate : Bool := false) (checkLinearResidual : Bool := false)
    (checkLinearAbsent : Bool := false) (checkReobserve : Bool := false)
    (checkRequested : Bool := false) (checkRequestedSample : Bool := true) : IO Unit := by
  have ordered : piece.start ≤ piece.stop := by
    cases chain with
    | single order _ => exact order.le
  let cell : ParameterCell piece := ⟨piece.start, piece.stop, ordered, le_rfl, le_rfl⟩
  let meshes : PieceMeshes [piece] := .cons (.single cell) .nil
  let pieceIndex : Fin [piece].length := ⟨0, Nat.zero_lt_succ _⟩
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  cases branch : (factors.get wanted.factor).result with
  | linear _ _ => exact throw (IO.userError "expected a higher determinant factor")
  | higher boxes degree =>
    let root := FactorRootCaches.higherRoot (roots.get wanted.factor) boxes degree branch wanted.root
    let cache := prepareCoefficients piece
    let slice := prepareSpectralSlice cache 0
    let view := prepareNormalized cache
    let exhausted := meshes.locateRoot root pieceIndex 0 0
    let attempt := meshes.locateRoot root pieceIndex 0 1
    let emptyResult := trackedFactor_quadraticEvent meshes pieceIndex inventory observed wanted.factor
      boxes degree branch wanted.root cache view slice exhausted
    let result := trackedFactor_quadraticEvent meshes pieceIndex inventory observed wanted.factor
      boxes degree branch wanted.root cache view slice attempt
    exact do
      unless emptyResult.2.2.1.isNone && emptyResult.1.spent root pieceIndex (meshes.atIndex pieceIndex) == 0 do
        throw (IO.userError "quadratic spectral attempt lost its exhausted result")
      match selected : result.2.2.1 with
      | none => throw (IO.userError "quadratic spectral attempt did not locate its original cell")
      | some located =>
        let payload : {occurrence : Purelib.Data.List.Search.Occurrence
              (cellFits (root.stateAt located.stage).box) (meshes.atIndex pieceIndex).cells //
                occurrence.entry = located.cell} ×'
            (table : Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable) ×'
            (tableEq : table = progressiveTail view root.value) ×'
            QuadraticEventSpectrum view root.value root.geometric root.geometric_agrees table tableEq := by
          have retained := result.2.2.2.2
          rw [selected] at retained
          exact retained
        let spectrum := payload.2.2.2
        if checkLinearAbsent then
          let scan := EventZeroScan.prepare root view.table.coeffs.reverse
          unless scan.count == 2 && (scan.linearResidualRoot? root view).isNone do
            throw (IO.userError "repeated zero event lost its certified prefix or returned a linear residual")
          Purelib.System.IO.println "stage: repeated event retains two zero coefficients and no linear residual"
        if checkLinearResidual then
          let scan := EventZeroScan.prepare root view.table.coeffs.reverse
          match scan.linearResidualRoot? root view with
          | none => throw (IO.userError "original event did not produce a monic linear residual")
          | some ⟨constant, _, zero⟩ =>
            unless decide (scan.unresolvedCoefficients.reverse.head? = some (normalizedHead view)) do
              throw (IO.userError "event cluster omitted an unverified leading coefficient")
            let reading := eventLinearRoot root constant
            let residual := eventPolynomial root reading scan.unresolvedCoefficients
            unless scan.count == 1 && scan.unresolvedCoefficients.length == 2 &&
                reading.source.sample 0 == -(constant.eval (root.geometric.sample 0)) &&
                residual.source.sample 0 == 0 do
              throw (IO.userError "linear residual lost its original event coefficient reading")
            let comparison := zero.compare 0 0 1 (by decide)
            let factorComparison := (scan.characteristic_factor root view payload.2.1 payload.2.2.1 reading).compare
              0 0 1 (by decide)
            Purelib.System.IO.println
              (s!"stage: linear residual root equation compared at {comparison.leftIndex}," ++
                s!"{comparison.rightIndex}")
            Purelib.System.IO.println
              (s!"stage: original linear residual factor compared at {factorComparison.leftIndex}," ++
                s!"{factorComparison.rightIndex}")
            if positive : 0 < scan.residualTable.degree then
              have _readback := scan.residual_eventPolynomial_sample view positive reading 0
              have entryBound : 0 < scan.residualTable.entries.length := positive
              have sourceBound : 0 < scan.unresolvedCoefficients.reverse.tail.length := by
                change 0 < (scan.unresolvedCoefficients.reverse.tail.map _).length at positive
                rw [Purelib.Data.List.Map.length_map] at positive
                exact positive
              let entry := scan.residualTable.entries[0]
              let coefficient := scan.unresolvedCoefficients.reverse.tail[0]
              let radius := quarterRadius
                (eventCoefficient root coefficient).source.errorScale 0
              have radiusNonnegative : 0 ≤ radius :=
                quarterRadius_nonneg
                  (eventCoefficient root coefficient).source.errorScale_nonneg 0
              have leftPositive : 0 < entry.allowance + 1 :=
                Purelib.Data.Rat.Fraction.Order.Arithmetic.add_pos_of_nonneg_of_pos_direct
                  entry.allowance_nonneg (by decide)
              have rightPositive : 0 < radius + 1 :=
                Purelib.Data.Rat.Fraction.Order.Arithmetic.add_pos_of_nonneg_of_pos_direct
                  radiusNonnegative (by decide)
              have leftPaid : entry.allowance < entry.allowance + 1 := by
                simpa only [add_zero] using
                  Purelib.Data.Rat.Fraction.Order.Arithmetic.add_lt_add_left_direct
                    (show (0 : Rational) < 1 by decide) entry.allowance
              have rightPaid : radius < radius + 1 := by
                simpa only [add_zero] using
                  Purelib.Data.Rat.Fraction.Order.Arithmetic.add_lt_add_left_direct
                    (show (0 : Rational) < 1 by decide) radius
              have _sampleBound := scan.residualTable_sample_le 0 sourceBound entryBound 0
                leftPositive rightPositive (show (0 : Rational) < 1 by decide) leftPaid rightPaid
              unless decide (Purelib.Data.Gaussian.Norm.Basic.normSq
                  (entry.value - coefficient.eval (root.geometric.sample 0)) ≤
                    32 * ((entry.allowance + 1) + (radius + 1)) + 4 * (1 : Rational)) do
                throw (IO.userError "residual state witness lost its original event sample bound")
              if checkRequested then
                checkRequestedResidual root scan checkRequestedSample
              let horner := scan.unresolvedCoefficients.reverse.tail.foldl (fun accumulator coefficient =>
                accumulator * reading.source.sample 0 + coefficient.eval (root.geometric.sample 0)) 1
              unless horner == residual.source.sample 0 do
                throw (IO.userError "monic residual Horner reading changed the original event sample")
              let initial := scan.initialRegion positive
              let selected := scan.refineRegion positive initial (scan.initialRegion_positive positive)
              let child := selected.val
              unless child.box.diagonalSq ≤ (4 / 9 : Rational) * initial.box.diagonalSq do
                throw (IO.userError "event cluster child did not retain the safe contraction")
              let winding := Purelib.Polynomial.Winding.Box.Basic.quadrupledBoxWinding
                scan.residualTable.polynomial child.box
              unless 0 < winding do
                throw (IO.userError "event cluster child lost its positive observed winding")
              match scan.childPayment child with
              | .paid step =>
                let transported := scan.transportChild child step
                unless transported.box.xLower == child.box.xLower && transported.box.xUpper == child.box.xUpper &&
                    transported.box.yLower == child.box.yLower && transported.box.yUpper == child.box.yUpper do
                  throw (IO.userError "event cluster transport changed its retained box")
                let successor := refineTransportedChild scan.residualTable positive child step selected.property.1
                let successorPayment := payObservedChild step.nextTable successor.val
                match successorPayment with
                | .paid _ => Purelib.System.IO.println "stage: successor cluster payment paid"
                | .unresolved _ => Purelib.System.IO.println "stage: successor cluster payment unresolved"
                Purelib.System.IO.println s!"stage: event cluster transport paid, winding={winding}"
              | .unresolved _ =>
                Purelib.System.IO.println s!"stage: event cluster allowance unresolved, winding={winding}"
                if checkReobserve then
                  Purelib.System.IO.println "stage: reobserving original event coefficient channels"
                  let retry := reobserveCluster scan.residualTable positive child
                  let newWinding := Purelib.Polynomial.Winding.Box.Basic.quadrupledBoxWinding
                    retry.observed.polynomial retry.selected.val.box
                  match retry.payment with
                  | .unresolved _ =>
                    Purelib.System.IO.println s!"stage: reobserved cluster payment unresolved, winding={newWinding}"
                  | .paid step =>
                    Purelib.System.IO.println s!"stage: reobserved cluster payment paid, winding={newWinding}"
                    let successor := refineTransportedChild retry.observed
                      (retry.degree_eq.symm ▸ positive) retry.selected.val step retry.selected.property.1
                    let after := payObservedChild step.nextTable successor.val
                    match after with
                    | .paid _ => Purelib.System.IO.println "stage: reobserved successor payment paid"
                    | .unresolved _ => Purelib.System.IO.println "stage: reobserved successor payment unresolved"
            else
              throw (IO.userError "linear residual had no positive observed degree")
        if checkSource then
          let source := prepareEventCandidateSource root view (FactorRootCaches.input (factors.get wanted.factor))
          unless source.coefficients.length == 2 && !source.pencil.polynomial.isZero && !source.indices.isEmpty do
            throw (IO.userError "candidate source lost its characteristic coefficients or isolation indices")
          let first : Fin 2 := ⟨0, by decide⟩
          let last : Fin 2 := ⟨1, by decide⟩
          let parameterIndex := source.companion.firstIndex
          let powers := eventBlockPowers 2 _ 1 1
          let firstRow := Purelib.Data.Fin.Product.Code.encode (first, parameterIndex)
          let lastRow := Purelib.Data.Fin.Product.Code.encode (last, parameterIndex)
          let firstValue := Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector source.matrix powers firstRow
          let lastValue := Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector source.matrix powers lastRow
          let expectedLast := -Purelib.Algebra.FiniteSum.Fin.sumFin (fun column : Fin 2 =>
            (1 : Canonical) ^ column.val * Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector
              (Purelib.Data.List.getD source.coefficients column.val Purelib.LinearAlgebra.Matrix.Arithmetic.zero)
              (Purelib.Data.Vector.Basic.vectorOfFn fun entry => (1 : Canonical) ^ entry.val) parameterIndex)
          unless firstValue == powers firstRow && lastValue == expectedLast do
            throw (IO.userError "candidate block action changed an original power-coordinate reading")
          let residual := source.blockResidual 1 1
          let inverse := Purelib.LinearAlgebra.PolynomialMatrix.Evaluation.evalMatrix 1 source.pencil.data.inverse
          let scalar := source.pencil.polynomial.eval 1
          unless scalar == Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector inverse residual firstRow do
            throw (IO.userError "candidate pencil residual changed its original scalar or inverse reading")
          let spectral := Reading.exact 0
          let fibre := trackedFactor_locateZero inventory observed wanted.factor boxes degree branch wanted.root
            cache view slice source payload.2.1 payload.2.2.1
          unless fibre.residual.source.sample 0 == spectral.source.sample 0 &&
              decide (0 ≤ fibre.residual.scale) do
            throw (IO.userError "candidate fibre residual lost its original reading or computed scale")
          Purelib.System.IO.println "stage: characteristic fibre produced candidate residual"
          Purelib.System.IO.println "stage: locating candidate fibre residual"
          let located := fibre.location
          let _ := fibre.mem_indices
          let original := located.located.1
          let comparison := located.readback.compare 0 0 1 (by decide)
          unless original.factor.val < located.branch.factors.length do
            throw (IO.userError "candidate locator returned an invalid original factor index")
          Purelib.System.IO.println s!"stage: candidate fibre factor={original.factor.val} root={original.root.val}"
          Purelib.System.IO.println s!"stage: readback at {comparison.leftIndex},{comparison.rightIndex}"
          Purelib.System.IO.println "stage: reading original candidate"
          let candidate := source.candidateReading located.resultIndex
          let deflation := trackedFactor_characteristicFactor inventory observed wanted.factor boxes degree branch
            wanted.root cache view slice payload.2.1 payload.2.2.1 candidate.reading
          let deflationComparison := deflation.compare 0 0 1 (by decide)
          unless view.table.coeffs.reverse.tail.length == 2 do
            throw (IO.userError "event deflation lost the original coefficient count")
          Purelib.System.IO.println
            (s!"stage: tracked event deflation compared at {deflationComparison.leftIndex}," ++
              s!"{deflationComparison.rightIndex}")
          let factorization := source.characteristic_factor (by decide) payload.2.1 payload.2.2.1 candidate.reading
          let factorComparison := factorization.compare 0 0 1 (by decide)
          Purelib.System.IO.println
            (s!"stage: candidate pencil factor compared at {factorComparison.leftIndex}," ++
              s!"{factorComparison.rightIndex}")
          let transportedZero := fibre.candidateZero candidate
          Purelib.System.IO.println "stage: preparing original event algebraic owner"
          let originalOwner := Algebraic.Sidecar.ofRoot
            (PolynomialRoot.Sidecar.ofIsolated root (FactorRootCaches.input (factors.get wanted.factor)))
          let ownerReady ← markInspection originalOwner (fun owner => 0 < owner.polynomial.natDegree)
          unless ownerReady do
            throw (IO.userError "original event algebraic owner has no positive degree")
          Purelib.System.IO.println "stage: original event algebraic owner prepared"
          Purelib.System.IO.println "stage: preparing original algebraic coefficient owners"
          let originalCoefficients := view.table.coeffs.map (algebraicEventCoefficient root originalOwner)
          let coefficientsReady ← markInspection originalCoefficients (fun coefficients => coefficients.length == 3)
          unless coefficientsReady do
            throw (IO.userError "original characteristic coefficient owners changed length")
          Purelib.System.IO.println "stage: original algebraic coefficient owners prepared"
          match originalCoefficients with
          | leading :: _ =>
            unless leading.2.polynomial.natDegree == 1 do
              throw (IO.userError "unit coefficient did not retain its degree-one cache")
            match leading.2.scalar? with
            | some scalar =>
              unless scalar.value == 1 do
                throw (IO.userError "unit coefficient changed its exact scalar readback")
            | none => throw (IO.userError "unit coefficient lost its exact scalar cache")
          | [] => throw (IO.userError "original characteristic lost its leading coefficient")
          let algebraicCandidate : AlgebraicReading := ⟨candidate.reading, candidate.owner⟩
          Purelib.System.IO.println "stage: stripping original algebraic coefficients"
          let stripped := AlgebraicSynthetic.strip [algebraicCandidate] originalCoefficients
          let stripReady ← markInspection stripped (fun coefficients => coefficients.length == 2)
          unless stripReady do
            throw (IO.userError "algebraic synthetic division lost its original coefficient occurrences")
          Purelib.System.IO.println "stage: original algebraic coefficients stripped"
          let _ := AlgebraicSynthetic.strip_length [algebraicCandidate] originalCoefficients
          unless stripped.length == 2 do
            throw (IO.userError "algebraic synthetic division lost its original coefficient occurrences")
          match stripped with
          | _ :: second :: _ =>
            Purelib.System.IO.println "stage: reading quotient sidecar polynomial degree"
            let degree := second.2.polynomial.natDegree
            unless 0 < degree do
              throw (IO.userError "algebraic synthetic quotient lost its positive-degree sidecar")
            Purelib.System.IO.println s!"stage: algebraic synthetic quotient sidecar degree={degree}"
          | _ => throw (IO.userError "algebraic synthetic quotient unexpectedly short")
          let coefficientZero := AlgebraicSynthetic.characteristic_zero root view payload.2.1 payload.2.2.1
            originalOwner candidate.reading transportedZero
          match shape : originalCoefficients with
          | [] => throw (IO.userError "original characteristic has no leading coefficient")
          | leading :: remaining =>
            have zero : Equivalence.Zero.ZeroIdentity
                (CoherentSynthetic.evaluate candidate.reading
                  ((leading :: remaining).map (fun value => value.1))).channel := by
              rw [← shape]
              exact coefficientZero
            have retainedEq : stripped = AlgebraicSynthetic.quotient algebraicCandidate (leading :: remaining) := by
              change AlgebraicSynthetic.quotient algebraicCandidate originalCoefficients = _
              rw [shape]
            let split := AlgebraicSynthetic.factor_of_zero algebraicCandidate leading remaining (Reading.exact 1)
              stripped retainedEq zero
            let splitComparison := split.compare 0 0 1 (by decide)
            Purelib.System.IO.println
              (s!"stage: original candidate zero split compared at {splitComparison.leftIndex}," ++
                s!"{splitComparison.rightIndex}")
          if checkResidual then
            let other := spectrum.roots 1
            have otherZero : Equivalence.NamedEquivalent
                (characteristicReadingAt view root.value root.residualCertificate.source
                  root.residualCertificate.equivalent payload.2.1 payload.2.2.1 other).channel.name
                (Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
              rw [characteristicReadingAt_channel_source view root.value root.residualCertificate.source
                root.geometric root.residualCertificate.equivalent root.geometric_agrees
                payload.2.1 payload.2.2.1 other]
              exact spectrum.equations 1
            let otherLocation := source.locateFibreRoot (by decide) payload.2.1 payload.2.2.1 other otherZero
            let otherCandidate := source.candidateReading otherLocation.location.resultIndex
            Purelib.System.IO.println "stage: inspecting stripped residual at second original candidate"
            let inspection : ResidualCandidateInspection source otherLocation.location.resultIndex stripped 1 :=
              otherCandidate.inspectResidual stripped 1
            let selected := inspection.split?.isSome
            Purelib.System.IO.println
              s!"stage: residual split selected={selected}; remaining={inspection.scan.remaining.length}"
          if checkIndexedResidual then
            Purelib.System.IO.println "stage: inspecting stripped residual at original candidate indices"
            let batch := source.inspectResidualCandidates stripped 1
            let spent := batch.pass.spent
            let prepared := batch.pass.prepared
            let inconclusive := batch.pass.inconclusive
            let remaining := batch.pass.remaining.length
            unless spent == 1 && prepared == 0 && inconclusive == 1 && remaining == 1 &&
                remaining + spent == source.indices.length do
              throw (IO.userError "residual pass lost its finite observations or original index suffix")
            Purelib.System.IO.println
              s!"stage: residual pass spent={spent} apart={prepared} inconclusive={inconclusive} remaining={remaining}"
          if checkExactCandidate then
            have firstIdentity : Equivalence.Zero.ZeroIdentity candidate.reading.channel := by
              change Equivalence.NamedEquivalent candidate.reading.channel.name
                (Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0).name
              rw [candidate.name_eq]
              exact located.readback.symm
            let firstExact := Provenance.Rational.Basic.RationalSidecar.zero firstIdentity
            match shape : originalCoefficients with
            | [] => throw (IO.userError "original characteristic has no leading coefficient")
            | leading :: remaining =>
              have firstZero : Equivalence.Zero.ZeroIdentity
                  (CoherentSynthetic.evaluate candidate.reading
                    ((leading :: remaining).map (fun entry => entry.1))).channel := by
                rw [← shape]
                exact coefficientZero
              let coincident := candidate.inspectStripped firstExact payload.2.1 payload.2.2.1 originalOwner
                algebraicCandidate firstExact leading remaining shape firstZero
              match coincident with
              | .coincident .. => pure ()
              | _ => throw (IO.userError "same original candidate did not retain its coincident outcome")
              let exhausted := source.inspectExactResidual payload.2.1 payload.2.2.1 originalOwner
                algebraicCandidate firstExact leading remaining shape firstZero 0 0
              unless exhausted.visited.isEmpty && exhausted.unvisited.length == source.indices.length do
                throw (IO.userError "zero candidate budget lost the original unvisited suffix")
              let _ := exhausted.coverage
              let pass := source.inspectExactResidual payload.2.1 payload.2.2.1 originalOwner
                algebraicCandidate firstExact leading remaining shape firstZero 0 1
              Purelib.System.IO.println "stage: selecting an original indexed residual candidate"
              unless pass.visited.length == 1 && pass.unvisited.length + 1 == source.indices.length do
                throw (IO.userError "exact candidate pass lost its visited or unvisited indices")
              let _ := pass.coverage
              let _ := pass.visited_le
              match pass.firstSplit? with
              | none => throw (IO.userError "exact candidate pass did not certify the residual split")
              | some ⟨_, _, value, selected⟩ =>
                unless value.value == 2 && selected.quotient.length == 1 do
                  throw (IO.userError "selected original candidate or residual quotient changed")
                let _ := selected.quotient_length
                let residual := AlgebraicSynthetic.quotient algebraicCandidate (leading :: remaining)
                match residualShape : residual with
                | [] => throw (IO.userError "certified residual unexpectedly empty")
                | residualLeading :: residualTail =>
                  let factor := selected.factor residualLeading residualTail residualShape (Reading.exact 1)
                  let comparison := factor.compare 0 0 1 (by decide)
                  Purelib.System.IO.println
                    (s!"stage: indexed residual factor compared at {comparison.leftIndex}," ++
                      s!"{comparison.rightIndex}")
          let transportedComparison := transportedZero.compare 0 0 1 (by decide)
          Purelib.System.IO.println
            (s!"stage: located fibre zero compared at {transportedComparison.leftIndex}," ++
              s!"{transportedComparison.rightIndex}")
          let sample := candidate.reading.source.sample 0
          let degree := candidate.owner.polynomial.natDegree
          let _ := candidate.name_eq
          Purelib.System.IO.println s!"stage: candidate owner degree={degree} sample-zero={sample.re == 0}"
          let second := Dense.Companion.ofPositive candidate.owner.polynomial candidate.owner.residual.degreePositive
          let terms := bivariateTerms view.table.coeffs
          let parameter := root.geometric.sample 0
          let row := Fin.mkDivMod source.companion.firstIndex second.firstIndex
          let powers := MatrixOwner.Tensor.vector
            (source.companion.powers parameter) (second.powers sample)
          let action := MatrixOwner.Multiplication.matrixVector
            (bivariateOperator source.companion second view.table) powers row
          let value := separatedValue parameter sample terms
          unless terms.length == 3 && value == Dense.Bivariate.Basic.eval view.table sample parameter &&
              action - value * powers row == separatedError source.companion second parameter sample row terms do
            throw (IO.userError "fixed tensor action changed the original bivariate reading or residual")
          Purelib.System.IO.println s!"stage: fixed tensor action used {terms.length} original coefficients"
          let pencil := bivariatePencil source.companion second view.table
          let inverse := Purelib.LinearAlgebra.PolynomialMatrix.Evaluation.evalMatrix value pencil.data.inverse
          let errors := Purelib.Data.Vector.Basic.vectorOfFn fun position =>
            -separatedError source.companion second parameter sample position terms
          let inverseReading := MatrixOwner.Multiplication.matrixVector inverse errors row
          unless pencil.polynomial.eval value == inverseReading do
            throw (IO.userError "fixed tensor pencil changed the original two-source residual")
          Purelib.System.IO.println s!"stage: fixed tensor pencil degree {pencil.polynomial.natDegree}"
          let firstBounds := Dense.Gaussian.Companion.Bounds.prepare source.companion (normSq parameter)
            (normSq_nonneg parameter)
          let secondBounds := Dense.Gaussian.Companion.Bounds.prepare second (normSq sample)
            (normSq_nonneg sample)
          let errorFactor := separatedErrorFactor firstBounds secondBounds row terms
          let sourceErrors := normSq ((factors.get wanted.factor).entry.part.polynomial.eval parameter) +
            normSq (candidate.owner.polynomial.eval sample)
          let outputRadius := separatedValueRadius (normSq parameter) (normSq sample) terms
          unless decide (normSq (separatedError source.companion second parameter sample row terms) ≤
              sourceErrors * errorFactor) && decide (normSq value ≤ outputRadius) do
            throw (IO.userError "fixed tensor disk bounds do not pay the original sample readings")
          Purelib.System.IO.println "stage: fixed tensor error and output disks checked"
          let pencilBounds := BivariatePencilBounds.prepare source.companion second view.table
            (normSq parameter) (normSq sample) (normSq_nonneg parameter) (normSq_nonneg sample)
          let dimension := (factors.get wanted.factor).entry.part.polynomial.natDegree *
            candidate.owner.polynomial.natDegree
          let multiplier := (dimension : Rational) ^ 2 * pencilBounds.inverseCeiling * pencilBounds.errorCeiling
          unless decide (normSq (pencilBounds.pencil.polynomial.eval value) ≤ sourceErrors * multiplier) do
            throw (IO.userError "fixed tensor pencil bound does not pay the original polynomial reading")
          Purelib.System.IO.println "stage: fixed tensor pencil polynomial bound checked"
          if checkEvaluation then
            checkLocatedCandidate source candidate payload.2.1 payload.2.2.1
          Purelib.System.IO.println s!"stage: candidate source retained {source.indices.length} original indices"
        if checkCandidate then
          let rootOwner := Provenance.Algebraic.Sidecar.ofRoot
            (Provenance.PolynomialRoot.Sidecar.ofIsolated root (FactorRootCaches.input (factors.get wanted.factor)))
          let spectral := Reading.exact 0
          let candidate := Provenance.Algebraic.Sidecar.ofRational
            (Provenance.Rational.Basic.RationalSidecar.exact 0)
          let checked := resolveEventCandidate root view payload.2.1 payload.2.2.1 rootOwner spectral candidate
          Purelib.System.IO.println "stage: resolving original event candidate"
          match checked.2.decision with
          | .prepared _ => throw (IO.userError "zero spectral candidate was classified as apart")
          | .excluded _ => Purelib.System.IO.println "stage: original zero candidate certified"
        let selectedIndex := spectrum.zeroOwner
        let zeroComparison := (spectrum.equations selectedIndex).compare 0 0 1 (by decide)
        let otherComparison := (spectrum.equations 1).compare 0 0 1 (by decide)
        let zeroReadback := spectrum.zeroOwner_reading
        let _ := zeroReadback
        let other := spectrum.roots 1
        let evaluated := characteristicReadingAt view root.value root.geometric root.geometric_agrees
          payload.2.1 payload.2.2.1 other
        unless evaluated.source.sample 0 == Dense.Bivariate.Basic.eval cache.table
            (other.source.sample 0) (root.geometric.sample 0) do
          throw (IO.userError "indexed root reading changed the original characteristic sample")
        unless payload.1.val.index.val == 0 && payload.2.1.degree == 2 && selectedIndex.val == 0 &&
            located.stage == 0 && result.1.spent root pieceIndex (meshes.atIndex pieceIndex) == 1 &&
            (spectrum.roots selectedIndex).source.sample 0 == 0 &&
            (spectrum.roots 1).source.sample 0 == -spectrum.first.source.sample 0 do
          throw (IO.userError "quadratic spectrum lost its original coefficient, cell or root index")
        Purelib.System.IO.println
          s!"stage: indexed quadratic roots compared at {zeroComparison.leftIndex},{otherComparison.leftIndex}"

end TestPurelib.LinearAlgebra.Matrix.RootCellCheck
