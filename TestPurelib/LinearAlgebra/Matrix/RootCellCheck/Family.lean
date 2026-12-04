module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootCell
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootFamily
public import TestPurelib.LinearAlgebra.Matrix.RootCellCheck.Base
import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootFibre
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Tensor.Bounds
import Purelib.LinearAlgebra.SpectralFlow.Clusters.OneDimensional
import Purelib.System.IO
import Purelib.Riemann.RootContinuation.CoherentRoot.PointSeparation
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Exclusion.Uniform
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
public import Purelib.RootIsolation.Newton.Extraction.Source.Replay
public import Purelib.RootIsolation.Newton.Band.State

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

/-- Exercise the retained zero factor at an original higher-factor event in positive dimension. -/
@[noinline] def checkTrackedDeflation {n : Nat} (piece : RawPiece (n + 1))
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Decomposition.Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor)
        (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (wanted : RootIndex factors) (chain : Chain [piece]) : IO Unit := by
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
    let attempt := meshes.locateRoot root pieceIndex 0 1
    let result := trackedFactor_progressiveEvent meshes pieceIndex inventory observed wanted.factor
      boxes degree branch wanted.root cache view slice attempt
    exact do
      match selected : result.2.2.1 with
      | none => throw (IO.userError "algebraic event did not locate its original cell")
      | some located =>
        let payload : {occurrence : Purelib.Data.List.Search.Occurrence
              (cellFits (root.stateAt located.stage).box) (meshes.atIndex pieceIndex).cells //
                occurrence.entry = located.cell} ×'
            (table : Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable) ×'
            (tableEq : table = progressiveTail view root.value) ×'
            (reading : Reading) ×'
            (reading = characteristicReading view root.value root.geometric root.geometric_agrees table tableEq 0) ×'
            Equivalence.NamedEquivalent reading.channel.name
              (Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
          have retained := result.2.2.2.2
          rw [selected] at retained
          exact retained
        let table := payload.2.1
        let tableEq := payload.2.2.1
        let readingEq := payload.2.2.2.2.1
        let zeroReading := payload.2.2.2.2.2
        have sliceZero : Equivalence.NamedEquivalent
            (slice.coherent root.value).name
            (Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
          rw [readingEq] at zeroReading
          exact (characteristicReading_zeroSlice view slice root.value root.geometric root.geometric_agrees
            table tableEq).symm.trans zeroReading
        let factor := characteristic_zeroFactor view slice root.value root.geometric root.geometric_agrees
          table tableEq sliceZero 1
        let comparison := factor.compare 0 0 1 (by decide)
        unless payload.1.val.index.val == 0 && table.degree == n + 1 && located.stage == 0 do
          throw (IO.userError "zero factor lost its original coefficient or cell indices")
        Purelib.System.IO.println
          s!"stage: algebraic event zero factor in dimension {n + 1} compared at \
            {comparison.leftIndex},{comparison.rightIndex}"

/-- Check the original quadratic factor's coherent zero and bounded cell scan. -/
@[noinline] def checkTrackedEvent (piece : RawPiece 1)
    (inventory : PieceDeterminantInventory piece)
    {preprocessing : Decomposition.Compute.PositivePreprocessing
      inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation
        (Part.Factor.toPart left.factor)
        (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (wanted : RootIndex factors) (chain : Chain [piece]) : IO Unit := by
  have ordered : piece.start ≤ piece.stop := by
    cases chain with
    | single order _ => exact order.le
  let cell : ParameterCell piece := ⟨piece.start, piece.stop, ordered, le_rfl, le_rfl⟩
  let meshes : PieceMeshes [piece] := .cons (.single cell) .nil
  let pieceIndex : Fin [piece].length := ⟨0, Nat.zero_lt_succ _⟩
  let early : ParameterCell piece := ⟨piece.start, piece.start, le_rfl, le_rfl, ordered⟩
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  cases branch : (factors.get wanted.factor).result with
  | linear root degree => exact throw (IO.userError "expected an original higher determinant factor")
  | higher boxes degree =>
    let root := FactorRootCaches.higherRoot (roots.get wanted.factor) boxes degree branch wanted.root
    let cache := prepareCoefficients piece
    let slice := prepareSpectralSlice cache 0
    let view := prepareNormalized cache
    let exhausted := meshes.locateRoot root pieceIndex 0 0
    let emptyResult := trackedFactor_oneEvent meshes pieceIndex inventory observed wanted.factor
      boxes degree branch wanted.root cache slice exhausted
    let attempt := meshes.locateRoot root pieceIndex 0 1
    let result := trackedFactor_oneEvent meshes pieceIndex inventory observed wanted.factor
      boxes degree branch wanted.root cache slice attempt
    let progressiveEmpty := trackedFactor_progressiveEvent meshes pieceIndex inventory observed wanted.factor
      boxes degree branch wanted.root cache view slice exhausted
    let progressive := trackedFactor_progressiveEvent meshes pieceIndex inventory observed wanted.factor
      boxes degree branch wanted.root cache view slice attempt
    exact do
      unless progressiveEmpty.1.spent root pieceIndex (meshes.atIndex pieceIndex) == 0 &&
          progressiveEmpty.2.2.1.isNone do
        throw (IO.userError "zero-budget progressive event did not remain unresolved")
      match observedProgressive : progressive.2.2.1 with
      | none => throw (IO.userError "progressive event lost its selected cell")
      | some located =>
        let payload : {occurrence : Purelib.Data.List.Search.Occurrence
              (cellFits (root.stateAt located.stage).box) (meshes.atIndex pieceIndex).cells //
                occurrence.entry = located.cell} ×'
            (table : Dense.Gaussian.Coefficient.Progressive.Table.CoefficientTable) ×'
            (tableEq : table = progressiveTail view root.value) ×'
            (reading : Reading) ×'
            (reading = characteristicReading view root.value root.geometric root.geometric_agrees table tableEq 0) ×'
            Equivalence.NamedEquivalent reading.channel.name
              (Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
          have retained := progressive.2.2.2.2
          rw [observedProgressive] at retained
          exact retained
        let comparison := payload.2.2.2.2.2.compare 0 0 1 (by decide)
        unless payload.1.val.index.val == 0 && payload.2.1.degree == 1 &&
            payload.2.2.2.1.source.sample 0 ==
              Dense.Bivariate.Basic.eval cache.table 0 (root.geometric.sample 0) &&
            progressive.1.spent root pieceIndex (meshes.atIndex pieceIndex) == 1 do
          throw (IO.userError "progressive event lost its source, cell or coefficient cache")
        Purelib.System.IO.println
          s!"stage: progressive event compared at {comparison.leftIndex},{comparison.rightIndex}"
      let entrySource := Purelib.Polynomial.Approximation.Evaluation.evaluate (piece.entries 0 0) root.geometric
      let pencil := onePencilAtEntry piece root.value root.geometric root.geometric_agrees
      let pencilSample := pencil.source.sample 0
      let actual := Dense.Bivariate.Basic.eval cache.table
        (entrySource.sample 0) (root.geometric.sample 0)
      let normalized := Dense.Bivariate.Basic.eval
        view.table
        (entrySource.sample 0) (root.geometric.sample 0)
      unless pencilSample == actual && pencilSample == normalized && pencilSample == 0 do
        throw (IO.userError "one-dimensional pencil lost its original characteristic sample")
      let rootComparison := (onePencilAtEntry_zero piece root.value root.geometric root.geometric_agrees).compare
        0 0 1 (by decide)
      Purelib.System.IO.println
        s!"stage: spectral root compared at {rootComparison.leftIndex},{rootComparison.rightIndex}"
      let leading := normalizedHead_one view root.value root.geometric root.geometric_agrees
      let leadingComparison := leading.compare 0 0 1 (by decide)
      Purelib.System.IO.println
        s!"stage: monic coefficient compared at {leadingComparison.leftIndex},{leadingComparison.rightIndex}"
      let coefficients := progressiveTail view root.value
      unless coefficients.degree == 1 do
        throw (IO.userError "progressive characteristic tail has an unexpected degree")
      let repeated := [early, cell, cell]
      let box := (root.stateAt 0).box
      match selected : findBoxCell repeated box with
      | none => throw (IO.userError "duplicate-cell root box did not find its cell")
      | some found =>
        let occurrence := findBoxCellOccurrence repeated box found selected
        unless occurrence.val.index.val == 1 do
          throw (IO.userError "first fitting occurrence was not retained among duplicate cells")
      unless emptyResult.1.spent root pieceIndex (meshes.atIndex pieceIndex) == 0 &&
          emptyResult.2.2.1.isNone do
        throw (IO.userError "zero-budget tracked cell attempt did not remain unresolved")
      match reading : result.2.2.1 with
      | none => throw (IO.userError "tracked determinant root did not locate its original cell")
      | some located =>
        let event : {occurrence : Purelib.Data.List.Search.Occurrence
              (cellFits (root.stateAt located.stage).box) (meshes.atIndex pieceIndex).cells //
                occurrence.entry = located.cell} ×'
            Equivalence.NamedEquivalent (piece.coherentEntry root.value 0 0).name
              (Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
          have retained := result.2.2.2.2
          rw [reading] at retained
          exact retained
        let slot := event.1.val.index
        let comparison := event.2.compare 0 0 1 (by decide)
        unless slot.val == 0 && located.stage == 0 &&
            result.1.spent root pieceIndex (meshes.atIndex pieceIndex) == 1 do
          throw (IO.userError "tracked zero lost its original bounded occurrence")
        Purelib.System.IO.println
          s!"stage: original spectral entry zero compared at {comparison.leftIndex},{comparison.rightIndex}"

/-- Inspect endpoint fibres of the very cell preparation selected for a parameter root. -/
@[noinline] private def checkEndpointFibres {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} {cell : ParameterCell piece}
    (prepared : FullCellPreparation (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) (hermitian := hermitian) cell)
    (expectedPaid : Bool) : IO Unit := do
  let fibres : Option (OwnerFibre prepared.leftBoundary.spectrum
      (spectralRectangle (-2) 2 1 (by decide) (by decide)) 0 ×
      ((upper : RationalSpectrum piece cell.upper) ×
        OwnerFibre upper (spectralRectangle (-2) 2 1 (by decide) (by decide)) 0)) :=
    prepared.endpointFibres (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel)
  match reading : fibres with
  | none =>
    if expectedPaid then throw (IO.userError "paid selected cell lost its endpoint fibres") else pure ()
  | some (first, ⟨upper, last⟩) =>
    unless expectedPaid && first.val.length == 1 && last.val.length == 1 &&
        first.unresolved.length == 1 && last.unresolved.length == 1 do
      throw (IO.userError "selected cell lost its unresolved endpoint owners")
    for firstEntry in first.val do
      for lastEntry in last.val do
        have coverage := prepared.endpointFibres_covers (epsilon := 1) (by decide) 0
          (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel)
          first upper last reading firstEntry.1 lastEntry.1
        let _ := coverage

/-- Inspect the actual family outcome for an original before or interior root. -/
private def checkFamilyOutcome {n : Nat} (piece : RawPiece n)
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (root : FactorRoot boxed) (source : FactorRootCaches.Source roots root)
    (chain : Chain [piece]) (position : FactorRootCaches.PositionWith roots root source chain 0 1)
    (attempts : PathMeshAttempts (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) [piece])
    (outcome : RootMeshOutcome (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) attempts roots root source position 0 1)
    (expectedInterior : Bool) : IO Unit := by
  revert outcome
  cases root with
  | linear _ _ _ =>
    intro _
    exact throw (IO.userError "expected a tracked family root")
  | higher boxes degree observed index =>
    cases position with
    | mk cache classification =>
      cases classification with
      | before _ _ _ _ =>
        intro outcome
        let _ := outcome.1
        exact if expectedInterior then throw (IO.userError "expected interior family root") else pure ()
      | interior _ _ location _ =>
        intro outcome
        let tracked := FactorRootCaches.higherRoot roots boxes degree observed index
        let mesh := (attempts.meshes (by decide) 0 (by decide) 1 (by decide)
          (by constructor <;> decide +kernel)).atIndex location.index
        let scan := outcome.1
        exact do
          unless expectedInterior && scan.spent tracked location.index mesh == 1 do
            throw (IO.userError "family interior scan lost its requested budget")
          match selected : scan.location tracked location.index mesh with
          | none => throw (IO.userError "family interior scan did not locate its cell")
          | some located =>
            have actual : FullCellPreparation (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
                (by decide) 1 (by decide) (by constructor <;> decide +kernel)
                (hermitian := attempts.indexHermitian (by decide) 0 (by decide) 1 (by decide)
                  (by constructor <;> decide +kernel) location.index) located.cell := by
              have prepared := outcome.2.2
              simp only [ClassifiedInteriorPreparation] at prepared
              dsimp only [mesh] at selected
              rw [selected] at prepared
              exact prepared
            checkEndpointFibres actual false
            unless actual.outcome.counts == none do
              throw (IO.userError "family lost its unpaid cached preparation")
      | _ =>
        intro _
        exact throw (IO.userError "unexpected family root classification")

/-- Check an original unresolved classification through its family outcome. -/
private def checkUnresolvedOutcome {n : Nat} (piece : RawPiece n)
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (root : FactorRoot boxed) (source : FactorRootCaches.Source roots root)
    (chain : Chain [piece]) (position : FactorRootCaches.PositionWith roots root source chain 0 0)
    (attempts : PathMeshAttempts (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) [piece])
    (outcome : RootMeshOutcome (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) attempts roots root source position 0 0) :
    IO Unit := by
  revert outcome
  cases root with
  | linear _ _ _ =>
    intro _
    exact throw (IO.userError "expected a tracked unresolved root")
  | higher _ _ _ _ =>
    cases position with
    | mk cache classification =>
      cases classification with
      | unresolved _ _ _ _ _ _ _ =>
        intro outcome
        let _ := outcome.1
        exact do
          unless (cache.interior.map fun scan => scan.attempt.spent) == some 0 do
            throw (IO.userError "family lost the unresolved zero-budget classification")
      | _ =>
        intro _
        exact throw (IO.userError "family classification did not remain unresolved")

/-- Check an exhausted interior mesh scan through its original family outcome. -/
private def checkExhaustedOutcome {n : Nat} (piece : RawPiece n)
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (root : FactorRoot boxed) (source : FactorRootCaches.Source roots root)
    (chain : Chain [piece]) (position : FactorRootCaches.PositionWith roots root source chain 0 1)
    (attempts : PathMeshAttempts (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) [piece])
    (outcome : RootMeshOutcome (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) attempts roots root source position 0 0) :
    IO Unit := by
  revert outcome
  cases root with
  | linear _ _ _ =>
    intro _
    exact throw (IO.userError "expected a tracked interior root")
  | higher boxes degree observed index =>
    cases position with
    | mk cache classification =>
      cases classification with
      | interior _ _ location _ =>
        intro outcome
        let tracked := FactorRootCaches.higherRoot roots boxes degree observed index
        let mesh := (attempts.meshes (by decide) 0 (by decide) 1 (by decide)
          (by constructor <;> decide +kernel)).atIndex location.index
        let scan := outcome.1
        exact do
          unless scan.spent tracked location.index mesh == 0 &&
              (scan.location tracked location.index mesh).isNone do
            throw (IO.userError "family lost the exhausted zero-budget cell scan")
      | _ =>
        intro _
        exact throw (IO.userError "exhausted family lost the interior classification")

/-- Execute an unresolved original-owner family using its retained classification cache. -/
@[noinline] private def checkUnresolvedFamily {n : Nat} (piece : RawPiece n)
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (chain : Chain [piece])
    (attempts : PathMeshAttempts (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) [piece])
    (unresolved : RootPositions roots chain 0 0 (RootIndex.enumerate factors))
    (positive : RootIndex factors) : IO Unit := do
  let unresolvedFamily := RootMeshFamily.prepare (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) attempts 0 0 unresolved
  let unresolvedEntry := RootMeshFamily.lookupComplete (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) attempts 0 0 unresolved unresolvedFamily positive
  let unresolvedOwner := (RootIndex.enumerate factors).get unresolvedEntry.1.val
  let unresolvedPosition := unresolved.get unresolvedEntry.1.val
  checkUnresolvedOutcome piece (roots.get unresolvedOwner.factor) unresolvedOwner.factorRoot unresolvedPosition.1
    chain unresolvedPosition.2 attempts unresolvedEntry.2

/-- Execute an exhausted original-owner mesh scan using its retained classification cache. -/
@[noinline] private def checkExhaustedFamily {n : Nat} (piece : RawPiece n)
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (chain : Chain [piece])
    (attempts : PathMeshAttempts (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) [piece])
    (positions : RootPositions roots chain 0 1 (RootIndex.enumerate factors))
    (positive : RootIndex factors) : IO Unit := do
  let exhaustedFamily := RootMeshFamily.prepare (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) attempts 0 0 positions
  let exhaustedEntry := RootMeshFamily.lookupComplete (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) attempts 0 0 positions exhaustedFamily positive
  let exhaustedOwner := (RootIndex.enumerate factors).get exhaustedEntry.1.val
  let exhaustedPosition := positions.get exhaustedEntry.1.val
  checkExhaustedOutcome piece (roots.get exhaustedOwner.factor) exhaustedOwner.factorRoot exhaustedPosition.1
    chain exhaustedPosition.2 attempts exhaustedEntry.2

/-- Inspect the cached family outcomes for two original determinant-root owners. -/
@[noinline] def checkFamily {n : Nat} (piece : RawPiece n)
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRootCaches factors)
    (chain : Chain [piece]) (unresolved : RootPositions roots chain 0 0 (RootIndex.enumerate factors))
    (positions : RootPositions roots chain 0 1 (RootIndex.enumerate factors))
    (negative positive : RootIndex factors) : IO Unit := do
  have ordered : piece.start ≤ piece.stop := by
    cases chain with
    | single order _ => exact order.le
  let cell : ParameterCell piece := ⟨piece.start, piece.stop, ordered, le_rfl, le_rfl⟩
  let meshes : PieceMeshes [piece] := .cons (.single cell) .nil
  let attempts := preparePathMeshes (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) chain meshes
  checkUnresolvedFamily piece roots chain attempts unresolved positive
  checkExhaustedFamily piece roots chain attempts positions positive
  let family := RootMeshFamily.prepare (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) attempts 0 1 positions
  let first := RootMeshFamily.lookupComplete (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) attempts 0 1 positions family negative
  let second := RootMeshFamily.lookupComplete (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) attempts 0 1 positions family positive
  let firstOwner := (RootIndex.enumerate factors).get first.1.val
  let secondOwner := (RootIndex.enumerate factors).get second.1.val
  let firstPosition := positions.get first.1.val
  let secondPosition := positions.get second.1.val
  checkFamilyOutcome piece (roots.get firstOwner.factor) firstOwner.factorRoot firstPosition.1
    chain firstPosition.2 attempts first.2 false
  checkFamilyOutcome piece (roots.get secondOwner.factor) secondOwner.factorRoot secondPosition.1
    chain secondPosition.2 attempts second.2 true
  unless RootPositions.sameIndex firstOwner negative && RootPositions.sameIndex secondOwner positive do
    throw (IO.userError "mesh family lost an original root owner")

/-- The original nonroot-point separation's coefficient-derived refinement index. -/
def pointSeparationIndex {polynomial : GaussianPolynomial} {ambient : Rational.Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track) (point : Canonical)
    (nonzero : polynomial.eval point ≠ 0) : Nat :=
  let radius := Uniform.uniformExclusionRadius polynomial ambient (normSq (polynomial.eval point))
  have positive : 0 < radius := Uniform.uniformExclusionRadius_pos polynomial ambient (normSq_pos nonzero)
  root.approximation.refineIndex 0 (radius ^ 2) (pow_pos_direct positive 2)

/-- The finite index is the one selected by the original point-separation construction. -/
theorem pointSeparationIndex_eq {polynomial : GaussianPolynomial} {ambient : Rational.Box}
    {track : WindingOneTrack polynomial ambient} (root : CertifiedName track) (point : Canonical)
    (nonzero : polynomial.eval point ≠ 0) :
    pointSeparationIndex root point nonzero = (PointSeparation.ofPoint root point nonzero 0).index := by
  rfl

/-- Inspect an already retained paid mesh cell selected by its original membership. -/
@[noinline] def checkPaid {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {first last : Purelib.Data.Rat.Fraction.Rational} {mesh : CellMesh piece first last}
    (prepared : MeshPreparation (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) (hermitian := hermitian) mesh)
    (cell : ParameterCell piece) (member : cell ∈ mesh.cells) : IO Unit := do
  let retained := prepared.atCell (by decide) 1 (by decide) 1 (by decide)
    (by constructor <;> decide +kernel) cell member
  match retained.outcome with
  | .paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    unless retained.outcome.counts == some (1, 1) do
      throw (IO.userError "paid selected cell lost its original counts")
  | _ => throw (IO.userError "selected cell lost its paid boundary evidence")

/-- Execute the retained interior scan and its cached preparation at two budgets. -/
@[noinline] def check {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Rational.Box}
    {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain realSource start budget)
    (attempts : PathMeshAttempts (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) (piece :: tail)) : IO Unit := by
  let found := attempts.classifyPreparedRootCells root (epsilon := 1) (by decide) 0
    (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel) cache 0 1
  let exhausted := attempts.classifyPreparedRootCells root (epsilon := 1) (by decide) 0
    (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel) cache 0 0
  match found with
  | ⟨.interior originalScan _ location _, scan, _, preparation⟩ =>
    let mesh := (attempts.meshes (by decide) 0 (by decide) 1 (by decide)
      (by constructor <;> decide +kernel)).atIndex location.index
    match selected : scan.location root location.index mesh with
    | none => exact throw (IO.userError "classified interior cell did not resolve")
    | some located =>
      have actual : FullCellPreparation (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
          (by decide) 1 (by decide) (by constructor <;> decide +kernel)
          (hermitian := attempts.indexHermitian (by decide) 0 (by decide) 1 (by decide)
            (by constructor <;> decide +kernel) location.index) located.cell := by
        simp only [ClassifiedInteriorPreparation] at preparation
        dsimp only [mesh] at selected
        rw [selected] at preparation
        exact preparation
      let coefficients := prepareCoefficients ((piece :: tail).get location.index)
      let leftSlice := prepareSpectralSlice coefficients ⟨-2, 0⟩
      let rightSlice := prepareSpectralSlice coefficients ⟨2, 0⟩
      have exclusions := located.prepared_boundaries_not_zero root location.index mesh
        (epsilon := 1) (left := -2) (right := 2) (by decide) 0 (by decide) 1 (by decide)
        (by constructor <;> decide +kernel) chain originalScan.source.source originalScan.source.agreement
        originalScan.source.real originalScan.source.sameReal actual coefficients leftSlice rightSlice
      let _ := exclusions
      match exhausted with
      | ⟨.interior _ _ exhaustedLocation _, exhaustedScan, _, _⟩ =>
        exact do
          checkEndpointFibres actual false
          unless scan.spent root location.index mesh == 1 && actual.outcome.counts == none &&
              exhaustedScan.spent root exhaustedLocation.index
                ((attempts.meshes (by decide) 0 (by decide) 1 (by decide)
                  (by constructor <;> decide +kernel)).atIndex exhaustedLocation.index) == 0 do
            throw (IO.userError "classified cell lost its cached unresolved preparation or scan budget")
      | _ => exact throw (IO.userError "exhausted classification changed its original interior branch")
  | _ => exact throw (IO.userError "expected a classified interior root")

/-- Inspect paid or unpaid boundaries at the same retained algebraic root. -/
@[noinline] def checkRootBoundary {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Rational.Box}
    {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain realSource start budget)
    (attempts : PathMeshAttempts (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) (piece :: tail))
    (cellBudget : Nat) (expected : Option (Rational × Rational)) : IO Bool := by
  let found := attempts.classifyPreparedRootCells root (epsilon := 1) (by decide) 0
    (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel) cache 0 cellBudget
  match found with
  | ⟨.interior originalScan _ location _, scan, _, preparation⟩ =>
    let mesh := (attempts.meshes (by decide) 0 (by decide) 1 (by decide)
      (by constructor <;> decide +kernel)).atIndex location.index
    match selected : scan.location root location.index mesh with
    | none => exact throw (IO.userError "paid root cell did not resolve")
    | some located =>
      have stageBounds := scan.location_stage_bounds root location.index mesh located selected
      have sufficient := scan.location_isSome_of_fit root location.index mesh located.stage
        stageBounds.1 stageBounds.2 located.cell located.member located.fit.1 located.fit.2
      have actual : FullCellPreparation (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
          (by decide) 1 (by decide) (by constructor <;> decide +kernel)
          (hermitian := attempts.indexHermitian (by decide) 0 (by decide) 1 (by decide)
            (by constructor <;> decide +kernel) location.index) located.cell := by
        simp only [ClassifiedInteriorPreparation] at preparation
        dsimp only [mesh] at selected sufficient
        cases reading : scan.location root location.index
            ((attempts.meshes (by decide) 0 (by decide) 1 (by decide)
              (by constructor <;> decide +kernel)).atIndex location.index) with
        | none => rw [reading] at sufficient; cases sufficient
        | some candidate =>
          rw [reading] at selected
          have same : candidate = located := Option.some.inj selected
          cases same
          rw [reading] at preparation
          exact preparation
      let coefficients := prepareCoefficients ((piece :: tail).get location.index)
      let leftSlice := prepareSpectralSlice coefficients ⟨-2, 0⟩
      let rightSlice := prepareSpectralSlice coefficients ⟨2, 0⟩
      have exclusions := located.prepared_boundaries_not_zero root location.index mesh
        (epsilon := 1) (left := -2) (right := 2) (by decide) 0 (by decide) 1 (by decide)
        (by constructor <;> decide +kernel) chain originalScan.source.source originalScan.source.agreement
        originalScan.source.real originalScan.source.sameReal actual coefficients leftSlice rightSlice
      match observed : actual.outcome with
      | .paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have both := exclusions
        rw [observed] at both
        let _left := both.1
        let _right := both.2
        exact do
          checkEndpointFibres actual true
          let spent := scan.spent root location.index mesh
          unless decide (0 < spent ∧ spent ≤ cellBudget) && location.index.val == 0 do
            throw (IO.userError "paid root cell changed its original owner or scan budget")
          if let some (lower, upper) := expected then
            unless decide (located.cell.lower = lower ∧ located.cell.upper = upper) do
              throw (IO.userError "paid root cell changed the requested original cell")
          Purelib.System.IO.println s!"stage: paid subdivided root scan spent={spent}"
          pure true
      | .leftUnpaid _ =>
        exact do
          checkEndpointFibres actual false
          let spent := scan.spent root location.index mesh
          unless decide (0 < spent ∧ spent ≤ cellBudget) && location.index.val == 0 do
            throw (IO.userError "unpaid root cell changed its original owner or scan budget")
          Purelib.System.IO.println s!"stage: unpaid subdivided root scan spent={spent}"
          pure false
      | .rightUnpaid _ => exact throw (IO.userError "paid root cell has an unpaid right boundary")
  | _ => exact throw (IO.userError "paid root classification is not interior")

/-- Locate the original root using endpoint-separation-derived stage bounds. -/
@[noinline] def checkSeparatedRoot {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {polynomial : GaussianPolynomial} {ambient : Rational.Box}
    {track : WindingOneTrack polynomial ambient}
    (root : CertifiedName track) {input : Input.PositiveInput polynomial} {chain : Chain (piece :: tail)}
    {realSource : Option (RootLocation.RealSource root)} {start budget : Nat}
    (cache : RootLocation.ClassificationCache root input chain realSource start budget)
    (attempts : PathMeshAttempts (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) (piece :: tail)) : IO Unit := by
  let lower : Canonical := ⟨45 / 32, 0⟩
  let upper : Canonical := ⟨23 / 16, 0⟩
  if leftNonzero : polynomial.eval lower ≠ 0 then
    if rightNonzero : polynomial.eval upper ≠ 0 then
      let leftStage := pointSeparationIndex root lower leftNonzero
      let rightStage := pointSeparationIndex root upper rightNonzero
      let cellBudget := max leftStage rightStage + 1
      exact do
        Purelib.System.IO.println s!"stage: original endpoint separation indices={leftStage},{rightStage}"
        let paid ← checkRootBoundary root cache attempts cellBudget (some (45 / 32, 23 / 16))
        unless paid do
          throw (IO.userError "separation-derived root cell remained unpaid")
    else
      exact throw (IO.userError "right cell endpoint is a determinant root")
  else
    exact throw (IO.userError "left cell endpoint is a determinant root")

end TestPurelib.LinearAlgebra.Matrix.RootCellCheck
