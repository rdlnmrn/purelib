module

import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Rectangle
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Classification.Readback
import Purelib.LinearAlgebra.SpectralFlow.Clusters.IndexedInventory
import Purelib.LinearAlgebra.SpectralFlow.Clusters.HigherInventory
import Purelib.LinearAlgebra.SpectralFlow.Clusters.HigherAttempt
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre.Weight
import Purelib.LinearAlgebra.SpectralFlow.Clusters.ProgressiveCoefficients
import Purelib.LinearAlgebra.SpectralFlow.Clusters.ProgressiveEvaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Elimination.Axis.Certificate
import Purelib.RootIsolation.Exact.Divisibility
import Purelib.RootIsolation.Exact.LargeSquare.Region
import Purelib.RootIsolation.FTA.Squarefree.Basic
import Purelib.RootIsolation.FTA.Squarefree.Input
import Purelib.RootIsolation.Newton.Band.Reambient
import Purelib.RootIsolation.Track.Basic
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Riemann.RootContinuation.CoherentRoot.Reambient
import Purelib.Riemann.RootContinuation.CoherentRoot.Reambient.Family
import Purelib.Riemann.RootContinuation.CoherentRoot.Reambient.OwnerMap
import Purelib.Geometry.Rational.Box.Point

import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Harness

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Geometric
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.RootIsolation
open Exact.Ownership.Reambient (AttemptCache OwnerMapAttempt ownerMap)
open Purelib.RootIsolation.Multiplicity
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.SpectralFlow.Clusters
open Purelib.Riemann.RootContinuation.CoherentRoot
open TestPurelib.LinearAlgebra.Matrix

universe u
open TestPurelib.LinearAlgebra.Matrix.HermitianAdmission

namespace TestPurelib.LinearAlgebra.Matrix.HermitianAdmission

private def checkInventoryLookup {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (spectrum : BoxSpectrum piece t) (target : Geometry.Rational.Box) (budget : Nat)
    (attempts : List (IndexedRectangleAttempt spectrum target budget))
    (actual : attempts = rectangleInventory spectrum target budget) : IO Unit := do
  for index in spectrum.indices do
    let selected := rectangleInventoryLookup spectrum target budget attempts actual index
    let scan := rectangleInventoryLookupScan selected.val
    unless decide (scan.spent ≤ budget) do
      throw (IO.userError "indexed rectangle lookup lost the retained scan budget")
    let _ := selected.val.entry_eq
    let _ := selected.val.accepted
  report "stage: indexed rectangle lookup retained original owners"

/-- Check the complete retained factor row at two existing finite scan budgets. -/
private def checkHigherFactorInventory {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (spectrum : BoxSpectrum piece t)
    (preprocessing : Dense.Gaussian.Squarefree.Decomposition.Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length)
    (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
    (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
    (branch : (factors.get factor).result = .higher boxes degree)
    {target : Geometry.Rational.Box}
    (initial : Clearance.Box.Region.ClearRegion (factors.get factor).entry.part.polynomial target)
    (localOutput : Exact.Basic.Output (factors.get factor).entry.part.polynomial target
      (Exact.Divisibility.regionCount initial))
    (supportEq : localOutput.support = target)
    (regionEq : localOutput.support = initial.box)
    (attempts : AttemptCache ⟨(factors.get factor).entry.part.squarefree, degree⟩
      localOutput boxes.isolation (epsilon := 1) (by decide))
    (attemptsEq : attempts = AttemptCache.prepare
      ⟨(factors.get factor).entry.part.squarefree, degree⟩ localOutput boxes.isolation (epsilon := 1) (by decide))
    (mapped : OwnerMapAttempt (fun index => (attempts.get index).owner?))
    (mappedEq : mapped = ownerMap (fun index => (attempts.get index).owner?)) : IO Unit := do
  let firstScans := rectangleInventory spectrum localOutput.support 1
  let first := higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree
    branch localOutput (epsilon := 1) (by decide) 1 firstScans rfl
  let unresolved := higherOwnerUnresolved spectrum preprocessing factors nonempty pairwise observed factor boxes
    degree branch localOutput (epsilon := 1) (by decide) 1 firstScans first
  let firstInside := higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree
    branch localOutput (epsilon := 1) (by decide) 1 firstScans first
  unless first.length == 2 && (unresolved.map Fin.val) == [0] && firstInside.isEmpty do
    throw (IO.userError "insufficient factor scan did not retain its unresolved original owner")
  let firstAttempt := HigherFactorAttempt.ofCaches spectrum preprocessing factors nonempty pairwise observed factor
    boxes degree branch localOutput (epsilon := 1) (by decide) 1 firstScans rfl
    attempts attemptsEq first rfl mapped mappedEq
  match firstAttempt.outcome with
  | .scansUnresolved _ => pure ()
  | _ => throw (IO.userError "insufficient higher-factor attempt lost its unresolved scan")
  let refinedScans := rectangleInventory spectrum localOutput.support 2
  let refined := higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree
    branch localOutput (epsilon := 1) (by decide) 2 refinedScans rfl
  let remaining := higherOwnerUnresolved spectrum preprocessing factors nonempty pairwise observed factor boxes
    degree branch localOutput (epsilon := 1) (by decide) 2 refinedScans refined
  let inside := higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree
    branch localOutput (epsilon := 1) (by decide) 2 refinedScans refined
  have originalScanCount := higherOwnerInside_length_eq_scanCount spectrum 2 preprocessing factors nonempty
    pairwise observed factor boxes degree branch localOutput (epsilon := 1) (by decide) refinedScans rfl
  let _ := originalScanCount
  unless refined.length == 2 && remaining.isEmpty &&
      (inside.map fun entry => (entry.1.val, entry.2.val)) == [(0, 0)] do
    throw (IO.userError "factor inventory lost its original inside assignment or unresolved entries")
  let refinedAttempt := HigherFactorAttempt.ofCaches spectrum preprocessing factors nonempty pairwise observed factor
    boxes degree branch localOutput (epsilon := 1) (by decide) 2 refinedScans rfl
    attempts attemptsEq refined rfl mapped mappedEq
  have supported : ∀ index, (localOutput.tracks.get index).initial.box.Refines localOutput.support := by
    intro index
    rw [supportEq]
    exact (localOutput.tracks.get index).initial.refinesAmbient
  match refinedAttempt.outcome with
  | .complete owner readback resolved =>
    have winding := HigherFactorAttempt.winding spectrum preprocessing factors nonempty pairwise observed factor boxes
      degree branch localOutput (epsilon := 1) (by decide) 2 refinedScans rfl refinedAttempt initial rfl
      regionEq supported owner readback resolved
    unless refinedAttempt.unresolvedAssignments.isEmpty && refinedAttempt.inside.length == 1 do
      throw (IO.userError "completed higher-factor attempt lost its retained assignments")
    let _ := winding
  | _ => throw (IO.userError "resolved higher-factor attempt remained unresolved")
  match mapped with
  | .unresolved _ _ => throw (IO.userError "local-to-original factor map was unresolved")
  | .complete owner readback =>
    have consistent := higherOwnerInventory_mapConsistent spectrum preprocessing factors nonempty pairwise
      observed factor boxes degree branch localOutput (epsilon := 1) (by decide) 2 refinedScans
      supported attempts owner readback refined
    unless inside.all (fun entry => (owner entry.2).val == (boxes.isolation.trackIndex entry.1).val) do
      throw (IO.userError "inside factor assignments did not return to their original owners")
    if resolved : remaining = [] then
      let bijection := higherOwnerInside_bijection spectrum preprocessing factors nonempty pairwise observed factor
        boxes degree branch localOutput (epsilon := 1) (by decide) 2 refinedScans rfl supported attempts
        owner readback resolved
      unless inside.all (fun pair =>
          let recovered := bijection.backward (bijection.forward pair)
          recovered.1.val == pair.1.val && recovered.2.val == pair.2.val) do
        throw (IO.userError "inside factor bijection did not return a retained entry")
      have count := higherOwnerInside_length spectrum preprocessing factors nonempty pairwise observed factor boxes
        degree branch localOutput (epsilon := 1) (by decide) 2 refinedScans rfl supported attempts owner
        readback resolved
      have winding := higherOwnerInside_winding spectrum preprocessing factors nonempty pairwise observed factor boxes
        degree branch initial localOutput (epsilon := 1) (by decide) 2 refinedScans regionEq rfl supported
        attempts owner readback resolved
      unless inside.length == localOutput.tracks.length do
        throw (IO.userError "factor inside count differs from the retained local track count")
      if one : inside.length = 1 then
        have rawEq : Winding.Box.Basic.quadrupledBoxWinding
            (factors.get factor).entry.part.polynomial localOutput.support = 4 := by
          rw [winding, one]
          decide
        let _ := rawEq
      else
        throw (IO.userError "nondiagonal factor did not retain one inside owner")
      let _ := count
    else
      throw (IO.userError "completed factor inventory retained unresolved owners")
    let _ := consistent
  report "stage: higher factor inventory retains unresolved and inside owners"

/-- Check the original root's fitted Newton bands and its recovered ambient owner.

Both successful comparisons use the same retained input root and isolation
family. The point-box attempt checks the refusal of a proper band. -/
private def checkReambientBand
    {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (input : FTA.Squarefree.Input polynomial)
    (boxes : FTA.Squarefree.BoxResult polynomial)
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate
      polynomial boxes.eliminationDegree)
    {track : Track.Basic.WindingOneTrack polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial)}
    (root : CertifiedName track) (family : Family boxes.isolation.tracks)
    (owner : Fin boxes.isolation.tracks.length)
    (cachedRoot : (family.get owner).value.name = root.value.name) : IO Unit := do
  let prepared := Newton.Band.Reambient.prepare input.degreeAtLeastTwo input.squarefree elimination
    track.initial.raw (epsilon := 1) (by decide) track.initial.box
  match prepared.outcome with
  | .fitted retained same =>
    unless decide (retained.box.xLower = prepared.original.box.xLower ∧
        retained.box.xUpper = prepared.original.box.xUpper ∧
        retained.box.yLower = prepared.original.box.yLower ∧
        retained.box.yUpper = prepared.original.box.yUpper) && decide (0 < retained.clearance.bound) do
      throw (IO.userError "reambient band lost its original box or clearance")
    let _ := same
    report "stage: original Newton band retained in its source box"
    let localRoot := Reambient.fittedRoot input retained
    let firstComparison := Reambient.equivalent input elimination root prepared retained localRoot same
    let localTrack := Reambient.fittedTrack input retained
    let again := Newton.Band.Reambient.prepare input.degreeAtLeastTwo input.squarefree elimination
      localTrack.initial.raw (epsilon := 1) (by decide)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial)
    match again.outcome with
    | .fitted global sameGlobal =>
      let := Geometry.Rational.Box.refinesDecidable global.box boxes.isolation.support
      if supported : global.box.Refines boxes.isolation.support then do
        let globalRoot := Reambient.fittedRoot input global
        let assigned := Reambient.assign
          input elimination localRoot again global globalRoot sameGlobal boxes.isolation family supported
        let actual := firstComparison.trans assigned.original_equivalent
        have cachedSource : Equivalence.NamedEquivalent
            (family.get owner).value.name localRoot.value.name := by
          rewrite [cachedRoot]
          exact firstComparison
        have recovered := assigned.selected_eq_of_cached owner cachedSource
        let comparison := actual.compare 0 0 1 (by decide)
        unless assigned.selected.selection.owner.val == owner.val do
          throw (IO.userError "cross-ambient assignment did not recover the original indexed owner")
        let _ := recovered
        report s!"stage: cross-ambient original owner={assigned.selected.selection.owner.val}"
        report s!"stage: cross-ambient comparison={comparison.leftIndex},{comparison.rightIndex}"
      else
        throw (IO.userError "cross-ambient band did not fit the original isolation support")
    | .notFitted _ => throw (IO.userError "cross-ambient band did not fit the original ambient")
  | .notFitted _ => throw (IO.userError "Newton band did not fit its original source box")
  let tiny := Geometry.Rational.Box.Point.pointBox prepared.original.box.anchor
  let refused := Newton.Band.Reambient.attempt input.degreeAtLeastTwo input.squarefree elimination
    track.initial.raw prepared.geometry prepared.original prepared.original_eq tiny
  match refused with
  | .fitted _ _ => throw (IO.userError "proper Newton band unexpectedly fit a point box")
  | .notFitted _ => report "stage: original Newton band retains a not-fitting result"

/-- Check the original higher factor's local owner assignment and rectangle scans. -/
private def checkTwoRootsHigher {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (spectrum : BoxSpectrum piece t)
    (preprocessing : Dense.Gaussian.Squarefree.Decomposition.Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
    (factorIndex : Fin factors.length)
    (boxes : FTA.Squarefree.BoxResult (factors.get factorIndex).entry.part.polynomial)
    (degree : 2 ≤ (factors.get factorIndex).entry.part.polynomial.natDegree)
    (factorObserved : (factors.get factorIndex).result = .higher boxes degree) : IO Unit := do
  let factor := factors.get factorIndex
  let readbacks := spectrum.readbacks
  let readback := (readbacks.positiveFactors preprocessing factors nonempty pairwise observed).get factorIndex
  let region := Exact.LargeSquare.Region.largeSquareRegion degree
  let count := Exact.Divisibility.regionCount region
  have normalized := Exact.Divisibility.regionCount_spec degree factor.entry.part.squarefree
    (boxes.elimination (Nat.lt_of_lt_of_le (by decide) degree)) region
  unless count == factor.entry.part.polynomial.natDegree do
    throw (IO.userError "computed clear-region winding count differs from the isolated factor degree")
  let _ := normalized
  report s!"stage: original higher factor has normalized large-square winding count={count}"
  let index : Fin factor.entry.part.polynomial.natDegree := ⟨0, Nat.lt_of_lt_of_le (by decide) degree⟩
  let track := boxes.isolation.trackAt index
  let root := readback.higherRoot boxes degree factorObserved index
  let elimination := boxes.elimination (Nat.lt_of_lt_of_le (by decide) degree)
  let input : FTA.Squarefree.Input factor.entry.part.polynomial := ⟨factor.entry.part.squarefree, degree⟩
  let localRegion : Clearance.Box.Region.ClearRegion factor.entry.part.polynomial track.initial.box :=
    { box := track.initial.box
      refinesAmbient := Geometry.Rational.Box.refines_refl _
      proper := track.initial.proper
      clearance := track.initial.clearance }
  let localOutput := Exact.Divisibility.isolateRegion degree factor.entry.part.squarefree
    elimination localRegion
  let localCache := Family.ofTracks input.degreePositive localOutput.tracks
  let globalCache := readback.higherFamily boxes degree factorObserved
  let attempts := Reambient.AttemptCache.prepare input boxes.isolation globalCache
    (epsilon := 1) (by decide) localCache
  let mapped := Reambient.ownerMap attempts
  let exactAttempts := AttemptCache.prepare input localOutput boxes.isolation
    (epsilon := 1) (by decide)
  let exactMap := ownerMap (fun index => (exactAttempts.get index).owner?)
  checkHigherFactorInventory spectrum preprocessing factors nonempty pairwise observed factorIndex boxes degree
    factorObserved localRegion localOutput rfl rfl exactAttempts rfl exactMap rfl
  match mapped with
  | .unresolved _ _ => throw (IO.userError "local family owner map retained an unresolved attempt")
  | .complete owner readback =>
    for localIndex in List.ofFn (fun i : Fin localOutput.tracks.length => i) do
      unless (owner localIndex).val == (boxes.isolation.trackIndex index).val do
        throw (IO.userError "complete local family map selected an unexpected original owner")
    have injective : Function.Injective owner := fun _ _ same =>
      Reambient.completeOwner_injective localOutput localCache boxes.isolation globalCache
        attempts owner readback same
    let _ := injective
    report "stage: complete cached local family map retains original owners"
  let originalIndex : ResultIndex spectrum.result :=
    observed.symm ▸ (⟨factorIndex, index⟩ : RootIndex factors)
  let originalScan := attemptRectangle spectrum originalIndex localOutput.support 0 2
  unless localOutput.tracks.length == 1 do
    throw (IO.userError "local winding-one isolation did not retain one track")
  let other : Fin factor.entry.part.polynomial.natDegree := ⟨1, degree⟩
  let otherIndex : ResultIndex spectrum.result :=
    observed.symm ▸ (⟨factorIndex, other⟩ : RootIndex factors)
  let otherScan := attemptRectangle spectrum otherIndex localOutput.support 0 1
  have outside := boxes.isolation.trackAt_pairwiseSeparated index other (by
    intro same
    have values := congrArg Fin.val same
    exact Nat.noConfusion values)
  let _ := outside
  for localIndex in List.ofFn (fun i : Fin localOutput.tracks.length => i) do
    match attempts.get localIndex with
    | .assigned _ _ _ _ selected =>
      let : DecidableEq (Fin boxes.isolation.tracks.length) := instDecidableEqFin _
      if ownerEq : selected.selected.selection.owner = boxes.isolation.trackIndex index then
        match originalScan.insideStage with
        | none => throw (IO.userError "original rectangle attempt did not find the inside owner")
        | some found =>
          have boxEq := (ownerBoxes_eq_resultOwnerBox spectrum readbacks originalIndex found.val).trans
            (resultOwnerBox_higher spectrum.result readbacks preprocessing factors nonempty pairwise observed
              factorIndex boxes degree factorObserved index found.val)
          have inside : (factorOwnerBox readback (.higher boxes degree factorObserved index)
              found.val).StrictInterior localOutput.support := by
            change (root.stateAt found.val).box.StrictInterior localOutput.support
            exact Eq.mp (congrArg (fun box : Geometry.Rational.Box =>
              box.StrictInterior localOutput.support) boxEq) found.property
          let reverse := assignHigherInside readback boxes degree factorObserved index localOutput localCache
            found.val inside (epsilon := 1) (by decide)
          have matching : Equivalence.NamedEquivalent (localCache.get localIndex).value.name
              root.value.name := by
            have comparison := selected.original_equivalent
            rw [ownerEq, readback.higherFamily_get boxes degree factorObserved index] at comparison
            exact comparison
          have recovered := reverse.selected_eq_of_cached localIndex matching
          unless reverse.assignment.selected.selection.owner.val == localIndex.val do
            throw (IO.userError "reverse assignment did not recover the original local index")
          let _ := recovered
          report "stage: classified original owner returns to its actual local owner"
          match otherScan.outsideStage with
          | none => throw (IO.userError "rectangle attempt did not classify the complementary owner outside")
          | some excluded =>
            have boxEq := (ownerBoxes_eq_resultOwnerBox spectrum readbacks otherIndex excluded.val).trans
              (resultOwnerBox_higher spectrum.result readbacks preprocessing factors nonempty pairwise observed
                factorIndex boxes degree factorObserved other excluded.val)
            have separated : (factorOwnerBox readback (.higher boxes degree factorObserved other)
                excluded.val).Separated localOutput.support := by
              change
                ((readback.higherRoot boxes degree factorObserved other).stateAt excluded.val).box.Separated
                  localOutput.support
              rw [← boxEq]
              exact excluded.property
            have supported : (localOutput.tracks.get localIndex).initial.box.Refines localOutput.support := by
              change (localOutput.tracks.get localIndex).initial.box.Refines localRegion.box
              exact (localOutput.tracks.get localIndex).initial.refinesAmbient
            have exclusion := higherOutside_not_equivalent readback boxes degree factorObserved other
              localOutput.support excluded.val separated (localCache.get localIndex) supported
            let _ := exclusion
            report "stage: classified outside owner is separated from the local root"
      else
        throw (IO.userError "local family selected an unexpected global root owner")
      report s!"stage: local isolation family assigned original owner={selected.selected.selection.owner.val}"
    | .notFitted _ _ => throw (IO.userError "local isolation family retained an unresolved ambient fit")
    | .unsupported _ _ _ _ => throw (IO.userError "local isolation family retained unresolved support")
  match Reambient.attemptFamily input boxes.isolation globalCache localOutput localCache
      (epsilon := 1) (by decide) (boxes.isolation.trackIndex other) with
  | .notFitted _ _ => report "stage: complementary original owner retains an unresolved fit"
  | _ => throw (IO.userError "complementary original owner unexpectedly fit the subrectangle")
  report "stage: local subrectangle has a separated complementary original owner"
  checkReambientBand input boxes elimination root globalCache (boxes.isolation.trackIndex index)
    (congrArg (fun cached => cached.value.name)
      (readback.higherFamily_get boxes degree factorObserved index))

/-- Check the cached owners and real samples of an already prepared slice. -/
private def checkTwoRoots {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (spectrum : BoxSpectrum piece t) : IO Unit := do
  let weights := spectrum.indices.map (resultMultiplicity spectrum.result)
  unless spectrum.indices.length == 2 && weights.foldr Nat.add 0 == 2 do
    throw (IO.userError "nondiagonal spectrum lost an owner or multiplicity")
  let samples := spectrum.indices.map fun index => (resultReal spectrum.result spectrum.readbacks index).sample 0
  unless samples.all (fun sample => decide (sample.im = 0)) &&
      samples.any (fun sample => decide (sample.re < 0)) &&
      samples.any (fun sample => decide (0 < sample.re)) do
    throw (IO.userError "nondiagonal samples did not retain two real opposite signs")
  let rectangle := spectralRectangle (-2) 2 1 (by decide) (by decide)
  let attempts := rectangleInventory spectrum rectangle 1
  match observed : spectrum.result with
  | .positive preprocessing factors nonempty pairwise =>
      unless factors.any (fun factor => match factor.result with
        | .higher _ _ => true
        | .linear _ _ => false) do
        throw (IO.userError "nondiagonal spectrum did not retain a shrinking factor owner")
      for factorIndex in List.ofFn (fun index : Fin factors.length => index) do
        let factor := factors.get factorIndex
        match factorObserved : factor.result with
        | .linear _ _ => pure ()
        | .higher boxes degree =>
          checkTwoRootsHigher spectrum preprocessing factors nonempty pairwise observed factorIndex
            boxes degree factorObserved
  | _ => throw (IO.userError "nondiagonal spectrum has no positive isolation")
  checkInventoryLookup spectrum rectangle 1 attempts rfl
  unless attempts.length == spectrum.indices.length &&
      decide (rectangleInventorySpent attempts ≤ spectrum.indices.length) do
    throw (IO.userError "tracked-root rectangle inventory lost its owners or spent budget")
  report s!"stage: tracked-root rectangle owners={attempts.length} spent={rectangleInventorySpent attempts}"
  report s!"stage: nondiagonal real owners={spectrum.indices.length} weighted={weights.foldr Nat.add 0}"

/-- Check the actual nondiagonal two-dimensional event with determinant t² - 2. -/

public def checkSpectrum : IO Unit := do
  let empty : RawPiece 0 := ⟨0, 1, matrixOfFn fun row _ => Fin.elim0 row⟩
  let emptySpectrum := BoxSpectrum.prepare empty 0
  unless emptySpectrum.indices.length == 0 do
    throw (IO.userError "zero-dimensional spectrum was not empty")
  report "stage: zero-dimensional spectrum empty"
  let piece : RawPiece 2 :=
    ⟨0, 1, matrixOfFn fun row column => if row = column then ⟨[1, 0]⟩ else ⟨[1]⟩⟩
  let cache := prepareCoefficients piece
  let view := prepareNormalized cache
  let parameter := Name.Coherent.CoherentNamed.Coherence.exact 0
  unless (progressiveTail view parameter).degree == 2 &&
      Dense.Bivariate.Basic.eval view.table 1 0 == Dense.Bivariate.Basic.eval cache.table 1 0 do
    throw (IO.userError "normalized nondiagonal characteristic view changed")
  let source := Geometric.GeometricApproximation.exact 0
  let agreement := Purelib.Polynomial.Approximation.CoherentEvaluation.exact_agrees 0
  let table := progressiveTail view parameter
  let reading := characteristicReading view parameter source agreement table rfl 1
  unless reading.source.sample 0 == Dense.Bivariate.Basic.eval cache.table 1 0 do
    throw (IO.userError "nondiagonal progressive characteristic reading changed")
  report "stage: nondiagonal normalized characteristic view retained"
  checkTwoRoots (BoxSpectrum.prepare piece 0)

end TestPurelib.LinearAlgebra.Matrix.HermitianAdmission
