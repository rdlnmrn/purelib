module

import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Rectangle
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Classification
import Purelib.LinearAlgebra.SpectralFlow.Clusters.HigherAttempt
import Purelib.LinearAlgebra.SpectralFlow.Clusters.SourceCount
import Purelib.LinearAlgebra.SpectralFlow.Clusters.CellCount
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre
import Purelib.LinearAlgebra.SpectralFlow.Clusters.IndexedSite
import Purelib.LinearAlgebra.SpectralFlow.Clusters.LocalContinuation
import Purelib.LinearAlgebra.SpectralFlow.Clusters.LinearWinding
import Purelib.RootIsolation.Exact.Divisibility
import Purelib.RootIsolation.Exact.LargeSquare.Region

import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Harness

open Purelib.Data.Rat.Geometric.QuarterRadius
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
open Purelib.RootIsolation.Multiplicity
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.SpectralFlow.Clusters
open Purelib.Riemann.RootContinuation.CoherentRoot
open TestPurelib.LinearAlgebra.Matrix

namespace TestPurelib.LinearAlgebra.Matrix.HermitianAdmission

/-- Build protected sites while retaining the supplied original box spectrum. -/
private def checkIndexedSpectrum {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (spectrum : BoxSpectrum piece t) : IO Unit := do
  let readbacks : ResultReadbacks piece t spectrum.result := spectrum.readbacks
  match observed : spectrum.result with
  | .positive preprocessing factors nonempty pairwise =>
    for factor in List.ofFn (fun index : Fin factors.length => index) do
      match branch : (factors.get factor).result with
      | .linear _ _ => throw (IO.userError "indexed site fixture unexpectedly has a linear factor")
      | .higher boxes degree =>
        for index in List.ofFn (fun root : Fin (factors.get factor).entry.part.polynomial.natDegree => root) do
          let site := indexedHigherSite spectrum readbacks preprocessing factors nonempty pairwise observed factor boxes
            degree branch index
          let readback := (readbacks.positiveFactors preprocessing factors nonempty pairwise observed).get factor
          let original := readback.higherRoot boxes degree branch index
          unless site.1.context.focus.multiplicity == (factors.get factor).entry.multiplicity &&
              site.2.root.approximation.sample 0 == original.approximation.sample 0 do
            throw (IO.userError "indexed site lost its original multiplicity or root cache")
          let parameterBox : Geometry.Rational.Box := ⟨t, t, 0, 0, le_rfl, le_rfl⟩
          have inside : parameterBox.Contains (⟨t, 0⟩ : Canonical) := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
          have pos : (0 : Data.Rat.Fraction.Rational) < 1 := by decide +kernel
          let continued : SiteContinuationAttempt parameterBox inside inside site.1 pos 2 :=
            prepareSiteContinuation parameterBox inside inside site.1 pos 2
          match continued with
          | .unpaid _ => throw (IO.userError "zero-displacement site continuation was unexpectedly unpaid")
          | .paid payment _ clearanceEq targetSpectrum _ attempt _ =>
            let attempt' := clearanceEq ▸ attempt
            match resolved : attempt'.count with
            | none => throw (IO.userError "zero-displacement site continuation remained unresolved")
            | some count =>
              have same := siteTargetCount_eq_multiplicity parameterBox inside inside site.1 pos 2 payment
                targetSpectrum attempt' count resolved
              have owner := siteTarget_owner parameterBox inside inside site.1 pos 2 payment
                targetSpectrum attempt' count resolved
              let _ := same
              let _ := owner
              unless count == site.1.context.focus.multiplicity do
                throw (IO.userError "site continuation changed its multiplicity")
    report "stage: indexed higher sites retain original root samples and multiplicities"
  | _ => throw (IO.userError "indexed site fixture lost positive isolation")

/-- Build protected-site inputs from both original nondiagonal spectral-root indices. -/
public def checkIndexedSite : IO Unit :=
  let piece : RawPiece 2 :=
    ⟨0, 1, matrixOfFn fun row column => if row = column then ⟨[1, 0]⟩ else ⟨[1]⟩⟩
  checkIndexedSpectrum (BoxSpectrum.prepare piece 0)

/-- Count a characteristic factor on its original isolated contour. -/
private def checkSourceCountSpectrum {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (spectrum : BoxSpectrum piece t) : IO Unit := do
  match observed : spectrum.result with
  | .positive preprocessing factors nonempty pairwise =>
    for factor in List.ofFn (fun index : Fin factors.length => index) do
      match branch : (factors.get factor).result with
      | .linear _ _ => throw (IO.userError "nondiagonal source factor was linear")
      | .higher boxes degree =>
        let index : Fin (factors.get factor).entry.part.polynomial.natDegree :=
          ⟨0, Nat.lt_of_lt_of_le (by decide) degree⟩
        let track := boxes.isolation.trackAt index
        if same : (factors.get factor).entry.part.polynomial = atParameter piece.entries ⟨t, 0⟩ then
          let target := track.initial.box
          let clearance : BoundaryClearance
              (atParameter piece.entries ⟨t, 0⟩) target := same ▸ track.initial.clearance
          let scans := rectangleInventory spectrum target 2
          let row := prepareSourceFactors spectrum preprocessing factors nonempty pairwise observed target
            track.initial.proper clearance (epsilon := 1) (by decide) 2 scans rfl
          let total := sourceFactorRowCount spectrum preprocessing factors nonempty pairwise observed target
            track.initial.proper clearance (epsilon := 1) (by decide) 2 scans rfl row
          unless row.length == factors.length do
            throw (IO.userError "nondiagonal factor row lost an original factor")
          match counted : total with
          | none =>
            unless row.any (fun entry => entry.2.count.isNone) do
              throw (IO.userError "unresolved source count lost its factor")
            report "stage: nondiagonal source count retains an unresolved factor"
          | some count =>
            have comparison := prepareSourceFactors_winding spectrum preprocessing factors nonempty pairwise
              observed target track.initial.proper clearance (epsilon := 1) (by decide) 2 scans rfl count counted
            unless count == 1 do
              throw (IO.userError "nondiagonal contour has an unexpected weighted count")
            let _ := comparison
            report "stage: nondiagonal source winding agrees with the weighted count"
        else
          throw (IO.userError "nondiagonal factor differs from its characteristic source")
  | _ => throw (IO.userError "nondiagonal source did not retain positive isolation")

/-- Count the actual nondiagonal characteristic factor. -/
public def checkSourceCount : IO Unit := do
  let piece : RawPiece 2 :=
    ⟨0, 1, matrixOfFn fun row column => if row = column then ⟨[1, 0]⟩ else ⟨[1]⟩⟩
  checkSourceCountSpectrum (BoxSpectrum.prepare piece 0)

/-- Inspect the actual forward factor assignment on a larger clear contour. -/
private def checkSourceMapSpectrum {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (spectrum : BoxSpectrum piece t) : IO Unit := do
  match observed : spectrum.result with
  | .positive preprocessing factors nonempty pairwise =>
    for factor in List.ofFn (fun index : Fin factors.length => index) do
      match (factors.get factor).result with
      | .linear _ _ => throw (IO.userError "expected a higher factor")
      | .higher _ degree =>
        if same : (factors.get factor).entry.part.polynomial = atParameter piece.entries ⟨t, 0⟩ then
          let radius := Dense.Gaussian.Bounds.RootRadius.denseLargeSquareRadius
            (factors.get factor).entry.part.polynomial
          have radiusBound : radius ≤ radius + radius :=
            le_add_of_nonneg_right (Dense.Gaussian.Bounds.RootRadius.denseLargeSquareRadius_pos _).le
          let region := Exact.LargeSquare.Region.symmetricRegion degree radiusBound
          let target := region.box
          let clearance : BoundaryClearance
              (atParameter piece.entries ⟨t, 0⟩) target := same ▸ region.clearance
          let scans := rectangleInventory spectrum target 0
          let source := prepareSourceFactor spectrum preprocessing factors nonempty pairwise observed target
            region.proper clearance (epsilon := 1) (by decide) 0 scans rfl factor
          match source with
          | .linear _ _ _ _ _ => throw (IO.userError "higher source produced a linear attempt")
          | .higher _ _ _ _ _ _ _ _ _ _ _ higher =>
            match higher.outcome with
            | .mapUnresolved _ _ => throw (IO.userError "forward assignment unexpectedly remained unresolved")
            | .complete _ _ _ => throw (IO.userError "zero-budget scans unexpectedly completed")
            | .scansUnresolved failure =>
              unless !higher.unresolved.isEmpty && source.count.isNone do
                throw (IO.userError "exhausted factor scans lost their unresolved count")
              let _ := failure
              report "stage: forward map completed; scans remain unresolved"
        else throw (IO.userError "higher factor differs from its characteristic source")
  | _ => throw (IO.userError "source lacks positive characteristic isolation")

/-- Run the fixed forward-map request on the original nondiagonal piece. -/
public def checkSourceMap : IO Unit := do
  let piece : RawPiece 2 :=
    ⟨0, 1, matrixOfFn fun row column => if row = column then ⟨[1, 0]⟩ else ⟨[1]⟩⟩
  checkSourceMapSpectrum (BoxSpectrum.prepare piece 0)

/-- A one-dimensional zero matrix with a zero characteristic root. -/
private def zeroRootPiece : RawPiece 1 :=
  ⟨0, 1, matrixOfFn fun _ _ => ⟨[]⟩⟩

/-- The zero-matrix piece is coefficientwise Hermitian. -/
private theorem zeroRootHermitian : CoefficientHermitian zeroRootPiece := by
  intro row column
  refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) row
  refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) column
  decide +kernel

/-- The exact zero source has zero residual for the original characteristic polynomial. -/
private theorem zeroRootResidual (index : Nat) :
    normSq ((atParameter zeroRootPiece.entries ⟨0, 0⟩).eval
      ((Geometric.GeometricApproximation.exact 0).sample index)) ≤ quarterRadius 0 index := by
  have evaluates : (atParameter zeroRootPiece.entries ⟨0, 0⟩).eval 0 = 0 := by decide +kernel
  change normSq ((atParameter zeroRootPiece.entries ⟨0, 0⟩).eval 0) ≤ _
  rw [evaluates, Purelib.Data.Gaussian.Norm.Basic.normSq_zero]
  exact quarterRadius_nonneg (by decide) index

/-- Locate the exact residual using the retained spectrum and read back its original owner. -/
private def checkResidualOwner {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (spectrum : RationalSpectrum piece t) (hermitian : CoefficientHermitian piece)
    (source : Geometric.GeometricApproximation)
    (residual : ∀ index, normSq ((atParameter piece.entries ⟨t, 0⟩).eval (source.sample index)) ≤
      quarterRadius 0 index) : IO Unit := do
  let located := spectrum.locateResidual source 0 (by decide) residual
  let index := located.index
  let sample := (resultReal spectrum.result spectrum.readbacks index).sample 0
  let sourceComparison := located.source_agrees.compare 0 0 1 (by decide)
  let realComparison := (located.real_agrees hermitian).compare 0 0 1 (by decide)
  unless spectrum.indices.length == 1 && resultMultiplicity spectrum.result index == 1 &&
      decide (sample.re = 0 ∧ sample.im = 0) do
    throw (IO.userError "residual source did not locate its original zero root")
  report "stage: residual source located original zero root"
  report s!"stage: cached source indices={sourceComparison.leftIndex},{sourceComparison.rightIndex}"
  report s!"stage: cached real indices={realComparison.leftIndex},{realComparison.rightIndex}"
  match branch : spectrum.result with
  | .positive preprocessing factors nonempty pairwise =>
      let retained := located.positive preprocessing factors nonempty pairwise branch
      let occurrence := retained.selection.occurrence
      unless occurrence.factorIndex.val == 0 do
        throw (IO.userError "retained selection has an unexpected factor")
      report s!"stage: retained selection factor={occurrence.factorIndex.val}"
  | _ => throw (IO.userError "residual source did not produce a positive isolation")

/-- Execute residual source location on the actual zero-matrix characteristic slice. -/
public def checkResidual : IO Unit :=
  checkResidualOwner (RationalSpectrum.prepare zeroRootPiece 0) zeroRootHermitian
    (Geometric.GeometricApproximation.exact 0) zeroRootResidual

/-- The constant zero matrix retains a double spectral root throughout the piece. -/
private def clusterPiece : RawPiece 2 := ⟨0, 1, matrixOfFn fun _ _ => ⟨[]⟩⟩

/-- The constant zero matrix is coefficientwise Hermitian. -/
private theorem clusterHermitian : CoefficientHermitian clusterPiece := by
  intro row column
  refine Purelib.Data.Fin.cases_induction ?_ (fun tail => ?_) row
  · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => ?_) column
    · decide +kernel
    · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) tail
      decide +kernel
  · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) tail
    refine Purelib.Data.Fin.cases_induction ?_ (fun tail => ?_) column
    · decide +kernel
    · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) tail
      decide +kernel

/-- The fixed small cell used for the computed spectral-boundary payment. -/
private def clusterCell : ParameterCell clusterPiece :=
  ⟨0, 1 / 16, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Read both weighted source counts from one computed cell preparation. -/
private def checkCellCounts {n : Nat} {piece : RawPiece n} (hermitian : CoefficientHermitian piece)
    (cell : ParameterCell piece) {left right : Data.Rat.Fraction.Rational} (ordered : left ≤ right)
    (height : Data.Rat.Fraction.Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (second : Data.Rat.Fraction.Rational) (inside : cell.lower ≤ second ∧ second ≤ cell.upper)
    (budget : Nat) (expected : Nat × Nat) : IO Unit := do
  let prepared := prepareCellCount (epsilon := 1) (by decide) budget ordered height heightPositive proper
    (hermitian := hermitian) (cell := cell) second inside
  let counts := CellCountOutcome.counts (epsilon := 1) (by decide) budget ordered height heightPositive proper
    prepared.leftBoundary prepared.rightBoundary second inside prepared.outcome
  match resolved : counts with
  | none => throw (IO.userError "paid cell source counts remained unresolved")
  | some (first, last) =>
    have same := CellCountOutcome.counts_eq (epsilon := 1) (by decide) budget ordered height heightPositive proper
      prepared.leftBoundary prepared.rightBoundary second inside prepared.outcome first last resolved
    unless (first, last) == expected do
      throw (IO.userError "cell source counts lost their original multiplicities")
    let _ := same
    report "stage: paid cell retains equal weighted source counts"

/-- Check the computed cell count on the existing double-root cell. -/
public def checkCellCountExample : IO Unit := do
  checkCellCounts clusterHermitian clusterCell (left := -2) (right := 2) (by decide) 1 (by decide)
    (by constructor <;> decide +kernel) clusterCell.upper ⟨clusterCell.ordered, le_rfl⟩ 1 (2, 2)

/-- Count the actual empty spectrum on a checked zero-dimensional piece. -/
public def checkEmptyCellCount : IO Unit := do
  let empty : RawPiece 0 := ⟨0, 1, matrixOfFn fun row _ => Fin.elim0 row⟩
  match checkPiece empty with
  | .valid _ hermitian =>
    let cell : ParameterCell empty := ⟨0, 1, by decide +kernel, by decide +kernel, by decide +kernel⟩
    checkCellCounts hermitian cell (left := -1) (right := 1) (by decide) 1 (by decide)
      (by constructor <;> decide +kernel) cell.upper ⟨cell.ordered, le_rfl⟩ 0 (0, 0)
  | _ => throw (IO.userError "zero-dimensional Hermitian piece validation failed")

end TestPurelib.LinearAlgebra.Matrix.HermitianAdmission
