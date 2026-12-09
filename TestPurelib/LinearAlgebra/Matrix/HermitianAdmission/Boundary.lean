module

import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Boundary.Coherent
import Purelib.LinearAlgebra.SpectralFlow.Clusters.ExactCount
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventBrackets.RationalRoots
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Variation
import Purelib.LinearAlgebra.SpectralFlow.Clusters.FactorWinding
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Classification
import Purelib.LinearAlgebra.SpectralFlow.Clusters.HigherInventory
import Purelib.LinearAlgebra.SpectralFlow.Clusters.SourceCount
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre.Weight
import Purelib.LinearAlgebra.SpectralFlow.Clusters.LinearWinding
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison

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
open Purelib.RootIsolation.Multiplicity
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.SpectralFlow.Clusters
open Purelib.Riemann.RootContinuation.CoherentRoot
open TestPurelib.LinearAlgebra.Matrix

universe u
open TestPurelib.LinearAlgebra.Matrix.HermitianAdmission

namespace TestPurelib.LinearAlgebra.Matrix.HermitianAdmission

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

/-- The full piece is retained for the insufficient-payment regression. -/
private def wideClusterCell : ParameterCell clusterPiece :=
  ⟨0, 1, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Transporting an original result index to a matching result and back recovers it. -/
private theorem resultIndex_roundtrip {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    {first second : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩)}
    (same : first = second) (index : ResultIndex first) :
    (same.symm ▸ (Eq.ndrec (motive := fun result => ResultIndex result) index same)) = index := by
  cases same
  rfl

/-- Compare each retained linear-factor scan with its independently computed winding. -/
private def checkLinearInventory {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (spectrum : BoxSpectrum piece t)
    (preprocessing : Dense.Gaussian.Squarefree.Decomposition.Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right =>
      Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
    (target : Geometry.Rational.Box) (proper : target.Proper) {budget : Nat}
    (entries : List (IndexedRectangleAttempt spectrum target budget))
    (actual : entries = rectangleInventory spectrum target budget) (expected : Option Nat) : IO Unit := do
  for entry in entries do
    let index : RootIndex factors := Eq.ndrec (motive := fun result => ResultIndex result) entry.1 observed
    let factor := index.factor
    let rootIndex := index.root
    have original : entry.1 = observed.symm ▸ (⟨factor, rootIndex⟩ : RootIndex factors) :=
      (resultIndex_roundtrip observed entry.1).symm
    let attempt := original ▸ entry.2
    match branch : (factors.get factor).result with
    | .higher _ _ => throw (IO.userError "expected a retained linear factor")
    | .linear root degree =>
      let cached := linearInventoryCount spectrum preprocessing factors nonempty pairwise observed factor degree
        target budget entries actual
      unless cached == expected do
        throw (IO.userError "indexed linear count lost the retained scan outcome")
      match resolvedCached : cached with
      | none => pure ()
      | some count =>
        have originalScanCount := linearInventoryCount_eq_scanCount spectrum target budget preprocessing factors
          nonempty pairwise observed factor degree entries actual count resolvedCached
        have comparison := linearInventory_winding spectrum preprocessing factors nonempty pairwise observed factor
          root degree branch target proper budget entries actual count resolvedCached
        let _ := originalScanCount
        let _ := comparison
      match resolved : attempt.status.insideCount with
      | none =>
        unless expected == none do
          throw (IO.userError "linear scan did not retain its expected unresolved state")
      | some count =>
        have comparison := linearScan_winding spectrum preprocessing factors nonempty pairwise observed
          factor root degree branch rootIndex target proper attempt count resolved
        unless expected == some count &&
            @decide _ (Int.decEq
              (Winding.Box.Basic.quadrupledBoxWinding (factors.get factor).entry.part.polynomial target)
              (4 * (count : Int))) do
          throw (IO.userError "linear scan count disagrees with the original factor winding")
        let _ := comparison

/-- Check positive-preprocessing factor scans and source-factor counts on the cluster contour. -/
@[noinline] private def checkBoundaryPositive
    (prepared : BoundaryPreparation clusterPiece clusterHermitian clusterCell 2)
    (contour outsideContour : Geometry.Rational.Box)
    (contourProper : contour.Proper) (outsideProper : outsideContour.Proper)
    (exhausted : List (IndexedRectangleAttempt prepared.spectrum contour 0))
    (inside : List (IndexedRectangleAttempt prepared.spectrum contour 1))
    (outside : List (IndexedRectangleAttempt prepared.spectrum outsideContour 1))
    (exhaustedEq : exhausted = rectangleInventory prepared.spectrum contour 0)
    (insideEq : inside = rectangleInventory prepared.spectrum contour 1)
    (outsideEq : outside = rectangleInventory prepared.spectrum outsideContour 1)
    (lowerWinding : Int)
    (lowerRectangle : BoundaryClearance (atParameter clusterPiece.entries ⟨clusterCell.lower, 0⟩) contour) :
    IO Unit := do
  match observed : prepared.spectrum.result with
  | .positive preprocessing factors nonempty pairwise =>
      checkLinearInventory prepared.spectrum preprocessing factors nonempty pairwise observed
        contour contourProper exhausted exhaustedEq none
      checkLinearInventory prepared.spectrum preprocessing factors nonempty pairwise observed
        contour contourProper inside insideEq (some 1)
      checkLinearInventory prepared.spectrum preprocessing factors nonempty pairwise observed
        outsideContour outsideProper outside outsideEq (some 0)
      report "stage: retained linear scans agree with the original factor winding"
      have factorComparison := spectrumPositiveWinding prepared.spectrum
          preprocessing factors nonempty pairwise
        observed contour contourProper lowerRectangle
      let exhaustedFactors := prepareSourceFactors prepared.spectrum preprocessing factors nonempty pairwise
        observed contour contourProper lowerRectangle (epsilon := 1) (by decide) 0
        exhausted exhaustedEq
      let exhaustedCount := sourceFactorRowCount prepared.spectrum preprocessing factors nonempty pairwise observed
        contour contourProper lowerRectangle (epsilon := 1) (by decide) 0 exhausted exhaustedEq
        exhaustedFactors
      unless exhaustedCount == none do
        throw (IO.userError "exhausted source factor row did not remain unresolved")
      let insideFactors := prepareSourceFactors prepared.spectrum preprocessing factors nonempty pairwise observed
        contour contourProper lowerRectangle (epsilon := 1) (by decide) 1 inside insideEq
      let insideCount := sourceFactorRowCount prepared.spectrum preprocessing factors nonempty pairwise observed
        contour contourProper lowerRectangle (epsilon := 1) (by decide) 1 inside insideEq
        insideFactors
      match counted : insideCount with
      | none => throw (IO.userError "linear source factor row remained unresolved")
      | some count =>
        have comparison := prepareSourceFactors_winding prepared.spectrum preprocessing factors nonempty pairwise
          observed contour contourProper lowerRectangle (epsilon := 1) (by decide) 1
          inside insideEq count counted
        unless count == 2 do
          throw (IO.userError "source factor row lost its original multiplicity")
        let _ := comparison
      for factor in List.ofFn (fun index : Fin factors.length => index) do
        let factorClear := spectrumFactorClearance prepared.spectrum
          preprocessing factors nonempty pairwise
          observed lowerRectangle factor
        unless decide (0 < factorClear.bound) do
          throw (IO.userError "original indexed factor lacks a positive contour clearance")
      let source := atParameter clusterPiece.entries ⟨clusterCell.lower, 0⟩
      have normalized : source.normalize = source := Dense.Basic.DensePolynomial.normalize_normalize _
      have sourceClear : BoundaryClearance source contour := lowerRectangle
      let normalizedClear : BoundaryClearance source.normalize contour :=
        normalized.symm ▸ sourceClear
      let entries := preprocessing.decomposition.positiveMultiplicityEntries
      if positive : 0 < entries.length then
        let factorClear := decompositionFactorClearance preprocessing.decomposition normalizedClear ⟨0, positive⟩
        unless decide (0 < factorClear.bound) do
          throw (IO.userError "retained multiplicity factor lacks a positive contour clearance")
      else
        throw (IO.userError "positive preprocessing retained no multiplicity factors")
      let factorWinding := factorWindingSum (factors.map fun factor => factor.entry) contour
      unless @decide _ (Int.decEq lowerWinding factorWinding) do
        throw (IO.userError "cluster source contour differs from its retained multiplicity factors")
      let _ := factorComparison
      report "stage: source contour agrees with retained multiplicity factors"
  | _ => throw (IO.userError "cluster spectrum did not retain positive preprocessing")

/-- Subdivide a scalar piece whose determinant crosses zero at one half, and reject a zero piece. -/
private def checkEventBrackets : IO Unit := do
  let piece : RawPiece 1 := ⟨0, 1, matrixOfFn fun _ _ => ⟨[1, -1 / 2]⟩⟩
  let cell : Purelib.Data.Rat.Interval.Proper.Cell := ⟨⟨0, 1, by decide⟩, by decide⟩
  let locate := Purelib.Polynomial.Dense.Rational.RootCandidates.locate (realEventPolynomial piece)
  let depth := EventBrackets.rationalSeparationDepth piece cell + 1
  match EventBrackets.prepare piece cell depth with
  | .identicallySingular _ => throw (IO.userError "the scalar determinant was classified as identically zero")
  | .subdivided _ _ _ leaves _ =>
    let mut single := 0
    for leaf in leaves do
      match leaf.2, locate leaf.1.interval with
      | .single _ _ _, .found x _ _ =>
        unless x == 1 / 2 do throw (IO.userError "the occupied leaf returned a different rational root")
        single := single + 1
      | .empty _ _ _, .empty _ => pure ()
      | _, _ => throw (IO.userError "the Sturm classification and rational root search disagree")
    unless single == 1 do
      throw (IO.userError "the determinant's only real event was lost or duplicated")
  let singularPiece : RawPiece 1 := ⟨0, 1, matrixOfFn fun _ _ => ⟨[]⟩⟩
  match EventBrackets.prepare singularPiece cell 1 with
  | .identicallySingular _ => pure ()
  | .subdivided _ _ _ _ _ => throw (IO.userError "an identically zero scalar determinant was not flagged singular")

/-- Check the computed cell guard and read the retained double-root spectrum. -/
@[noinline] private def checkBoundaryImpl : IO Unit := do
  checkEventBrackets
  let prepared := prepareBoundary clusterPiece clusterHermitian clusterCell 2
  let roots := prepared.spectrum.indices
  let weights := roots.map (resultMultiplicity prepared.spectrum.result)
  unless roots.length == 1 && weights.foldr Nat.add 0 == 2 do
    throw (IO.userError "cluster boundary did not retain its double spectral root")
  match prepared.outcome with
  | .clear clear _ paid =>
      let inverse := prepared.uniform_inverse clear paid clusterCell.upper
        ⟨clusterCell.ordered, le_rfl⟩
      unless decide (0 < inverse.actionGap) do
        throw (IO.userError "uniform boundary inverse lacks its positive gap")
      let cache := prepareCoefficients clusterPiece
      let slice := prepareSpectralSlice cache (⟨2, 0⟩ : Canonical)
      let lower := (clear.inverse.actionGap / 4) ^ 2
      let sample := slice.coefficients.eval (⟨clusterCell.upper, 0⟩ : Canonical)
      have certified := prepared.uniform_slice_lower clear paid cache slice clusterCell.upper
        ⟨clusterCell.ordered, le_rfl⟩
      let source := Geometric.GeometricApproximation.exact 0
      let parameter := Name.Coherent.CoherentNamed.Coherence.exact 0
      have agreement := Geometric.Coherent.Comparison.exact_agreesWith 0 source (fun _ => rfl)
      have real : ∀ index, (source.sample index).im = 0 := fun _ => rfl
      have inside : ∀ index, clusterCell.lower ≤ (source.sample index).re ∧
          (source.sample index).re ≤ clusterCell.upper := by
        intro index
        rw [Geometric.GeometricApproximation.exact_sample]
        decide +kernel
      have exclusion := prepared.slice_not_zero clear paid cache slice parameter source agreement real inside
      unless decide (lower ≤ normSq sample) do
        throw (IO.userError "characteristic boundary sample did not meet its retained lower bound")
      let _ := certified
      let _ := exclusion
      report "stage: double-root cell has a clear boundary and retained inverse"
  | .singular _ _ _ => throw (IO.userError "cluster boundary anchor was singular")
  | .unresolved _ _ _ => throw (IO.userError "cluster cell boundary payment was unresolved")
  let opposite := prepareBoundary clusterPiece clusterHermitian clusterCell (-2)
  match opposite.outcome with
  | .clear clear _ paid =>
      let inverse := opposite.uniform_inverse clear paid clusterCell.upper
        ⟨clusterCell.ordered, le_rfl⟩
      unless decide (0 < inverse.actionGap) do
        throw (IO.userError "opposite boundary inverse lacks its positive gap")
      report "stage: opposite boundary has a retained inverse"
  | _ => throw (IO.userError "opposite boundary was not certified clear")
  match opposite.outcome, prepared.outcome with
  | .clear leftClear _ leftPaid, .clear rightClear _ rightPaid =>
      let rectangle := rectangleClearance (left := -2) (right := 2) (by decide) 1 (by decide)
        opposite.toBoundaryWitness leftClear leftPaid prepared.toBoundaryWitness rightClear rightPaid clusterCell.upper
        ⟨clusterCell.ordered, le_rfl⟩
      let points : List Canonical := [⟨-2, 0⟩, ⟨2, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨2, 1⟩]
      let characteristic := atParameter clusterPiece.entries ⟨clusterCell.upper, 0⟩
      unless decide (0 < rectangle.bound) &&
          points.all (fun point => decide (rectangle.bound ≤ normSq (characteristic.eval point))) do
        throw (IO.userError "spectral rectangle did not retain its positive contour bound")
      have sameWinding := characteristicWinding_eq_on_cell (left := -2) (right := 2)
        (by decide) 1 (by decide) (by constructor <;> decide +kernel)
        opposite.toBoundaryWitness leftClear leftPaid prepared.toBoundaryWitness rightClear rightPaid
        (first := clusterCell.lower) (second := clusterCell.upper) ⟨le_rfl, clusterCell.ordered⟩
        ⟨clusterCell.ordered, le_rfl⟩
      let contour := spectralRectangle (-2) 2 1 (by decide) (by decide)
      let exhausted := rectangleInventory prepared.spectrum contour 0
      let inside := rectangleInventory prepared.spectrum contour 1
      let outsideContour := spectralRectangle 2 4 1 (by decide) (by decide)
      let outside := rectangleInventory prepared.spectrum outsideContour 1
      unless exhausted.length == 1 && rectangleInventorySpent exhausted == 0 &&
          exhausted.all (fun entry => entry.2.status == .unresolved) &&
          inside.length == 1 && rectangleInventorySpent inside == 1 &&
          inside.all (fun entry => entry.2.status == .inside && entry.2.insideStage.isSome) &&
          outside.length == 1 && rectangleInventorySpent outside == 1 &&
          outside.all (fun entry => entry.2.status == .outside && entry.2.outsideStage.isSome) do
        throw (IO.userError "rectangle owner attempts lost an exact root or its budgeted classification")
      report "stage: exact spectral owner classified inside, outside and unresolved"
      let lowerWinding := Winding.Box.Basic.quadrupledBoxWinding
        (atParameter clusterPiece.entries ⟨clusterCell.lower, 0⟩) contour
      let upperWinding := Winding.Box.Basic.quadrupledBoxWinding characteristic contour
      unless @decide _ (Int.decEq lowerWinding upperWinding) do
        throw (IO.userError "cluster contour readings changed across the paid cell")
      let _ := sameWinding
      let lowerRectangle := rectangleClearance (left := -2) (right := 2) (by decide) 1 (by decide)
        opposite.toBoundaryWitness leftClear leftPaid prepared.toBoundaryWitness rightClear rightPaid
        clusterCell.lower ⟨le_rfl, clusterCell.ordered⟩
      let exactCount := countBoxSpectrum clusterPiece clusterCell.lower contour
        (by constructor <;> decide +kernel) lowerRectangle
      unless exactCount.val == 2 do
        throw (IO.userError "exact box spectrum lost the double root's multiplicity")
      checkBoundaryPositive prepared contour outsideContour (by constructor <;> decide +kernel)
        (by constructor <;> decide +kernel) exhausted inside outside rfl rfl rfl lowerWinding lowerRectangle
      report "stage: actual cluster contour readings agree across the paid cell"
      report "stage: double-root spectral rectangle has a positive contour bound"
  | _, _ => throw (IO.userError "spectral rectangle did not retain both clear boundaries")
  let unresolved := prepareBoundary clusterPiece clusterHermitian wideClusterCell 2
  match unresolved.outcome with
  | .unresolved _ _ _ => report "stage: wide cell retains unpaid boundary variation"
  | _ => throw (IO.userError "wide cell did not retain its unresolved payment")

/-- Check the computed cell guard and read the retained double-root spectrum. -/
public def checkBoundary : IO Unit := checkBoundaryImpl

end TestPurelib.LinearAlgebra.Matrix.HermitianAdmission
