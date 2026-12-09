module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coverage
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Polynomial.Dense.Basic

/-! Complete characteristic-root readings at a rational parameter. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece CoefficientHermitian)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Rational.Geometric
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition

/-- Read the original coherent root from the result's retained cache. -/
def resultRoot {n : Nat} {piece : RawPiece n} {t : Rational}
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result) (index : ResultIndex result) : CoherentNamed := by
  cases result with
  | zero _ => exact nomatch index
  | constant _ _ => exact nomatch index
  | positive _ _ _ _ => exact index.coherent readbacks

/-- Corresponding result indices name equivalent roots in the two original retained caches.

The result identity determines the same factor and degree indices. The two
readback caches are compared by their common original track, not identified.
-/
def resultRoot_transport_equivalent {n : Nat} {firstPiece secondPiece : RawPiece n}
    {firstTime secondTime : Rational}
    (first : FTA.Multiplicity.Basic.BoxResult (atParameter firstPiece.entries ⟨firstTime, 0⟩))
    (second : FTA.Multiplicity.Basic.BoxResult (atParameter secondPiece.entries ⟨secondTime, 0⟩))
    (firstReadbacks : ResultReadbacks firstPiece firstTime first)
    (secondReadbacks : ResultReadbacks secondPiece secondTime second)
    (polynomialEq : atParameter firstPiece.entries ⟨firstTime, 0⟩ =
      atParameter secondPiece.entries ⟨secondTime, 0⟩)
    (same : (polynomialEq ▸ first) = second) (index : ResultIndex first) :
    Equivalence.NamedEquivalent (resultRoot first firstReadbacks index).name
      (resultRoot second secondReadbacks (transportResultIndex polynomialEq same index)).name := by
  have factorsEq := resultFactors_transport polynomialEq same
  cases first with
  | zero _ => exact nomatch index
  | constant _ _ => exact nomatch index
  | positive firstPreprocessing firstFactors firstNonempty firstPairwise =>
    cases second with
    | zero _ => exact (firstNonempty factorsEq).elim
    | constant _ _ => exact (firstNonempty factorsEq).elim
    | positive secondPreprocessing secondFactors secondNonempty secondPairwise =>
      change firstFactors = secondFactors at factorsEq
      cases factorsEq
      have sameIndex : transportResultIndex polynomialEq same index = index :=
        eq_of_heq (transportResultIndex_heq polynomialEq same index)
      rw [sameIndex]
      exact RootIndex.readbacks_equivalent firstReadbacks secondReadbacks index

/-- Read the real projected approximation of an original indexed root. -/
def resultReal {n : Nat} {piece : RawPiece n} {t : Rational}
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result) (index : ResultIndex result) : GeometricApproximation := by
  cases result with
  | zero _ => exact nomatch index
  | constant _ _ => exact nomatch index
  | positive _ _ _ _ => exact index.realApproximation readbacks

/-- The real projected root agrees with the original coherent root. -/
def resultReal_agrees {n : Nat} {piece : RawPiece n} {t : Rational}
    (hermitian : CoefficientHermitian piece)
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result) (index : ResultIndex result) :
    Equivalence.NamedEquivalent (resultRoot result readbacks index).name
      (resultReal result readbacks index).toApproximation.toNamed := by
  cases result with
  | zero _ => exact nomatch index
  | constant _ _ => exact nomatch index
  | positive preprocessing factors _ _ =>
      change FactorReadbacks piece t preprocessing factors at readbacks
      change Equivalence.NamedEquivalent (index.coherent readbacks).name
        (index.realApproximation readbacks).toApproximation.toNamed
      rw [RootIndex.coherent_name readbacks index]
      exact index.real_agrees hermitian readbacks

/-- The characteristic polynomial vanishes at the original coherent root. -/
def resultRoot_zero {n : Nat} {piece : RawPiece n} {t : Rational}
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result) (index : ResultIndex result) :
    Equivalence.NamedEquivalent
      (Horner.polynomialEval (atParameter piece.entries ⟨t, 0⟩) (resultRoot result readbacks index)).name
      (CoherentNamed.Coherence.exact 0).name := by
  cases result with
  | zero _ => exact nomatch index
  | constant _ _ => exact nomatch index
  | positive _ _ _ _ => exact index.source_zero readbacks

/-- Every sample of the projected root has zero imaginary component. -/
theorem resultReal_im_zero {n : Nat} {piece : RawPiece n} {t : Rational}
    (hermitian : CoefficientHermitian piece)
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (readbacks : ResultReadbacks piece t result) (index : ResultIndex result) (sample : Nat) :
    ((resultReal result readbacks index).sample sample).im = 0 := by
  cases result with
  | zero _ => exact nomatch index
  | constant _ _ => exact nomatch index
  | positive _ _ _ _ => exact index.realApproximation_im_zero hermitian readbacks sample

set_option genInjectivity false in
/-- The exact characteristic isolation together with coherent readbacks of its original boxes. -/
structure RationalSpectrum {n : Nat} (piece : RawPiece n) (t : Rational) extends BoxSpectrum piece t where
  /-- Coherent readbacks indexed by the same original box result. -/
  readbacks : ResultReadbacks piece t result

/-- Prepare optional coherent readbacks of the same original exact isolation. -/
@[expose] def BoxSpectrum.readbacks {n : Nat} {piece : RawPiece n} {t : Rational}
    (boxes : BoxSpectrum piece t) : ResultReadbacks piece t boxes.result :=
  ResultReadbacks.build piece t boxes.result boxes.result_eq

namespace RationalSpectrum

/-- Compute the original isolation once and build its readbacks from that result. -/
@[expose] def prepare {n : Nat} (piece : RawPiece n) (t : Rational) : RationalSpectrum piece t :=
  let boxes := BoxSpectrum.prepare piece t
  ⟨boxes, boxes.readbacks⟩

/-- A nonzero constant characteristic polynomial cannot have a shrinking residual. -/
private theorem constant_no_residual {n : Nat} (piece : RawPiece n) (t : Rational)
    (nonzero : (atParameter piece.entries ⟨t, 0⟩).isZero = false)
    (degree : (atParameter piece.entries ⟨t, 0⟩).natDegree = 0)
    (source : GeometricApproximation) (scale : Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, normSq ((atParameter piece.entries ⟨t, 0⟩).eval (source.sample index)) ≤
      quarterRadius scale index) : False := by
  let p := atParameter piece.entries ⟨t, 0⟩
  have coeffPositive : 0 < normSq p.leadingCoeff :=
    Purelib.Data.Gaussian.Norm.Basic.normSq_pos (DensePolynomial.leadingCoeff_ne_zero nonzero)
  let index := Search.firstQuarterBelow scale 0 (normSq p.leadingCoeff)
  have small : quarterRadius scale index < normSq p.leadingCoeff :=
    Search.firstQuarterBelow_accurate scale nonnegative 0 _ coeffPositive
  have evaluates : p.eval (source.sample index) = p.leadingCoeff := by
    calc
      _ = p.normalize.eval (source.sample index) := (DensePolynomial.eval_normalize p _).symm
      _ = _ := by
        rw [DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nonzero degree,
          DensePolynomial.eval_constant]
  have bound := residual index
  rw [evaluates] at bound
  exact (not_lt_of_ge bound) small

/-- The original residual-location cache for a retained isolation branch.

The positive branch is the existing `Characteristic.ResidualLocation`, with
its preparation, selection and located-result equations. The other branches
carry no location. -/
@[expose] def ResidualCache {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t) (source : GeometricApproximation)
    (scale : Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, normSq ((atParameter piece.entries ⟨t, 0⟩).eval (source.sample index)) ≤
      quarterRadius scale index) : Type 1 := by
  rcases spectrum with ⟨⟨result, result_eq, _, _⟩, readbacks⟩
  cases result with
  | zero _ => exact PEmpty
  | constant _ _ => exact PEmpty
  | positive preprocessing factors nonempty pairwise =>
      exact Characteristic.ResidualLocation piece t preprocessing factors nonempty pairwise result_eq.symm
        readbacks source scale nonnegative residual

/-- Locate a shrinking residual in the retained spectrum's original root indices.

The isolation branch and its preprocessing equation are derived from the
retained result. The returned comparison uses the same cached root readback. -/
def locateResidual {n : Nat} {piece : RawPiece n} {t : Rational}
    (spectrum : RationalSpectrum piece t) (source : GeometricApproximation)
    (scale : Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, normSq ((atParameter piece.entries ⟨t, 0⟩).eval (source.sample index)) ≤
      quarterRadius scale index) :
    ResidualCache spectrum source scale nonnegative residual := by
  rcases spectrum with ⟨⟨result, result_eq, _, _⟩, readbacks⟩
  have shape := isolate_shape piece.entries ⟨t, 0⟩
  rw [← result_eq] at shape
  cases result with
  | zero certificate => exact shape.elim
  | constant nonzero degree =>
      exact (constant_no_residual piece t nonzero degree source scale nonnegative residual).elim
  | positive preprocessing factors nonempty pairwise =>
      exact Characteristic.locateResidual piece t preprocessing factors nonempty pairwise
        result_eq.symm readbacks source scale nonnegative residual

namespace ResidualCache

variable {n : Nat} {piece : RawPiece n} {t : Rational}
  {spectrum : RationalSpectrum piece t} {source : GeometricApproximation} {scale : Rational}
  {nonnegative : 0 ≤ scale}
  {residual : ∀ index, normSq ((atParameter piece.entries ⟨t, 0⟩).eval (source.sample index)) ≤
    quarterRadius scale index}

/-- Read the existing residual-location cache in its original positive branch.

The result retains the original preparation, selection, decomposition and
located-result equations; this projection does not rerun their construction. -/
def positive (location : ResidualCache spectrum source scale nonnegative residual)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : spectrum.result = .positive preprocessing factors nonempty pairwise) :
    Characteristic.ResidualLocation piece t preprocessing factors nonempty pairwise
      (spectrum.result_eq.symm.trans observed)
      (spectrum.readbacks.positiveFactors preprocessing factors nonempty pairwise observed)
      source scale nonnegative residual := by
  rcases spectrum with ⟨⟨result, result_eq, _, _⟩, readbacks⟩
  cases result with
  | zero _ => cases observed
  | constant _ _ => cases observed
  | positive _ _ _ _ =>
      cases observed
      exact location

/-- Read the original index from the retained residual location. -/
def index (location : ResidualCache spectrum source scale nonnegative residual) : ResultIndex spectrum.result := by
  rcases spectrum with ⟨⟨result, result_eq, _, _⟩, readbacks⟩
  cases result with
  | zero _ => exact nomatch location
  | constant _ _ => exact nomatch location
  | positive _ _ _ _ => exact location.located.1

/-- Compare the source with the original root read from the same cached location. -/
def source_agrees (location : ResidualCache spectrum source scale nonnegative residual) :
    Equivalence.NamedEquivalent source.toApproximation.toNamed
      (resultRoot spectrum.result spectrum.readbacks location.index).name := by
  rcases spectrum with ⟨⟨result, result_eq, _, _⟩, readbacks⟩
  cases result with
  | zero _ => exact nomatch location
  | constant _ _ => exact nomatch location
  | positive preprocessing factors _ _ =>
      change FactorReadbacks piece t preprocessing factors at readbacks
      change Equivalence.NamedEquivalent source.toApproximation.toNamed
        (location.located.1.coherent readbacks).name
      rw [RootIndex.coherent_name readbacks location.located.1]
      exact location.located.2

/-- The located residual is one of the spectrum's original enumerated indices. -/
theorem mem_indices (location : ResidualCache spectrum source scale nonnegative residual) :
    location.index ∈ spectrum.indices := spectrum.mem_indices _

/-- The residual source agrees with the located root's real projection. -/
def real_agrees (location : ResidualCache spectrum source scale nonnegative residual)
    (hermitian : CoefficientHermitian piece) :
    Equivalence.NamedEquivalent source.toApproximation.toNamed
      (resultReal spectrum.result spectrum.readbacks location.index).toApproximation.toNamed :=
  location.source_agrees.trans
    (resultReal_agrees hermitian spectrum.result spectrum.readbacks _)

/-- No other original spectrum index names the same residual source. -/
theorem unique (location : ResidualCache spectrum source scale nonnegative residual)
    (candidate : ResultIndex spectrum.result)
    (equivalent : Equivalence.NamedEquivalent source.toApproximation.toNamed
      (resultRoot spectrum.result spectrum.readbacks candidate).name) :
    candidate = location.index := by
  rcases spectrum with ⟨⟨result, result_eq, _, _⟩, readbacks⟩
  cases result with
  | zero _ => exact nomatch candidate
  | constant _ _ => exact nomatch candidate
  | positive preprocessing factors nonempty pairwise =>
      change FactorReadbacks piece t preprocessing factors at readbacks
      apply RootIndex.eq_of_common_source readbacks pairwise candidate _
      · change Equivalence.NamedEquivalent source.toApproximation.toNamed
          (candidate.coherent readbacks).name at equivalent
        rw [RootIndex.coherent_name readbacks candidate] at equivalent
        exact equivalent
      · have located := location.source_agrees
        change Equivalence.NamedEquivalent source.toApproximation.toNamed (location.located.1.coherent
            readbacks).name at located
        rw [RootIndex.coherent_name readbacks location.located.1] at located
        exact located

end ResidualCache

end RationalSpectrum

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
