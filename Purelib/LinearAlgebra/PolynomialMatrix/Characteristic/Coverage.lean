module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Selection
public import Purelib.Approximation.Gaussian.Sequence.Selection.Separation
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Riemann.RootContinuation.CoherentRoot.Comparison
import Purelib.Riemann.RootContinuation.CoherentRoot.PairSeparation
import Purelib.Riemann.RootContinuation.CoherentRoot.PointSeparation
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Data.List.Pairwise
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup
import Purelib.Data.List.Fold
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! Returned characteristic roots and source-channel location. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece CoefficientHermitian)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial.Approximation.Gaussian.Localization (Preparation)
open Purelib.Riemann.RootContinuation.CoherentRoot (PairSeparation PointSeparation CertifiedName)

set_option genInjectivity false in
/-- An original exact or degree-indexed root of one actual returned factor.

The branch equation retains the exact returned factor result. A higher root
uses the original degree index, which the output converts to its track index. -/
inductive FactorRoot (boxed : FTA.Multiplicity.Basic.BoxFactor) : Type where
  /-- The single exact root retained by a linear factor. -/
  | linear (root : Gaussian.Roots.Certificate.ExactRoot boxed.entry.part.polynomial)
      (degree : boxed.entry.part.polynomial.natDegree = 1) (observed : boxed.result = .linear root degree)
  /-- A degree-indexed track retained by a higher factor. -/
  | higher (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
      (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (observed : boxed.result = .higher boxes degree)
      (index : Fin boxed.entry.part.polynomial.natDegree)

constructive_injectivity FactorRoot

namespace FactorRoot

/-- Enumerate an actual factor's original roots in its degree-sized order. -/
@[expose] def ofFin (boxed : FTA.Multiplicity.Basic.BoxFactor) (index : Fin boxed.entry.part.polynomial.natDegree) :
    FactorRoot boxed := by
  cases observed : boxed.result with
  | linear root degree => exact .linear root degree observed
  | higher boxes degree => exact .higher boxes degree observed index

/-- Read the original degree index of an actual returned factor root. -/
@[expose] def toFin {boxed : FTA.Multiplicity.Basic.BoxFactor} (root : FactorRoot boxed) :
    Fin boxed.entry.part.polynomial.natDegree := by
  cases root with
  | linear root degree observed => exact ⟨0, by rw [degree]; decide⟩
  | higher boxes degree observed index => exact index

/-- Enumerating and reading an original degree position recovers that position. -/
theorem toFin_ofFin (boxed : FTA.Multiplicity.Basic.BoxFactor)
    (index : Fin boxed.entry.part.polynomial.natDegree) : (ofFin boxed index).toFin = index := by
  cases boxed with
  | mk entry result =>
    cases result with
    | linear root degree =>
      apply Fin.ext
      have bound : index.val < 1 := index.isLt.trans_eq degree
      change 0 = index.val
      omega0
    | higher boxes degree => rfl

/-- Every returned root occurs at its original degree position in the enumeration. -/
theorem ofFin_toFin {boxed : FTA.Multiplicity.Basic.BoxFactor} (root : FactorRoot boxed) :
    ofFin boxed root.toFin = root := by
  cases boxed with
  | mk entry result =>
    cases result with
    | linear exactRoot degree =>
      cases root with
      | linear root degree observed =>
        cases observed
        rfl
      | higher boxes degree observed index => cases observed
    | higher boxes degree =>
      cases root with
      | linear root degree observed => cases observed
      | higher other otherDegree observed index =>
        cases observed
        rfl

/-- Each returned root retains the exact channel from its factor's cached readback. -/
def name {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (root : FactorRoot boxed) : Name.Basic.Named :=
  match root with
  | .linear exactRoot _ _ => (CoherentNamed.Coherence.exact exactRoot.point).name
  | .higher boxes degree observed index => (readback.higherRoot boxes degree observed index).value.name

/-- Read the original numerical program for a returned root from the retained cache. -/
@[expose] def approximation {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (root : FactorRoot boxed) : Sequence.ApproximationData :=
  match root with
  | .linear exactRoot _ _ => (GeometricApproximation.exact exactRoot.point).toApproximation
  | .higher boxes degree observed index => (readback.higherRoot boxes degree observed index).approximation

/-- The returned named channel agrees with its own retained approximation program. -/
def name_agrees {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (root : FactorRoot boxed) :
    Equivalence.NamedEquivalent (root.name readback) (root.approximation readback).toNamed := by
  cases root with
  | linear exactRoot degree observed =>
    exact Geometric.Coherent.Comparison.exact_agreesWith exactRoot.point
      (GeometricApproximation.exact exactRoot.point) (fun _ => rfl)
  | higher boxes degree observed index =>
    change Equivalence.NamedEquivalent (readback.higherRoot boxes degree observed index).value.name
      (readback.higherRoot boxes degree observed index).approximation.toNamed
    rw [(readback.higherRoot boxes degree observed index).value_approximation]
    exact Equivalence.NamedEquivalent.refl _

/-- Distinct degree indices in one returned factor name inequivalent roots.

The linear branch has only one index. The higher branch uses the original
isolation's separated boxes and the same cached degree-indexed root programs. -/
theorem sameFactor_not_equivalent {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (first second : Fin boxed.entry.part.polynomial.natDegree) (different : first ≠ second) :
    Equivalence.NamedEquivalent ((ofFin boxed first).name readback) ((ofFin boxed second).name readback) → False := by
  cases boxed with
  | mk entry result =>
    cases result with
    | linear root degree =>
      have equal : first = second := by
        apply Fin.ext
        have firstBound : first.val < 1 := first.isLt.trans_eq degree
        have secondBound : second.val < 1 := second.isLt.trans_eq degree
        omega0
      exact (different equal).elim
    | higher boxes degree =>
      change Equivalence.NamedEquivalent (readback.higherRoot boxes degree rfl first).value.name
        (readback.higherRoot boxes degree rfl second).value.name → False
      let separation := Purelib.Geometry.Rational.Box.separationCertificate
        (boxes.isolation.trackAt_pairwiseSeparated first second different)
      exact (readback.higherRoot boxes degree rfl first).not_equivalent_of_separation
        (readback.higherRoot boxes degree rfl second) separation

/-- Distinct coprime factors yield a positive tail separation of their actual cached roots.

Both candidate readbacks identify the original numerical programs. The four
exact and higher cases use the original roots and computed Bézout certificate. -/
def coprimePairBound {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {firstBox secondBox : FTA.Multiplicity.Basic.BoxFactor}
    (firstReadback : FactorReadback piece t preprocessing firstBox)
    (secondReadback : FactorReadback piece t preprocessing secondBox)
    (first : FactorRoot firstBox) (second : FactorRoot secondBox)
    (coprime : Gaussian.Coprime.Basic.CoprimeCertificate
      firstBox.entry.part.polynomial secondBox.entry.part.polynomial)
    {count : Nat} (candidates : Fin count → Sequence.ApproximationData) (left right : Fin count)
    (left_eq : candidates left = first.approximation firstReadback)
    (right_eq : candidates right = second.approximation secondReadback) :
    Sequence.Selection.PairBound candidates left right := by
  cases first with
  | linear firstRoot firstDegree firstObserved =>
    have leftRead : ∀ index, (candidates left).sample index = firstRoot.point := by
      intro index
      rw [left_eq]
      rfl
    have secondNonzero : secondBox.entry.part.polynomial.eval firstRoot.point ≠ 0 := by
      cases coprime.eval_ne_zero firstRoot.point with
      | inl nonzero => exact (nonzero firstRoot.root).elim
      | inr nonzero => exact nonzero
    cases second with
    | linear secondRoot secondDegree secondObserved =>
      have rightRead : ∀ index, (candidates right).sample index = secondRoot.point := by
        intro index
        rw [right_eq]
        rfl
      have different : firstRoot.point - secondRoot.point ≠ 0 := by
        intro zero
        have equal := Purelib.Data.Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero
        have root := secondRoot.root
        rw [← equal] at root
        exact secondNonzero root
      exact ⟨0, 0, Purelib.Data.Gaussian.Norm.Basic.normSq (firstRoot.point - secondRoot.point),
        Purelib.Data.Gaussian.Norm.Basic.normSq_pos different, by
          intro _ firstLater secondLater _ _
          rw [leftRead firstLater, rightRead secondLater]⟩
    | higher boxes degree observed index =>
      let certificate := PointSeparation.ofPoint (secondReadback.higherRoot boxes degree observed index)
        firstRoot.point secondNonzero 0
      exact (certificate.toPairBound candidates right left right_eq leftRead).symm
  | higher firstBoxes firstDegree firstObserved firstIndex =>
    cases second with
    | linear secondRoot secondDegree secondObserved =>
      have rightRead : ∀ index, (candidates right).sample index = secondRoot.point := by
        intro index
        rw [right_eq]
        rfl
      have firstNonzero : firstBox.entry.part.polynomial.eval secondRoot.point ≠ 0 := by
        cases coprime.eval_ne_zero secondRoot.point with
        | inl nonzero => exact nonzero
        | inr nonzero => exact (nonzero secondRoot.root).elim
      let certificate := PointSeparation.ofPoint (firstReadback.higherRoot firstBoxes firstDegree
        firstObserved firstIndex) secondRoot.point firstNonzero 0
      exact certificate.toPairBound candidates left right left_eq rightRead
    | higher secondBoxes secondDegree secondObserved secondIndex =>
      let certificate := PairSeparation.ofCoprime
        (firstReadback.higherRoot firstBoxes firstDegree firstObserved firstIndex)
        (secondReadback.higherRoot secondBoxes secondDegree secondObserved secondIndex) coprime 0 0
      exact certificate.toPairBound candidates left right left_eq right_eq

/-- The actual source comparison supplies an original factor root and its cached-channel comparison. -/
def fromComparison {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    {source : Name.Basic.Named} (comparison : ReturnedComparison readback source) :
    (root : FactorRoot boxed) ×' Equivalence.NamedEquivalent source (root.name readback) := by
  cases comparison with
  | linear root degree observed equivalent =>
      exact ⟨.linear root degree observed, equivalent⟩
  | higher boxes degree observed index equivalent =>
      let rootIndex := Fin.cast boxes.isolation.tracks_length index
      have same : boxes.isolation.trackIndex rootIndex = index := Fin.ext (by rfl)
      rw [← same, readback.higherFamily_get boxes degree observed rootIndex] at equivalent
      exact ⟨.higher boxes degree observed rootIndex, equivalent⟩

/-- Every original factor root supplies an actual real geometric reading.

Linear roots retain their exact point. Higher roots project the same cached
original track samples to the real axis without selecting a completed root. -/
def realApproximation {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (root : FactorRoot boxed) : GeometricApproximation :=
  match root with
  | .linear exactRoot _ _ => GeometricApproximation.exact exactRoot.point
  | .higher boxes degree observed index =>
      let retained := readback.contextHigherRoot boxes degree observed index
      factorRealApproximation piece t preprocessing readback.context _ retained.1 retained.2

/-- The coherent input retained by the original factor-root source equation. -/
def coherent {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (root : FactorRoot boxed) : CoherentNamed :=
  match root with
  | .linear exactRoot _ _ => CoherentNamed.Coherence.exact exactRoot.point
  | .higher boxes degree observed index => (readback.contextHigherRoot boxes degree observed index).2.value

/-- The coherent input names the same returned root channel. -/
theorem coherent_name {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (root : FactorRoot boxed) : (root.coherent readback).name = root.name readback := by
  cases root with
  | linear exactRoot degree observed => rfl
  | higher boxes degree observed index =>
      exact readback.contextHigherRoot_name boxes degree observed index

/-- The original characteristic polynomial vanishes at the retained coherent root. -/
def source_zero {n : Nat} {piece : RawPiece n} {t : Rational} (hermitian : CoefficientHermitian piece)
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (root : FactorRoot boxed) :
    Equivalence.NamedEquivalent (Horner.polynomialEval (atParameter piece.entries ⟨t, 0⟩)
      (root.coherent readback)).name (CoherentNamed.Coherence.exact 0).name := by
  cases root with
  | linear exactRoot degree observed =>
      have correct := readback.linearRoot_correct hermitian
      rw [observed] at correct
      have evaluated := Horner.polynomialEval_exact (atParameter piece.entries ⟨t, 0⟩) exactRoot.point
      rw [correct.2] at evaluated
      exact evaluated
  | higher boxes degree observed index =>
      exact readback.higherRoot_source_zero boxes degree observed index

/-- Each returned characteristic-root channel agrees with its same-cache real reading. -/
def real_agrees {n : Nat} {piece : RawPiece n} {t : Rational} (hermitian : CoefficientHermitian piece)
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (root : FactorRoot boxed) :
    Equivalence.NamedEquivalent (root.name readback) (root.realApproximation readback).toApproximation.toNamed := by
  cases root with
  | linear exactRoot degree observed =>
      exact Geometric.Coherent.Comparison.exact_agreesWith exactRoot.point
        (GeometricApproximation.exact exactRoot.point) (fun _ => rfl)
  | higher boxes degree observed index =>
      have comparison := readback.higherRoot_real_agrees hermitian boxes degree observed index
      rw [readback.contextHigherRoot_name boxes degree observed index] at comparison
      exact comparison

/-- Every sample of the actual real reading has zero imaginary coordinate. -/
theorem realApproximation_im_zero {n : Nat} {piece : RawPiece n} {t : Rational}
    (hermitian : CoefficientHermitian piece)
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (root : FactorRoot boxed) (index : Nat) : ((root.realApproximation readback).sample index).im = 0 := by
  cases root with
  | linear exactRoot degree observed =>
      have correct := readback.linearRoot_correct hermitian
      rw [observed] at correct
      exact correct.1
  | higher boxes degree observed rootIndex => rfl

/-- Separate retained caches of the same original factor root name equivalent roots.

The linear case retains the same exact point. In the higher case both cached
certificates name the same original isolation track and are compared there.
-/
def readbacks_equivalent {n : Nat} {firstPiece secondPiece : RawPiece n}
    {firstTime secondTime : Rational}
    {firstPreprocessing : Compute.PositivePreprocessing (atParameter firstPiece.entries ⟨firstTime, 0⟩)}
    {secondPreprocessing : Compute.PositivePreprocessing (atParameter secondPiece.entries ⟨secondTime, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (first : FactorReadback firstPiece firstTime firstPreprocessing boxed)
    (second : FactorReadback secondPiece secondTime secondPreprocessing boxed) (root : FactorRoot boxed) :
    Equivalence.NamedEquivalent (root.coherent first).name (root.coherent second).name := by
  rw [root.coherent_name first, root.coherent_name second]
  cases root with
  | linear exactRoot degree observed => exact Equivalence.NamedEquivalent.refl _
  | higher boxes degree observed index =>
    change Equivalence.NamedEquivalent (first.higherRoot boxes degree observed index).value.name
      (second.higherRoot boxes degree observed index).value.name
    exact CertifiedName.equivalent_initial ⟨boxed.entry.part.squarefree, degree⟩
      (first.higherRoot boxes degree observed index) (second.higherRoot boxes degree observed index) rfl


end FactorRoot

set_option genInjectivity false in
/-- A source channel located at the actual returned factor and root indices.

The comparison uses the same supplied readback spine at the returned factor
index. The root remains attached to the original result branch. -/
structure LocatedRoot {n : Nat} {piece : RawPiece n} {t : Rational}
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (readbacks : FactorReadbacks piece t preprocessing factors)
    (source : Name.Basic.Named) where
  /-- The original returned factor-list index. -/
  factorIndex : Fin factors.length
  /-- The actual exact or degree-indexed root at that factor. -/
  root : FactorRoot (factors.get factorIndex)
  /-- The source agrees with the root channel from the supplied cached readback. -/
  equivalent : Equivalence.NamedEquivalent source (root.name (readbacks.get factorIndex))

constructive_injectivity LocatedRoot

set_option genInjectivity false in
/-- A returned factor index and the original degree index of one of its roots. -/
structure RootIndex (factors : List FTA.Multiplicity.Basic.BoxFactor) where
  /-- The original returned factor-list position. -/
  factor : Fin factors.length
  /-- The degree index in that same returned factor. -/
  root : Fin (factors.get factor).entry.part.polynomial.natDegree

constructive_injectivity RootIndex

namespace RootIndex

/-- Enumerate every returned factor and every original degree index in their displayed order. -/
@[expose] def enumerate (factors : List FTA.Multiplicity.Basic.BoxFactor) : List (RootIndex factors) :=
  (List.ofFn fun factor : Fin factors.length => factor).flatMap fun factor =>
    List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree => ⟨factor, root⟩

/-- Every original returned factor/degree index occurs in the nested enumeration. -/
theorem mem_enumerate {factors : List FTA.Multiplicity.Basic.BoxFactor} (index : RootIndex factors) :
    index ∈ enumerate factors := by
  cases index with
  | mk factor root =>
    apply Purelib.Data.List.Flatten.mem_flatMap.mpr
    exact ⟨factor, OfFn.Basic.mem_ofFn.mpr ⟨factor, rfl⟩,
      OfFn.Basic.mem_ofFn.mpr ⟨root, rfl⟩⟩

private theorem rows_nodup {factors : List FTA.Multiplicity.Basic.BoxFactor}
    (indices : List (Fin factors.length)) (unique : indices.Nodup) :
    (indices.flatMap fun factor =>
      List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
        (⟨factor, root⟩ : RootIndex factors)).Nodup := by
  induction indices with
  | nil => exact List.Pairwise.nil
  | cons head tail previous =>
    obtain ⟨fresh, tailUnique⟩ := List.pairwise_cons.mp unique
    change (List.ofFn (fun root : Fin (factors.get head).entry.part.polynomial.natDegree =>
      (⟨head, root⟩ : RootIndex factors)) ++ tail.flatMap (fun factor =>
        List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
          (⟨factor, root⟩ : RootIndex factors))).Nodup
    refine Purelib.Data.List.Nodup.nodup_append ?_ (previous tailUnique) ?_
    · apply Purelib.Data.List.OfFn.Nodup.nodup_ofFn_of_injective
      intro first second equal
      apply Fin.ext
      exact congrArg (fun index : RootIndex factors => index.root.val) equal
    · intro first firstMember second secondMember equal
      obtain ⟨_, firstEq⟩ := OfFn.Basic.mem_ofFn.mp firstMember
      obtain ⟨factor, factorMember, rootMember⟩ := Purelib.Data.List.Flatten.mem_flatMap.mp secondMember
      obtain ⟨_, secondEq⟩ := OfFn.Basic.mem_ofFn.mp rootMember
      have left : first.factor = head := (congrArg RootIndex.factor firstEq).symm
      have right : second.factor = factor := (congrArg RootIndex.factor secondEq).symm
      exact fresh factor factorMember (left.symm.trans ((congrArg RootIndex.factor equal).trans right))

/-- The nested returned-index enumeration contains no repeated original index. -/
theorem enumerate_nodup (factors : List FTA.Multiplicity.Basic.BoxFactor) :
    (enumerate factors).Nodup := by
  apply rows_nodup
  exact Purelib.Data.List.OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)

/-- Read the actual returned factor root at the retained pair of indices. -/
@[expose] def factorRoot {factors : List FTA.Multiplicity.Basic.BoxFactor} (index : RootIndex factors) :
    FactorRoot (factors.get index.factor) := FactorRoot.ofFin _ index.root

/-- Reconstructing an index from a returned root reads that same root. -/
theorem factorRoot_ofRoot {factors : List FTA.Multiplicity.Basic.BoxFactor}
    (factor : Fin factors.length) (root : FactorRoot (factors.get factor)) :
    (RootIndex.mk factor root.toFin).factorRoot = root := FactorRoot.ofFin_toFin root

/-- Read the same cached original root channel at the retained pair of indices. -/
def name {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (index : RootIndex factors) : Name.Basic.Named := index.factorRoot.name (readbacks.get index.factor)

/-- Read the numerical program at the same returned factor and degree indices. -/
@[expose] def approximation {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (index : RootIndex factors) : Sequence.ApproximationData :=
  index.factorRoot.approximation (readbacks.get index.factor)

/-- Read the original coherent root at the returned factor and degree indices. -/
def coherent {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (index : RootIndex factors) : CoherentNamed := index.factorRoot.coherent (readbacks.get index.factor)

/-- The coherent source-equation input has the same name as the returned index. -/
theorem coherent_name {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (index : RootIndex factors) : (index.coherent readbacks).name = index.name readbacks :=
  index.factorRoot.coherent_name (readbacks.get index.factor)

/-- Separate caches at the same original factor/root index name equivalent roots. -/
def readbacks_equivalent {n : Nat} {firstPiece secondPiece : RawPiece n} {firstTime secondTime : Rational}
    {firstPreprocessing : Compute.PositivePreprocessing (atParameter firstPiece.entries ⟨firstTime, 0⟩)}
    {secondPreprocessing : Compute.PositivePreprocessing (atParameter secondPiece.entries ⟨secondTime, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor}
    (first : FactorReadbacks firstPiece firstTime firstPreprocessing factors)
    (second : FactorReadbacks secondPiece secondTime secondPreprocessing factors) (index : RootIndex factors) :
    Equivalence.NamedEquivalent (index.coherent first).name (index.coherent second).name :=
  index.factorRoot.readbacks_equivalent (first.get index.factor) (second.get index.factor)

/-- The original characteristic polynomial vanishes at this same cached index. -/
def source_zero {n : Nat} {piece : RawPiece n} {t : Rational} (hermitian : CoefficientHermitian piece)
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (index : RootIndex factors) :
    Equivalence.NamedEquivalent (Horner.polynomialEval (atParameter piece.entries ⟨t, 0⟩)
      (index.coherent readbacks)).name (CoherentNamed.Coherence.exact 0).name :=
  index.factorRoot.source_zero hermitian (readbacks.get index.factor)

/-- Read the real-projected geometric approximation of this cached index. -/
def realApproximation {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (index : RootIndex factors) : GeometricApproximation :=
  index.factorRoot.realApproximation (readbacks.get index.factor)

/-- The returned root channel agrees with its same-cache real projection. -/
def real_agrees {n : Nat} {piece : RawPiece n} {t : Rational} (hermitian : CoefficientHermitian piece)
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (index : RootIndex factors) :
    Equivalence.NamedEquivalent (index.name readbacks) (index.realApproximation readbacks).toApproximation.toNamed :=
  index.factorRoot.real_agrees hermitian (readbacks.get index.factor)

/-- Every sample of the indexed real projection has zero imaginary part. -/
theorem realApproximation_im_zero {n : Nat} {piece : RawPiece n} {t : Rational}
    (hermitian : CoefficientHermitian piece)
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (index : RootIndex factors) (sample : Nat) : ((index.realApproximation readbacks).sample sample).im = 0 :=
  index.factorRoot.realApproximation_im_zero hermitian (readbacks.get index.factor) sample

/-- Compute a tail gap between roots of different returned factors.

The pairwise coprimality is the actual result's evidence, and both root
programs are read from the supplied original cache at their original indices. -/
def crossFactorPairBound {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (first second : RootIndex factors) (different : first.factor ≠ second.factor)
    {count : Nat} (candidates : Fin count → Sequence.ApproximationData) (left right : Fin count)
    (left_eq : candidates left = first.approximation readbacks)
    (right_eq : candidates right = second.approximation readbacks) :
    Sequence.Selection.PairBound candidates left right := by
  have relation : Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart (factors.get first.factor).factor)
      (Part.Factor.toPart (factors.get second.factor).factor) := by
    if ordered : first.factor.val < second.factor.val then
      exact Purelib.Data.List.Pairwise.pairwise_get_of_val_lt pairwise first.factor second.factor ordered
    else
      have reverse : second.factor.val < first.factor.val := by
        have unequal : first.factor.val ≠ second.factor.val := fun eq => different (Fin.ext eq)
        omega0
      exact Gaussian.Multiplicity.CoprimeRelation.coprimeRelation_symm
        (Purelib.Data.List.Pairwise.pairwise_get_of_val_lt pairwise second.factor first.factor reverse)
  let coprime := Gaussian.Multiplicity.CoprimeRelation.coprimeCertificateOfRelation _ _ relation
  exact FactorRoot.coprimePairBound (readbacks.get first.factor) (readbacks.get second.factor)
    first.factorRoot second.factorRoot coprime candidates left right left_eq right_eq

/-- Roots in distinct returned factors have inequivalent original named channels.

The computed positive gap applies at the distinct positions zero and one of
the displayed two-program family. The comparison uses the same cached programs. -/
theorem crossFactor_not_equivalent {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (first second : RootIndex factors) (different : first.factor ≠ second.factor) :
    Equivalence.NamedEquivalent (first.name readbacks) (second.name readbacks) → False := by
  intro equivalent
  let firstApprox := first.approximation readbacks
  let secondApprox := second.approximation readbacks
  let candidates : Fin 2 → Sequence.ApproximationData := fun index =>
    if index = 0 then firstApprox else secondApprox
  let bound := crossFactorPairBound readbacks pairwise first second different candidates 0 1 rfl rfl
  have names : Equivalence.NamedEquivalent firstApprox.toNamed secondApprox.toNamed :=
    (first.factorRoot.name_agrees (readbacks.get first.factor)).symm.trans
      (equivalent.trans (second.factorRoot.name_agrees (readbacks.get second.factor)))
  let numeric := Equivalence.Equivalent.trans
    (Equivalence.Equivalent.symm (Equivalence.Equivalent.toNamed_sampling firstApprox))
    (Equivalence.Equivalent.trans names (Equivalence.Equivalent.toNamed_sampling secondApprox))
  let comparison := numeric.compare bound.leftIndex bound.rightIndex bound.gap bound.positive
  have lower := bound.lower (by decide) comparison.leftIndex comparison.rightIndex
    comparison.left_ge comparison.right_ge
  have upper := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  exact not_lt_of_ge lower upper

/-- Distinct returned factor/degree indices have inequivalent original root names.

Both same-factor isolation and cross-factor coprimality are read from the
original result and the single supplied cache. -/
theorem not_equivalent {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (first second : RootIndex factors) (different : first ≠ second) :
    Equivalence.NamedEquivalent (first.name readbacks) (second.name readbacks) → False := by
  if same : first.factor = second.factor then
    cases first with
    | mk firstFactor firstRoot =>
      cases second with
      | mk secondFactor secondRoot =>
        change firstFactor = secondFactor at same
        cases same
        have rootsDifferent : firstRoot ≠ secondRoot := by
          intro equal
          cases equal
          exact different rfl
        exact FactorRoot.sameFactor_not_equivalent (readbacks.get firstFactor) firstRoot secondRoot rootsDifferent
  else
    exact crossFactor_not_equivalent readbacks pairwise first second same

/-- A source channel cannot agree with two different original returned root indices. -/
theorem eq_of_common_source {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} (readbacks : FactorReadbacks piece t preprocessing factors)
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    {source : Name.Basic.Named} (first second : RootIndex factors)
    (left : Equivalence.NamedEquivalent source (first.name readbacks))
    (right : Equivalence.NamedEquivalent source (second.name readbacks)) : first = second := by
  cases first with
  | mk firstFactor firstRoot =>
    cases second with
    | mk secondFactor secondRoot =>
      by_cases sameFactor : firstFactor = secondFactor
      · cases sameFactor
        by_cases sameRoot : firstRoot = secondRoot
        · cases sameRoot
          rfl
        · have different : (⟨firstFactor, firstRoot⟩ : RootIndex factors) ≠ ⟨firstFactor, secondRoot⟩ := by
            intro equal
            cases equal
            exact sameRoot rfl
          exact (not_equivalent readbacks pairwise _ _ different (left.symm.trans right)).elim
      · have different : (⟨firstFactor, firstRoot⟩ : RootIndex factors) ≠ ⟨secondFactor, secondRoot⟩ := by
          intro equal
          cases equal
          exact sameFactor rfl
        exact (not_equivalent readbacks pairwise _ _ different (left.symm.trans right)).elim

/-- The original factor multiplicity attached to this actual root occurrence. -/
@[expose] def multiplicity {factors : List FTA.Multiplicity.Basic.BoxFactor} (index : RootIndex factors) : Nat :=
  (factors.get index.factor).entry.multiplicity

/-- Every retained root occurrence has positive original factor multiplicity. -/
theorem multiplicity_positive {factors : List FTA.Multiplicity.Basic.BoxFactor} (index : RootIndex factors) :
    0 < index.multiplicity := (factors.get index.factor).entry.multiplicityPositive

private theorem constant_sum (count weight : Nat) :
    (List.ofFn (fun _ : Fin count => weight)).foldr Nat.add 0 = weight * count := by
  induction count with
  | zero => rfl
  | succ count previous =>
    rw [OfFn.Basic.ofFn_succ]
    change weight + (List.ofFn (fun _ : Fin count => weight)).foldr Nat.add 0 = weight * (count + 1)
    rw [previous, Nat.mul_succ, Nat.add_comm]

private theorem row_weight (factors : List FTA.Multiplicity.Basic.BoxFactor) (factor : Fin factors.length) :
    ((List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
      (⟨factor, root⟩ : RootIndex factors)).map multiplicity).foldr Nat.add 0 =
      (factors.get factor).entry.multiplicity * (factors.get factor).entry.part.polynomial.natDegree := by
  rw [OfFn.Basic.map_ofFn]
  change (List.ofFn (fun _ : Fin (factors.get factor).entry.part.polynomial.natDegree =>
    (factors.get factor).entry.multiplicity)).foldr Nat.add 0 = _
  exact constant_sum _ _

private theorem rows_weight {factors : List FTA.Multiplicity.Basic.BoxFactor}
    (indices : List (Fin factors.length)) :
    (((indices.flatMap fun factor =>
      List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
        (⟨factor, root⟩ : RootIndex factors)).map multiplicity).foldr Nat.add 0) =
      (indices.map fun factor => (factors.get factor).entry.multiplicity *
        (factors.get factor).entry.part.polynomial.natDegree).foldr Nat.add 0 := by
  induction indices with
  | nil => rfl
  | cons head tail previous =>
    change ((List.ofFn (fun root : Fin (factors.get head).entry.part.polynomial.natDegree =>
      (⟨head, root⟩ : RootIndex factors)) ++ tail.flatMap (fun factor =>
        List.ofFn fun root : Fin (factors.get factor).entry.part.polynomial.natDegree =>
          (⟨factor, root⟩ : RootIndex factors))).map multiplicity).foldr Nat.add 0 = _
    rw [Purelib.Data.List.Map.map_append, Purelib.Data.List.Fold.foldr_add_append, row_weight, previous]
    rfl

private theorem factor_weights (factors : List FTA.Multiplicity.Basic.BoxFactor) :
    (factors.map fun boxed => boxed.entry.multiplicity * boxed.entry.part.polynomial.natDegree).foldr Nat.add 0 =
      weightedOwnerCount factors := by
  induction factors with
  | nil => rfl
  | cons head tail previous =>
    change head.entry.multiplicity * head.entry.part.polynomial.natDegree +
      (tail.map fun boxed => boxed.entry.multiplicity * boxed.entry.part.polynomial.natDegree).foldr Nat.add 0 =
      head.entry.multiplicity * ownerCount head + weightedOwnerCount tail
    rw [previous, ownerCount_eq_degree]

/-- Summing the original multiplicity at each returned root index equals the retained owner count. -/
theorem enumerate_weighted (factors : List FTA.Multiplicity.Basic.BoxFactor) :
    ((enumerate factors).map multiplicity).foldr Nat.add 0 = weightedOwnerCount factors := by
  unfold enumerate
  rw [rows_weight, OfFn.Basic.map_ofFn]
  have entries : List.ofFn (fun factor : Fin factors.length => factors.get factor) = factors :=
    OfFn.Basic.ofFn_getElem factors
  have table : List.ofFn (fun factor : Fin factors.length =>
      (factors.get factor).entry.multiplicity * (factors.get factor).entry.part.polynomial.natDegree) =
      factors.map (fun boxed => boxed.entry.multiplicity * boxed.entry.part.polynomial.natDegree) := by
    calc
      _ = (List.ofFn (fun factor : Fin factors.length => factors.get factor)).map
          (fun boxed => boxed.entry.multiplicity * boxed.entry.part.polynomial.natDegree) :=
        OfFn.Basic.map_ofFn.symm
      _ = _ := congrArg (List.map (fun boxed : FTA.Multiplicity.Basic.BoxFactor =>
        boxed.entry.multiplicity * boxed.entry.part.polynomial.natDegree)) entries
  change (List.ofFn (fun factor : Fin factors.length =>
    (factors.get factor).entry.multiplicity * (factors.get factor).entry.part.polynomial.natDegree)).foldr
      Nat.add 0 = _
  rw [table, factor_weights]

/-- An actual positive isolation enumerates the matrix dimension with original multiplicities. -/
theorem isolate_enumerate_weighted {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise) :
    ((enumerate factors).map multiplicity).foldr Nat.add 0 = n := by
  have count := isolate_weightedOwnerCount piece.entries ⟨t, 0⟩
  rw [observed] at count
  exact (enumerate_weighted factors).trans count

end RootIndex

/-- Locate a source channel using one retained cache of the actual returned factor list. -/
def locateSource {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise)
    (readbacks : FactorReadbacks piece t preprocessing factors)
    {source : GeometricApproximation} (preparation : Preparation (atParameter piece.entries ⟨t, 0⟩) source)
    (same : preparation.decomposition = preprocessing.decomposition)
    (selection : Preparation.Selection preparation) :
    LocatedRoot preprocessing factors readbacks source.toApproximation.toNamed := by
  let index := sourceFactorIndex piece t preprocessing factors nonempty pairwise observed preparation same selection
  let readback := readbacks.get index
  let comparison := sourceReturnedComparison piece t preprocessing factors nonempty pairwise observed
    preparation same selection readback
  let retained := FactorRoot.fromComparison readback comparison
  exact ⟨index, retained.1, retained.2⟩

/-- Locate the original source channel at a pair in the actual returned root enumeration.

The returned indices use the same factor list and the caller's retained
readback spine. Both exact and higher result branches are covered. -/
def locateSourceIndex {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise)
    (readbacks : FactorReadbacks piece t preprocessing factors)
    {source : GeometricApproximation} (preparation : Preparation (atParameter piece.entries ⟨t, 0⟩) source)
    (same : preparation.decomposition = preprocessing.decomposition)
    (selection : Preparation.Selection preparation) :
    (index : RootIndex factors) ×' Equivalence.NamedEquivalent source.toApproximation.toNamed
      (index.name readbacks) := by
  let located := locateSource piece t preprocessing factors nonempty pairwise observed readbacks
    preparation same selection
  let index : RootIndex factors := ⟨located.factorIndex, located.root.toFin⟩
  refine ⟨index, ?_⟩
  change Equivalence.NamedEquivalent source.toApproximation.toNamed
    ((FactorRoot.ofFin _ located.root.toFin).name (readbacks.get located.factorIndex))
  rw [FactorRoot.ofFin_toFin]
  exact located.equivalent

/-- The located original source channel has no other returned factor/degree index.

The same retained result, readback spine, source preparation and selection
are used for the locator and for the comparison with any competing index. -/
theorem locateSourceIndex_unique {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise)
    (readbacks : FactorReadbacks piece t preprocessing factors)
    {source : GeometricApproximation} (preparation : Preparation (atParameter piece.entries ⟨t, 0⟩) source)
    (same : preparation.decomposition = preprocessing.decomposition)
    (selection : Preparation.Selection preparation) (candidate : RootIndex factors)
    (equivalent : Equivalence.NamedEquivalent source.toApproximation.toNamed (candidate.name readbacks)) :
    candidate = (locateSourceIndex piece t preprocessing factors nonempty pairwise observed readbacks
      preparation same selection).1 :=
  RootIndex.eq_of_common_source readbacks pairwise candidate _ equivalent
    (locateSourceIndex piece t preprocessing factors nonempty pairwise observed readbacks preparation same selection).2

section ResidualLocation

variable {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise)
    (readbacks : FactorReadbacks piece t preprocessing factors)
    (source : GeometricApproximation) (scale : Rational) (positive : 0 ≤ scale)
    (residual : ∀ index, Purelib.Data.Gaussian.Norm.Basic.normSq
      ((atParameter piece.entries ⟨t, 0⟩).eval (source.sample index)) ≤
        quarterRadius scale index)

set_option genInjectivity false in
/-- A residual source located in the actual returned factor and degree indices.

The original preparation and selection are retained with their defining
equations. The located channel uses the supplied returned-factor cache. -/
structure ResidualLocation where
  /-- The preparation constructed from the original source and residual. -/
  preparation : Preparation (atParameter piece.entries ⟨t, 0⟩) source
  /-- The preparation is the actual residual-based construction. -/
  preparation_eq : preparation = sourcePreparation piece t preprocessing source scale positive residual
  /-- The stable selection computed from that preparation. -/
  selection : Preparation.Selection preparation
  /-- The retained selection is the computed selection. -/
  selection_eq : selection = preparation.select
  /-- The preparation retains the original characteristic decomposition. -/
  decomposition_eq : preparation.decomposition = preprocessing.decomposition
  /-- The original returned index and its source-channel comparison. -/
  located : (index : RootIndex factors) ×' Equivalence.NamedEquivalent source.toApproximation.toNamed
    (index.name readbacks)
  /-- The located result is computed from the retained preparation and selection. -/
  located_eq : located = locateSourceIndex piece t preprocessing factors nonempty pairwise observed readbacks
    preparation decomposition_eq selection

constructive_injectivity ResidualLocation

/-- Construct the source location from a geometric residual and the actual isolation cache. -/
def locateResidual : ResidualLocation piece t preprocessing factors nonempty pairwise observed readbacks
    source scale positive residual := by
  let preparation := sourcePreparation piece t preprocessing source scale positive residual
  let same := sourcePreparation_decomposition piece t preprocessing source scale positive residual
  let selection := preparation.select
  let located := locateSourceIndex piece t preprocessing factors nonempty pairwise observed readbacks
    preparation same selection
  exact ⟨preparation, rfl, selection, rfl, same, located, rfl⟩

/-- The returned index is in the original duplicate-free enumeration. -/
theorem ResidualLocation.mem_enumerate
    (location : ResidualLocation piece t preprocessing factors nonempty pairwise observed readbacks
      source scale positive residual) : location.located.1 ∈ RootIndex.enumerate factors :=
  RootIndex.mem_enumerate location.located.1

/-- No other original returned index names the same source channel. -/
theorem ResidualLocation.unique
    (location : ResidualLocation piece t preprocessing factors nonempty pairwise observed readbacks
      source scale positive residual) (candidate : RootIndex factors)
    (equivalent : Equivalence.NamedEquivalent source.toApproximation.toNamed (candidate.name readbacks)) :
    candidate = location.located.1 :=
  RootIndex.eq_of_common_source readbacks pairwise candidate location.located.1 equivalent location.located.2

/-- The original source agrees with the located index's same-cache real projection. -/
def ResidualLocation.real_agrees (hermitian : CoefficientHermitian piece)
    (location : ResidualLocation piece t preprocessing factors nonempty pairwise observed readbacks
      source scale positive residual) :
    Equivalence.NamedEquivalent source.toApproximation.toNamed
      (location.located.1.realApproximation readbacks).toApproximation.toNamed :=
  location.located.2.trans (location.located.1.real_agrees hermitian readbacks)

end ResidualLocation

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
