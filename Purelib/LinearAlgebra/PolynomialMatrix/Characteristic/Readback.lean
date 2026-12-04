module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Realization
public import Purelib.Riemann.RootContinuation.CoherentRoot.Family
import Purelib.Data.List.Map
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
meta import Purelib.Elab.ConstructiveInjectivity

/-! Indexed readbacks of the characteristic isolator's original factors. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic (PositiveContext)
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation.CoherentRoot (Family CertifiedName)

/-- The retained root-cache type for one actual returned factor.

An exact linear result needs no track cache. A higher result retains a family
indexed by the original ordered isolation track list. -/
@[expose] def FactorRoots (boxed : FTA.Multiplicity.Basic.BoxFactor) : Type 1 :=
  match boxed.result with
  | .linear _ _ => PUnit
  | .higher boxes _ => Family boxes.isolation.tracks

/-- Build the coherent cache from the actual result of one original factor. -/
@[expose] def factorRoots (boxed : FTA.Multiplicity.Basic.BoxFactor) : FactorRoots boxed := by
  unfold FactorRoots
  cases observed : boxed.result with
  | linear root degree => exact PUnit.unit
  | higher boxes degree => exact Family.ofTracks boxed.entry.degreePositive boxes.isolation.tracks

set_option genInjectivity false in
/-- One actual returned factor, its original preprocessing context, and its root cache.

The parent factor remains an index, and its focused entry is identified with
the original preprocessing occurrence. Higher roots retain their track spine. -/
structure FactorReadback {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (boxed : FTA.Multiplicity.Basic.BoxFactor) where
  /-- The focused occurrence in the same original preprocessing. -/
  context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries
  /-- The focus is the entry retained by the actual returned factor. -/
  focus_eq : context.focus = boxed.entry
  /-- The cache is built over the exact returned factor result. -/
  roots : FactorRoots boxed

constructive_injectivity FactorReadback

/-- Build a factor readback from its exact original context and returned entry identity. -/
@[expose] def FactorReadback.build {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (boxed : FTA.Multiplicity.Basic.BoxFactor)
    (context : PositiveContext preprocessing.decomposition.positiveMultiplicityEntries)
    (focusEq : context.focus = boxed.entry) : FactorReadback piece t preprocessing boxed :=
  ⟨context, focusEq, factorRoots boxed⟩

/-- Read the cached root at an original degree index of the same returned higher factor.

The supplied branch equation identifies the original result with its higher
constructor. Lookup consumes the retained family and original track index. -/
@[expose] def FactorReadback.higherRoot {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :
    CertifiedName (boxes.isolation.trackAt index) := by
  have roots := readback.roots
  unfold FactorRoots at roots
  rw [observed] at roots
  exact roots.get (boxes.isolation.trackIndex index)

/-- A returned linear root is real and zeros the original characteristic polynomial.

The conclusion inspects the exact result already retained by this factor;
the preprocessing context supplies the same focused factorization. -/
theorem FactorReadback.linearRoot_correct {n : Nat} {piece : RawPiece n}
    (hermitian : Purelib.LinearAlgebra.Matrix.Hermitian.Path.CoefficientHermitian piece) {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed) :
    match boxed.result with
    | .linear root _ => root.point.im = 0 ∧ (atParameter piece.entries ⟨t, 0⟩).eval root.point = 0
    | .higher _ _ => True := by
  cases observed : boxed.result with
  | linear root degree =>
      have focused : readback.context.focus.part.polynomial.eval root.point = 0 := by
        rw [readback.focus_eq]
        exact root.root
      let converted : Gaussian.Roots.Certificate.ExactRoot readback.context.focus.part.polynomial :=
        ⟨root.point, focused⟩
      constructor
      · exact factor_exactRoot_im_zero piece hermitian t preprocessing readback.context converted
      · rw [← Basic.DensePolynomial.eval_normalize (atParameter piece.entries ⟨t, 0⟩) root.point]
        rw [Gaussian.Factorization.Identity.eval_factorization
          (readback.context.focusFactorization preprocessing.decomposition rfl), focused, zero_mul]
  | higher boxes degree => exact True.intro

/-- Transport the same cached higher root to the retained original factor context.

The dependent pair contains the original track and its cached certificate.
Only their polynomial index is transported along the stored focus identity. -/
@[expose] def FactorReadback.contextHigherRoot {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :
    (track : Track.Basic.WindingOneTrack readback.context.focus.part.polynomial
      (Gaussian.Bounds.RootRadius.Box.largeSquareBox readback.context.focus.part.polynomial)) ×'
      CertifiedName track := by
  let bundle := fun polynomial : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial =>
    (track : Track.Basic.WindingOneTrack polynomial (Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial)) ×'
      CertifiedName track
  let actual : bundle boxed.entry.part.polynomial :=
    ⟨boxes.isolation.trackAt index, readback.higherRoot boxes degree observed index⟩
  have same : boxed.entry.part.polynomial = readback.context.focus.part.polynomial :=
    congrArg (fun entry => entry.part.polynomial) readback.focus_eq.symm
  exact Eq.mp (congrArg bundle same) actual

/-- The same cached returned higher root satisfies the original characteristic equation. -/
def FactorReadback.higherRoot_source_zero {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :=
  let retained := readback.contextHigherRoot boxes degree observed index
  factorRoot_source_zero piece t preprocessing readback.context _ retained.1 retained.2

/-- The same cached returned higher root agrees with its real-projected sample stream. -/
def FactorReadback.higherRoot_real_agrees {n : Nat} {piece : RawPiece n}
    (hermitian : Purelib.LinearAlgebra.Matrix.Hermitian.Path.CoefficientHermitian piece) {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :=
  let retained := readback.contextHigherRoot boxes degree observed index
  factorRealApproximation_agrees piece hermitian t preprocessing readback.context _ retained.1 retained.2

set_option genInjectivity false in
/-- Cached readbacks following the actual ordered returned-factor spine. -/
inductive FactorReadbacks {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)) :
    List FTA.Multiplicity.Basic.BoxFactor → Type 1 where
  /-- No returned factors remain. -/ | nil : FactorReadbacks piece t preprocessing []
  /-- Retain this exact factor's cache and the cache of the original tail. -/
  | cons {head tail} (first : FactorReadback piece t preprocessing head)
      (remaining : FactorReadbacks piece t preprocessing tail) : FactorReadbacks piece t preprocessing (head :: tail)

constructive_injectivity FactorReadbacks

namespace FactorReadbacks

/-- Construct one cache for every original returned-factor index. -/
@[expose] def ofFn {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)) :
    (factors : List FTA.Multiplicity.Basic.BoxFactor) →
    ((index : Fin factors.length) → FactorReadback piece t preprocessing (factors.get index)) →
    FactorReadbacks piece t preprocessing factors
  | [], _ => .nil
  | _ :: tail, read => .cons (read 0) (ofFn piece t preprocessing tail (fun index => read index.succ))

/-- Read the already retained cache at its original returned-factor index. -/
@[expose] def get {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)} :
    {factors : List FTA.Multiplicity.Basic.BoxFactor} → FactorReadbacks piece t preprocessing factors →
    (index : Fin factors.length) → FactorReadback piece t preprocessing (factors.get index)
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .cons first _, ⟨0, _⟩ => first
  | _ :: _, .cons _ remaining, ⟨index + 1, bound⟩ =>
      remaining.get ⟨index, Nat.lt_of_succ_lt_succ bound⟩

end FactorReadbacks

/-- Readbacks indexed by the exact factor list of a characteristic isolation result. -/
@[expose] def ResultReadbacks {n : Nat} (piece : RawPiece n) (t : Rational) :
    FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩) → Type 1
  | .positive preprocessing factors _ _ =>
      FactorReadbacks piece t preprocessing factors
  | _ => PUnit

/-- Project the cached factor spine using an exact positive-result equation.

The same preprocessing and returned factor list index the output; no factor
enumeration or coherent-root cache is recomputed. -/
@[expose] def ResultReadbacks.positiveFactors {n : Nat} {piece : RawPiece n} {t : Rational}
    {result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩)}
    (readbacks : ResultReadbacks piece t result)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : result = .positive preprocessing factors nonempty pairwise) :
    FactorReadbacks piece t preprocessing factors := by
  rw [observed] at readbacks
  exact readbacks

/-- Build readbacks from an already computed characteristic isolation result.

The equality connects this result to the original isolation and preprocessing.
The returned cache is indexed by the supplied result, so a caller can retain
and reuse the same isolation rather than run it again. -/
@[expose] def ResultReadbacks.build {n : Nat} (piece : RawPiece n) (t : Rational)
    (result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩))
    (observed : result = isolate piece.entries ⟨t, 0⟩) : ResultReadbacks piece t result := by
  have computed := isolate_factors piece.entries ⟨t, 0⟩
  rw [← observed] at computed
  cases result with
  | zero certificate => exact PUnit.unit
  | constant nonzero degree => exact PUnit.unit
  | positive preprocessing factors nonempty pairwise =>
      change FactorReadbacks piece t preprocessing factors
      apply FactorReadbacks.ofFn piece t preprocessing factors
      intro index
      have lengths : factors.length = preprocessing.decomposition.positiveMultiplicityEntries.length := by
        rw [computed, Purelib.Data.List.Map.length_map]
      let entryIndex := Fin.cast lengths index
      let context := positiveContextAt piece t preprocessing entryIndex
      have focus : context.focus = (factors.get index).entry := by
        rw [show context.focus = preprocessing.decomposition.positiveMultiplicityEntries.get entryIndex from
          positiveContextAt_focus piece t preprocessing entryIndex]
        have mappedBound : index.val <
            (preprocessing.decomposition.positiveMultiplicityEntries.map
              FTA.Multiplicity.Build.isolateBoxFactor).length := by
          rw [← computed]
          exact index.isLt
        have mapped := Purelib.Data.List.Map.getElem_map FTA.Multiplicity.Build.isolateBoxFactor
          preprocessing.decomposition.positiveMultiplicityEntries index.val entryIndex.isLt mappedBound
        have selected := getElem_congr computed (Eq.refl index.val) index.isLt
        exact (congrArg FTA.Multiplicity.Basic.BoxFactor.entry (selected.trans mapped)).symm
      exact FactorReadback.build piece t preprocessing (factors.get index) context focus

/-- Build readbacks for all factors in the actual characteristic isolation result.

The result is eliminated once. Each bounded returned-list index is transported
through the constructor's original factor-map length equality, and the root
cache follows that actual returned factor without rerunning isolation. -/
@[expose] def isolateReadbacks {n : Nat} (piece : RawPiece n) (t : Rational) :
    ResultReadbacks piece t (isolate piece.entries ⟨t, 0⟩) :=
  ResultReadbacks.build piece t (isolate piece.entries ⟨t, 0⟩) rfl

/-- Read one original factor from a retained positive isolation-result cache.

The supplied cache is consumed directly, and the returned factor remains indexed
by its original position in the actual result. -/
def ResultReadbacks.factorAt {n : Nat} {piece : RawPiece n} {t : Rational}
    {result : FTA.Multiplicity.Basic.BoxResult (atParameter piece.entries ⟨t, 0⟩)}
    (readbacks : ResultReadbacks piece t result)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : result = .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length) : FactorReadback piece t preprocessing (factors.get index) :=
  (readbacks.positiveFactors preprocessing factors nonempty pairwise observed).get index

/-- Read one factor from the characteristic isolator's computed cache.

This operation retains the actual positive result and its original factor
index. For multiple lookups, retain `isolateReadbacks` and use `factorAt`. -/
def isolateFactorAt {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length) : FactorReadback piece t preprocessing (factors.get index) :=
  (isolateReadbacks piece t).factorAt preprocessing factors nonempty pairwise observed index

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
