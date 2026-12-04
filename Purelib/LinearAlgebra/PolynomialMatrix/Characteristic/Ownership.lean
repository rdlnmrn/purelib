module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Readback
public import Purelib.Riemann.RootContinuation.CoherentRoot.Identification
import Purelib.RootIsolation.FTA.Positive.Build
import Purelib.RootIsolation.FTA.Squarefree.Build
import Purelib.RootIsolation.Exact.LargeSquare
import Purelib.Data.List.Map

/-! Original characteristic-factor owner selection and cached-root identification. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation.CoherentRoot (Assignment CertifiedName Family)
open Purelib.Approximation.Gaussian

/-- A higher branch of the original factor constructor keeps the original large-square support. -/
theorem isolateBoxFactor_higher_support
    (entry : Gaussian.Multiplicity.Basis.Positive.PositiveEntry)
    (boxes : FTA.Squarefree.BoxResult entry.part.polynomial)
    (degree : 2 ≤ entry.part.polynomial.natDegree)
    (branch : (FTA.Multiplicity.Build.isolateBoxFactor entry).result = .higher boxes degree) :
    boxes.isolation.support = largeSquareBox entry.part.polynomial := by
  let input : FTA.Positive.Input.PositiveInput entry.part.polynomial :=
    ⟨entry.part.squarefree, entry.degreePositive⟩
  have built : FTA.Positive.Build.provePositive input = .higher boxes degree := branch
  have original := FTA.Positive.Build.provePositive_eq_higher input degree
  have same : boxes = FTA.Squarefree.Build.BoxFTA.prove ⟨input.squarefree, degree⟩ :=
    FTA.Positive.Basic.PositiveResult.higher.inj (built.symm.trans original)
  rw [same, FTA.Squarefree.Build.BoxFTA.prove_none]
  exact Exact.LargeSquare.isolateLargeSquare_support degree input.squarefree _

/-- A higher factor of the actual characteristic result retains its original large-square support.

The positive-result equation and original factor index identify the same
factor constructor whose returned box result is inspected. -/
theorem isolate_higher_support {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length)
    (boxes : FTA.Squarefree.BoxResult (factors.get index).entry.part.polynomial)
    (degree : 2 ≤ (factors.get index).entry.part.polynomial.natDegree)
    (branch : (factors.get index).result = .higher boxes degree) :
    boxes.isolation.support =
      largeSquareBox (factors.get index).entry.part.polynomial := by
  have computed := isolate_factors piece.entries ⟨t, 0⟩
  rw [observed] at computed
  have lengths : factors.length = preprocessing.decomposition.positiveMultiplicityEntries.length := by
    rw [computed, Purelib.Data.List.Map.length_map]
  let entryIndex := Fin.cast lengths index
  have mappedBound : index.val <
      (preprocessing.decomposition.positiveMultiplicityEntries.map
        FTA.Multiplicity.Build.isolateBoxFactor).length := by
    rw [← computed]
    exact index.isLt
  have mapped := Purelib.Data.List.Map.getElem_map FTA.Multiplicity.Build.isolateBoxFactor
    preprocessing.decomposition.positiveMultiplicityEntries index.val entryIndex.isLt mappedBound
  have selectedEntry := getElem_congr computed (Eq.refl index.val) index.isLt
  have same : FTA.Multiplicity.Build.isolateBoxFactor
      (preprocessing.decomposition.positiveMultiplicityEntries.get entryIndex) = factors.get index :=
    (selectedEntry.trans mapped).symm
  let property : FTA.Multiplicity.Basic.BoxFactor → Prop := fun boxed =>
    ∀ (candidate : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
      (bound : 2 ≤ boxed.entry.part.polynomial.natDegree),
      boxed.result = .higher candidate bound →
        candidate.isolation.support = largeSquareBox boxed.entry.part.polynomial
  have constructed : property (FTA.Multiplicity.Build.isolateBoxFactor
      (preprocessing.decomposition.positiveMultiplicityEntries.get entryIndex)) :=
    fun candidate bound result => isolateBoxFactor_higher_support
      (preprocessing.decomposition.positiveMultiplicityEntries.get entryIndex) candidate bound result
  have selected : property (factors.get index) := Eq.mp (congrArg property same) constructed
  exact selected boxes degree branch

/-- A track and its root certificate over a given original polynomial. -/
private def RootBundle (polynomial : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial) : Type 1 :=
  (track : Track.Basic.WindingOneTrack polynomial (largeSquareBox polynomial)) ×'
    CertifiedName track

/-- Transporting a root bundle changes its indices without changing its name. -/
private theorem transportedRoot_name
    {first second : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (same : first = second) (root : RootBundle first) :
    (Eq.mp (congrArg RootBundle same) root).2.value.name = root.2.value.name := by
  cases same
  rfl

/-- Read the retained family of a returned higher factor.

The branch equation identifies the original result with the supplied box
result. No isolation or root-family construction is performed by this lookup. -/
@[expose] def FactorReadback.higherFamily {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree) : Family boxes.isolation.tracks := by
  have roots := readback.roots
  unfold FactorRoots at roots
  rw [observed] at roots
  exact roots

/-- Degree-indexed root lookup reads the same entry of the retained higher family. -/
theorem FactorReadback.higherFamily_get {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :
    (readback.higherFamily boxes degree observed).get (boxes.isolation.trackIndex index) =
      readback.higherRoot boxes degree observed index := by
  unfold FactorReadback.higherFamily FactorReadback.higherRoot
  rfl

/-- Transport to the original factor context preserves the cached root's name. -/
theorem FactorReadback.contextHigherRoot_name {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree) :
    (readback.contextHigherRoot boxes degree observed index).2.value.name =
      (readback.higherRoot boxes degree observed index).value.name := by
  exact transportedRoot_name (congrArg (fun entry => entry.part.polynomial) readback.focus_eq.symm)
    ⟨boxes.isolation.trackAt index, readback.higherRoot boxes degree observed index⟩

/-- Assign a supported factor-root channel to an original cached isolation owner.

The original box result computes its own selection. Its exact refinement and
the existing coherent comparison construction connect the input root to the
retained root cache at that same original bounded track-list index. -/
def FactorReadback.assignHigher {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree)
    {track : Track.Basic.WindingOneTrack boxed.entry.part.polynomial
      (largeSquareBox boxed.entry.part.polynomial)}
    (root : CertifiedName track) (supported : track.initial.box.Refines boxes.isolation.support) :
    Assignment boxes.isolation (readback.higherFamily boxes degree observed) root :=
  Assignment.ofSelection ⟨boxed.entry.part.squarefree, degree⟩ boxes.isolation
    (readback.higherFamily boxes degree observed) root (boxes.ownership track supported)

/-- A supported factor root agrees with the selected owner's real-projected channel.

The owner index and both comparisons use the returned factor's retained cache.
The real projection is formed from that same root after the focus transport. -/
def FactorReadback.assignHigher_real_agrees {n : Nat} {piece : RawPiece n}
    (hermitian : Purelib.LinearAlgebra.Matrix.Hermitian.Path.CoefficientHermitian piece) {t : Rational}
    {preprocessing : Compute.PositivePreprocessing
      (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree)
    (observed : boxed.result = .higher boxes degree)
    {track : Track.Basic.WindingOneTrack boxed.entry.part.polynomial
      (largeSquareBox boxed.entry.part.polynomial)}
    (root : CertifiedName track) (supported : track.initial.box.Refines boxes.isolation.support) :
    let assigned := readback.assignHigher boxes degree observed root supported
    let index := Fin.cast boxes.isolation.tracks_length assigned.selection.owner
    let retained := readback.contextHigherRoot boxes degree observed index
    Equivalence.NamedEquivalent root.value.name
      (factorRealApproximation piece t preprocessing readback.context _
        retained.1 retained.2).toApproximation.toNamed := by
  let assigned := readback.assignHigher boxes degree observed root supported
  let index := Fin.cast boxes.isolation.tracks_length assigned.selection.owner
  have sameIndex : boxes.isolation.trackIndex index = assigned.selection.owner := Fin.ext (by rfl)
  have toOwner := assigned.equivalent
  rw [← sameIndex, readback.higherFamily_get boxes degree observed index] at toOwner
  have real := readback.higherRoot_real_agrees hermitian boxes degree observed index
  rw [readback.contextHigherRoot_name boxes degree observed index] at real
  exact toOwner.trans real

/-- Assign an original higher-factor root from the actual characteristic result.

The actual factor constructor supplies the support equality, so the original
track's ambient refinement discharges support. The supplied readback and its
cached family remain the assignment's owners. -/
def isolateAssignHigher {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length) (readback : FactorReadback piece t preprocessing (factors.get index))
    (boxes : FTA.Squarefree.BoxResult (factors.get index).entry.part.polynomial)
    (degree : 2 ≤ (factors.get index).entry.part.polynomial.natDegree)
    (branch : (factors.get index).result = .higher boxes degree)
    {track : Track.Basic.WindingOneTrack (factors.get index).entry.part.polynomial
      (largeSquareBox (factors.get index).entry.part.polynomial)}
    (root : CertifiedName track) : Assignment boxes.isolation (readback.higherFamily boxes degree branch) root :=
  readback.assignHigher boxes degree branch root (by
    rw [isolate_higher_support piece t preprocessing factors nonempty pairwise observed index boxes degree branch]
    exact track.initial.refinesAmbient)

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
