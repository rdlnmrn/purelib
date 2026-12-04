module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Ownership
public import Purelib.Polynomial.Approximation.Gaussian.Localization.Selection
import Purelib.Data.List.Map
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Evaluation
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! Stable factor selection on the original characteristic preprocessing. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Polynomial.Approximation.Gaussian.Localization (Preparation)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.RootContinuation.CoherentRoot (CertifiedName)
open Purelib.Riemann.RootContinuation.CoherentRoot.Multiplicity (Realization count)

/-- Prepare source-channel localization with the actual characteristic decomposition.

The supplied residual bound belongs to the original geometric channel. The
decomposition is read from the actual characteristic preprocessing; the
localization root caches are separately prepared and are not identified with
the characteristic isolator's returned root caches by this construction. -/
@[expose] def sourcePreparation {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (source : GeometricApproximation) (scale : Rational) (scaleNonnegative : 0 ≤ scale)
    (residual : ∀ index, Purelib.Data.Gaussian.Norm.Basic.normSq
      ((atParameter piece.entries ⟨t, 0⟩).eval (source.sample index)) ≤
        quarterRadius scale index) :
    Preparation (atParameter piece.entries ⟨t, 0⟩) source :=
  Preparation.ofDecomposition (atParameter piece.entries ⟨t, 0⟩) preprocessing.decomposition
    source scale scaleNonnegative residual

/-- Source localization keeps the decomposition from the actual characteristic preprocessing. -/
theorem sourcePreparation_decomposition {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (source : GeometricApproximation) (scale : Rational) (scaleNonnegative : 0 ≤ scale)
    (residual : ∀ index, Purelib.Data.Gaussian.Norm.Basic.normSq
      ((atParameter piece.entries ⟨t, 0⟩).eval (source.sample index)) ≤
        quarterRadius scale index) :
    (sourcePreparation piece t preprocessing source scale scaleNonnegative residual).decomposition =
      preprocessing.decomposition := rfl

/-- Transport a stable source selection to the actual returned factor-list index.

The selection retains the computed source comparison and its original bounded
factor index. The index is transported through the original factor-map
equation, without identifying the separately prepared root isolations. -/
def sourceFactorIndex {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise)
    {source : GeometricApproximation} (preparation : Preparation (atParameter piece.entries ⟨t, 0⟩) source)
    (same : preparation.decomposition = preprocessing.decomposition)
    (selection : Preparation.Selection preparation) : Fin factors.length := by
  have computed := isolate_factors piece.entries ⟨t, 0⟩
  rw [observed] at computed
  have entries : preparation.factors.entries = preprocessing.decomposition.positiveMultiplicityEntries :=
    preparation.factors.entries_eq.trans (congrArg (fun d => d.positiveMultiplicityEntries) same)
  have lengths : preparation.factors.entries.length = factors.length := by
    rw [computed, Purelib.Data.List.Map.length_map]
    exact congrArg List.length entries
  exact Fin.cast lengths selection.occurrence.factorIndex

/-- The stable source factor is the exact entry at the transported returned index. -/
theorem sourceFactorIndex_entry {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise)
    {source : GeometricApproximation} (preparation : Preparation (atParameter piece.entries ⟨t, 0⟩) source)
    (same : preparation.decomposition = preprocessing.decomposition)
    (selection : Preparation.Selection preparation) :
    preparation.factors.entries.get selection.occurrence.factorIndex =
      (factors.get (sourceFactorIndex piece t preprocessing factors nonempty pairwise observed
        preparation same selection)).entry := by
  have computed := isolate_factors piece.entries ⟨t, 0⟩
  rw [observed] at computed
  have entries : preparation.factors.entries = preprocessing.decomposition.positiveMultiplicityEntries :=
    preparation.factors.entries_eq.trans (congrArg (fun d => d.positiveMultiplicityEntries) same)
  let index := selection.occurrence.factorIndex
  let returned := sourceFactorIndex piece t preprocessing factors nonempty pairwise observed preparation same selection
  have position : returned.val = index.val := rfl
  have entryBound : index.val < preprocessing.decomposition.positiveMultiplicityEntries.length := by
    rw [← entries]
    exact index.isLt
  have mapBound : index.val < (preprocessing.decomposition.positiveMultiplicityEntries.map
      FTA.Multiplicity.Build.isolateBoxFactor).length := by
    rw [← computed, ← position]
    exact returned.isLt
  have selected := getElem_congr entries (Eq.refl index.val) index.isLt
  have mapped := Purelib.Data.List.Map.getElem_map FTA.Multiplicity.Build.isolateBoxFactor
    preprocessing.decomposition.positiveMultiplicityEntries index.val entryBound mapBound
  have actual := getElem_congr computed position returned.isLt
  exact selected.trans (congrArg FTA.Multiplicity.Basic.BoxFactor.entry (mapped.symm.trans actual.symm))

set_option genInjectivity false in
/-- A source comparison to the actual returned factor's exact root or retained root cache.

The nonlinear branch retains an index in the returned isolation's track list;
the linear branch retains the exact root already stored in the returned factor. -/
inductive ReturnedComparison {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (readback : FactorReadback piece t preprocessing boxed)
    (source : Name.Basic.Named) : Type where
  /-- The actual returned linear root and its source-channel comparison. -/
  | linear (root : Gaussian.Roots.Certificate.ExactRoot boxed.entry.part.polynomial)
      (degree : boxed.entry.part.polynomial.natDegree = 1) (observed : boxed.result = .linear root degree)
      (equivalent : Equivalence.NamedEquivalent source (CoherentNamed.Coherence.exact root.point).name)
  /-- The actual returned higher isolation, its cached owner index and source comparison. -/
  | higher (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
      (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (observed : boxed.result = .higher boxes degree)
      (index : Fin boxes.isolation.tracks.length)
      (equivalent : Equivalence.NamedEquivalent source
        ((readback.higherFamily boxes degree observed).get index).value.name)

constructive_injectivity ReturnedComparison

/-- Compare a retained factor realization with the actual returned factor root.

The original factor identity fixes the polynomial. Linear exact-root
uniqueness handles the degree-one case; for higher degree the actual
isolation's owner selector compares the independently prepared track with
the returned cached track at its retained bounded index. -/
def compareReturnedFactor {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise)
    (index : Fin factors.length) (readback : FactorReadback piece t preprocessing (factors.get index))
    {factor : Residual.Multiplicity.Factor (factors.get index).entry}
    (roots : Realization factor) (rootIndex : Fin (count factor)) :
    ReturnedComparison readback (roots.channel rootIndex).name := by
  cases factor with
  | linear degree data inverseNorm inverseNorm_eq =>
    cases roots with
    | linear value value_eq geometric geometric_eq =>
      cases branch : (factors.get index).result with
      | linear root resultDegree =>
        have same : root.point = data.point := data.point_eq_of_root root.point root.root
        apply ReturnedComparison.linear root resultDegree branch
        change Equivalence.NamedEquivalent value.name (CoherentNamed.Coherence.exact root.point).name
        rw [value_eq, same]
        exact Equivalence.NamedEquivalent.refl _
      | higher boxes resultDegree =>
        have impossible : False := by omega0
        exact impossible.elim
  | higher degree prepared =>
    cases roots with
    | higher roots =>
      cases branch : (factors.get index).result with
      | linear root resultDegree =>
        have impossible : False := by omega0
        exact impossible.elim
      | higher boxes resultDegree =>
        let root := roots.get rootIndex
        let assigned := isolateAssignHigher piece t preprocessing factors nonempty pairwise observed
          index readback boxes resultDegree branch root
        exact .higher boxes resultDegree branch assigned.selection.owner assigned.equivalent

set_option genInjectivity false in
/-- A retained factor, its actual realization and an index into that realization. -/
structure FactorBundle (entry : Gaussian.Multiplicity.Basis.Positive.PositiveEntry) : Type 1 where
  /-- The retained squarefree multiplicity factor for `entry`. -/
  factor : Residual.Multiplicity.Factor entry
  /-- The actual root realization of `factor`. -/
  roots : Realization factor
  /-- The bounded root index into `roots`. -/
  rootIndex : Fin (count factor)

/-- The numerical channel of the retained factor-root bundle. -/
@[expose] def FactorBundle.name {entry : Gaussian.Multiplicity.Basis.Positive.PositiveEntry}
    (bundle : FactorBundle entry) : Name.Basic.Named :=
  (bundle.roots.channel bundle.rootIndex).name

/-- Transporting a factor-root bundle preserves its original numerical channel. -/
theorem transportedFactorBundle_name
    {first second : Gaussian.Multiplicity.Basis.Positive.PositiveEntry}
    (same : first = second) (bundle : FactorBundle first) :
    (Eq.mp (congrArg FactorBundle same) bundle).name = bundle.name := by
  cases same
  rfl

/-- Precompose a returned-root comparison with an original source-channel comparison. -/
def ReturnedComparison.precompose {n : Nat} {piece : RawPiece n} {t : Rational}
    {preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} {readback : FactorReadback piece t preprocessing boxed}
    {source selected : Name.Basic.Named} (comparison : ReturnedComparison readback selected)
    (equivalent : Equivalence.NamedEquivalent source selected) : ReturnedComparison readback source := by
  cases comparison with
  | linear root degree observed retained => exact .linear root degree observed (equivalent.trans retained)
  | higher boxes degree observed index retained =>
      exact .higher boxes degree observed index (equivalent.trans retained)

/-- Compare a stably selected source channel with the actual returned factor-root cache.

The original source selector determines the bounded factor index. Its cached
factor-root bundle is transported along the proved same-entry equality, then
compared with the actual returned linear root or higher isolation owner. The
two independently prepared isolation caches are not assumed equal. -/
def sourceReturnedComparison {n : Nat} (piece : RawPiece n) (t : Rational)
    (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : isolate piece.entries ⟨t, 0⟩ = .positive preprocessing factors nonempty pairwise)
    {source : GeometricApproximation} (preparation : Preparation (atParameter piece.entries ⟨t, 0⟩) source)
    (same : preparation.decomposition = preprocessing.decomposition)
    (selection : Preparation.Selection preparation)
    (readback : FactorReadback piece t preprocessing
      (factors.get (sourceFactorIndex piece t preprocessing factors nonempty pairwise observed
        preparation same selection))) : ReturnedComparison readback source.toApproximation.toNamed := by
  let index := sourceFactorIndex piece t preprocessing factors nonempty pairwise observed preparation same selection
  let occurrence := selection.occurrence
  let bundle : FactorBundle (preparation.factors.entries.get occurrence.factorIndex) :=
    ⟨preparation.factors.factors.get occurrence.factorIndex,
      preparation.roots.get occurrence.factorIndex, occurrence.rootIndex⟩
  let entryEq := sourceFactorIndex_entry piece t preprocessing factors nonempty pairwise observed
    preparation same selection
  let moved : FactorBundle (factors.get index).entry := Eq.mp (congrArg FactorBundle entryEq) bundle
  have nameEq : moved.name = bundle.name := transportedFactorBundle_name entryEq bundle
  have channelEq : selection.channel = (bundle.roots.channel bundle.rootIndex) :=
    preparation.roots.channel_projections occurrence
  have sourceComparison : Equivalence.NamedEquivalent source.toApproximation.toNamed moved.name := by
    rw [nameEq]
    change Equivalence.NamedEquivalent source.toApproximation.toNamed (bundle.roots.channel bundle.rootIndex).name
    rw [← channelEq]
    exact selection.namedEquivalent
  let comparison := compareReturnedFactor piece t preprocessing factors nonempty pairwise observed index
    readback moved.roots moved.rootIndex
  exact comparison.precompose sourceComparison

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
