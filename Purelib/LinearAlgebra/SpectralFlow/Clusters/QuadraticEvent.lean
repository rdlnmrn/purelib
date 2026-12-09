module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.ProgressiveDeflation
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Field
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.OfFn.Basic

/-! Indexed characteristic roots at a quadratic coherent zero slice. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.RootIsolation
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache SpectralSlice)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- Evaluate the actual retained characteristic coefficient channels at a coherent spectral reading. -/
def characteristicReadingAt {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) (spectral : Reading) : Reading :=
  (characteristicTailReadings view parameter source agreement table tableEq).foldl
    (fun accumulator coefficient => (accumulator.mul spectral).add coefficient) (Reading.exact 1)

private theorem characteristic_fold_channel (spectral : Reading) :
    ∀ (readings : List Reading) (initial : Reading),
      (readings.foldl (fun accumulator coefficient => (accumulator.mul spectral).add coefficient) initial).channel =
        (readings.map Reading.channel).foldl
          (fun accumulator coefficient =>
            CoherentNamed.add (CoherentNamed.mul accumulator spectral.channel)
              coefficient) initial.channel
  | [], _ => rfl
  | _ :: rest, _ => characteristic_fold_channel spectral rest _

/-- The characteristic channel is independent of its parameter sample program. -/
theorem characteristicReadingAt_channel_source {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed)
    (left right : GeometricApproximation)
    (leftAgreement : Equivalence.NamedEquivalent parameter.name left.toApproximation.toNamed)
    (rightAgreement : Equivalence.NamedEquivalent parameter.name right.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) (spectral : Reading) :
    (characteristicReadingAt view parameter left leftAgreement table tableEq spectral).channel =
      (characteristicReadingAt view parameter right rightAgreement table tableEq spectral).channel := by
  unfold characteristicReadingAt
  rw [characteristic_fold_channel, characteristic_fold_channel]
  congr 1
  rw [characteristicTailReadings_eq, characteristicTailReadings_eq]
  rw [Purelib.Data.List.OfFn.Basic.map_ofFn, Purelib.Data.List.OfFn.Basic.map_ofFn]
  apply Purelib.Data.List.OfFn.Basic.ofFn_congr
  intro index
  exact tailReading_channel_source view parameter left right leftAgreement rightAgreement table tableEq index

private theorem fold_spectral_sample (spectral : Reading) (sample : Nat) :
    ∀ (values : List Reading) (left right : Reading), left.source.sample sample = right.source.sample sample →
      (values.foldl (fun accumulator coefficient => (accumulator.mul spectral).add coefficient) left).source.sample
          sample =
        (values.foldl (fun accumulator coefficient =>
          (accumulator.mul (Reading.exact (spectral.source.sample sample))).add coefficient) right).source.sample sample
  | [], _, _, equal => equal
  | head :: tail, left, right, equal => by
    rw [List.foldl_cons, List.foldl_cons]
    apply fold_spectral_sample spectral sample tail
    change ((left.source.mul spectral.source).add head.source).sample sample =
      ((right.source.mul (GeometricApproximation.exact (spectral.source.sample sample))).add head.source).sample sample
    rw [GeometricApproximation.add_sample, GeometricApproximation.add_sample,
      GeometricApproximation.mul_sample, GeometricApproximation.mul_sample,
      GeometricApproximation.exact_sample, equal]

/-- Every coherent spectral sample evaluates the original characteristic at the same parameter sample. -/
theorem characteristicReadingAt_sample {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter)
    (spectral : Reading) (sample : Nat) :
    (characteristicReadingAt view parameter source agreement table tableEq spectral).source.sample sample =
      Bivariate.Basic.eval view.table (spectral.source.sample sample) (source.sample sample) := by
  calc
    (characteristicReadingAt view parameter source agreement table tableEq spectral).source.sample sample =
        (characteristicReading view parameter source agreement table tableEq
          (spectral.source.sample sample)).source.sample sample := by
      rw [characteristicReadingAt, characteristicReading_fold, ← characteristicTailReadings_eq]
      exact fold_spectral_sample spectral sample _ _ _ rfl
    _ = Bivariate.Basic.eval view.table (spectral.source.sample sample) (source.sample sample) :=
      characteristicReading_sample view parameter source agreement table tableEq (spectral.source.sample sample) sample

/-- A zero-dimensional characteristic reading is exact one for every spectral reading. -/
theorem characteristicReadingAt_zero_dimension {piece : RawPiece 0} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) (spectral : Reading) :
    characteristicReadingAt view parameter source agreement table tableEq spectral = Reading.exact 1 := by
  have dimension := progressiveTail_dimension view parameter
  rw [progressiveTail_degree] at dimension
  have empty : characteristicTailReadings view parameter source agreement table tableEq = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [characteristicTailReadings_eq, Purelib.Data.List.OfFn.Basic.length_ofFn]
    exact dimension
  unfold characteristicReadingAt
  rw [empty]
  rfl

/-- The actual degree-two tail has exactly two original coefficient readings. -/
theorem quadraticTail_length {piece : RawPiece 2} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) :
    (characteristicTailReadings view parameter source agreement table tableEq).length = 2 := by
  rw [characteristicTailReadings_eq, Purelib.Data.List.OfFn.Basic.length_ofFn]
  have dimension := progressiveTail_dimension view parameter
  rw [progressiveTail_degree] at dimension
  exact dimension

/-- Extract both entries of an actual two-entry list, retaining the same order and identity. -/
private def splitTwo (values : List Reading) (length : values.length = 2) :
    (first : Reading) ×' (last : Reading) ×' (values = [first, last]) := by
  cases values with
  | nil => cases length
  | cons first rest =>
    cases rest with
    | nil => cases length
    | cons last rest =>
      have empty : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj (Nat.succ.inj length))
      cases empty
      exact ⟨first, last, rfl⟩

/-- The two indexed roots of a monic quadratic whose retained constant channel is zero. -/
def quadraticRootReadings (first : Reading) : Fin 2 → Reading :=
  Fin.cases (Reading.exact 0) (fun _ => first.neg)

private theorem quadratic_sample (first last spectral : Reading) (sample : Nat) :
    ((((Reading.exact 1).mul spectral).add first).mul spectral |>.add last).source.sample sample =
      ((1 : Canonical) * spectral.source.sample sample + first.source.sample sample) *
        spectral.source.sample sample + last.source.sample sample := by
  change (((((GeometricApproximation.exact 1).mul spectral.source).add first.source).mul spectral.source).add
    last.source).sample sample = _
  rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample, GeometricApproximation.add_sample,
    GeometricApproximation.mul_sample, GeometricApproximation.exact_sample]

private theorem root_sample (first last : Reading) (index : Fin 2) (sample : Nat) :
    ((((Reading.exact 1).mul (quadraticRootReadings first index)).add first).mul
      (quadraticRootReadings first index) |>.add last).source.sample sample = last.source.sample sample := by
  rw [quadratic_sample]
  refine Fin.cases ?_ (fun later => ?_) index
  · change ((1 : Canonical) * (GeometricApproximation.exact 0).sample sample + first.source.sample sample) *
      (GeometricApproximation.exact 0).sample sample + last.source.sample sample = _
    rw [GeometricApproximation.exact_sample]
    ring1
  · refine Fin.cases ?_ (fun impossible => Fin.elim0 impossible) later
    change ((1 : Canonical) * first.source.neg.sample sample + first.source.sample sample) *
      first.source.neg.sample sample + last.source.sample sample = _
    rw [GeometricApproximation.neg_sample]
    ring1

set_option genInjectivity false in
/-- A degree-two indexed characteristic family at one retained coherent parameter.

The two indices retain the ordered zero-factor roots, and their equations use the actual
coefficient channels. The roots can coincide; no separation is asserted. -/
structure QuadraticEventSpectrum {piece : RawPiece 2} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) where
  /-- The original first non-leading coefficient reading. -/
  first : Reading
  /-- The original constant coefficient reading. -/
  constant : Reading
  /-- The two coefficients are exactly the original ordered characteristic tail. -/
  tail_eq : characteristicTailReadings view parameter source agreement table tableEq = [first, constant]
  /-- The indexed actual zero-factor root readings. -/
  roots : Fin 2 → Reading
  /-- The roots are constructed from the same retained coefficient reading. -/
  roots_eq : roots = quadraticRootReadings first
  /-- Each original indexed reading is a zero of the actual characteristic channels. -/
  equations : ∀ index, Equivalence.NamedEquivalent
    (characteristicReadingAt view parameter source agreement table tableEq (roots index)).channel.name
    (CoherentNamed.Coherence.exact 0).name

constructive_injectivity QuadraticEventSpectrum

/-- Construct the indexed degree-two characteristic roots from a certified original zero slice.

The two root channels are zero and the negation of the actual first coefficient channel.
Coincident roots retain their two separate indices. -/
def prepareQuadraticEvent {piece : RawPiece 2} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (slice : SpectralSlice cache 0) (parameter : CoherentNamed)
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter)
    (zero : Equivalence.NamedEquivalent (slice.coherent parameter).name (CoherentNamed.Coherence.exact 0).name) :
    QuadraticEventSpectrum view parameter source agreement table tableEq := by
  let values := characteristicTailReadings view parameter source agreement table tableEq
  let split := splitTwo values (quadraticTail_length view parameter source agreement table tableEq)
  let first := split.1
  let last := split.2.1
  have tailEq : values = [first, last] := split.2.2
  let staticZero := characteristicReading view parameter source agreement table tableEq 0
  have static_eq : ∀ sample, staticZero.source.sample sample = last.source.sample sample := by
    intro sample
    dsimp only [staticZero]
    rw [characteristicReading_fold]
    rw [← characteristicTailReadings_eq]
    change (values.foldl (fun accumulator coefficient => (accumulator.mul (Reading.exact 0)).add coefficient)
      (Reading.exact 1)).source.sample sample = _
    rw [tailEq]
    exact root_sample first last 0 sample
  refine ⟨first, last, tailEq, quadraticRootReadings first, rfl, ?_⟩
  intro index
  let evaluation := characteristicReadingAt view parameter source agreement table tableEq
    (quadraticRootReadings first index)
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq evaluation.source.toApproximation
    staticZero.source.toApproximation (fun sample => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [evaluation, characteristicReadingAt]
      change (values.foldl
        (fun accumulator coefficient => (accumulator.mul (quadraticRootReadings first index)).add coefficient)
        (Reading.exact 1)).source.sample sample = _
      rw [tailEq, static_eq sample]
      exact root_sample first last index sample)
  exact evaluation.agreement.trans (samples.toNamed.trans (staticZero.agreement.symm.trans
    ((characteristicReading_zeroSlice view slice parameter source agreement table tableEq).trans zero)))

/-- The distinguished zero owner is the first original coordinate-factor index. -/
def QuadraticEventSpectrum.zeroOwner {piece : RawPiece 2} {cache : CoefficientCache piece}
    {view : NormalizedCache cache} {parameter : CoherentNamed} {source : GeometricApproximation}
    {agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed}
    {table : CoefficientTable} {tableEq : table = progressiveTail view parameter}
    (_spectrum : QuadraticEventSpectrum view parameter source agreement table tableEq) : Fin 2 := 0

/-- The distinguished index reads the exact zero spectral channel. -/
theorem QuadraticEventSpectrum.zeroOwner_reading {piece : RawPiece 2} {cache : CoefficientCache piece}
    {view : NormalizedCache cache} {parameter : CoherentNamed} {source : GeometricApproximation}
    {agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed}
    {table : CoefficientTable} {tableEq : table = progressiveTail view parameter}
    (spectrum : QuadraticEventSpectrum view parameter source agreement table tableEq) :
    spectrum.roots spectrum.zeroOwner = Reading.exact 0 := by
  rw [spectrum.roots_eq]
  rfl

/-- Construct the quadratic indexed spectrum from the actual tracked determinant-root scan.

The original attempt and first-fitting cell occurrence remain attached. An exhausted scan
returns its unresolved branch; both spectral indices are retained even if the roots coincide. -/
def trackedFactor_quadraticEvent {pieces : List (RawPiece 2)}
    (meshes : PieceMeshes pieces) (pieceIndex : Fin pieces.length)
    (inventory : PieceDeterminantInventory (pieces.get pieceIndex))
    {preprocessing : Compute.PositivePreprocessing inventory.polynomial}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {nonempty : factors ≠ []}
    {pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)}
    (observed : inventory.isolation.result = .positive preprocessing factors nonempty pairwise)
    (factor : Fin factors.length)
    (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
    (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
    (branch : (factors.get factor).result = .higher boxes degree)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree)
    (cache : CoefficientCache (pieces.get pieceIndex)) (view : NormalizedCache cache)
    (slice : SpectralSlice cache 0) {start budget : Nat} :
    let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
    let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
    (attempt : RootCellAttempt root pieceIndex (meshes.atIndex pieceIndex) start budget) →
      (retained : RootCellAttempt root pieceIndex (meshes.atIndex pieceIndex) start budget) ×'
      (retained = attempt) ×'
      (location : Option (RootCellLocation root pieceIndex (meshes.atIndex pieceIndex))) ×'
      (location = retained.location root pieceIndex (meshes.atIndex pieceIndex)) ×'
      match location with
      | none => PUnit
      | some located =>
          {occurrence : Purelib.Data.List.Search.Occurrence
            (cellFits (root.stateAt located.stage).box) (meshes.atIndex pieceIndex).cells //
              occurrence.entry = located.cell} ×'
          (table : CoefficientTable) ×' (tableEq : table = progressiveTail view root.value) ×'
          QuadraticEventSpectrum view root.value root.geometric root.geometric_agrees table tableEq := by
  dsimp only
  intro attempt
  let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
  let root := FactorRootCaches.higherRoot (roots.get factor) boxes degree branch index
  let result := trackedFactor_attemptZero meshes pieceIndex inventory observed factor boxes degree branch index
    cache slice attempt
  cases locationEq : result.2.2.1 with
  | none => exact ⟨result.1, result.2.1, none, locationEq.symm.trans result.2.2.2.1, PUnit.unit⟩
  | some located =>
    have found := result.2.2.2.2
    rw [locationEq] at found
    let table := progressiveTail view root.value
    let spectrum := prepareQuadraticEvent view slice root.value root.geometric root.geometric_agrees table rfl found.2
    exact ⟨result.1, result.2.1, some located, locationEq.symm.trans result.2.2.2.1,
      found.1, table, rfl, spectrum⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
