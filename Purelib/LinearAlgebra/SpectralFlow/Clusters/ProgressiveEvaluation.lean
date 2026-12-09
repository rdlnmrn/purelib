module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.ProgressiveCoefficients
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.TrackedEventZero
public import Purelib.LinearAlgebra.Matrix.Determinant.Coherent
import Purelib.Data.List.OfFn.Basic
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.SpectralFlow.Clusters.MonicShape

/-! Evaluation of the retained progressive characteristic channels. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache SpectralSlice)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Polynomial.Approximation.Evaluation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.CoherentEvaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- Read one original progressive coefficient using its retained channel and parameter source. -/
def tailReading {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter)
    (index : Fin view.table.coeffs.tail.length) : Reading := by
  let position : Fin table.entries.length := ⟨index.val, by
    rw [tableEq]
    change index.val < (progressiveTail view parameter).degree
    rw [progressiveTail_degree]
    exact index.isLt⟩
  let coefficient := view.table.coeffs.tail.get index
  let channel := (table.entries.get position).channel
  have channelEq : channel = Horner.polynomialEval coefficient parameter := by
    cases tableEq
    exact progressiveTail_channel view parameter index
  exact ⟨channel, evaluate coefficient source, by
    rw [channelEq]
    exact evaluate_agrees coefficient parameter source agreement⟩

/-- The retained coefficient channel does not depend on its numerical source. -/
theorem tailReading_channel_source {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (left right : GeometricApproximation)
    (leftAgreement : Equivalence.NamedEquivalent parameter.name left.toApproximation.toNamed)
    (rightAgreement : Equivalence.NamedEquivalent parameter.name right.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter)
    (index : Fin view.table.coeffs.tail.length) :
    (tailReading view parameter left leftAgreement table tableEq index).channel =
      (tailReading view parameter right rightAgreement table tableEq index).channel := by
  unfold tailReading
  rfl

/-- Compute the monic characteristic reading using the supplied retained coefficient table.

The table equality ties every selected channel to the original normalized
characteristic tail. The returned reading reuses those exact channels. -/
def characteristicReading {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) (spectral : Canonical) : Reading :=
  (List.ofFn fun index : Fin view.table.coeffs.tail.length =>
    tailReading view parameter source agreement table tableEq index).foldl
      (fun accumulator coefficient => (accumulator.mul (Reading.exact spectral)).add coefficient) (Reading.exact 1)

/-- Read the actual retained Horner fold used by the characteristic reading. -/
theorem characteristicReading_fold {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) (spectral : Canonical) :
    characteristicReading view parameter source agreement table tableEq spectral =
      (List.ofFn fun index : Fin view.table.coeffs.tail.length =>
        tailReading view parameter source agreement table tableEq index).foldl
          (fun accumulator coefficient => (accumulator.mul (Reading.exact spectral)).add coefficient)
          (Reading.exact 1) := by
  unfold characteristicReading
  rfl

private theorem fold_sample (spectral : Canonical) (sample : Nat) : ∀ (values : List Reading) (initial : Reading),
    (values.foldl (fun accumulator coefficient => (accumulator.mul (Reading.exact spectral)).add coefficient)
      initial).source.sample sample =
    (values.map fun coefficient => coefficient.source.sample sample).foldl
      (fun accumulator coefficient => accumulator * spectral + coefficient) (initial.source.sample sample)
  | [], _ => rfl
  | head :: tail, initial => by
      rw [List.foldl_cons, List.map_cons, List.foldl_cons, fold_sample]
      rw [show ((initial.mul (Reading.exact spectral)).add head).source.sample sample = _ from by
        change ((initial.source.mul (GeometricApproximation.exact spectral)).add head.source).sample sample = _
        rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
          GeometricApproximation.exact_sample]]

private theorem fold_eval (spectral point : Canonical) :
    ∀ (values : List (Basic.CoefficientPolynomial Canonical)) (initial : Canonical),
      (values.map fun coefficient => coefficient.eval point).foldl
          (fun accumulator coefficient => accumulator * spectral + coefficient) initial =
        values.foldl (fun accumulator coefficient => accumulator * spectral + coefficient.eval point) initial
  | [], _ => rfl
  | head :: tail, initial => by
      rw [List.map_cons, List.foldl_cons, List.foldl_cons]
      exact fold_eval spectral point tail _

/-- Each sample of the reading is the actual original characteristic at the same parameter sample. -/
theorem characteristicReading_sample {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter)
    (spectral : Canonical) (sample : Nat) :
    (characteristicReading view parameter source agreement table tableEq spectral).source.sample sample =
      Bivariate.Basic.eval view.table spectral (source.sample sample) := by
  rw [characteristicReading, fold_sample]
  have mapped : (List.ofFn fun index : Fin view.table.coeffs.tail.length =>
      tailReading view parameter source agreement table tableEq index).map (fun entry => entry.source.sample sample) =
      view.table.coeffs.tail.map (fun coefficient => coefficient.eval (source.sample sample)) := by
    rw [Purelib.Data.List.OfFn.Basic.map_ofFn]
    change (List.ofFn fun index : Fin view.table.coeffs.tail.length =>
      (view.table.coeffs.tail.get index).eval (source.sample sample)) = _
    have original := Purelib.Data.List.OfFn.Basic.map_ofFn
      (function := fun index : Fin view.table.coeffs.tail.length => view.table.coeffs.tail.get index)
      (transform := fun coefficient => coefficient.eval (source.sample sample))
    change (List.ofFn fun index : Fin view.table.coeffs.tail.length =>
      view.table.coeffs.tail[index.val]'index.isLt).map
        (fun coefficient => coefficient.eval (source.sample sample)) = _ at original
    rw [Purelib.Data.List.OfFn.Basic.ofFn_getElem] at original
    exact original.symm
  rw [mapped]
  obtain ⟨head, tail, shape, _, one⟩ := characteristic_outer_monic piece.entries
  have viewShape : view.table.coeffs = head :: tail := by
    rw [view.table_eq, cache.table_eq, shape]
  change _ = view.table.coeffs.foldl
    (fun accumulator coefficient => accumulator * spectral + coefficient.eval (source.sample sample)) 0
  rw [viewShape]
  change (tail.map (fun coefficient => coefficient.eval (source.sample sample))).foldl
      (fun accumulator coefficient => accumulator * spectral + coefficient) 1 =
    (head :: tail).foldl (fun accumulator coefficient => accumulator * spectral +
      coefficient.eval (source.sample sample)) 0
  rw [List.foldl_cons, zero_mul, zero_add, one]
  exact fold_eval spectral (source.sample sample) tail 1

/-- The computed progressive reading at zero agrees with the original cached zero slice. -/
def characteristicReading_zeroSlice {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (slice : SpectralSlice cache 0) (parameter : CoherentNamed)
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) :
    Equivalence.NamedEquivalent (characteristicReading view parameter source agreement table tableEq 0).channel.name
      (slice.coherent parameter).name := by
  let reading := characteristicReading view parameter source agreement table tableEq 0
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq reading.source.toApproximation
    (evaluate slice.coefficients source).toApproximation (fun index => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample,
        characteristicReading_sample, evaluate_sample, normalized_characteristic_eval,
        slice.eval_eq_pencil, Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.eval_polynomial])
  exact reading.agreement.trans (samples.toNamed.trans (slice.coherent_agrees parameter source agreement).symm)

/-- Construct the progressive zero reading for a located original determinant-root attempt.

The result retains the exact attempt, selected original cell occurrence,
coefficient table and computed characteristic reading. A missing location
remains unresolved; zero is derived from the original tracked factor. -/
def trackedFactor_progressiveEvent {n : Nat} {pieces : List (RawPiece n)}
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
          (reading : Reading) ×'
          (reading = characteristicReading view root.value root.geometric root.geometric_agrees table tableEq 0) ×'
          Equivalence.NamedEquivalent reading.channel.name (CoherentNamed.Coherence.exact 0).name := by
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
    let reading := characteristicReading view root.value root.geometric root.geometric_agrees table rfl 0
    have zero := (characteristicReading_zeroSlice view slice root.value root.geometric root.geometric_agrees
      table rfl).trans found.2
    exact ⟨result.1, result.2.1, some located, locationEq.symm.trans result.2.2.2.1,
      found.1, table, rfl, reading, rfl, zero⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
