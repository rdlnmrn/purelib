module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.ProgressiveEvaluation
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.OfFn.Basic

/-! A retained coordinate factor at a coherent characteristic zero. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache SpectralSlice)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- The ordered actual coefficient readings used in the characteristic Horner fold. -/
def characteristicTailReadings {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) : List Reading :=
  List.ofFn fun index : Fin view.table.coeffs.tail.length =>
    tailReading view parameter source agreement table tableEq index

/-- Read the original ordered coefficient readings as the bounded-index materialization. -/
theorem characteristicTailReadings_eq {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) :
    characteristicTailReadings view parameter source agreement table tableEq =
      List.ofFn (fun index : Fin view.table.coeffs.tail.length =>
        tailReading view parameter source agreement table tableEq index) := by
  unfold characteristicTailReadings
  rfl

/-- A positive-dimensional characteristic retains at least one non-leading coefficient. -/
theorem characteristicTailReadings_nonempty {n : Nat} {piece : RawPiece (n + 1)}
    {cache : CoefficientCache piece} (view : NormalizedCache cache) (parameter : CoherentNamed)
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) :
    characteristicTailReadings view parameter source agreement table tableEq ≠ [] := by
  intro empty
  have size : view.table.coeffs.tail.length = n + 1 := by
    have dimension := progressiveTail_dimension view parameter
    rw [progressiveTail_degree] at dimension
    exact dimension
  have lengths := congrArg List.length empty
  rw [characteristicTailReadings, Purelib.Data.List.OfFn.Basic.length_ofFn, size] at lengths
  cases lengths

/-- Horner evaluation after dropping the actual final coefficient reading. -/
def characteristicDeflatedReading {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) (spectral : Canonical) : Reading :=
  (characteristicTailReadings view parameter source agreement table tableEq).dropLast.foldl
    (fun accumulator coefficient => (accumulator.mul (Reading.exact spectral)).add coefficient) (Reading.exact 1)

/-- The final original coefficient reading in a positive-dimensional characteristic. -/
def characteristicConstantReading {n : Nat} {piece : RawPiece (n + 1)} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) : Reading :=
  (characteristicTailReadings view parameter source agreement table tableEq).getLast
    (characteristicTailReadings_nonempty view parameter source agreement table tableEq)

private theorem fold_split (spectral : Canonical) (sample : Nat) :
    ∀ (values : List Reading) (initial : Reading) (nonempty : values ≠ []),
      (values.foldl (fun accumulator coefficient => (accumulator.mul (Reading.exact spectral)).add coefficient)
        initial).source.sample sample =
      (((values.dropLast.foldl
        (fun accumulator coefficient => (accumulator.mul (Reading.exact spectral)).add coefficient)
        initial).mul (Reading.exact spectral)).add (values.getLast nonempty)).source.sample sample
  | [], _, nonempty => (nonempty rfl).elim
  | [_], _, _ => rfl
  | first :: second :: rest, initial, _ => by
      change ((second :: rest).foldl _ ((initial.mul (Reading.exact spectral)).add first)).source.sample sample = _
      exact fold_split spectral sample (second :: rest) _ (by intro impossible; cases impossible)

/-- The full reading is the retained shortened Horner reading times the coordinate, plus its original constant. -/
def characteristic_split {n : Nat} {piece : RawPiece (n + 1)} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) (spectral : Canonical) :
    Equivalence.NamedEquivalent
      (characteristicReading view parameter source agreement table tableEq spectral).channel.name
      (((characteristicDeflatedReading view parameter source agreement table tableEq spectral).mul
        (Reading.exact spectral)).add
          (characteristicConstantReading view parameter source agreement table tableEq)).channel.name := by
  let full := characteristicReading view parameter source agreement table tableEq spectral
  let split := ((characteristicDeflatedReading view parameter source agreement table tableEq spectral).mul
    (Reading.exact spectral)).add (characteristicConstantReading view parameter source agreement table tableEq)
  have equal := Sequence.Equivalence.approximationEquivalentOfSamplesEq full.source.toApproximation
    split.source.toApproximation (fun index => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [full, split, characteristicDeflatedReading, characteristicConstantReading]
      rw [characteristicReading_fold]
      exact fold_split spectral index _ _ _)
  exact full.agreement.trans (equal.toNamed.trans split.agreement.symm)

/-- The original final coefficient agrees with the original characteristic evaluated at zero. -/
def characteristicConstant_zeroSlice {n : Nat} {piece : RawPiece (n + 1)} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (slice : SpectralSlice cache 0) (parameter : CoherentNamed)
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter) :
    Equivalence.NamedEquivalent
      (characteristicConstantReading view parameter source agreement table tableEq).channel.name
      (slice.coherent parameter).name := by
  let full := characteristicReading view parameter source agreement table tableEq 0
  let constant := characteristicConstantReading view parameter source agreement table tableEq
  have equal := Sequence.Equivalence.approximationEquivalentOfSamplesEq full.source.toApproximation
    constant.source.toApproximation (fun index => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [full]
      rw [characteristicReading_fold, fold_split 0 index _ _ _]
      change ((_ : GeometricApproximation).add constant.source).sample index = _
      rw [GeometricApproximation.add_sample]
      change ((_ : GeometricApproximation).mul (GeometricApproximation.exact 0)).sample index +
        constant.source.sample index = _
      rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
        Purelib.Data.Gaussian.Basic.mul_zero,
        Purelib.Data.Gaussian.Basic.zero_add])
  exact (constant.agreement.trans (equal.toNamed.symm.trans full.agreement.symm)).trans
    (characteristicReading_zeroSlice view slice parameter source agreement table tableEq)

/-- At a certified zero slice, the characteristic reading has the retained spectral-coordinate factor.

The shortened Horner reading reuses all preceding coefficient channels in order. No claim is made that its
remaining roots are separated or that the extracted zero is simple. -/
def characteristic_zeroFactor {n : Nat} {piece : RawPiece (n + 1)} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (slice : SpectralSlice cache 0) (parameter : CoherentNamed)
    (source : GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (table : CoefficientTable) (tableEq : table = progressiveTail view parameter)
    (zero : Equivalence.NamedEquivalent (slice.coherent parameter).name (CoherentNamed.Coherence.exact 0).name)
    (spectral : Canonical) :
    Equivalence.NamedEquivalent
      (characteristicReading view parameter source agreement table tableEq spectral).channel.name
      ((characteristicDeflatedReading view parameter source agreement table tableEq spectral).mul
        (Reading.exact spectral)).channel.name := by
  let factor := ((characteristicDeflatedReading view parameter source agreement table tableEq spectral).mul
    (Reading.exact spectral)).channel
  let constant := (characteristicConstantReading view parameter source agreement table tableEq).channel
  have constantZero := (characteristicConstant_zeroSlice view slice parameter source agreement table tableEq).trans zero
  have replace := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects factor factor
    constant (CoherentNamed.Coherence.exact 0) (Equivalence.NamedEquivalent.refl factor.name) constantZero
  exact (characteristic_split view parameter source agreement table tableEq spectral).trans
    (replace.trans (Arithmetic.Add.coherentAdd_zero_right factor))

end Purelib.LinearAlgebra.SpectralFlow.Clusters
