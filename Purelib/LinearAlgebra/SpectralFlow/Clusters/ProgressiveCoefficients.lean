module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.MonicShape
public import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-! Progressive states for the original characteristic coefficient channels. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.State (CoefficientState)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.CoherentEvaluation
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Data.Gaussian.Basic (Canonical)

set_option genInjectivity false in
/-- An outer-normalized view retaining the original characteristic cache. -/
structure NormalizedCache {n : Nat} {piece : RawPiece n} (cache : CoefficientCache piece) where
  /-- The computed normalized outer table. -/
  table : Bivariate.Basic.DenseBivariate Canonical
  /-- The table comes from the same retained original cache. -/
  table_eq : table = Bivariate.Basic.normalizeOuter cache.table

constructive_injectivity NormalizedCache

/-- Compute the outer normalization once for subsequent head and tail readings. -/
@[expose] def prepareNormalized {n : Nat} {piece : RawPiece n} (cache : CoefficientCache piece) :
    NormalizedCache cache := ⟨Bivariate.Basic.normalizeOuter cache.table, rfl⟩

/-- Read an original coefficient polynomial at the retained coherent parameter and its initial state. -/
def coefficientState (coefficient : Basic.CoefficientPolynomial Canonical)
    (parameter : CoherentNamed) : CoefficientState :=
  let channel := Horner.polynomialEval coefficient parameter
  ⟨channel, channel.name.state⟩

/-- Build progressive states for the tail of the cached normalized characteristic table.

The leading coefficient is excluded; the remaining original coefficient
polynomials are visited in descending order at the same retained parameter.
The table values are finite observations of the coherent channels. -/
def progressiveTail {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) : CoefficientTable :=
  ⟨view.table.coeffs.tail.map (fun coefficient => coefficientState coefficient parameter)⟩

/-- The progressive tail retains exactly one state for every normalized tail occurrence. -/
theorem progressiveTail_degree {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) :
    (progressiveTail view parameter).degree = view.table.coeffs.tail.length := by
  exact Purelib.Data.List.Map.length_map (fun coefficient => coefficientState coefficient parameter) _

/-- A progressive tail position reads the channel of the same original tail coefficient. -/
theorem progressiveTail_channel {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (index : Fin view.table.coeffs.tail.length) :
    ((progressiveTail view parameter).entries.get
      ⟨index.val, by
        change index.val < (progressiveTail view parameter).degree
        rw [progressiveTail_degree]
        exact index.isLt⟩).channel =
      Horner.polynomialEval (view.table.coeffs.tail.get index) parameter := by
  have bound : index.val <
      (view.table.coeffs.tail.map (fun coefficient => coefficientState coefficient parameter)).length := by
    rw [Purelib.Data.List.Map.length_map]
    exact index.isLt
  change ((view.table.coeffs.tail.map (fun coefficient => coefficientState coefficient parameter))[
    index.val]'bound).channel = _
  rw [Purelib.Data.List.Map.getElem_map _ _ _ index.isLt bound]
  rfl

/-- Read all retained tail channels in the order of their original coefficient occurrences. -/
theorem progressiveTail_channels {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) :
    (progressiveTail view parameter).entries.map (fun state => state.channel) =
      view.table.coeffs.tail.map (fun coefficient => Horner.polynomialEval coefficient parameter) := by
  unfold progressiveTail
  rw [Purelib.Data.List.Map.map_map]
  rfl

/-- The normalized characteristic tail has exactly the original matrix dimension. -/
theorem progressiveTail_dimension {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) : (progressiveTail view parameter).degree = n := by
  rw [progressiveTail_degree, view.table_eq, cache.table_eq]
  obtain ⟨head, tail, shape, length, _⟩ := characteristic_outer_monic piece.entries
  rw [shape]
  exact length

/-- The actual normalized outer head of the retained characteristic table. -/
def normalizedHead {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) : Basic.CoefficientPolynomial Canonical :=
  view.table.coeffs.headD 0

/-- The normalized head is read from the original normalized table. -/
theorem normalizedHead_eq {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) : normalizedHead view = view.table.coeffs.headD 0 := by
  unfold normalizedHead
  rfl

/-- The normalized head evaluates to one at every Gaussian parameter. -/
theorem normalizedHead_eval {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : Canonical) : (normalizedHead view).eval parameter = 1 := by
  obtain ⟨head, tail, shape, _, one⟩ := characteristic_outer_monic piece.entries
  rw [normalizedHead, view.table_eq, cache.table_eq, shape]
  exact one parameter

/-- The normalized head's coherent reading is operationally the exact monic coefficient. -/
def normalizedHead_one {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (parameter : CoherentNamed) (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) :
    Equivalence.NamedEquivalent (Horner.polynomialEval (normalizedHead view) parameter).name
      (CoherentNamed.Coherence.exact 1).name := by
  have equal := evaluate_of_eval_eq (normalizedHead view) (Basic.DensePolynomial.constant 1)
    parameter source agreement (fun point => by
      rw [normalizedHead_eval, Basic.DensePolynomial.eval_constant])
  exact equal.trans (evaluate_constant_agrees 1 parameter source agreement)

/-- The cached normalized table evaluates as the same original matrix pencil. -/
theorem normalized_characteristic_eval {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (spectral parameter : Canonical) :
    Bivariate.Basic.eval view.table spectral parameter =
      Bivariate.Basic.eval (Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.polynomial piece.entries)
        spectral parameter := by
  rw [view.table_eq, Bivariate.Basic.eval_normalizeOuter, cache.table_eq]

end Purelib.LinearAlgebra.SpectralFlow.Clusters
