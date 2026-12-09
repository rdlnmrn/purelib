module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Source
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Horner
import Purelib.Algebra.FiniteSum.Rational.Order
public import Purelib.Polynomial.Approximation.Gaussian.Residual
public import Purelib.LinearAlgebra.Matrix.Determinant.Coherent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite disk bounds for the retained event-candidate coefficient errors. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Algebra.FiniteSum
open Purelib.Data.Rat
open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod mkDivMod_divNat_modNat)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache)
open Purelib.Polynomial.Dense
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)

/-- A finite common squared-norm ceiling for all powers indexed by the original count. -/
def candidatePowerCeiling (count : Nat) (radius : Rational) : Rational :=
  1 + Fin.sumFin (fun index : Fin count => radius ^ index.val)

/-- A nonnegative squared radius gives a nonnegative common power ceiling. -/
theorem candidatePowerCeiling_nonnegative (count : Nat) (radius : Rational) (nonnegative : 0 ≤ radius) :
    0 ≤ candidatePowerCeiling count radius := by
  unfold candidatePowerCeiling
  exact add_nonneg (by decide) (Rational.Order.weight_sum_nonnegative _
    (fun index => pow_nonneg_direct nonnegative index.val))

/-- Every original bounded power is controlled by the same finite ceiling. -/
theorem normSq_power_le_candidatePowerCeiling {count : Nat} (radius : Rational) (nonnegative : 0 ≤ radius)
    (point : Canonical) (inside : normSq point ≤ radius) (index : Fin count) :
    normSq (point ^ index.val) ≤ candidatePowerCeiling count radius := by
  rw [Power.normSq_pow]
  have power := pow_le_pow_direct (normSq_nonneg point) inside index.val
  have retained := Rational.Order.entry_le_sumFin (fun index : Fin count => radius ^ index.val)
    (fun index => pow_nonneg_direct nonnegative index.val) index
  have floor : Fin.sumFin (fun index : Fin count => radius ^ index.val) ≤ candidatePowerCeiling count radius := by
    unfold candidatePowerCeiling
    have ordered := add_le_add_direct (by decide : (0 : Rational) ≤ 1)
      (show Fin.sumFin (fun index : Fin count => radius ^ index.val) ≤
        Fin.sumFin (fun index : Fin count => radius ^ index.val) from le_rfl)
    rw [Fraction.zero_add] at ordered
    exact ordered
  exact power.trans (retained.trans floor)

/-- A computed disk Horner bound controls the same original coefficient-error coordinate. -/
theorem normSq_companionCoefficientError_le (matrix : SquareMatrix Canonical dimension)
    (terminal : Purelib.Data.Vector Canonical dimension) (coefficients : List Canonical)
    (radius : Rational) (nonnegative : 0 ≤ radius) (parameter : Canonical) (inside : normSq parameter ≤ radius)
    (row : Fin dimension) :
    normSq (companionCoefficientError matrix terminal parameter coefficients row) ≤
      (Gaussian.Bounds.Horner.onDisk (companionErrorPolynomial matrix terminal coefficients row) radius).value := by
  rw [← companionErrorPolynomial_eval]
  exact Gaussian.Bounds.Horner.normSq_eval_le_onDisk _ radius nonnegative parameter inside

/-- The original retained coefficient error has its computed finite disk bound. -/
theorem EventCandidateSource.normSq_coefficientError_le {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (radius : Rational) (nonnegative : 0 ≤ radius)
    (parameter : Canonical) (inside : normSq parameter ≤ radius) (column : Fin n) (row : Fin q.natDegree) :
    normSq (source.coefficientError parameter column row) ≤
      (Gaussian.Bounds.Horner.onDisk (companionErrorPolynomial source.companion.matrix
        (vectorOfFn fun index => if index.val + 1 = q.natDegree then source.companion.leadingInverse else 0)
        (Purelib.Data.List.getD view.table.coeffs.tail.reverse column.val 0).coeffs row) radius).value := by
  rw [source.coefficientError_eq]
  exact normSq_companionCoefficientError_le _ _ _ radius nonnegative parameter inside row

set_option genInjectivity false in
/-- Cached disk bounds for every original coefficient-error coordinate. -/
structure CandidateErrorBounds {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (radius : Rational) where
  /-- The requested parameter squared radius is nonnegative. -/
  radius_nonnegative : 0 ≤ radius
  /-- The original coefficient and companion-row indexed disk bounds. -/
  entries : Purelib.Data.Vector Purelib.Polynomial.Bounds.Horner (n * q.natDegree)
  /-- Every entry reads the same original characteristic coefficient and companion row. -/
  entries_eq : ∀ column row, entries (Fin.mkDivMod column row) = Gaussian.Bounds.Horner.onDisk
    (companionErrorPolynomial source.companion.matrix
      (vectorOfFn fun index => if index.val + 1 = q.natDegree then source.companion.leadingInverse else 0)
      (Purelib.Data.List.getD view.table.coeffs.tail.reverse column.val 0).coeffs row) radius
  /-- A common ceiling of the cached bounds. -/
  ceiling : Rational
  /-- The ceiling retains the actual cached entries. -/
  ceiling_eq : ceiling = 1 + Fin.sumFin (fun index => (entries index).value)

constructive_injectivity CandidateErrorBounds

/-- Compute one disk bound at each original coefficient and companion-row position. -/
def CandidateErrorBounds.prepare {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (radius : Rational)
    (nonnegative : 0 ≤ radius) : CandidateErrorBounds source radius :=
  let entries := vectorOfFn fun index => Gaussian.Bounds.Horner.onDisk
    (companionErrorPolynomial source.companion.matrix
      (vectorOfFn fun i => if i.val + 1 = q.natDegree then source.companion.leadingInverse else 0)
      (Purelib.Data.List.getD view.table.coeffs.tail.reverse (divNat index).val 0).coeffs (modNat index)) radius
  ⟨nonnegative, entries, fun column row => by
    rw [vectorOfFn_apply, divNat_mkDivMod, modNat_mkDivMod],
    1 + Fin.sumFin (fun i => (entries i).value), rfl⟩

/-- Every retained coefficient-error bound is nonnegative. -/
theorem CandidateErrorBounds.entries_nonnegative {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {radius : Rational}
    (bounds : CandidateErrorBounds source radius) (index : Fin (n * q.natDegree)) :
    0 ≤ (bounds.entries index).value := by
  rw [← mkDivMod_divNat_modNat index, bounds.entries_eq]
  exact (Gaussian.Bounds.Horner.onDisk_nonnegative _ radius bounds.radius_nonnegative).1

/-- The common coefficient-error ceiling is nonnegative. -/
theorem CandidateErrorBounds.ceiling_nonnegative {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {radius : Rational} (bounds : CandidateErrorBounds source radius) :
    0 ≤ bounds.ceiling := by
  rw [bounds.ceiling_eq]
  exact add_nonneg (by decide) (Rational.Order.weight_sum_nonnegative _ bounds.entries_nonnegative)

/-- The cached ceiling controls every original coefficient-error coordinate on the requested disk. -/
theorem CandidateErrorBounds.normSq_entry_le {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {radius : Rational}
    (bounds : CandidateErrorBounds source radius) (parameter : Canonical) (inside : normSq parameter ≤ radius)
    (column : Fin n) (row : Fin q.natDegree) :
    normSq (source.coefficientError parameter column row) ≤ bounds.ceiling := by
  have reading : normSq (source.coefficientError parameter column row) ≤
      (bounds.entries (Fin.mkDivMod column row)).value := by
    rw [bounds.entries_eq]
    exact source.normSq_coefficientError_le radius bounds.radius_nonnegative parameter inside column row
  have retained := Rational.Order.entry_le_sumFin (fun index => (bounds.entries index).value)
    bounds.entries_nonnegative (Fin.mkDivMod column row)
  have floor : Fin.sumFin (fun index => (bounds.entries index).value) ≤ bounds.ceiling := by
    rw [bounds.ceiling_eq]
    have ordered := add_le_add_direct
      (by decide : (0 : Rational) ≤ 1)
      (show Fin.sumFin (fun index => (bounds.entries index).value) ≤
        Fin.sumFin (fun index => (bounds.entries index).value) from le_rfl)
    rw [Fraction.zero_add] at ordered
    exact ordered
  exact reading.trans (retained.trans floor)

set_option genInjectivity false in
/-- Cached disk bounds for the retained candidate pencil inverse row at its unit coordinate. -/
structure CandidateInverseBounds {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (positive : 0 < n) (radius : Rational) where
  /-- The requested spectral squared radius is nonnegative. -/
  radius_nonnegative : 0 ≤ radius
  /-- The same original inverse-row coefficient bounds. -/
  entries : Purelib.Data.Vector Purelib.Polynomial.Bounds.Horner (n * q.natDegree)
  /-- Each bound uses the actual inverse coefficient and original unit row. -/
  entries_eq : ∀ column, entries column = Gaussian.Bounds.Horner.onDisk
    (source.pencil.data.inverse (Fin.mkDivMod ⟨0, positive⟩ ⟨0, input.degreePositive⟩) column) radius
  /-- A common ceiling of the cached bounds. -/
  ceiling : Rational
  /-- The ceiling retains the actual cached entries. -/
  ceiling_eq : ceiling = 1 + Fin.sumFin (fun column => (entries column).value)

constructive_injectivity CandidateInverseBounds

/-- Compute the original pencil's inverse-row disk bounds once. -/
def CandidateInverseBounds.prepare {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (positive : 0 < n) (radius : Rational)
    (nonnegative : 0 ≤ radius) : CandidateInverseBounds source positive radius :=
  let entries := vectorOfFn fun column => Gaussian.Bounds.Horner.onDisk
    (source.pencil.data.inverse (Fin.mkDivMod ⟨0, positive⟩ ⟨0, input.degreePositive⟩) column) radius
  ⟨nonnegative, entries, fun column => vectorOfFn_apply _ column, 1 + Fin.sumFin (fun i => (entries i).value), rfl⟩

/-- Every cached inverse-row entry bound is nonnegative. -/
theorem CandidateInverseBounds.entries_nonnegative {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {radius : Rational}
    (bounds : CandidateInverseBounds source positive radius) (column : Fin (n * q.natDegree)) :
    0 ≤ (bounds.entries column).value := by
  rw [bounds.entries_eq]
  exact (Gaussian.Bounds.Horner.onDisk_nonnegative _ radius bounds.radius_nonnegative).1

/-- The common inverse-row ceiling is nonnegative. -/
theorem CandidateInverseBounds.ceiling_nonnegative {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {radius : Rational}
    (bounds : CandidateInverseBounds source positive radius) : 0 ≤ bounds.ceiling := by
  rw [bounds.ceiling_eq]
  exact add_nonneg (by decide) (Rational.Order.weight_sum_nonnegative _ bounds.entries_nonnegative)

/-- The same cached ceiling bounds every evaluated inverse entry at a contained spectral sample. -/
theorem CandidateInverseBounds.normSq_entry_le {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {radius : Rational}
    (bounds : CandidateInverseBounds source positive radius) (spectral : Canonical) (inside : normSq spectral ≤ radius)
    (column : Fin (n * q.natDegree)) :
    normSq ((source.pencil.data.inverse (Fin.mkDivMod ⟨0, positive⟩ ⟨0, input.degreePositive⟩) column).eval
      spectral) ≤ bounds.ceiling := by
  have reading : normSq ((source.pencil.data.inverse
      (Fin.mkDivMod ⟨0, positive⟩ ⟨0, input.degreePositive⟩) column).eval spectral) ≤
      (bounds.entries column).value := by
    rw [bounds.entries_eq]
    exact Gaussian.Bounds.Horner.normSq_eval_le_onDisk _ radius bounds.radius_nonnegative spectral inside
  have retained := Rational.Order.entry_le_sumFin (fun column => (bounds.entries column).value)
    bounds.entries_nonnegative column
  have floor : Fin.sumFin (fun column => (bounds.entries column).value) ≤ bounds.ceiling := by
    rw [bounds.ceiling_eq]
    have ordered := add_le_add_direct
      (by decide : (0 : Rational) ≤ 1)
      (show Fin.sumFin (fun column => (bounds.entries column).value) ≤
        Fin.sumFin (fun column => (bounds.entries column).value) from le_rfl)
    rw [Fraction.zero_add] at ordered
    exact ordered
  exact reading.trans (retained.trans floor)

/-- The two original squared polynomial errors at one pair of Gaussian samples. -/
def EventCandidateSource.sampleErrors {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (_source : EventCandidateSource root view input) (spectral parameter : Canonical) : Rational :=
  normSq (Bivariate.Basic.eval view.table spectral parameter) + normSq (q.eval parameter)

/-- The retained power and coefficient ceilings pay every block residual coordinate. -/
def CandidateErrorBounds.residualFactor {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {radius : Rational}
    (bounds : CandidateErrorBounds source radius) (spectralRadius : Rational) : Rational :=
  2 * (candidatePowerCeiling q.natDegree radius +
    (n : Rational) ^ 2 * (candidatePowerCeiling n spectralRadius * bounds.ceiling))

/-- The computed block residual factor is nonnegative on nonnegative disks. -/
theorem CandidateErrorBounds.residualFactor_nonnegative {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {radius : Rational}
    (bounds : CandidateErrorBounds source radius) (spectralRadius : Rational) (nonnegative : 0 ≤ spectralRadius) :
    0 ≤ bounds.residualFactor spectralRadius := by
  unfold CandidateErrorBounds.residualFactor
  exact mul_nonneg_direct (by decide) (add_nonneg
    (candidatePowerCeiling_nonnegative _ _ bounds.radius_nonnegative)
    (mul_nonneg_direct (sq_nonneg_direct _)
      (mul_nonneg_direct (candidatePowerCeiling_nonnegative _ _ nonnegative)
        bounds.ceiling_nonnegative)))

/-- Each actual block residual is bounded by its two original sample errors and cached finite factor. -/
theorem CandidateErrorBounds.normSq_blockResidual_le {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {radius : Rational}
    (bounds : CandidateErrorBounds source radius) (spectralRadius : Rational) (spectralNonnegative : 0 ≤ spectralRadius)
    (spectral parameter : Canonical) (spectralInside : normSq spectral ≤ spectralRadius)
    (parameterInside : normSq parameter ≤ radius) (row : Fin (n * q.natDegree)) :
    normSq (source.factoredBlockResidual spectral parameter row) ≤
      source.sampleErrors spectral parameter * bounds.residualFactor spectralRadius := by
  let errors := source.sampleErrors spectral parameter
  let characteristic := Bivariate.Basic.eval view.table spectral parameter
  let spectralPowers := candidatePowerCeiling n spectralRadius
  let parameterPowers := candidatePowerCeiling q.natDegree radius
  have errorsNonnegative : 0 ≤ errors := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  have characteristicBound : normSq characteristic ≤ errors := by
    have ordered := add_le_add_direct
      (show normSq characteristic ≤ normSq characteristic from le_rfl) (normSq_nonneg (q.eval parameter))
    rw [add_zero] at ordered
    exact ordered
  have parameterBound : normSq (q.eval parameter) ≤ errors := by
    have ordered := add_le_add_direct (normSq_nonneg characteristic)
      (show normSq (q.eval parameter) ≤ normSq (q.eval parameter) from le_rfl)
    rw [Fraction.zero_add] at ordered
    exact ordered
  have spectralPowersNonnegative : 0 ≤ spectralPowers := candidatePowerCeiling_nonnegative _ _ spectralNonnegative
  let i := divNat row
  let j := modNat row
  have rowEq : Fin.mkDivMod i j = row := mkDivMod_divNat_modNat row
  rw [source.factoredBlockResidual_apply, source.blockResidual_apply, ← rowEq]
  by_cases next : i.val + 1 < n
  · rw [source.matrixLaws.matrix_eq, eventBlockCompanion_shift _ _ _ _ _ next, sub_self, Norm.Basic.normSq_zero]
    exact mul_nonneg_direct errorsNonnegative
      (bounds.residualFactor_nonnegative spectralRadius spectralNonnegative)
  · rw [source.terminal_residual_factored spectral parameter i j next]
    have terms : ∀ column : Fin n, normSq (spectral ^ column.val * source.coefficientError parameter column j) ≤
        spectralPowers * bounds.ceiling := by
      intro column
      rw [Norm.Basic.normSq_mul]
      exact mul_le_mul_direct
        (normSq_power_le_candidatePowerCeiling spectralRadius spectralNonnegative spectral spectralInside column)
        (bounds.normSq_entry_le parameter parameterInside column j)
        (normSq_nonneg _) spectralPowersNonnegative
    have sumBound := Norm.Sum.Indexed.normSq_sumFin_le
      (fun column : Fin n => spectral ^ column.val * source.coefficientError parameter column j)
      (spectralPowers * bounds.ceiling) terms
    have first : normSq (characteristic * parameter ^ j.val) ≤ errors * parameterPowers := by
      rw [Norm.Basic.normSq_mul]
      exact mul_le_mul_direct characteristicBound
        (normSq_power_le_candidatePowerCeiling radius bounds.radius_nonnegative parameter parameterInside j)
        (normSq_nonneg _) errorsNonnegative
    have second : normSq (q.eval parameter * Fin.sumFin
        (fun column : Fin n => spectral ^ column.val * source.coefficientError parameter column j)) ≤
        errors * ((n : Rational) ^ 2 * (spectralPowers * bounds.ceiling)) := by
      rw [Norm.Basic.normSq_mul]
      exact mul_le_mul_direct parameterBound sumBound (normSq_nonneg _) errorsNonnegative
    have combined := mul_le_mul_of_nonneg_left_direct
      (add_le_add_direct first second) (by decide : (0 : Rational) ≤ 2)
    exact (Norm.Bounds.normSq_add_le_two _ _).trans (combined.trans_eq (by
      unfold CandidateErrorBounds.residualFactor
      ring1))

/-- The retained pencil reading is bounded by its two original polynomial errors on the requested disks.

The multiplier uses the original product dimension and the same cached inverse
row, coefficient-error ceilings and finite power bounds. No root equation is assumed. -/
theorem CandidateInverseBounds.normSq_polynomial_le {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {spectralRadius parameterRadius : Rational}
    (inverse : CandidateInverseBounds source positive spectralRadius)
    (errors : CandidateErrorBounds source parameterRadius)
    (spectral parameter : Canonical) (spectralInside : normSq spectral ≤ spectralRadius)
    (parameterInside : normSq parameter ≤ parameterRadius) :
    normSq (source.pencil.polynomial.eval spectral) ≤
      source.sampleErrors spectral parameter *
        (((n * q.natDegree : Nat) : Rational) ^ 2 * inverse.ceiling * errors.residualFactor spectralRadius) := by
  let index := Fin.mkDivMod ⟨0, positive⟩ ⟨0, input.degreePositive⟩
  let residual := source.factoredBlockResidual spectral parameter
  let budget := source.sampleErrors spectral parameter * errors.residualFactor spectralRadius
  have terms : ∀ row : Fin (n * q.natDegree), normSq
      (Evaluation.evalMatrix spectral source.pencil.data.inverse index row * residual row) ≤
      inverse.ceiling * budget := by
    intro row
    have inverseBound : normSq (Evaluation.evalMatrix spectral source.pencil.data.inverse index row) ≤
        inverse.ceiling := by
      rw [Evaluation.evalMatrix_apply]
      exact inverse.normSq_entry_le spectral spectralInside row
    have residualBound : normSq (residual row) ≤ budget :=
      errors.normSq_blockResidual_le spectralRadius inverse.radius_nonnegative spectral parameter
        spectralInside parameterInside row
    rw [Norm.Basic.normSq_mul]
    exact mul_le_mul_direct inverseBound residualBound (normSq_nonneg _)
      inverse.ceiling_nonnegative
  have estimate := Norm.Sum.Indexed.normSq_sumFin_le
    (fun row : Fin (n * q.natDegree) =>
      Evaluation.evalMatrix spectral source.pencil.data.inverse index row * residual row)
    (inverse.ceiling * budget) terms
  rw [source.polynomial_residual_factored spectral parameter positive,
    SquareMatrix.Multiplication.matrixVector_apply]
  exact estimate.trans_eq (by dsimp only [budget]; ring1)

/-- The computed original-dimension multiplier for the retained candidate pencil residual. -/
def CandidateInverseBounds.residualMultiplier {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {spectralRadius parameterRadius : Rational}
    (inverse : CandidateInverseBounds source positive spectralRadius)
    (errors : CandidateErrorBounds source parameterRadius) : Rational :=
  ((n * q.natDegree : Nat) : Rational) ^ 2 * inverse.ceiling * errors.residualFactor spectralRadius

/-- The retained candidate multiplier is nonnegative on its original disk requests. -/
theorem CandidateInverseBounds.residualMultiplier_nonnegative {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {spectralRadius parameterRadius : Rational}
    (inverse : CandidateInverseBounds source positive spectralRadius)
    (errors : CandidateErrorBounds source parameterRadius) : 0 ≤ inverse.residualMultiplier errors := by
  unfold CandidateInverseBounds.residualMultiplier
  exact mul_nonneg_direct
    (mul_nonneg_direct (sq_nonneg_direct _)
      inverse.ceiling_nonnegative) (errors.residualFactor_nonnegative _ inverse.radius_nonnegative)

/-- Synchronized quarter-radius source errors produce a quarter-radius pencil residual.

Both bounds refer to the same supplied finite index and the original cached
disk data. The conclusion is a quantitative transport, not an isolation locator. -/
theorem CandidateInverseBounds.normSq_polynomial_le_quarterRadius {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {spectralRadius parameterRadius : Rational}
    (inverse : CandidateInverseBounds source positive spectralRadius)
    (errors : CandidateErrorBounds source parameterRadius) (spectral parameter : Canonical)
    (spectralInside : normSq spectral ≤ spectralRadius) (parameterInside : normSq parameter ≤ parameterRadius)
    (characteristicScale parameterScale : Rational) (index : Nat)
    (characteristicBound : normSq (Bivariate.Basic.eval view.table spectral parameter) ≤
      quarterRadius characteristicScale index)
    (parameterBound : normSq (q.eval parameter) ≤ quarterRadius parameterScale index) :
    normSq (source.pencil.polynomial.eval spectral) ≤
      quarterRadius ((characteristicScale + parameterScale) * inverse.residualMultiplier errors) index := by
  have inputBound : source.sampleErrors spectral parameter ≤
      quarterRadius characteristicScale index + quarterRadius parameterScale index :=
    add_le_add_direct characteristicBound parameterBound
  have scaled := mul_le_mul_of_nonneg_right_direct inputBound
    (inverse.residualMultiplier_nonnegative errors)
  have result := inverse.normSq_polynomial_le errors spectral parameter spectralInside parameterInside
  change normSq (source.pencil.polynomial.eval spectral) ≤
    source.sampleErrors spectral parameter * inverse.residualMultiplier errors at result
  exact result.trans (scaled.trans_eq (by
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring1))

/-- Construct a residual on the original spectral reading from synchronized characteristic sample bounds.

The parameter samples and their residual scale come from the retained event
root. The caller supplies a bound for the actual characteristic at those same
samples; locating the characteristic root and proving that bound remain separate. -/
def CandidateInverseBounds.residualFromCharacteristicBound {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {spectralRadius parameterRadius : Rational}
    (inverse : CandidateInverseBounds source positive spectralRadius)
    (errors : CandidateErrorBounds source parameterRadius) (spectral : Reading)
    (spectralContained : spectral.source.centerBound ≤ spectralRadius)
    (parameterContained : root.residualCertificate.source.centerBound ≤ parameterRadius)
    (characteristicScale : Rational) (scaleNonnegative : 0 ≤ characteristicScale)
    (characteristicBound : ∀ index, normSq (Bivariate.Basic.eval view.table (spectral.source.sample index)
      (root.residualCertificate.source.sample index)) ≤ quarterRadius characteristicScale index) :
    Purelib.Polynomial.Approximation.Gaussian.Residual source.pencil.polynomial spectral.channel := by
  let parameter := root.residualCertificate
  let multiplier := inverse.residualMultiplier errors
  let scale := (characteristicScale + parameter.scale) * multiplier
  have nonnegative : 0 ≤ scale := mul_nonneg_direct
    (add_nonneg scaleNonnegative parameter.scale_nonnegative) (inverse.residualMultiplier_nonnegative errors)
  refine Purelib.Polynomial.Approximation.Gaussian.Residual.ofGeometric
    (source.pencil.degree_pos (Nat.mul_pos positive input.degreePositive)) spectral.source spectral.agreement
    scale nonnegative ?_
  intro index
  exact inverse.normSq_polynomial_le_quarterRadius errors (spectral.source.sample index)
    (parameter.source.sample index) ((spectral.source.sample_bounded index).trans spectralContained)
    ((parameter.source.sample_bounded index).trans parameterContained) characteristicScale parameter.scale index
    (characteristicBound index) (parameter.bound index)

/-- The constructed quantitative residual proves the retained pencil equation on the original spectral channel. -/
def CandidateInverseBounds.polynomialZeroFromCharacteristicBound {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {spectralRadius parameterRadius : Rational}
    (inverse : CandidateInverseBounds source positive spectralRadius)
    (errors : CandidateErrorBounds source parameterRadius) (spectral : Reading)
    (spectralContained : spectral.source.centerBound ≤ spectralRadius)
    (parameterContained : root.residualCertificate.source.centerBound ≤ parameterRadius)
    (characteristicScale : Rational) (scaleNonnegative : 0 ≤ characteristicScale)
    (characteristicBound : ∀ index, normSq (Bivariate.Basic.eval view.table (spectral.source.sample index)
      (root.residualCertificate.source.sample index)) ≤ quarterRadius characteristicScale index) :=
  (inverse.residualFromCharacteristicBound errors spectral spectralContained parameterContained
    characteristicScale scaleNonnegative characteristicBound).equation

end Purelib.LinearAlgebra.SpectralFlow.Clusters
