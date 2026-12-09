module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
public import Purelib.Polynomial.Dense.Companion
public import Purelib.Data.Fin.Product.Code
import Purelib.Data.Fin
import Purelib.LinearAlgebra.Matrix.Arithmetic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.LinearAlgebra.SpectralFlow.Clusters.MonicShape

/-! A finite pencil candidate source for one retained algebraic event. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod mkDivMod_divNat_modNat)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
  (CoefficientCache ResultIndex RootIndex resultFactors resultIndices)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece FactorRootCaches)
open Purelib.Polynomial.Dense
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)

/-- Evaluate one parameter polynomial on the same retained companion matrix by finite Horner steps. -/
def companionCoefficient (matrix : SquareMatrix Canonical dimension) (coefficient : GaussianPolynomial) :
    SquareMatrix Canonical dimension :=
  coefficient.coeffs.foldl (fun accumulator value =>
    Arithmetic.add (SquareMatrix.Multiplication.mul accumulator matrix)
      (SquareMatrix.Multiplication.scaleIdentity value)) Arithmetic.zero

private theorem arithmeticAdd_eq (first second : SquareMatrix Canonical dimension) :
    Arithmetic.add first second = SquareMatrix.add first second := by
  apply SquareMatrix.matrix_ext
  intro row column
  rw [Arithmetic.add_apply, SquareMatrix.add_apply]

private theorem matrixVector_scale (matrix : SquareMatrix Canonical dimension)
    (vector : Purelib.Data.Vector Canonical dimension) (value : Canonical) (row : Fin dimension) :
    SquareMatrix.Multiplication.matrixVector matrix (vectorOfFn fun index => value * vector index) row =
      value * SquareMatrix.Multiplication.matrixVector matrix vector row := by
  rw [SquareMatrix.Multiplication.matrixVector_apply, SquareMatrix.Multiplication.matrixVector_apply,
    ← sumFin_mul_left]
  apply sumFin_congr
  intro index
  rw [vectorOfFn_apply]
  ring1

private theorem matrixVector_sub (matrix : SquareMatrix Canonical dimension)
    (left right : Purelib.Data.Vector Canonical dimension) (row : Fin dimension) :
    SquareMatrix.Multiplication.matrixVector matrix (vectorOfFn fun index => left index - right index) row =
      SquareMatrix.Multiplication.matrixVector matrix left row -
        SquareMatrix.Multiplication.matrixVector matrix right row := by
  rw [SquareMatrix.Multiplication.matrixVector_apply, SquareMatrix.Multiplication.matrixVector_apply,
    SquareMatrix.Multiplication.matrixVector_apply, ← sumFin_sub]
  apply sumFin_congr
  intro index
  rw [vectorOfFn_apply]
  ring1

/-- Propagate one matrix Horner scan's error against a retained terminal vector. -/
def companionCoefficientError (matrix : SquareMatrix Canonical dimension)
    (terminal : Purelib.Data.Vector Canonical dimension) (parameter : Canonical)
    (coefficients : List Canonical) : Purelib.Data.Vector Canonical dimension :=
  (coefficients.foldl (fun state value =>
    (Arithmetic.add (SquareMatrix.Multiplication.mul state.1 matrix)
        (SquareMatrix.Multiplication.scaleIdentity value),
      vectorOfFn fun row => parameter * state.2 row -
        SquareMatrix.Multiplication.matrixVector state.1 terminal row))
    (Arithmetic.zero, vectorOfFn fun _ => 0)).2

/-- Retain the forcing coefficients of one original matrix Horner scan. -/
def companionErrorCoefficients (matrix : SquareMatrix Canonical dimension)
    (terminal : Purelib.Data.Vector Canonical dimension) (row : Fin dimension) :
    List Canonical → SquareMatrix Canonical dimension → List Canonical
  | [], _ => []
  | coefficient :: remaining, initial =>
      -SquareMatrix.Multiplication.matrixVector initial terminal row ::
        companionErrorCoefficients matrix terminal row remaining
          (Arithmetic.add (SquareMatrix.Multiplication.mul initial matrix)
            (SquareMatrix.Multiplication.scaleIdentity coefficient))

private theorem companionError_fold (matrix : SquareMatrix Canonical dimension)
    (terminal : Purelib.Data.Vector Canonical dimension) (parameter : Canonical) (row : Fin dimension) :
    (coefficients : List Canonical) → (initial : SquareMatrix Canonical dimension) →
    (error : Purelib.Data.Vector Canonical dimension) →
    (coefficients.foldl (fun state value =>
      (Arithmetic.add (SquareMatrix.Multiplication.mul state.1 matrix)
          (SquareMatrix.Multiplication.scaleIdentity value),
        vectorOfFn fun index => parameter * state.2 index -
          SquareMatrix.Multiplication.matrixVector state.1 terminal index)) (initial, error)).2 row =
    (companionErrorCoefficients matrix terminal row coefficients initial).foldl
      (fun accumulator coefficient => accumulator * parameter + coefficient) (error row)
  | [], _, _ => rfl
  | coefficient :: remaining, initial, error => by
    simp only [List.foldl_cons, companionErrorCoefficients]
    rw [companionError_fold, vectorOfFn_apply]
    congr 1
    ring1

/-- The finite scalar polynomial whose reading is the same computed companion error coordinate. -/
def companionErrorPolynomial (matrix : SquareMatrix Canonical dimension)
    (terminal : Purelib.Data.Vector Canonical dimension) (coefficients : List Canonical) (row : Fin dimension) :
    Basic.DensePolynomial Canonical :=
  ⟨companionErrorCoefficients matrix terminal row coefficients Arithmetic.zero⟩

/-- The polynomial reads exactly the original finite Horner error at every Gaussian parameter. -/
theorem companionErrorPolynomial_eval (matrix : SquareMatrix Canonical dimension)
    (terminal : Purelib.Data.Vector Canonical dimension) (coefficients : List Canonical)
    (parameter : Canonical) (row : Fin dimension) :
    (companionErrorPolynomial matrix terminal coefficients row).eval parameter =
      companionCoefficientError matrix terminal parameter coefficients row := by
  unfold companionErrorPolynomial companionCoefficientError Basic.DensePolynomial.eval Basic.DensePolynomial.evalCoeffs
  have result := companionError_fold matrix terminal parameter row coefficients Arithmetic.zero (vectorOfFn fun _ => 0)
  rw [vectorOfFn_apply] at result
  exact result.symm

private theorem matrixHorner_residual (matrix : SquareMatrix Canonical dimension)
    (vector terminal : Purelib.Data.Vector Canonical dimension) (parameter residual : Canonical)
    (action : ∀ row, SquareMatrix.Multiplication.matrixVector matrix vector row =
      parameter * vector row - residual * terminal row) :
    (coefficients : List Canonical) → (initial : SquareMatrix Canonical dimension) → (scalar : Canonical) →
    (error : Purelib.Data.Vector Canonical dimension) →
    (∀ row, SquareMatrix.Multiplication.matrixVector initial vector row - scalar * vector row =
      residual * error row) → ∀ row,
    SquareMatrix.Multiplication.matrixVector
      (coefficients.foldl (fun accumulator coefficient =>
        Arithmetic.add (SquareMatrix.Multiplication.mul accumulator matrix)
          (SquareMatrix.Multiplication.scaleIdentity coefficient)) initial) vector row -
      (coefficients.foldl (fun accumulator coefficient => accumulator * parameter + coefficient) scalar) *
        vector row = residual *
      (coefficients.foldl (fun state value =>
        (Arithmetic.add (SquareMatrix.Multiplication.mul state.1 matrix)
            (SquareMatrix.Multiplication.scaleIdentity value),
          vectorOfFn fun index => parameter * state.2 index -
            SquareMatrix.Multiplication.matrixVector state.1 terminal index)) (initial, error)).2 row
  | [], _, _, _, same, row => same row
  | coefficient :: remaining, initial, scalar, error, same, row => by
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
    apply matrixHorner_residual matrix vector terminal parameter residual action remaining _
      (scalar * parameter + coefficient) _ ?_ row
    intro position
    rw [arithmeticAdd_eq, SquareMatrix.Multiplication.matrixVector_add,
      SquareMatrix.Multiplication.matrixVector_mul, SquareMatrix.Multiplication.matrixVector_scaleIdentity,
      vectorOfFn_apply]
    have vectorEq : SquareMatrix.Multiplication.matrixVector matrix vector =
        vectorOfFn (fun index => parameter * vector index - residual * terminal index) := by
      apply vector_ext
      intro index
      rw [vectorOfFn_apply, action]
    have splitVector : (vectorOfFn fun index => parameter * vector index - residual * terminal index) =
        vectorOfFn (fun index => (vectorOfFn fun i => parameter * vector i) index -
          (vectorOfFn fun i => residual * terminal i) index) := by
      apply vector_ext
      intro index
      rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
    rw [vectorEq, splitVector, matrixVector_sub, matrixVector_scale, matrixVector_scale, vectorOfFn_apply]
    calc
      _ = parameter * (SquareMatrix.Multiplication.matrixVector initial vector position -
          scalar * vector position) -
          residual * SquareMatrix.Multiplication.matrixVector initial terminal position := by
        ring1
      _ = _ := by rw [same]; ring1

private theorem matrixHorner_action (matrix : SquareMatrix Canonical dimension)
    (vector : Purelib.Data.Vector Canonical dimension) (value : Canonical)
    (eigenvector : ∀ row, SquareMatrix.Multiplication.matrixVector matrix vector row = value * vector row) :
    (coefficients : List Canonical) → (initial : SquareMatrix Canonical dimension) → (scalar : Canonical) →
    (∀ row, SquareMatrix.Multiplication.matrixVector initial vector row = scalar * vector row) →
    ∀ row, SquareMatrix.Multiplication.matrixVector
      (coefficients.foldl (fun accumulator coefficient =>
        Arithmetic.add (SquareMatrix.Multiplication.mul accumulator matrix)
          (SquareMatrix.Multiplication.scaleIdentity coefficient)) initial) vector row =
      (coefficients.foldl (fun accumulator coefficient => accumulator * value + coefficient) scalar) * vector row
  | [], _, _, same, row => same row
  | coefficient :: remaining, initial, scalar, same, row => by
    rw [List.foldl_cons, List.foldl_cons]
    apply matrixHorner_action matrix vector value eigenvector remaining _ (scalar * value + coefficient) ?_ row
    intro position
    rw [arithmeticAdd_eq, SquareMatrix.Multiplication.matrixVector_add,
      SquareMatrix.Multiplication.matrixVector_mul, SquareMatrix.Multiplication.matrixVector_scaleIdentity]
    have vectorEq : SquareMatrix.Multiplication.matrixVector matrix vector =
        vectorOfFn (fun index => value * vector index) := by
      apply vector_ext
      intro index
      rw [vectorOfFn_apply, eigenvector]
    rw [vectorEq, matrixVector_scale, same, vectorOfFn_apply]
    ring1

/-- A parameter polynomial acts on the original companion power vector by its value at an exact parameter root.

The proof uses the retained companion's eigenvector equation and the same finite
Horner scan used to construct the coefficient matrix. -/
theorem companionCoefficient_action {q : GaussianPolynomial} (companion : Companion q)
    (coefficient : GaussianPolynomial) (parameter : Canonical) (parameterRoot : q.eval parameter = 0)
    (row : Fin q.natDegree) :
    SquareMatrix.Multiplication.matrixVector (companionCoefficient companion.matrix coefficient)
      (companion.powers parameter) row = coefficient.eval parameter * companion.powers parameter row := by
  have zeroAction : ∀ index, SquareMatrix.Multiplication.matrixVector
      (Arithmetic.zero : SquareMatrix Canonical q.natDegree) (companion.powers parameter) index =
        (0 : Canonical) * companion.powers parameter index := by
    intro index
    rw [SquareMatrix.Multiplication.matrixVector_apply, zero_mul]
    calc
      _ = sumFin (fun _ : Fin q.natDegree => (0 : Canonical)) := by
        apply sumFin_congr
        intro column
        rw [Arithmetic.zero_apply, zero_mul]
      _ = 0 := sumFin_zero
  exact matrixHorner_action companion.matrix (companion.powers parameter) parameter
    (companion.eigenvector parameter parameterRoot) coefficient.coeffs Arithmetic.zero 0 zeroAction row

/-- The original coefficient-matrix discrepancy factors through the parameter-polynomial value.

The finite Horner scan computes the cofactor from the same companion matrix
and its terminal coordinate; no exact root hypothesis is needed. -/
theorem companionCoefficient_residual {q : GaussianPolynomial} (companion : Companion q)
    (coefficient : GaussianPolynomial) (parameter : Canonical) (row : Fin q.natDegree) :
    SquareMatrix.Multiplication.matrixVector (companionCoefficient companion.matrix coefficient)
        (companion.powers parameter) row - coefficient.eval parameter * companion.powers parameter row =
      q.eval parameter * companionCoefficientError companion.matrix
        (vectorOfFn fun index => if index.val + 1 = q.natDegree then companion.leadingInverse else 0)
        parameter coefficient.coeffs row := by
  let terminal := vectorOfFn fun index : Fin q.natDegree =>
    if index.val + 1 = q.natDegree then companion.leadingInverse else 0
  have action : ∀ index, SquareMatrix.Multiplication.matrixVector companion.matrix
      (companion.powers parameter) index = parameter * companion.powers parameter index -
        q.eval parameter * terminal index := by
    intro index
    rw [Companion.action, vectorOfFn_apply]
    by_cases last : index.val + 1 = q.natDegree
    · rw [ite_eq_left last, ite_eq_left last]
    · rw [ite_eq_right last, ite_eq_right last, mul_zero]
  have zeroAction : ∀ index, SquareMatrix.Multiplication.matrixVector
      (Arithmetic.zero : SquareMatrix Canonical q.natDegree) (companion.powers parameter) index -
        (0 : Canonical) * companion.powers parameter index =
      q.eval parameter * (vectorOfFn fun _ => 0) index := by
    intro index
    rw [vectorOfFn_apply, mul_zero, zero_mul]
    have original : SquareMatrix.Multiplication.matrixVector
        (Arithmetic.zero : SquareMatrix Canonical q.natDegree) (companion.powers parameter) index = 0 := by
      rw [SquareMatrix.Multiplication.matrixVector_apply]
      calc
        _ = sumFin (fun _ : Fin q.natDegree => (0 : Canonical)) := by
          apply sumFin_congr
          intro column
          rw [Arithmetic.zero_apply, zero_mul]
        _ = 0 := sumFin_zero
    rw [original]
    ring1
  exact matrixHorner_residual companion.matrix (companion.powers parameter) terminal parameter (q.eval parameter)
    action coefficient.coeffs Arithmetic.zero 0 (vectorOfFn fun _ => 0) zeroAction row

/-- Compute the original characteristic tail's coefficient matrices in ascending spectral order. -/
def companionCoefficients {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} (view : NormalizedCache cache) (companion : Companion q) :
    List (SquareMatrix Canonical q.natDegree) :=
  view.table.coeffs.tail.reverse.map (companionCoefficient companion.matrix)

/-- The cached coefficient matrices retain one entry per original characteristic tail coefficient. -/
theorem companionCoefficients_length {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} (view : NormalizedCache cache) (companion : Companion q) :
    (companionCoefficients view companion).length = n := by
  unfold companionCoefficients
  rw [Purelib.Data.List.Map.length_map, Purelib.Data.List.Reverse.length_reverse]
  have size := progressiveTail_dimension view
    (Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0)
  rw [progressiveTail_degree] at size
  exact size

/-- Each cached coefficient matrix uses the same original ascending coefficient occurrence. -/
theorem companionCoefficients_getD {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} (view : NormalizedCache cache) (companion : Companion q) (index : Nat) :
    Purelib.Data.List.getD (companionCoefficients view companion) index Arithmetic.zero =
      companionCoefficient companion.matrix (Purelib.Data.List.getD view.table.coeffs.tail.reverse index 0) := by
  unfold companionCoefficients
  have zero : companionCoefficient companion.matrix 0 = Arithmetic.zero := by
    unfold companionCoefficient
    rfl
  rw [← zero, Purelib.Data.List.getD_map]

/-- Build the monic spectral block companion using the retained parameter-coefficient matrices.

Rows and columns retain the row-major pair of the original spectral and parameter coordinates.
This matrix is a candidate-source construction; root coverage requires a separate proof. -/
def eventBlockCompanion (n d : Nat) (coefficients : List (SquareMatrix Canonical d)) :
    SquareMatrix Canonical (n * d) :=
  SquareMatrix.matrixOfFn fun row column =>
    let spectralRow := divNat row
    let spectralColumn := divNat column
    let parameterRow := modNat row
    let parameterColumn := modNat column
    if spectralRow.val + 1 < n then
      if spectralColumn.val = spectralRow.val + 1 ∧ parameterRow = parameterColumn then 1 else 0
    else -(Purelib.Data.List.getD coefficients spectralColumn.val Arithmetic.zero) parameterRow parameterColumn

/-- Read one block entry using its original spectral and parameter indices. -/
theorem eventBlockCompanion_apply {n d : Nat} (coefficients : List (SquareMatrix Canonical d))
    (spectralRow spectralColumn : Fin n) (parameterRow parameterColumn : Fin d) :
    eventBlockCompanion n d coefficients (Fin.mkDivMod spectralRow parameterRow)
      (Fin.mkDivMod spectralColumn parameterColumn) =
    if spectralRow.val + 1 < n then
      if spectralColumn.val = spectralRow.val + 1 ∧ parameterRow = parameterColumn then 1 else 0
    else -(Purelib.Data.List.getD coefficients spectralColumn.val Arithmetic.zero) parameterRow parameterColumn := by
  rw [eventBlockCompanion, SquareMatrix.matrixOfFn_apply, divNat_mkDivMod, divNat_mkDivMod,
    modNat_mkDivMod, modNat_mkDivMod]

/-- The original spectral and parameter power coordinates in the block matrix's row-major order. -/
def eventBlockPowers (n d : Nat) (spectral parameter : Canonical) : Purelib.Data.Vector Canonical (n * d) :=
  vectorOfFn fun index => spectral ^ (divNat index).val * parameter ^ (modNat index).val

/-- Read the same two original exponents at a displayed bounded coordinate pair. -/
theorem eventBlockPowers_apply {n d : Nat} (spectral parameter : Canonical)
    (i : Fin n) (j : Fin d) :
    eventBlockPowers n d spectral parameter (Fin.mkDivMod i j) = spectral ^ i.val * parameter ^ j.val := by
  unfold eventBlockPowers
  rw [vectorOfFn_apply, divNat_mkDivMod, modNat_mkDivMod]

/-- A nonterminal spectral block advances the retained power-vector coordinate exactly.

The identity holds for arbitrary Gaussian sample values; it does not require
either value to be a root. -/
theorem eventBlockCompanion_shift {n d : Nat} (coefficients : List (SquareMatrix Canonical d))
    (spectral parameter : Canonical) (i : Fin n) (j : Fin d) (next : i.val + 1 < n) :
    SquareMatrix.Multiplication.matrixVector (eventBlockCompanion n d coefficients)
      (eventBlockPowers n d spectral parameter) (Fin.mkDivMod i j) =
        spectral * eventBlockPowers n d spectral parameter (Fin.mkDivMod i j) := by
  let target : Fin n := ⟨i.val + 1, next⟩
  rw [SquareMatrix.Multiplication.matrixVector_apply, sumFin_product]
  have rows :
      sumFin (fun column : Fin n => sumFin (fun entry : Fin d =>
        eventBlockCompanion n d coefficients (Fin.mkDivMod i j) (Fin.mkDivMod column entry) *
          eventBlockPowers n d spectral parameter (Fin.mkDivMod column entry))) =
      sumFin (fun column : Fin n => if column = target then spectral ^ target.val * parameter ^ j.val else 0) := by
    apply sumFin_congr
    intro column
    by_cases same : column = target
    · subst column
      rw [ite_eq_left rfl]
      calc
        _ = sumFin (fun entry : Fin d =>
            if entry = j then spectral ^ target.val * parameter ^ entry.val else 0) := by
          apply sumFin_congr
          intro entry
          rw [eventBlockCompanion_apply, ite_eq_left next, eventBlockPowers_apply]
          have selected : target.val = i.val + 1 := rfl
          by_cases equal : entry = j
          · subst entry
            rw [ite_eq_left ⟨selected, rfl⟩, ite_eq_left rfl, one_mul]
          · have different : j ≠ entry := fun equality => equal equality.symm
            rw [ite_eq_right (fun both => different both.2), ite_eq_right equal, zero_mul]
        _ = _ := sumFin_ite_eq j _
    · rw [ite_eq_right same]
      calc
        _ = sumFin (fun _ : Fin d => (0 : Canonical)) := by
          apply sumFin_congr
          intro entry
          rw [eventBlockCompanion_apply, ite_eq_left next, eventBlockPowers_apply]
          have different : column.val ≠ i.val + 1 := by
            intro equal
            apply same
            apply Fin.ext
            exact equal
          rw [ite_eq_right (fun both => different both.1), zero_mul]
        _ = 0 := sumFin_zero
  rw [rows, sumFin_ite_eq, eventBlockPowers_apply]
  change spectral ^ (i.val + 1) * parameter ^ j.val = spectral * (spectral ^ i.val * parameter ^ j.val)
  rw [pow_succ]
  ring1

/-- The terminal block reads the original coefficient matrices against the parameter power vector.

The identity retains every finite spectral and parameter index and holds at
arbitrary sample values, including nonroots. -/
theorem eventBlockCompanion_terminal {n d : Nat} (coefficients : List (SquareMatrix Canonical d))
    (spectral parameter : Canonical) (i : Fin n) (j : Fin d) (last : ¬ i.val + 1 < n) :
    SquareMatrix.Multiplication.matrixVector (eventBlockCompanion n d coefficients)
      (eventBlockPowers n d spectral parameter) (Fin.mkDivMod i j) =
        -sumFin (fun column : Fin n => spectral ^ column.val *
          SquareMatrix.Multiplication.matrixVector
            (Purelib.Data.List.getD coefficients column.val Arithmetic.zero)
            (vectorOfFn fun entry => parameter ^ entry.val) j) := by
  rw [SquareMatrix.Multiplication.matrixVector_apply, sumFin_product, ← sumFin_neg]
  apply sumFin_congr
  intro column
  rw [SquareMatrix.Multiplication.matrixVector_apply, ← sumFin_mul_left, ← sumFin_neg]
  apply sumFin_congr
  intro entry
  rw [eventBlockCompanion_apply, ite_eq_right last, eventBlockPowers_apply, vectorOfFn_apply]
  ring1

/-- A positive spectral dimension and positive parameter degree supply a unit power coordinate. -/
theorem eventBlockPowers_first {n d : Nat} (spectral parameter : Canonical) (spectralPositive : 0 < n)
    (parameterPositive : 0 < d) :
    eventBlockPowers n d spectral parameter (Fin.mkDivMod ⟨0, spectralPositive⟩ ⟨0, parameterPositive⟩) = 1 := by
  rw [eventBlockPowers_apply, pow_zero, pow_zero, one_mul]

set_option genInjectivity false in
/-- Defining equations for the companion, coefficient matrices, and block companion of an event candidate source. -/
structure EventCandidateMatrixLaws {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (input : FTA.Positive.Input.PositiveInput q)
    (event : CertifiedName track) (companion : Companion q)
    (coefficients : List (SquareMatrix Canonical q.natDegree))
    (matrix : SquareMatrix Canonical (n * q.natDegree)) : Prop where
  /-- The event is the same retained original root. -/
  event_eq : event = root
  /-- The companion uses the original positive-degree certificate. -/
  companion_eq : companion = Companion.ofPositive q input.degreePositive
  /-- Every coefficient matrix comes from the same retained characteristic and companion. -/
  coefficients_eq : coefficients = companionCoefficients view companion
  /-- The block matrix uses exactly those original coefficient matrices. -/
  matrix_eq : matrix = eventBlockCompanion n q.natDegree coefficients

set_option genInjectivity false in
/-- Defining equations for the pencil, isolation, and factor-root caches of an event candidate source. -/
structure EventCandidatePencilLaws {m : Nat} (matrix : SquareMatrix Canonical m)
    (pencil : Pencil.Certificate matrix) (isolation : FTA.Multiplicity.Basic.BoxResult pencil.polynomial)
    (roots : FactorRootCaches (resultFactors isolation)) : Prop where
  /-- The pencil is computed from the same retained block matrix. -/
  pencil_eq : pencil = Pencil.prepare matrix
  /-- Isolation uses exactly the same cached pencil scalar. -/
  isolation_eq : isolation = FTA.Multiplicity.Build.isolateByBoxes pencil.polynomial
  /-- Root caches use exactly the factor list returned by this isolation. -/
  roots_eq : roots = FactorRootCaches.build (resultFactors isolation)

set_option genInjectivity false in
/-- A retained pencil and its original isolation attempt for one algebraic parameter event.

The computed pencil scalar may contain extraneous roots, including roots associated with
other roots of the parameter polynomial. No fibre multiplicity or completeness is asserted. -/
structure EventCandidateSource {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (input : FTA.Positive.Input.PositiveInput q) where
  /-- The original event root owner. -/
  event : CertifiedName track
  /-- The actual companion of the original event polynomial. -/
  companion : Companion q
  /-- The original characteristic tail evaluated at that companion. -/
  coefficients : List (SquareMatrix Canonical q.natDegree)
  /-- The block companion built from those retained coefficient matrices. -/
  matrix : SquareMatrix Canonical (n * q.natDegree)
  /-- The actual checked or fallback pencil certificate on that matrix. -/
  pencil : Pencil.Certificate matrix
  /-- The actual isolation result for the pencil's own scalar polynomial. -/
  isolation : FTA.Multiplicity.Basic.BoxResult pencil.polynomial
  /-- The original root caches for every returned candidate factor. -/
  roots : FactorRootCaches (resultFactors isolation)
  /-- Defining equations for the event, companion, coefficients, and block companion matrix. -/
  matrixLaws : EventCandidateMatrixLaws root view input event companion coefficients matrix
  /-- Defining equations for the pencil, isolation, and factor-root caches. -/
  pencilLaws : EventCandidatePencilLaws matrix pencil isolation roots

constructive_injectivity EventCandidateSource

/-- Compute one candidate source from the original event, characteristic and factor input. -/
def prepareEventCandidateSource {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (input : FTA.Positive.Input.PositiveInput q) :
    EventCandidateSource root view input :=
  let companion := Companion.ofPositive q input.degreePositive
  let coefficients := companionCoefficients view companion
  let matrix := eventBlockCompanion n q.natDegree coefficients
  let pencil := Pencil.prepare matrix
  let isolation := FTA.Multiplicity.Build.isolateByBoxes pencil.polynomial
  let roots := FactorRootCaches.build (resultFactors isolation)
  ⟨root, companion, coefficients, matrix, pencil, isolation, roots, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- Enumerate the original factor and degree indices of the same candidate isolation. -/
def EventCandidateSource.indices {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) : List (ResultIndex source.isolation) :=
  resultIndices source.isolation

private theorem resultIndex_mem {polynomial : GaussianPolynomial} :
    (result : FTA.Multiplicity.Basic.BoxResult polynomial) →
    (index : ResultIndex result) → index ∈ resultIndices result
  | .zero _, index => nomatch index
  | .constant _ _, index => nomatch index
  | .positive _ _ _ _, index => RootIndex.mem_enumerate index

/-- Every original index of the retained candidate isolation appears in its ordered enumeration. -/
theorem EventCandidateSource.mem_indices {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation) :
    index ∈ source.indices := resultIndex_mem source.isolation index

/-- The candidate polynomial is the nonzero scalar from this same retained pencil. -/
theorem EventCandidateSource.polynomial_nonzero {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) : source.pencil.polynomial.isZero = false :=
  source.pencil.nonzero

/-- A unit-coordinate eigenvector of the retained block matrix zeros its actual candidate scalar.

This is the pencil's own kernel implication. Constructing such a vector from an
algebraic event and a characteristic-fibre root is a separate coverage obligation. -/
theorem EventCandidateSource.eigenvalue_zero {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (value : Canonical)
    (vector : Purelib.Data.Vector Canonical (n * q.natDegree)) (index : Fin (n * q.natDegree))
    (unit : vector index = 1)
    (eigenvector : ∀ row, SquareMatrix.Multiplication.matrixVector source.matrix vector row = value * vector row) :
    source.pencil.polynomial.eval value = 0 :=
  source.pencil.eigenvalue_zero value vector index unit eigenvector

/-- At an exact parameter root, the terminal block acts through the original characteristic tail.

The spectral argument is arbitrary. This finite scalar identity is one step
toward a residual estimate for coherent algebraic parameter readings. -/
theorem EventCandidateSource.terminal_action {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (spectral parameter : Canonical)
    (parameterRoot : q.eval parameter = 0)
    (i : Fin n) (j : Fin q.natDegree) (last : ¬ i.val + 1 < n) :
    SquareMatrix.Multiplication.matrixVector source.matrix
      (eventBlockPowers n q.natDegree spectral parameter) (Fin.mkDivMod i j) =
        -sumFin (fun column : Fin n => spectral ^ column.val *
          (Purelib.Data.List.getD view.table.coeffs.tail.reverse column.val 0).eval parameter * parameter ^ j.val) := by
  rw [source.matrixLaws.matrix_eq, eventBlockCompanion_terminal _ _ _ _ _ last, source.matrixLaws.coefficients_eq]
  apply congrArg Neg.neg
  apply sumFin_congr
  intro column
  rw [companionCoefficients_getD]
  have powers : (vectorOfFn fun entry : Fin q.natDegree => parameter ^ entry.val) =
      source.companion.powers parameter := by
    apply vector_ext
    intro index
    rw [vectorOfFn_apply, Companion.powers_apply]
  rw [powers, companionCoefficient_action source.companion _ parameter parameterRoot j, Companion.powers_apply]
  ring1

/-- The retained monic characteristic value is its leading power plus its original tail sum.

Both the parameter and spectral arguments are arbitrary Gaussian values. The
coefficient occurrences are those used in the retained block companion. -/
theorem normalized_characteristic_power_sum {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    (view : NormalizedCache cache) (spectral parameter : Canonical) :
    Bivariate.Basic.eval view.table spectral parameter = spectral ^ n +
      sumFin (fun index : Fin n =>
        (Purelib.Data.List.getD view.table.coeffs.tail.reverse index.val 0).eval parameter * spectral ^ index.val) := by
  obtain ⟨head, tail, shape, length, monic⟩ := characteristic_outer_monic piece.entries
  have tableShape : view.table.coeffs = head :: tail := by
    rw [view.table_eq, cache.table_eq, shape]
  have lower := Basic.DensePolynomial.evalCoeffs_reverse_sum spectral
    (tail.reverse.map fun coefficient => coefficient.eval parameter)
  rw [← Purelib.Data.List.Reverse.map_reverse, Purelib.Data.List.Reverse.reverse_reverse] at lower
  have lower' : Basic.DensePolynomial.evalCoeffs spectral (tail.map fun coefficient => coefficient.eval parameter) =
      sumFin (fun index : Fin n =>
        (Purelib.Data.List.getD tail.reverse index.val 0).eval parameter * spectral ^ index.val) := by
    rw [lower]
    apply sumFin_congr_size
      ((Purelib.Data.List.Map.length_map _ _).trans (Purelib.Data.List.Reverse.length_reverse tail) |>.trans length)
    intro first second same
    have entry := Purelib.Data.List.getD_map
      (fun coefficient : Basic.CoefficientPolynomial Canonical => coefficient.eval parameter)
      tail.reverse first.val 0
    rw [Basic.DensePolynomial.eval_zero] at entry
    rw [entry, same]
  rw [← Bivariate.Specialization.eval_atInner]
  change Basic.DensePolynomial.evalCoeffs spectral
    (view.table.coeffs.map fun coefficient => coefficient.eval parameter) = _
  rw [tableShape]
  change Basic.DensePolynomial.evalCoeffs spectral
    (head.eval parameter :: tail.map (fun coefficient => coefficient.eval parameter)) = _
  rw [Basic.DensePolynomial.evalCoeffs_cons_expansion, Purelib.Data.List.Map.length_map, length,
    monic parameter, one_mul, lower']
  rfl

/-- The discrepancy between one retained coefficient matrix action and its scalar parameter reading. -/
def EventCandidateSource.coefficientResidual {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (parameter : Canonical)
    (column : Fin n) (row : Fin q.natDegree) : Canonical :=
  SquareMatrix.Multiplication.matrixVector
    (Purelib.Data.List.getD source.coefficients column.val Arithmetic.zero)
    (vectorOfFn fun entry => parameter ^ entry.val) row -
      (Purelib.Data.List.getD view.table.coeffs.tail.reverse column.val 0).eval parameter * parameter ^ row.val

/-- The finite Horner cofactor for one original characteristic coefficient occurrence. -/
def EventCandidateSource.coefficientError {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (parameter : Canonical)
    (column : Fin n) (row : Fin q.natDegree) : Canonical :=
  companionCoefficientError source.companion.matrix
    (vectorOfFn fun index => if index.val + 1 = q.natDegree then source.companion.leadingInverse else 0)
    parameter (Purelib.Data.List.getD view.table.coeffs.tail.reverse column.val 0).coeffs row

/-- Read the same retained coefficient occurrence through its finite companion Horner error. -/
theorem EventCandidateSource.coefficientError_eq {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (parameter : Canonical)
    (column : Fin n) (row : Fin q.natDegree) :
    source.coefficientError parameter column row = companionCoefficientError source.companion.matrix
      (vectorOfFn fun index => if index.val + 1 = q.natDegree then source.companion.leadingInverse else 0)
      parameter (Purelib.Data.List.getD view.table.coeffs.tail.reverse column.val 0).coeffs row := by
  unfold EventCandidateSource.coefficientError
  rfl

/-- Each retained coefficient discrepancy is the original parameter-polynomial value times its computed cofactor. -/
theorem EventCandidateSource.coefficientResidual_factor {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (parameter : Canonical)
    (column : Fin n) (row : Fin q.natDegree) :
    source.coefficientResidual parameter column row =
      q.eval parameter * source.coefficientError parameter column row := by
  unfold EventCandidateSource.coefficientResidual EventCandidateSource.coefficientError
  rw [source.matrixLaws.coefficients_eq, companionCoefficients_getD]
  have powers : (vectorOfFn fun entry : Fin q.natDegree => parameter ^ entry.val) =
      source.companion.powers parameter := by
    apply vector_ext
    intro index
    rw [vectorOfFn_apply, Companion.powers_apply]
  rw [powers, ← Companion.powers_apply]
  exact companionCoefficient_residual source.companion _ parameter row

/-- An exact parameter root makes every original coefficient-action discrepancy vanish. -/
theorem EventCandidateSource.coefficientResidual_eq_zero {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (parameter : Canonical) (parameterRoot : q.eval parameter = 0)
    (column : Fin n) (row : Fin q.natDegree) : source.coefficientResidual parameter column row = 0 := by
  unfold EventCandidateSource.coefficientResidual
  rw [source.matrixLaws.coefficients_eq, companionCoefficients_getD]
  have powers : (vectorOfFn fun entry : Fin q.natDegree => parameter ^ entry.val) =
      source.companion.powers parameter := by
    apply vector_ext
    intro index
    rw [vectorOfFn_apply, Companion.powers_apply]
  rw [powers, companionCoefficient_action source.companion _ parameter parameterRoot row, Companion.powers_apply,
    sub_self]

/-- The terminal pencil residual separates the original characteristic value from coefficient-action discrepancies.

This is an exact identity at arbitrary Gaussian samples, including points that
are not roots of the parameter or characteristic polynomials. -/
theorem EventCandidateSource.terminal_residual {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (spectral parameter : Canonical)
    (i : Fin n) (j : Fin q.natDegree) (last : ¬ i.val + 1 < n) :
    spectral * eventBlockPowers n q.natDegree spectral parameter (Fin.mkDivMod i j) -
        SquareMatrix.Multiplication.matrixVector source.matrix
          (eventBlockPowers n q.natDegree spectral parameter) (Fin.mkDivMod i j) =
      Bivariate.Basic.eval view.table spectral parameter * parameter ^ j.val +
        sumFin (fun column : Fin n => spectral ^ column.val * source.coefficientResidual parameter column j) := by
  have lastEq : i.val + 1 = n :=
    Nat.le_antisymm (Nat.succ_le_of_lt i.isLt) (Nat.le_of_not_gt last)
  rw [source.matrixLaws.matrix_eq, eventBlockCompanion_terminal _ _ _ _ _ last, eventBlockPowers_apply,
    normalized_characteristic_power_sum, add_mul, ← sumFin_mul_right]
  have difference : sumFin (fun column : Fin n => spectral ^ column.val *
      source.coefficientResidual parameter column j) =
      sumFin (fun column : Fin n => spectral ^ column.val *
        SquareMatrix.Multiplication.matrixVector
          (Purelib.Data.List.getD source.coefficients column.val Arithmetic.zero)
          (vectorOfFn fun entry => parameter ^ entry.val) j) -
      sumFin (fun column : Fin n =>
        ((Purelib.Data.List.getD view.table.coeffs.tail.reverse column.val 0).eval parameter *
          spectral ^ column.val) * parameter ^ j.val) := by
    rw [← sumFin_sub]
    apply sumFin_congr
    intro column
    unfold EventCandidateSource.coefficientResidual
    ring1
  rw [difference]
  have power : spectral * spectral ^ i.val = spectral ^ n := by
    calc
      _ = spectral ^ (i.val + 1) := by rw [pow_succ]; ring1
      _ = spectral ^ n := congrArg (spectral ^ ·) lastEq
  rw [← power]
  ring1

/-- The terminal residual is a sum of the original characteristic and parameter-polynomial errors.

The second coefficient is computed from the original finite companion Horner
scans and remains meaningful at arbitrary Gaussian sample values. -/
theorem EventCandidateSource.terminal_residual_factored {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (spectral parameter : Canonical)
    (i : Fin n) (j : Fin q.natDegree) (last : ¬ i.val + 1 < n) :
    spectral * eventBlockPowers n q.natDegree spectral parameter (Fin.mkDivMod i j) -
        SquareMatrix.Multiplication.matrixVector source.matrix
          (eventBlockPowers n q.natDegree spectral parameter) (Fin.mkDivMod i j) =
      Bivariate.Basic.eval view.table spectral parameter * parameter ^ j.val + q.eval parameter *
        sumFin (fun column : Fin n => spectral ^ column.val * source.coefficientError parameter column j) := by
  rw [source.terminal_residual spectral parameter i j last, ← sumFin_mul_left]
  apply congrArg (fun value => Bivariate.Basic.eval view.table spectral parameter * parameter ^ j.val + value)
  apply sumFin_congr
  intro column
  rw [source.coefficientResidual_factor]
  ring1

/-- The block pencil residual expressed through the original characteristic and coefficient actions. -/
def EventCandidateSource.blockResidual {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (spectral parameter : Canonical) :
    Purelib.Data.Vector Canonical (n * q.natDegree) :=
  vectorOfFn fun row =>
    let i := divNat row
    let j := modNat row
    if i.val + 1 < n then 0 else
      Bivariate.Basic.eval view.table spectral parameter * parameter ^ j.val +
        sumFin (fun column : Fin n => spectral ^ column.val * source.coefficientResidual parameter column j)

/-- Each computed block residual is the original pencil action error at the same row.

Nonterminal rows vanish. The terminal row retains the characteristic reading
and every coefficient-action discrepancy without assuming either root equation. -/
theorem EventCandidateSource.blockResidual_apply {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (spectral parameter : Canonical)
    (row : Fin (n * q.natDegree)) :
    source.blockResidual spectral parameter row =
      spectral * eventBlockPowers n q.natDegree spectral parameter row -
        SquareMatrix.Multiplication.matrixVector source.matrix (eventBlockPowers n q.natDegree spectral parameter)
          row := by
  let i := divNat row
  let j := modNat row
  have rowEq : Fin.mkDivMod i j = row := mkDivMod_divNat_modNat row
  rw [← rowEq]
  unfold EventCandidateSource.blockResidual
  rw [vectorOfFn_apply, divNat_mkDivMod, modNat_mkDivMod]
  by_cases next : i.val + 1 < n
  · rw [ite_eq_left next, source.matrixLaws.matrix_eq, eventBlockCompanion_shift _ _ _ _ _ next, sub_self]
  · rw [ite_eq_right next]
    exact (source.terminal_residual spectral parameter i j next).symm

/-- The retained pencil scalar is the original inverse action on the explicit block residual.

The unit power coordinate and the evaluated inverse come from the same source.
No characteristic-root or parameter-root equation is assumed. -/
theorem EventCandidateSource.polynomial_residual {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (spectral parameter : Canonical) (positive : 0 < n) :
    source.pencil.polynomial.eval spectral =
      SquareMatrix.Multiplication.matrixVector
        (Evaluation.evalMatrix spectral source.pencil.data.inverse) (source.blockResidual spectral parameter)
        (Fin.mkDivMod ⟨0, positive⟩ ⟨0, input.degreePositive⟩) := by
  let index := Fin.mkDivMod ⟨0, positive⟩ ⟨0, input.degreePositive⟩
  have scalar := source.pencil.residual_component spectral (eventBlockPowers n q.natDegree spectral parameter) index
  rw [eventBlockPowers_first spectral parameter positive input.degreePositive, mul_one] at scalar
  have residual :
      (vectorOfFn fun row => spectral * eventBlockPowers n q.natDegree spectral parameter row -
        SquareMatrix.Multiplication.matrixVector source.matrix (eventBlockPowers n q.natDegree spectral parameter)
          row) = source.blockResidual spectral parameter := by
    apply vector_ext
    intro row
    rw [vectorOfFn_apply, source.blockResidual_apply]
  exact scalar.trans (congrArg (fun value => SquareMatrix.Multiplication.matrixVector
    (Evaluation.evalMatrix spectral source.pencil.data.inverse) value index) residual)

/-- The block residual represented by the two original polynomial errors and finite Horner cofactors. -/
def EventCandidateSource.factoredBlockResidual {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (spectral parameter : Canonical) :
    Purelib.Data.Vector Canonical (n * q.natDegree) :=
  vectorOfFn fun row =>
    let i := divNat row
    let j := modNat row
    if i.val + 1 < n then 0 else
      Bivariate.Basic.eval view.table spectral parameter * parameter ^ j.val + q.eval parameter *
        sumFin (fun column : Fin n => spectral ^ column.val * source.coefficientError parameter column j)

/-- The two-error residual is exactly the same retained pencil action error. -/
theorem EventCandidateSource.factoredBlockResidual_apply {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (spectral parameter : Canonical)
    (row : Fin (n * q.natDegree)) :
    source.factoredBlockResidual spectral parameter row = source.blockResidual spectral parameter row := by
  let i := divNat row
  let j := modNat row
  have rowEq : Fin.mkDivMod i j = row := mkDivMod_divNat_modNat row
  rw [← rowEq, source.blockResidual_apply]
  unfold EventCandidateSource.factoredBlockResidual
  rw [vectorOfFn_apply, divNat_mkDivMod, modNat_mkDivMod]
  by_cases next : i.val + 1 < n
  · rw [ite_eq_left next, source.matrixLaws.matrix_eq, eventBlockCompanion_shift _ _ _ _ _ next, sub_self]
  · rw [ite_eq_right next]
    exact (source.terminal_residual_factored spectral parameter i j next).symm

/-- The retained pencil scalar is the original inverse action on the two-polynomial residual.

The source and characteristic errors and all finite Horner cofactors are
explicit, with the same retained pencil and positive-dimensional unit index. -/
theorem EventCandidateSource.polynomial_residual_factored {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (spectral parameter : Canonical) (positive : 0 < n) :
    source.pencil.polynomial.eval spectral =
      SquareMatrix.Multiplication.matrixVector
        (Evaluation.evalMatrix spectral source.pencil.data.inverse) (source.factoredBlockResidual spectral parameter)
        (Fin.mkDivMod ⟨0, positive⟩ ⟨0, input.degreePositive⟩) := by
  have same : source.blockResidual spectral parameter = source.factoredBlockResidual spectral parameter := by
    apply vector_ext
    intro row
    exact (source.factoredBlockResidual_apply spectral parameter row).symm
  rw [source.polynomial_residual spectral parameter positive, same]

end Purelib.LinearAlgebra.SpectralFlow.Clusters
