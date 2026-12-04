module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Coherent
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.RootLocation
public import Purelib.LinearAlgebra.Matrix.Determinant.Coherent
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
public import Purelib.Polynomial.Dense.Bivariate.Specialization.Affine
public import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-! Coherent parameter readings of the actual characteristic coefficient table. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Roots.Certificate (ExactRoot)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Determinant
open Purelib.Polynomial.Approximation.Evaluation
open Purelib.Polynomial.Approximation.CoherentEvaluation

set_option genInjectivity false in
/-- A cached actual characteristic table, retaining its original matrix entries. -/
structure CoefficientCache {n : Nat} (piece : RawPiece n) where
  /-- The actual retained bivariate coefficient table. -/
  table : Bivariate.Basic.DenseBivariate Canonical
  /-- The table is the original matrix's characteristic determinant. -/
  table_eq : table = polynomial piece.entries

constructive_injectivity CoefficientCache

/-- Compute the characteristic table once for subsequent indexed readings. -/
@[expose] def prepareCoefficients {n : Nat} (piece : RawPiece n) : CoefficientCache piece :=
  ⟨polynomial piece.entries, rfl⟩

/-- Evaluate one retained spectral coefficient at the supplied coherent parameter. -/
def coherentCoefficient {n : Nat} {piece : RawPiece n} (cache : CoefficientCache piece)
    (parameter : CoherentNamed) (index : Fin cache.table.coeffs.length) : CoherentNamed :=
  Horner.polynomialEval (cache.table.coeffs.get index) parameter

/-- The same outer index in the retained rationally specialized coefficient table. -/
def specializationIndex {n : Nat} {piece : RawPiece n} (cache : CoefficientCache piece) (t : Rational)
    (index : Fin cache.table.coeffs.length) :
    Fin (Bivariate.Specialization.atInner (⟨t, 0⟩ : Canonical) cache.table).coeffs.length :=
  ⟨index.val, by
    change index.val < (cache.table.coeffs.map (fun c => c.eval (⟨t, 0⟩ : Canonical))).length
    rw [Purelib.Data.List.Map.length_map]
    exact index.isLt⟩

/-- Rational specialization reads the same cached coefficient at the same outer index. -/
theorem specializationIndex_readback {n : Nat} {piece : RawPiece n} (cache : CoefficientCache piece)
    (t : Rational) (index : Fin cache.table.coeffs.length) :
    (Bivariate.Specialization.atInner (⟨t, 0⟩ : Canonical) cache.table).coeffs.get
      (@specializationIndex n piece cache t index) =
      (cache.table.coeffs.get index).eval (⟨t, 0⟩ : Canonical) := by
  have mappedBound : index.val < (cache.table.coeffs.map (fun c => c.eval (⟨t, 0⟩ : Canonical))).length := by
    rw [Purelib.Data.List.Map.length_map]
    exact index.isLt
  change (cache.table.coeffs.map (fun c => c.eval (⟨t, 0⟩ : Canonical)))[index.val]'mappedBound = _
  exact Purelib.Data.List.Map.getElem_map (fun c => c.eval (⟨t, 0⟩ : Canonical)) cache.table.coeffs
    index.val index.isLt mappedBound

/-- Specialization of the cached table is the original characteristic specialization. -/
theorem specialization_eq_original {n : Nat} {piece : RawPiece n} (cache : CoefficientCache piece) (t : Rational) :
    Bivariate.Specialization.atInner (⟨t, 0⟩ : Canonical) cache.table =
      Bivariate.Specialization.atInner (⟨t, 0⟩ : Canonical) (polynomial piece.entries) :=
  congrArg (fun table : Bivariate.Basic.DenseBivariate Canonical =>
    Bivariate.Specialization.atInner (⟨t, 0⟩ : Canonical) table) cache.table_eq

/-- At an exact rational parameter the coherent reading agrees with actual specialization. -/
def coherentCoefficient_exact {n : Nat} {piece : RawPiece n} (cache : CoefficientCache piece)
    (t : Rational)
    (index : Fin cache.table.coeffs.length) :
    Equivalence.NamedEquivalent
      (coherentCoefficient cache (CoherentNamed.Coherence.exact (⟨t, 0⟩ : Canonical)) index).name
      (Name.Basic.Named.exact ((Bivariate.Specialization.atInner (⟨t, 0⟩ : Canonical) cache.table).coeffs.get
        (@specializationIndex n piece cache t index))) := by
  rw [@specializationIndex_readback n piece cache t index]
  exact Horner.polynomialEval_exact (cache.table.coeffs.get index) (⟨t, 0⟩ : Canonical)

/-- Equivalent parameter channels give equivalent readings of the same cached characteristic coefficient. -/
def coherentCoefficient_respects {n : Nat} {piece : RawPiece n} (cache : CoefficientCache piece)
    (left right : CoherentNamed) (equivalent : Equivalence.NamedEquivalent left.name right.name)
    (index : Fin cache.table.coeffs.length) :
    Equivalence.NamedEquivalent (coherentCoefficient cache left index).name
      (coherentCoefficient cache right index).name :=
  Horner.horner_respects left right (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    equivalent (Equivalence.NamedEquivalent.refl _) (cache.table.coeffs.get index).coeffs

set_option genInjectivity false in
/-- A cached parameter polynomial at one displayed spectral coordinate.

The polynomial is the affine restriction of the same retained characteristic
table, with the spectral coordinate fixed and the parameter left unchanged. -/
structure SpectralSlice {n : Nat} {piece : RawPiece n} (cache : CoefficientCache piece) (z : Canonical) where
  /-- The computed restriction of the cached actual characteristic table. -/
  coefficients : Basic.CoefficientPolynomial Canonical
  /-- The restriction uses the original cache and the displayed spectral coordinate. -/
  coefficients_eq : coefficients = Bivariate.Specialization.Affine.composeLine cache.table z 0 0 1

constructive_injectivity SpectralSlice

/-- Compute the fixed-spectral-coordinate restriction once from the original cache. -/
@[expose] def prepareSpectralSlice {n : Nat} {piece : RawPiece n} (cache : CoefficientCache piece)
    (z : Canonical) : SpectralSlice cache z :=
  ⟨Bivariate.Specialization.Affine.composeLine cache.table z 0 0 1, rfl⟩

/-- Evaluate the retained spectral slice at a coherent parameter. -/
def SpectralSlice.coherent {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece} {z : Canonical}
    (slice : SpectralSlice cache z) (parameter : CoherentNamed) : CoherentNamed :=
  Horner.polynomialEval slice.coefficients parameter

/-- Evaluation of the retained slice at any Gaussian parameter reads the original pencil determinant.

This is an identity at the actual parameter sample, including non-real samples;
it uses the retained characteristic table and the original matrix entries. -/
theorem SpectralSlice.eval_eq_pencil {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {z : Canonical} (slice : SpectralSlice cache z) (parameter : Canonical) :
    slice.coefficients.eval parameter =
      Laplace.scalarDeterminant n
        (SquareMatrix.matrixOfFn fun row column =>
          (if row = column then z else 0) - (piece.entries row column).eval parameter) := by
  rw [slice.coefficients_eq, Bivariate.Specialization.Affine.eval_composeLine]
  have outer : z + parameter * 0 = z := by rw [mul_zero, add_zero]
  have inner : (0 : Canonical) + parameter * 1 = parameter := by rw [mul_one, zero_add]
  rw [outer, inner, cache.table_eq, eval_polynomial]

/-- Each geometric slice sample is the determinant of the original pencil at the same input sample. -/
theorem SpectralSlice.sample_eq_pencil {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {z : Canonical} (slice : SpectralSlice cache z) (source : Geometric.GeometricApproximation)
    (index : Nat) :
    (evaluate slice.coefficients source).sample index =
      Laplace.scalarDeterminant n
        (SquareMatrix.matrixOfFn fun row column =>
          (if row = column then z else 0) - (piece.entries row column).eval (source.sample index)) := by
  rw [evaluate_sample]
  exact slice.eval_eq_pencil (source.sample index)

/-- The coherent slice and its same-source geometric evaluation have operationally equivalent readings. -/
def SpectralSlice.coherent_agrees {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {z : Canonical} (slice : SpectralSlice cache z) (parameter : CoherentNamed)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) :
    Equivalence.NamedEquivalent (slice.coherent parameter).name
      (evaluate slice.coefficients source).toApproximation.toNamed :=
  evaluate_agrees slice.coefficients parameter source agreement

/-- Read one original pencil entry through its coherent channel and the retained parameter samples. -/
@[expose] def pencilEntry {n : Nat} (piece : RawPiece n) (z : Canonical) (parameter : CoherentNamed)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed)
    (row column : Fin n) : Coherent.Reading :=
  let entry : Coherent.Reading :=
    ⟨piece.coherentEntry parameter row column,
      evaluate (piece.entries row column) source,
      evaluate_agrees
        (piece.entries row column) parameter source agreement⟩
  (Coherent.Reading.exact (if row = column then z else 0)).add entry.neg

/-- Compute the coherent Laplace determinant of the original pencil entry channels. -/
def pencilDeterminant {n : Nat} (piece : RawPiece n) (z : Canonical) (parameter : CoherentNamed)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) :
    Coherent.Reading :=
  Coherent.determinant n (pencilEntry piece z parameter source agreement)

/-- Each determinant-program sample is the original pencil determinant at the same parameter sample. -/
theorem pencilDeterminant_sample {n : Nat} (piece : RawPiece n) (z : Canonical) (parameter : CoherentNamed)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) (index : Nat) :
    (pencilDeterminant piece z parameter source agreement).source.sample index =
      Laplace.scalarDeterminant n
        (SquareMatrix.matrixOfFn fun row column =>
          (if row = column then z else 0) - (piece.entries row column).eval (source.sample index)) := by
  rw [pencilDeterminant, Coherent.determinant_sample]
  apply Laplace.scalarDeterminant_congr
  intro row column
  rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply]
  change ((Geometric.GeometricApproximation.exact (if row = column then z else 0)).add
    (evaluate (piece.entries row column) source).neg).sample index = _
  rw [Geometric.GeometricApproximation.add_sample, Geometric.GeometricApproximation.exact_sample,
    Geometric.GeometricApproximation.neg_sample, evaluate_sample]
  rfl

/-- Compare the cached slice with the determinant computed from the original coherent pencil entries.

Both constructions consume the same geometric parameter source. The
operational comparisons retain their actual finite refinement payments. -/
def SpectralSlice.pencil_agrees {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {z : Canonical} (slice : SpectralSlice cache z) (parameter : CoherentNamed)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent parameter.name source.toApproximation.toNamed) :
    Equivalence.NamedEquivalent (slice.coherent parameter).name
      (pencilDeterminant piece z parameter source agreement).channel.name :=
  (slice.coherent_agrees parameter source agreement).trans
    (((Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (evaluate slice.coefficients source).toApproximation
      (pencilDeterminant piece z parameter source agreement).source.toApproximation
      (fun index => (slice.sample_eq_pencil source index).trans
        (pencilDeterminant_sample piece z parameter source agreement index).symm)).toNamed).trans
          (pencilDeterminant piece z parameter source agreement).agreement.symm)

/-- Compare the slice and original pencil at the same retained root-path incidence. -/
def SpectralSlice.pencil_agrees_at {n : Nat} {pieces : List (RawPiece n)}
    {polynomial : GaussianPolynomial}
    {ambient : Box}
    {track : WindingOneTrack polynomial ambient}
    {root : CertifiedName track}
    (location : Matrix.Hermitian.Path.RootLocation pieces root)
    {cache : CoefficientCache location.piece} {z : Canonical} (slice : SpectralSlice cache z) :
    Equivalence.NamedEquivalent (slice.coherent root.value).name
      (pencilDeterminant location.piece z root.value location.source location.agreement).channel.name :=
  slice.pencil_agrees root.value location.source location.agreement

/-- Rational evaluation of the retained slice is the original matrix pencil's determinant. -/
theorem SpectralSlice.eval_eq_determinant {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {z : Canonical} (slice : SpectralSlice cache z) (t : Rational) :
    slice.coefficients.eval ⟨t, 0⟩ =
      Laplace.scalarDeterminant n
        (SquareMatrix.matrixOfFn fun row column =>
          (if row = column then z else 0) - piece.eval t row column) := by
  rw [slice.coefficients_eq, Bivariate.Specialization.Affine.eval_composeLine]
  have outer : z + (⟨t, 0⟩ : Canonical) * 0 = z := by rw [mul_zero, add_zero]
  have inner : (0 : Canonical) + (⟨t, 0⟩ : Canonical) * 1 = ⟨t, 0⟩ := by rw [mul_one, zero_add]
  rw [outer, inner, cache.table_eq, eval_polynomial]
  apply Laplace.scalarDeterminant_congr
  intro row column
  rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply,
    Matrix.Hermitian.Path.RawPiece.eval, Evaluation.evalMatrix_apply]

/-- At an exact rational parameter the same coherent slice reads the original determinant. -/
def SpectralSlice.coherent_exact {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {z : Canonical} (slice : SpectralSlice cache z) (t : Rational) :
    Equivalence.NamedEquivalent (slice.coherent (CoherentNamed.Coherence.exact ⟨t, 0⟩)).name
      (Name.Basic.Named.exact (Laplace.scalarDeterminant n
        (SquareMatrix.matrixOfFn fun row column =>
          (if row = column then z else 0) - piece.eval t row column))) := by
  rw [← slice.eval_eq_determinant t]
  exact Horner.polynomialEval_exact slice.coefficients ⟨t, 0⟩

/-- Compare the actual characteristic readings on both sides of a checked exact-root join.

Both determinant programs use the original incident pieces and the same
retained root. Their exact readings agree by the chain's entrywise join law. -/
def ExactRootJoin.spectral_agrees {n : Nat} {polynomial : GaussianPolynomial}
    {root : ExactRoot polynomial}
    {pieces : List (RawPiece n)} {chain : Matrix.Hermitian.Path.Chain pieces}
    (location : Matrix.Hermitian.Path.ExactRootJoin root chain) (z : Canonical) :
    let left := pieces.get location.leftIndex
    let right := pieces.get location.rightIndex
    let leftSlice := prepareSpectralSlice (prepareCoefficients left) z
    let rightSlice := prepareSpectralSlice (prepareCoefficients right) z
    Equivalence.NamedEquivalent
      (leftSlice.coherent (CoherentNamed.Coherence.exact root.point)).name
      (rightSlice.coherent (CoherentNamed.Coherence.exact root.point)).name := by
  dsimp only
  let left := pieces.get location.leftIndex
  let right := pieces.get location.rightIndex
  have coordinate : left.stop = right.start := location.join.1
  have determinants :
      Laplace.scalarDeterminant n (SquareMatrix.matrixOfFn fun row column =>
        (if row = column then z else 0) - left.eval left.stop row column) =
      Laplace.scalarDeterminant n (SquareMatrix.matrixOfFn fun row column =>
        (if row = column then z else 0) - right.eval right.start row column) := by
    apply Laplace.scalarDeterminant_congr
    intro row column
    rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply, location.join.2 row column]
  have leftReading := (prepareSpectralSlice (prepareCoefficients left) z).coherent_exact left.stop
  have rightReading := (prepareSpectralSlice (prepareCoefficients right) z).coherent_exact right.start
  rw [← determinants, ← coordinate] at rightReading
  rw [location.point_eq]
  exact leftReading.trans rightReading.symm

/-- Compare the original pencil determinant programs on both sides of the same exact-root join.

Both programs consume one retained geometric parameter source and the same
operational agreement with the original exact root name. -/
def ExactRootJoin.pencil_agrees {n : Nat} {polynomial : GaussianPolynomial}
    {root : ExactRoot polynomial}
    {pieces : List (RawPiece n)} {chain : Matrix.Hermitian.Path.Chain pieces}
    (location : Matrix.Hermitian.Path.ExactRootJoin root chain) (z : Canonical)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent (CoherentNamed.Coherence.exact root.point).name
      source.toApproximation.toNamed) :
    let parameter := CoherentNamed.Coherence.exact root.point
    Equivalence.NamedEquivalent
      (pencilDeterminant (pieces.get location.leftIndex) z parameter source agreement).channel.name
      (pencilDeterminant (pieces.get location.rightIndex) z parameter source agreement).channel.name := by
  let parameter := CoherentNamed.Coherence.exact root.point
  let left := prepareSpectralSlice (prepareCoefficients (pieces.get location.leftIndex)) z
  let right := prepareSpectralSlice (prepareCoefficients (pieces.get location.rightIndex)) z
  exact (left.pencil_agrees parameter source agreement).symm.trans
    ((ExactRootJoin.spectral_agrees location z).trans (right.pencil_agrees parameter source agreement))

/-- Equivalent parameter channels preserve the reading of the same retained spectral slice. -/
def SpectralSlice.coherent_respects {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {z : Canonical} (slice : SpectralSlice cache z) (left right : CoherentNamed)
    (equivalent : Equivalence.NamedEquivalent left.name right.name) :
    Equivalence.NamedEquivalent (slice.coherent left).name (slice.coherent right).name :=
  Horner.horner_respects left right (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    equivalent (Equivalence.NamedEquivalent.refl _) slice.coefficients.coeffs

/-- Compare both incident characteristic channels at the original tracked root when its point comparison agrees.

Nonroot and separated outcomes return none. The caller retains the original
comparison, including its cofactor, paid refinement and separation evidence. -/
def ExactRootJoin.track_spectral? {n : Nat} {polynomial : GaussianPolynomial}
    {candidate : ExactRoot polynomial}
    {pieces : List (RawPiece n)} {chain : Matrix.Hermitian.Path.Chain pieces}
    (location : Matrix.Hermitian.Path.ExactRootJoin candidate chain)
    {ambient : Box} {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    (comparison : Riemann.RootContinuation.CoherentRoot.PointComparison root
      ⟨(pieces.get location.leftIndex).stop, 0⟩ start) (z : Canonical) :
    let left := prepareSpectralSlice (prepareCoefficients (pieces.get location.leftIndex)) z
    let right := prepareSpectralSlice (prepareCoefficients (pieces.get location.rightIndex)) z
    Option (Equivalence.NamedEquivalent (left.coherent root.value).name (right.coherent root.value).name) := by
  let left := prepareSpectralSlice (prepareCoefficients (pieces.get location.leftIndex)) z
  let right := prepareSpectralSlice (prepareCoefficients (pieces.get location.rightIndex)) z
  cases comparison with
  | nonroot _ => exact none
  | root _ _ _ outcome =>
    cases outcome with
    | distinct _ => exact none
    | equal equivalent =>
      have same : Equivalence.NamedEquivalent root.value.name (CoherentNamed.Coherence.exact candidate.point).name := by
        rw [location.point_eq]
        exact equivalent
      exact some ((left.coherent_respects root.value (CoherentNamed.Coherence.exact candidate.point) same).trans
        ((ExactRootJoin.spectral_agrees location z).trans
          (right.coherent_respects root.value (CoherentNamed.Coherence.exact candidate.point) same).symm))

/-- A tracked characteristic comparison succeeds exactly on the retained point comparison's equality branch. -/
theorem ExactRootJoin.track_spectral?_isSome {n : Nat} {polynomial : GaussianPolynomial}
    {candidate : ExactRoot polynomial}
    {pieces : List (RawPiece n)} {chain : Matrix.Hermitian.Path.Chain pieces}
    (location : Matrix.Hermitian.Path.ExactRootJoin candidate chain)
    {ambient : Box} {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    (comparison : Riemann.RootContinuation.CoherentRoot.PointComparison root
      ⟨(pieces.get location.leftIndex).stop, 0⟩ start) (z : Canonical) :
    (ExactRootJoin.track_spectral? location comparison z).isSome = comparison.scalar?.isSome := by
  cases comparison with
  | nonroot _ => rfl
  | root _ _ _ outcome =>
    cases outcome with
    | distinct _ => rfl
    | equal _ => rfl

/-- Compare both original pencil determinant channels at the same tracked root when the point comparison agrees. -/
def ExactRootJoin.track_pencil? {n : Nat} {polynomial : GaussianPolynomial}
    {candidate : ExactRoot polynomial}
    {pieces : List (RawPiece n)} {chain : Matrix.Hermitian.Path.Chain pieces}
    (location : Matrix.Hermitian.Path.ExactRootJoin candidate chain)
    {ambient : Box} {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    (comparison : Riemann.RootContinuation.CoherentRoot.PointComparison root
      ⟨(pieces.get location.leftIndex).stop, 0⟩ start) (z : Canonical)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed) :
    Option (Equivalence.NamedEquivalent
      (pencilDeterminant (pieces.get location.leftIndex) z root.value source agreement).channel.name
      (pencilDeterminant (pieces.get location.rightIndex) z root.value source agreement).channel.name) := by
  let left := prepareSpectralSlice (prepareCoefficients (pieces.get location.leftIndex)) z
  let right := prepareSpectralSlice (prepareCoefficients (pieces.get location.rightIndex)) z
  match ExactRootJoin.track_spectral? location comparison z with
  | none => exact none
  | some equivalent =>
    exact some ((left.pencil_agrees root.value source agreement).symm.trans
      (equivalent.trans (right.pencil_agrees root.value source agreement)))

/-- The tracked pencil comparison has exactly the same success branch as the characteristic comparison. -/
theorem ExactRootJoin.track_pencil?_isSome {n : Nat} {polynomial : GaussianPolynomial}
    {candidate : ExactRoot polynomial}
    {pieces : List (RawPiece n)} {chain : Matrix.Hermitian.Path.Chain pieces}
    (location : Matrix.Hermitian.Path.ExactRootJoin candidate chain)
    {ambient : Box} {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    (comparison : Riemann.RootContinuation.CoherentRoot.PointComparison root
      ⟨(pieces.get location.leftIndex).stop, 0⟩ start) (z : Canonical)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed) :
    (ExactRootJoin.track_pencil? location comparison z source agreement).isSome =
      (ExactRootJoin.track_spectral? location comparison z).isSome := by
  unfold ExactRootJoin.track_pencil?
  cases ExactRootJoin.track_spectral? location comparison z with
  | none => rfl
  | some _ => rfl

/-- Compare both characteristic channels using the actual scanned join match. -/
def TrackJoinMatch.spectral? {n : Nat} {polynomial : GaussianPolynomial}
    {ambient : Box} {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    {pieces : List (RawPiece n)} {chain : Matrix.Hermitian.Path.Chain pieces}
    (found : Matrix.Hermitian.Path.TrackJoinMatch root start chain) (z : Canonical) :=
  ExactRootJoin.track_spectral? found.location found.comparison z

/-- The scanned match supplies the actual successful characteristic comparison. -/
theorem TrackJoinMatch.spectral?_isSome {n : Nat} {polynomial : GaussianPolynomial}
    {ambient : Box} {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    {pieces : List (RawPiece n)} {chain : Matrix.Hermitian.Path.Chain pieces}
    (found : Matrix.Hermitian.Path.TrackJoinMatch root start chain) (z : Canonical) :
    (TrackJoinMatch.spectral? found z).isSome = true :=
  (ExactRootJoin.track_spectral?_isSome found.location found.comparison z).trans found.equal

/-- Compare both original pencil determinants using the actual scanned join match. -/
def TrackJoinMatch.pencil? {n : Nat} {polynomial : GaussianPolynomial}
    {ambient : Box} {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    {pieces : List (RawPiece n)} {chain : Matrix.Hermitian.Path.Chain pieces}
    (found : Matrix.Hermitian.Path.TrackJoinMatch root start chain) (z : Canonical)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed) :=
  ExactRootJoin.track_pencil? found.location found.comparison z source agreement

/-- The scanned match supplies the actual successful original-pencil comparison. -/
theorem TrackJoinMatch.pencil?_isSome {n : Nat} {polynomial : GaussianPolynomial}
    {ambient : Box} {track : WindingOneTrack polynomial ambient} {root : CertifiedName track} {start : Nat}
    {pieces : List (RawPiece n)} {chain : Matrix.Hermitian.Path.Chain pieces}
    (found : Matrix.Hermitian.Path.TrackJoinMatch root start chain) (z : Canonical)
    (source : Geometric.GeometricApproximation)
    (agreement : Equivalence.NamedEquivalent root.value.name source.toApproximation.toNamed) :
    (TrackJoinMatch.pencil? found z source agreement).isSome = true :=
  (ExactRootJoin.track_pencil?_isSome found.location found.comparison z source agreement).trans
    (TrackJoinMatch.spectral?_isSome found z)

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
