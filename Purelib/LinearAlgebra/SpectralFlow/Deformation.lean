module

public import Purelib.LinearAlgebra.SpectralFlow.Index
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.LinearAlgebra.Matrix.Pivot
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite certified 2D Hermitian path deformations preserving endpoint gaps,
admitting nontransverse internal slices (births, deaths, tangencies), with typed
invalidity/inconclusivity outcomes and proved deformation invariance of spectral flow,
suspension winding, and compared Laurent boundary index. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Deformation

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical conj)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization (EndpointClear EndpointPreparation)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Extensionality (gaussian_normalized_eq_of_eval_eq)
open Purelib.LinearAlgebra.SpectralFlow.Crossings
open Purelib.LinearAlgebra.SpectralFlow.Suspension
  (suspensionWindingOfClear suspensionWindingOfClear_eq_inertia_diff boolNegCount_diagSigns)
open Purelib.LinearAlgebra.SpectralFlow.Index

/-! ## Bivariate Hermitian polynomial cells and exact slice evaluation -/

/-- Exact evaluation of a big-endian list of `PolyMatrix n`s (in `u`) at a rational parameter `u`. -/
@[expose] def evalPolyMatrixList {n : Nat} (uCoeffs : List (PolyMatrix n)) (u : Rational) : PolyMatrix n :=
  let scalarU : DensePolynomial Canonical := DensePolynomial.constant ⟨u, 0⟩
  let zeroMat : PolyMatrix n := matrixOfFn fun _ _ => (0 : DensePolynomial Canonical)
  uCoeffs.foldl
    (fun acc coeff => matrixOfFn fun r c => acc r c * scalarU + coeff r c)
    zeroMat

/-- Evaluate each `u`-coefficient polynomial matrix at fixed `t`, yielding a `PolyMatrix n` in `u`. -/
@[expose] def evalAtTEntries {n : Nat} (uCoeffs : List (PolyMatrix n)) (t : Rational) : PolyMatrix n :=
  matrixOfFn fun r c => ⟨uCoeffs.map fun M => (M r c).eval ⟨t, 0⟩⟩

/-- Helper: folding `evalPolyMatrixList` from an arbitrary accumulator agrees with Horner evaluation at `t`. -/
private theorem evalPolyMatrixList_foldl_eval {n : Nat} (uCoeffs : List (PolyMatrix n)) (u : Rational)
    (z : Canonical) (acc : PolyMatrix n) (r c : Fin n) :
    ((uCoeffs.foldl
      (fun a coeff => matrixOfFn fun i j => a i j * DensePolynomial.constant ⟨u, 0⟩ + coeff i j)
      acc) r c).eval z =
    (uCoeffs.map fun M => (M r c).eval z).foldl (fun a b => a * ⟨u, 0⟩ + b) ((acc r c).eval z) := by
  induction uCoeffs generalizing acc with
  | nil => rfl
  | cons M rest ih =>
      dsimp only [List.foldl, List.map]
      rw [ih]
      have hStep : ((matrixOfFn fun i j =>
          acc i j * DensePolynomial.constant (⟨u, 0⟩ : Canonical) + M i j) r c).eval z =
          (acc r c).eval z * ⟨u, 0⟩ + (M r c).eval z := by
        rw [matrixOfFn_apply, DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_constant]
      rw [hStep]

/-- Exact evaluation consistency: evaluating a `u`-slice at `t` equals evaluating the `t`-slice at `u`. -/
theorem evalPolyMatrixList_eval_eq_evalAtT {n : Nat} (uCoeffs : List (PolyMatrix n)) (u t : Rational)
    (r c : Fin n) :
    ((evalPolyMatrixList uCoeffs u) r c).eval ⟨t, 0⟩ = ((evalAtTEntries uCoeffs t) r c).eval ⟨u, 0⟩ := by
  unfold evalPolyMatrixList evalAtTEntries
  rw [evalPolyMatrixList_foldl_eval, matrixOfFn_apply, matrixOfFn_apply]
  have hZero : (0 : DensePolynomial Canonical).eval ⟨t, 0⟩ = 0 := rfl
  rw [hZero]
  rfl

/-- Coefficientwise Hermitian property for one `PolyMatrix n` (matching `CoefficientHermitian`). -/
@[expose] def PolyMatrixHermitian {n : Nat} (M : PolyMatrix n) : Prop :=
  ∀ row column : Fin n, (M row column).normalize = (Conjugate.polynomial (M column row)).normalize

set_option genInjectivity false in
/-- Outcome of checking whether a single `PolyMatrix n` is coefficientwise Hermitian. -/
inductive PolyMatrixHermitianCheck {n : Nat} (M : PolyMatrix n) where
  /-- Exact coordinate mismatch witnessing non-Hermiticity. -/
  | mismatch (row column : Fin n)
      (failure : (M row column).normalize ≠ (Conjugate.polynomial (M column row)).normalize)
  /-- All entries satisfy `PolyMatrixHermitian`. -/
  | valid (hermitian : PolyMatrixHermitian M)

constructive_injectivity PolyMatrixHermitianCheck

/-- Decide coefficientwise Hermiticity of a single `PolyMatrix n` by scanning all coordinates. -/
@[expose] def checkPolyMatrixHermitian {n : Nat} (M : PolyMatrix n) : PolyMatrixHermitianCheck M :=
  let mismatch := fun row col : Fin n =>
    if (M row col).normalize = (Conjugate.polynomial (M col row)).normalize then (0 : Nat) else 1
  match Matrix.Pivot.scan mismatch with
  | .found row col nonzero =>
      .mismatch row col (fun equal => nonzero (ite_eq_left equal))
  | .zero allZero =>
      .valid (fun row col => by
        by_cases h : (M row col).normalize = (Conjugate.polynomial (M col row)).normalize
        · exact h
        · have hz := allZero row col
          change (if (M row col).normalize = (Conjugate.polynomial (M col row)).normalize then (0 : Nat) else 1) = 0
            at hz
          rw [ite_eq_right h] at hz
          exact Nat.noConfusion hz)

set_option genInjectivity false in
/-- List-level coefficientwise Hermiticity check with exact failing coefficient index and coordinates. -/
inductive PolyMatrixListHermitianCheck {n : Nat} (uCoeffs : List (PolyMatrix n)) where
  /-- Failing coefficient index and matrix coordinates. -/
  | mismatch (coeffIndex : Nat) (row column : Fin n)
  /-- Every coefficient matrix in the list is `PolyMatrixHermitian`. -/
  | valid (allHermitian : ∀ M ∈ uCoeffs, PolyMatrixHermitian M)

constructive_injectivity PolyMatrixListHermitianCheck

/-- Check `PolyMatrixHermitian` across a list of `u`-coefficient polynomial matrices. -/
@[expose] def checkPolyMatrixListHermitian {n : Nat} (offset : Nat) :
    (uCoeffs : List (PolyMatrix n)) → PolyMatrixListHermitianCheck uCoeffs
  | [] => .valid (fun _ hMem => nomatch hMem)
  | M :: rest =>
      match checkPolyMatrixHermitian M with
      | .mismatch row col _ => .mismatch offset row col
      | .valid hM =>
          match checkPolyMatrixListHermitian (offset + 1) rest with
          | .mismatch idx row col => .mismatch idx row col
          | .valid hRest =>
              .valid (fun N hMem => by
                cases hMem with
                | head => exact hM
                | tail _ hTail => exact hRest N hTail)

/-- `PolyMatrixHermitian M` implies `(M r c).eval z = conj ((M c r).eval (conj z))` for every `z : Canonical`. -/
private theorem polyMatrixHermitian_eval {n : Nat} {M : PolyMatrix n} (hM : PolyMatrixHermitian M)
    (r c : Fin n) (z : Canonical) :
    (M r c).eval z = conj ((M c r).eval (conj z)) := by
  have eqN := congrArg (fun p : DensePolynomial Canonical => p.eval z) (hM r c)
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval] at eqN
  exact eqN

/-- Every `u`-slice of a `PolyMatrixHermitian` list is `CoefficientHermitian`. -/
theorem evalPolyMatrixList_coefficientHermitian {n : Nat} (tStart tStop : Rational)
    (uCoeffs : List (PolyMatrix n)) (allHerm : ∀ M ∈ uCoeffs, PolyMatrixHermitian M) (u : Rational) :
    CoefficientHermitian (⟨tStart, tStop, evalPolyMatrixList uCoeffs u⟩ : RawPiece n) := by
  intro r c
  apply gaussian_normalized_eq_of_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro z
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval]
  unfold evalPolyMatrixList
  rw [evalPolyMatrixList_foldl_eval, evalPolyMatrixList_foldl_eval]
  have hZero1 : ((matrixOfFn (n := n) fun _ _ => (0 : DensePolynomial Canonical)) r c).eval z = 0 := by
    rw [matrixOfFn_apply]; rfl
  have hZero2 : ((matrixOfFn (n := n) fun _ _ => (0 : DensePolynomial Canonical)) c r).eval z.conj = 0 := by
    rw [matrixOfFn_apply]; rfl
  rw [hZero1, hZero2]
  have hConjU : conj (⟨u, 0⟩ : Canonical) = ⟨u, 0⟩ := conj_real u
  have hAux : ∀ (cs : List (PolyMatrix n)) (accX accY : Canonical),
      (∀ M ∈ cs, PolyMatrixHermitian M) →
      accX = conj accY →
      (cs.map fun M => (M r c).eval z).foldl (fun a b => a * ⟨u, 0⟩ + b) accX =
        conj ((cs.map fun M => (M c r).eval (conj z)).foldl (fun a b => a * ⟨u, 0⟩ + b) accY) := by
    intro cs
    induction cs with
    | nil => intro accX accY _ hAcc; exact hAcc
    | cons M rest ih =>
        intro accX accY hCs hAcc
        dsimp only [List.map, List.foldl]
        apply ih
        · intro N hN; exact hCs N (List.Mem.tail _ hN)
        · rw [Gaussian.Basic.conj_add, Gaussian.Basic.conj_mul, hConjU, hAcc,
            polyMatrixHermitian_eval (hCs M (List.Mem.head _)) r c z]
  exact hAux uCoeffs 0 0 allHerm Gaussian.Basic.conj_zero.symm

/-- Every constant-`t` slice of a `PolyMatrixHermitian` list is `CoefficientHermitian` in `u`. -/
theorem evalAtTEntries_coefficientHermitian {n : Nat} (uStart uStop : Rational)
    (uCoeffs : List (PolyMatrix n)) (allHerm : ∀ M ∈ uCoeffs, PolyMatrixHermitian M) (t : Rational) :
    CoefficientHermitian (⟨uStart, uStop, evalAtTEntries uCoeffs t⟩ : RawPiece n) := by
  intro r c
  apply gaussian_normalized_eq_of_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro w
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval]
  unfold evalAtTEntries
  rw [matrixOfFn_apply, matrixOfFn_apply]
  have hConjT : conj (⟨t, 0⟩ : Canonical) = ⟨t, 0⟩ := conj_real t
  have hAux : ∀ (cs : List (PolyMatrix n)) (accX accY : Canonical),
      (∀ M ∈ cs, PolyMatrixHermitian M) →
      accX = conj accY →
      (cs.map fun M => (M r c).eval ⟨t, 0⟩).foldl (fun a b => a * w + b) accX =
        conj ((cs.map fun M => (M c r).eval ⟨t, 0⟩).foldl (fun a b => a * conj w + b) accY) := by
    intro cs
    induction cs with
    | nil => intro accX accY _ hAcc; exact hAcc
    | cons M rest ih =>
        intro accX accY hCs hAcc
        dsimp only [List.map, List.foldl]
        apply ih
        · intro N hN; exact hCs N (List.Mem.tail _ hN)
        · have hM := polyMatrixHermitian_eval (hCs M (List.Mem.head _)) r c ⟨t, 0⟩
          rw [hConjT] at hM
          rw [Gaussian.Basic.conj_add, Gaussian.Basic.conj_mul, Gaussian.Basic.conj_conj, hAcc, hM]
  exact hAux uCoeffs 0 0 allHerm Gaussian.Basic.conj_zero.symm

set_option genInjectivity false in
/-- One rectangular bivariate Hermitian polynomial matrix cell on `[uStart, uStop] × [tStart, tStop]`. -/
structure RawDeformationCell (n : Nat) where
  /-- Left deformation-parameter bound. -/
  uStart : Rational
  /-- Right deformation-parameter bound. -/
  uStop : Rational
  /-- Left path-parameter bound. -/
  tStart : Rational
  /-- Right path-parameter bound. -/
  tStop : Rational
  /-- Big-endian list of `PolyMatrix n` coefficients in `u`. -/
  uCoeffs : List (PolyMatrix n)

constructive_injectivity RawDeformationCell

namespace RawDeformationCell

/-- Evaluate a 2D cell at a fixed deformation parameter `u`, yielding a `RawPiece n` in `t`. -/
@[expose] def evalSlice {n : Nat} (cell : RawDeformationCell n) (u : Rational) : RawPiece n :=
  ⟨cell.tStart, cell.tStop, evalPolyMatrixList cell.uCoeffs u⟩

/-- Evaluate a 2D cell at a fixed path parameter `t`, yielding a `RawPiece n` in `u`. -/
@[expose] def evalAtT {n : Nat} (cell : RawDeformationCell n) (t : Rational) : RawPiece n :=
  ⟨cell.uStart, cell.uStop, evalAtTEntries cell.uCoeffs t⟩

/-- Evaluating a `u`-slice at `t` agrees identically with evaluating the `t`-slice at `u`. -/
theorem evalSlice_eval_eq_evalAtT {n : Nat} (cell : RawDeformationCell n) (u t : Rational) :
    (cell.evalSlice u).eval t = (cell.evalAtT t).eval u := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [RawPiece.eval, RawPiece.eval, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
  exact evalPolyMatrixList_eval_eq_evalAtT cell.uCoeffs u t r c

/-- Coefficientwise Hermiticity of every `u`-slice of a Hermitian cell. -/
theorem evalSlice_hermitian {n : Nat} (cell : RawDeformationCell n)
    (allHerm : ∀ M ∈ cell.uCoeffs, PolyMatrixHermitian M) (u : Rational) :
    CoefficientHermitian (cell.evalSlice u) :=
  evalPolyMatrixList_coefficientHermitian cell.tStart cell.tStop cell.uCoeffs allHerm u

/-- Coefficientwise Hermiticity of every `t`-slice of a Hermitian cell. -/
theorem evalAtT_hermitian {n : Nat} (cell : RawDeformationCell n)
    (allHerm : ∀ M ∈ cell.uCoeffs, PolyMatrixHermitian M) (t : Rational) :
    CoefficientHermitian (cell.evalAtT t) :=
  evalAtTEntries_coefficientHermitian cell.uStart cell.uStop cell.uCoeffs allHerm t

end RawDeformationCell

set_option genInjectivity false in
/-- One `u`-strip `[uStart, uStop]` partitioned horizontally into `t`-cells. -/
structure RawDeformationStrip (n : Nat) where
  /-- Left deformation-parameter bound of this strip. -/
  uStart : Rational
  /-- Right deformation-parameter bound of this strip. -/
  uStop : Rational
  /-- Ordered list of `t`-cells covering the path domain on `[uStart, uStop]`. -/
  cells : List (RawDeformationCell n)

constructive_injectivity RawDeformationStrip

/-- Evaluate every cell of a `u`-strip at `u`, yielding the slice's piecewise path list. -/
@[expose] def RawDeformationStrip.evalSlice {n : Nat} (strip : RawDeformationStrip n) (u : Rational) :
    List (RawPiece n) :=
  strip.cells.map (·.evalSlice u)

set_option genInjectivity false in
/-- Finite 2D piecewise-polynomial Hermitian deformation presented as a sequence of `u`-strips. -/
structure RawDeformation (n : Nat) where
  /-- Ordered `u`-strips covering `[u_source, u_target]`. -/
  strips : List (RawDeformationStrip n)

constructive_injectivity RawDeformation

/-- Convenience constructor for a single-cell 2D deformation. -/
@[expose] def RawDeformation.singleCell {n : Nat} (cell : RawDeformationCell n) : RawDeformation n :=
  ⟨[⟨cell.uStart, cell.uStop, [cell]⟩]⟩

/-! ## Checked 2D deformation strips, endpoint clearances, and grid certificates -/

set_option genInjectivity false in
/-- Checked horizontal `t`-chain of Hermitian bivariate cells sharing `[uStart, uStop]`. -/
inductive StripCellChain {n : Nat} (uStart uStop : Rational) : List (RawDeformationCell n) → Type where
  /-- Single checked cell. -/
  | single {cell : RawDeformationCell n}
      (uStart_eq : cell.uStart = uStart)
      (uStop_eq : cell.uStop = uStop)
      (tOrdered : cell.tStart < cell.tStop)
      (allHerm : ∀ M ∈ cell.uCoeffs, PolyMatrixHermitian M) :
      StripCellChain uStart uStop [cell]
  /-- Adjacent checked cells whose shared `t`-boundary matches identically as polynomials in `u`. -/
  | cons {cell next : RawDeformationCell n} {rest : List (RawDeformationCell n)}
      (uStart_eq : cell.uStart = uStart)
      (uStop_eq : cell.uStop = uStop)
      (tOrdered : cell.tStart < cell.tStop)
      (allHerm : ∀ M ∈ cell.uCoeffs, PolyMatrixHermitian M)
      (tJoin : cell.tStop = next.tStart)
      (entryJoin : ∀ r c : Fin n,
        ((cell.evalAtT cell.tStop).entries r c).normalize =
          ((next.evalAtT next.tStart).entries r c).normalize)
      (tail : StripCellChain uStart uStop (next :: rest)) :
      StripCellChain uStart uStop (cell :: next :: rest)

constructive_injectivity StripCellChain

namespace StripCellChain

/-- Leading `t`-cell of a checked strip cell chain. -/
@[expose] def firstCell {n : Nat} {uStart uStop : Rational} :
    {cell : RawDeformationCell n} → {rest : List (RawDeformationCell n)} →
    StripCellChain uStart uStop (cell :: rest) → RawDeformationCell n
  | cell, _, _ => cell

/-- Trailing `t`-cell of a checked strip cell chain. -/
@[expose] def lastCell {n : Nat} {uStart uStop : Rational} :
    {cell : RawDeformationCell n} → {rest : List (RawDeformationCell n)} →
    StripCellChain uStart uStop (cell :: rest) → RawDeformationCell n
  | cell, [], .single .. => cell
  | _, _ :: _, .cons _ _ _ _ _ _ tail => tail.lastCell

/-- Coefficientwise Hermiticity of the leading `t`-cell. -/
theorem firstHerm {n : Nat} {uStart uStop : Rational} :
    {cell : RawDeformationCell n} → {rest : List (RawDeformationCell n)} →
    (ch : StripCellChain uStart uStop (cell :: rest)) →
    ∀ M ∈ ch.firstCell.uCoeffs, PolyMatrixHermitian M
  | _, _, .single _ _ _ h => h
  | _, _, .cons _ _ _ h _ _ _ => h

/-- Coefficientwise Hermiticity of the trailing `t`-cell. -/
theorem lastHerm {n : Nat} {uStart uStop : Rational} :
    {cell : RawDeformationCell n} → {rest : List (RawDeformationCell n)} →
    (ch : StripCellChain uStart uStop (cell :: rest)) →
    ∀ M ∈ ch.lastCell.uCoeffs, PolyMatrixHermitian M
  | _, [], .single _ _ _ h => h
  | _, _ :: _, .cons _ _ _ _ _ _ tail => tail.lastHerm

/-- The trailing cell's `u`-bounds match the strip's `[uStart, uStop]`. -/
theorem lastUStart {n : Nat} {uStart uStop : Rational} :
    {cell : RawDeformationCell n} → {rest : List (RawDeformationCell n)} →
    (ch : StripCellChain uStart uStop (cell :: rest)) → ch.lastCell.uStart = uStart
  | _, [], .single h _ _ _ => h
  | _, _ :: _, .cons _ _ _ _ _ _ tail => tail.lastUStart

/-- The trailing cell's `uStop` matches `uStop`. -/
theorem lastUStop {n : Nat} {uStart uStop : Rational} :
    {cell : RawDeformationCell n} → {rest : List (RawDeformationCell n)} →
    (ch : StripCellChain uStart uStop (cell :: rest)) → ch.lastCell.uStop = uStop
  | _, [], .single _ h _ _ => h
  | _, _ :: _, .cons _ _ _ _ _ _ tail => tail.lastUStop

/-- Every `u`-slice of a checked `StripCellChain` forms a valid checked Hermitian path `Chain`. -/
@[expose] def sliceChain {n : Nat} {uStart uStop : Rational} :
    {cell : RawDeformationCell n} → {rest : List (RawDeformationCell n)} →
    StripCellChain uStart uStop (cell :: rest) → (u : Rational) →
    Chain (cell.evalSlice u :: rest.map (·.evalSlice u))
  | cell, [], .single _ _ tOrd allHerm, u =>
      .single tOrd (cell.evalSlice_hermitian allHerm u)
  | cell, next :: rest, .cons _ _ tOrd allHerm tJoin entryJoin tail, u =>
      .cons tOrd (cell.evalSlice_hermitian allHerm u) tJoin
        (fun r c => by
          have hNorm := congrArg (fun p : DensePolynomial Canonical => p.eval ⟨u, 0⟩) (entryJoin r c)
          rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize] at hNorm
          change ((cell.evalSlice u).eval cell.tStop) r c = ((next.evalSlice u).eval next.tStart) r c
          rw [cell.evalSlice_eval_eq_evalAtT u cell.tStop, next.evalSlice_eval_eq_evalAtT u next.tStart,
            RawPiece.eval, RawPiece.eval, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
          exact hNorm)
        (tail.sliceChain u)

/-- The last piece of `sliceChain u` is `ch.lastCell.evalSlice u`. -/
theorem sliceChain_lastPiece {n : Nat} {uStart uStop : Rational} :
    {cell : RawDeformationCell n} → {rest : List (RawDeformationCell n)} →
    (ch : StripCellChain uStart uStop (cell :: rest)) → (u : Rational) →
    (ch.sliceChain u).lastPiece = ch.lastCell.evalSlice u
  | _, [], .single .., _ => rfl
  | _, _ :: _, .cons _ _ _ _ _ _ tail, u => tail.sliceChain_lastPiece u

end StripCellChain

set_option genInjectivity false in
/-- One certified `u`-strip with checked `t`-cells and uniform endpoint clearance along BOTH `t = a` and `t = b`.
Internal slices `u ∈ (uStart, uStop)` need NOT be transverse! -/
structure CertifiedStrip {n : Nat} (strip : RawDeformationStrip n) where
  /-- Strict ordering `strip.uStart < strip.uStop`. -/
  uOrdered : strip.uStart < strip.uStop
  /-- Nonempty head cell of the strip. -/
  headCell : RawDeformationCell n
  /-- Remaining cells of the strip. -/
  tailCells : List (RawDeformationCell n)
  /-- Exact decomposition of `strip.cells`. -/
  cells_eq : strip.cells = headCell :: tailCells
  /-- Checked horizontal `t`-chain of bivariate Hermitian cells. -/
  cellChain : StripCellChain strip.uStart strip.uStop (headCell :: tailCells)
  /-- Certified uniform clearance along the left path boundary `u ↦ H(u, t_start)`. -/
  leftClearance : IntervalClearance (headCell.evalAtT headCell.tStart)
    (headCell.evalAtT_hermitian cellChain.firstHerm headCell.tStart)
    strip.uStart strip.uStop uOrdered.le
  /-- Certified uniform clearance along the right path boundary `u ↦ H(u, t_stop)`. -/
  rightClearance : IntervalClearance (cellChain.lastCell.evalAtT cellChain.lastCell.tStop)
    (cellChain.lastCell.evalAtT_hermitian cellChain.lastHerm cellChain.lastCell.tStop)
    strip.uStart strip.uStop uOrdered.le

constructive_injectivity CertifiedStrip

namespace CertifiedStrip

/-- Checked Hermitian path `Chain` at any slice `u` of a certified strip. -/
@[expose] def sliceChain {n : Nat} {strip : RawDeformationStrip n} (cs : CertifiedStrip strip) (u : Rational) :
    Chain (cs.headCell.evalSlice u :: cs.tailCells.map (·.evalSlice u)) :=
  cs.cellChain.sliceChain u

/-- Constant left-endpoint sign counts across a certified strip. -/
theorem left_signCounts_eq {n : Nat} {strip : RawDeformationStrip n} (cs : CertifiedStrip strip) :
    (Diagonalization.build ((cs.headCell.evalSlice strip.uStart).eval cs.headCell.tStart)
      ((cs.headCell.evalSlice strip.uStart).eval_hermitian
        (cs.sliceChain strip.uStart).headHermitian cs.headCell.tStart)).signCounts =
    (Diagonalization.build ((cs.headCell.evalSlice strip.uStop).eval cs.headCell.tStart)
      ((cs.headCell.evalSlice strip.uStop).eval_hermitian
        (cs.sliceChain strip.uStop).headHermitian cs.headCell.tStart)).signCounts := by
  have hConst := cs.leftClearance.signCounts_endpoints.symm
  have h1 := cs.headCell.evalSlice_eval_eq_evalAtT strip.uStart cs.headCell.tStart
  have h2 := cs.headCell.evalSlice_eval_eq_evalAtT strip.uStop cs.headCell.tStart
  exact (signCounts_eq_of_matrix_eq h1 _ _).trans (hConst.trans (signCounts_eq_of_matrix_eq h2.symm _ _))

/-- Constant right-endpoint sign counts across a certified strip. -/
theorem right_signCounts_eq {n : Nat} {strip : RawDeformationStrip n} (cs : CertifiedStrip strip) :
    (Diagonalization.build ((cs.sliceChain strip.uStart).lastPiece.eval (cs.sliceChain strip.uStart).lastPiece.stop)
      ((cs.sliceChain strip.uStart).lastPiece.eval_hermitian
        (cs.sliceChain strip.uStart).lastHermitian (cs.sliceChain strip.uStart).lastPiece.stop)).signCounts =
    (Diagonalization.build ((cs.sliceChain strip.uStop).lastPiece.eval (cs.sliceChain strip.uStop).lastPiece.stop)
      ((cs.sliceChain strip.uStop).lastPiece.eval_hermitian
        (cs.sliceChain strip.uStop).lastHermitian (cs.sliceChain strip.uStop).lastPiece.stop)).signCounts := by
  have hConst := cs.rightClearance.signCounts_endpoints.symm
  have hLast0 := cs.cellChain.sliceChain_lastPiece strip.uStart
  have hLast1 := cs.cellChain.sliceChain_lastPiece strip.uStop
  have hMat0 : (cs.sliceChain strip.uStart).lastPiece.eval (cs.sliceChain strip.uStart).lastPiece.stop =
      (cs.cellChain.lastCell.evalAtT cs.cellChain.lastCell.tStop).eval strip.uStart := by
    change (cs.cellChain.sliceChain strip.uStart).lastPiece.eval
      (cs.cellChain.sliceChain strip.uStart).lastPiece.stop = _
    rw [hLast0]
    exact cs.cellChain.lastCell.evalSlice_eval_eq_evalAtT strip.uStart cs.cellChain.lastCell.tStop
  have hMat1 : (cs.sliceChain strip.uStop).lastPiece.eval (cs.sliceChain strip.uStop).lastPiece.stop =
      (cs.cellChain.lastCell.evalAtT cs.cellChain.lastCell.tStop).eval strip.uStop := by
    change (cs.cellChain.sliceChain strip.uStop).lastPiece.eval
      (cs.cellChain.sliceChain strip.uStop).lastPiece.stop = _
    rw [hLast1]
    exact cs.cellChain.lastCell.evalSlice_eval_eq_evalAtT strip.uStop cs.cellChain.lastCell.tStop
  exact (signCounts_eq_of_matrix_eq hMat0 _ _).trans (hConst.trans (signCounts_eq_of_matrix_eq hMat1.symm _ _))

end CertifiedStrip

set_option genInjectivity false in
/-- Multi-strip certified 2D deformation grid retaining original strip owners and checked `u`-joins. -/
inductive CertifiedDeformationGrid {n : Nat} :
    (head : RawDeformationStrip n) → CertifiedStrip head → List (RawDeformationStrip n) → Type where
  /-- Single certified `u`-strip. -/
  | single {strip : RawDeformationStrip n} (cert : CertifiedStrip strip) :
      CertifiedDeformationGrid strip cert []
  /-- Two or more certified `u`-strips joined at shared `u`-boundaries with matching endpoint matrices. -/
  | cons {strip next : RawDeformationStrip n} {rest : List (RawDeformationStrip n)}
      (cert : CertifiedStrip strip) {nextCert : CertifiedStrip next}
      (uJoin : strip.uStop = next.uStart)
      (leftEndpointJoin :
        (cert.headCell.evalSlice strip.uStop).eval cert.headCell.tStart =
          (nextCert.headCell.evalSlice next.uStart).eval nextCert.headCell.tStart)
      (rightEndpointJoin :
        (cert.sliceChain strip.uStop).lastPiece.eval (cert.sliceChain strip.uStop).lastPiece.stop =
          (nextCert.sliceChain next.uStart).lastPiece.eval
            (nextCert.sliceChain next.uStart).lastPiece.stop)
      (tail : CertifiedDeformationGrid next nextCert rest) :
      CertifiedDeformationGrid strip cert (next :: rest)

constructive_injectivity CertifiedDeformationGrid

namespace CertifiedDeformationGrid

/-- Trailing strip of a certified grid. -/
@[expose] def lastStrip {n : Nat} :
    {s : RawDeformationStrip n} → {cs : CertifiedStrip s} → {rest : List (RawDeformationStrip n)} →
    CertifiedDeformationGrid s cs rest → RawDeformationStrip n
  | s, _, [], .single _ => s
  | _, _, _ :: _, .cons _ _ _ _ tail => tail.lastStrip

/-- Trailing certified strip of a certified grid. -/
@[expose] def lastCert {n : Nat} :
    {s : RawDeformationStrip n} → {cs : CertifiedStrip s} → {rest : List (RawDeformationStrip n)} →
    (g : CertifiedDeformationGrid s cs rest) → CertifiedStrip g.lastStrip
  | _, _, [], .single c => c
  | _, _, _ :: _, .cons _ _ _ _ tail => tail.lastCert

/-- Source Hermitian path `Chain` at `u = firstStrip.uStart`. -/
@[expose] def sourceChain {n : Nat} {s : RawDeformationStrip n} {cs : CertifiedStrip s}
    {rest : List (RawDeformationStrip n)} (_g : CertifiedDeformationGrid s cs rest) :
    Chain (cs.headCell.evalSlice s.uStart :: cs.tailCells.map (·.evalSlice s.uStart)) :=
  cs.sliceChain s.uStart

/-- Target Hermitian path `Chain` at `u = lastStrip.uStop`. -/
@[expose] def targetChain {n : Nat} {s : RawDeformationStrip n} {cs : CertifiedStrip s}
    {rest : List (RawDeformationStrip n)} (g : CertifiedDeformationGrid s cs rest) :
    Chain (g.lastCert.headCell.evalSlice g.lastStrip.uStop ::
      g.lastCert.tailCells.map (·.evalSlice g.lastStrip.uStop)) :=
  g.lastCert.sliceChain g.lastStrip.uStop

/-- Constant left-endpoint sign counts across an entire multi-strip certified deformation grid. -/
theorem left_signCounts_eq {n : Nat} :
    {s : RawDeformationStrip n} → {cs : CertifiedStrip s} → {rest : List (RawDeformationStrip n)} →
    (g : CertifiedDeformationGrid s cs rest) →
    (Diagonalization.build ((cs.headCell.evalSlice s.uStart).eval (cs.headCell.evalSlice s.uStart).start)
      ((cs.headCell.evalSlice s.uStart).eval_hermitian
        g.sourceChain.headHermitian (cs.headCell.evalSlice s.uStart).start)).signCounts =
    (Diagonalization.build ((g.lastCert.headCell.evalSlice g.lastStrip.uStop).eval
        (g.lastCert.headCell.evalSlice g.lastStrip.uStop).start)
      ((g.lastCert.headCell.evalSlice g.lastStrip.uStop).eval_hermitian
        g.targetChain.headHermitian (g.lastCert.headCell.evalSlice g.lastStrip.uStop).start)).signCounts
  | _, _, [], .single c => c.left_signCounts_eq
  | _, _, _ :: _, .cons c _ hJoin _ tail => by
      have hHead := c.left_signCounts_eq
      have hTail := tail.left_signCounts_eq
      exact hHead.trans ((signCounts_eq_of_matrix_eq hJoin _ _).trans hTail)

/-- Constant right-endpoint sign counts across an entire multi-strip certified deformation grid. -/
theorem right_signCounts_eq {n : Nat} :
    {s : RawDeformationStrip n} → {cs : CertifiedStrip s} → {rest : List (RawDeformationStrip n)} →
    (g : CertifiedDeformationGrid s cs rest) →
    (Diagonalization.build (g.sourceChain.lastPiece.eval g.sourceChain.lastPiece.stop)
      (g.sourceChain.lastPiece.eval_hermitian g.sourceChain.lastHermitian g.sourceChain.lastPiece.stop)).signCounts =
    (Diagonalization.build (g.targetChain.lastPiece.eval g.targetChain.lastPiece.stop)
      (g.targetChain.lastPiece.eval_hermitian g.targetChain.lastHermitian g.targetChain.lastPiece.stop)).signCounts
  | _, _, [], .single c => c.right_signCounts_eq
  | _, _, _ :: _, .cons c _ _ hJoin tail => by
      have hHead := c.right_signCounts_eq
      have hTail := tail.right_signCounts_eq
      exact hHead.trans ((signCounts_eq_of_matrix_eq hJoin _ _).trans hTail)

/-- Deformation invariance of signed spectral flow across any certified 2D endpoint-gapped deformation,
admitting arbitrary nontransverse internal slices (births, deaths, tangencies). -/
theorem signedFlow_eq {n : Nat} {s : RawDeformationStrip n} {cs : CertifiedStrip s}
    {rest : List (RawDeformationStrip n)} (g : CertifiedDeformationGrid s cs rest)
    (sourceInv : PathInventory g.sourceChain)
    (targetInv : PathInventory g.targetChain) :
    targetInv.signedFlow = sourceInv.signedFlow := by
  rw [targetInv.signedFlow_eq_inertia_diff, sourceInv.signedFlow_eq_inertia_diff]
  have hL := congrArg SignCounts.negative g.left_signCounts_eq
  have hR := congrArg SignCounts.negative g.right_signCounts_eq
  rw [hL, hR]

/-- Derive `EndpointClear` at the source left endpoint directly from the grid's own clearance. -/
def sourceStartClear {n : Nat} {s : RawDeformationStrip n} {cs : CertifiedStrip s}
    {rest : List (RawDeformationStrip n)} (g : CertifiedDeformationGrid s cs rest) :
    EndpointClear (Diagonalization.build
      ((cs.headCell.evalSlice s.uStart).eval (cs.headCell.evalSlice s.uStart).start)
      ((cs.headCell.evalSlice s.uStart).eval_hermitian
        g.sourceChain.headHermitian (cs.headCell.evalSlice s.uStart).start)) :=
  endpointClearOfZeroNullity _ (by
    have hZ := cs.leftClearance.zero_count_at s.uStart ⟨Basic.le_refl _, cs.uOrdered.le⟩
    have hEq := cs.headCell.evalSlice_eval_eq_evalAtT s.uStart cs.headCell.tStart
    exact (congrArg SignCounts.zero (signCounts_eq_of_matrix_eq hEq _ _)).trans hZ)

/-- Derive `EndpointClear` at the source right endpoint directly from the grid's own clearance. -/
def sourceEndClear {n : Nat} {s : RawDeformationStrip n} {cs : CertifiedStrip s}
    {rest : List (RawDeformationStrip n)} (g : CertifiedDeformationGrid s cs rest) :
    EndpointClear (Diagonalization.build
      (g.sourceChain.lastPiece.eval g.sourceChain.lastPiece.stop)
      (g.sourceChain.lastPiece.eval_hermitian g.sourceChain.lastHermitian g.sourceChain.lastPiece.stop)) :=
  endpointClearOfZeroNullity _ (by
    have hZ := cs.rightClearance.zero_count_at s.uStart ⟨Basic.le_refl _, cs.uOrdered.le⟩
    have hLast := cs.cellChain.sliceChain_lastPiece s.uStart
    have hMat : g.sourceChain.lastPiece.eval g.sourceChain.lastPiece.stop =
        (cs.cellChain.lastCell.evalAtT cs.cellChain.lastCell.tStop).eval s.uStart := by
      change (cs.cellChain.sliceChain s.uStart).lastPiece.eval
        (cs.cellChain.sliceChain s.uStart).lastPiece.stop = _
      rw [hLast]
      exact cs.cellChain.lastCell.evalSlice_eval_eq_evalAtT s.uStart cs.cellChain.lastCell.tStop
    exact (congrArg SignCounts.zero (signCounts_eq_of_matrix_eq hMat _ _)).trans hZ)

/-- Derive `EndpointClear` at the target left endpoint directly from the grid's own clearance. -/
def targetStartClear {n : Nat} {s : RawDeformationStrip n} {cs : CertifiedStrip s}
    {rest : List (RawDeformationStrip n)} (g : CertifiedDeformationGrid s cs rest) :
    EndpointClear (Diagonalization.build
      ((g.lastCert.headCell.evalSlice g.lastStrip.uStop).eval
        (g.lastCert.headCell.evalSlice g.lastStrip.uStop).start)
      ((g.lastCert.headCell.evalSlice g.lastStrip.uStop).eval_hermitian
        g.targetChain.headHermitian (g.lastCert.headCell.evalSlice g.lastStrip.uStop).start)) :=
  endpointClearOfZeroNullity _ (by
    have hZ := g.lastCert.leftClearance.zero_count_at g.lastStrip.uStop ⟨g.lastCert.uOrdered.le, Basic.le_refl _⟩
    have hEq := g.lastCert.headCell.evalSlice_eval_eq_evalAtT g.lastStrip.uStop g.lastCert.headCell.tStart
    exact (congrArg SignCounts.zero (signCounts_eq_of_matrix_eq hEq _ _)).trans hZ)

/-- Derive `EndpointClear` at the target right endpoint directly from the grid's own clearance. -/
def targetEndClear {n : Nat} {s : RawDeformationStrip n} {cs : CertifiedStrip s}
    {rest : List (RawDeformationStrip n)} (g : CertifiedDeformationGrid s cs rest) :
    EndpointClear (Diagonalization.build
      (g.targetChain.lastPiece.eval g.targetChain.lastPiece.stop)
      (g.targetChain.lastPiece.eval_hermitian g.targetChain.lastHermitian g.targetChain.lastPiece.stop)) :=
  endpointClearOfZeroNullity _ (by
    have hZ := g.lastCert.rightClearance.zero_count_at g.lastStrip.uStop ⟨g.lastCert.uOrdered.le, Basic.le_refl _⟩
    have hLast := g.lastCert.cellChain.sliceChain_lastPiece g.lastStrip.uStop
    have hMat : g.targetChain.lastPiece.eval g.targetChain.lastPiece.stop =
        (g.lastCert.cellChain.lastCell.evalAtT g.lastCert.cellChain.lastCell.tStop).eval g.lastStrip.uStop := by
      change (g.lastCert.cellChain.sliceChain g.lastStrip.uStop).lastPiece.eval
        (g.lastCert.cellChain.sliceChain g.lastStrip.uStop).lastPiece.stop = _
      rw [hLast]
      exact g.lastCert.cellChain.lastCell.evalSlice_eval_eq_evalAtT g.lastStrip.uStop
        g.lastCert.cellChain.lastCell.tStop
    exact (congrArg SignCounts.zero (signCounts_eq_of_matrix_eq hMat _ _)).trans hZ)

/-- Deformation invariance of the independent rectangular suspension winding across any certified 2D deformation,
deriving all endpoint clearances directly from `g` and allowing independent positive half-heights `ε1, ε2 > 0`. -/
theorem suspensionWinding_eq {n : Nat} {s : RawDeformationStrip n} {cs : CertifiedStrip s}
    {rest : List (RawDeformationStrip n)} (g : CertifiedDeformationGrid s cs rest)
    (ε1 ε2 : Rational) (ε1Pos : 0 < ε1) (ε2Pos : 0 < ε2) :
    suspensionWindingOfClear g.targetChain g.targetStartClear g.targetEndClear ε2 ε2Pos =
      suspensionWindingOfClear g.sourceChain g.sourceStartClear g.sourceEndClear ε1 ε1Pos := by
  rw [suspensionWindingOfClear_eq_inertia_diff g.targetChain g.targetStartClear g.targetEndClear ε2 ε2Pos,
    suspensionWindingOfClear_eq_inertia_diff g.sourceChain g.sourceStartClear g.sourceEndClear ε1 ε1Pos]
  have hL := congrArg SignCounts.negative g.left_signCounts_eq
  have hR := congrArg SignCounts.negative g.right_signCounts_eq
  rw [hL, hR]

/-- Deformation invariance of the compared rational-circle Laurent boundary index. -/
theorem boundaryIndex_eq {n : Nat} {s : RawDeformationStrip n} {cs : CertifiedStrip s}
    {rest : List (RawDeformationStrip n)} (g : CertifiedDeformationGrid s cs rest) :
    (SuspensionLaurentModel.prepareOfClear g.targetChain).boundaryIndex =
      (SuspensionLaurentModel.prepareOfClear g.sourceChain).boundaryIndex := by
  rw [SuspensionLaurentModel.boundaryIndex_eq_neg_signDiff,
    SuspensionLaurentModel.boundaryIndex_eq_neg_signDiff,
    boolNegCount_diagSigns, boolNegCount_diagSigns, boolNegCount_diagSigns, boolNegCount_diagSigns]
  have hL := congrArg SignCounts.negative g.left_signCounts_eq
  have hR := congrArg SignCounts.negative g.right_signCounts_eq
  rw [hL, hR]

end CertifiedDeformationGrid

/-! ## Executable 2D deformation preparation with typed invalid/inconclusive outcomes -/

set_option genInjectivity false in
/-- Bounded request parameters for certifying a 2D Hermitian path deformation. -/
structure DeformationRequest where
  /-- Bisection budget for certifying uniform endpoint clearances on each `u`-strip. -/
  clearanceBudget : Nat

constructive_injectivity DeformationRequest

/-- Default moderate budget for 2D deformation certification. -/
@[expose] def DeformationRequest.default : DeformationRequest := ⟨12⟩

set_option genInjectivity false in
/-- Exact invalidity witness for a failed 2D deformation validation or endpoint singularity. -/
inductive DeformationInvalidReason (n : Nat) where
  /-- Empty list of `u`-strips. -/
  | emptyStrips
  /-- A `u`-strip has no `t`-cells. -/
  | emptyStripCells (stripIndex : Nat)
  /-- A `u`-strip has non-increasing `u`-bounds. -/
  | badUOrder (stripIndex : Nat) (uStart uStop : Rational) (failure : ¬ uStart < uStop)
  /-- A cell's `u`-bounds disagree with its enclosing `u`-strip. -/
  | cellUBoundsMismatch (stripIndex cellIndex : Nat)
  /-- A cell has non-increasing `t`-bounds. -/
  | badTOrder (stripIndex cellIndex : Nat) (tStart tStop : Rational) (failure : ¬ tStart < tStop)
  /-- A cell coefficient matrix failed the Hermitian check. -/
  | nonHermitian (stripIndex cellIndex coeffIndex : Nat) (row column : Fin n)
  /-- Adjacent `t`-cells within a strip disagree on their shared `t`-boundary. -/
  | tJoinMismatch (stripIndex cellIndex : Nat)
  /-- Adjacent `u`-strips disagree on their shared `u`-boundary or endpoints. -/
  | uJoinMismatch (stripIndex : Nat)
  /-- One of the two path endpoints became singular at a parameter `uBad` inside a `u`-strip. -/
  | endpointSingular (stripIndex : Nat) (isRightEnd : Bool) (uBad : Rational)
      (badMatrix : SquareMatrix Canonical n) (herm : IsHermitian badMatrix)
      (ep : EndpointPreparation badMatrix herm) (index : Fin n)
      (zeroDiag : ep.diagonalization.diagonal index index = 0)
      (outcome_eq : ep.outcome = .singular index zeroDiag)

constructive_injectivity DeformationInvalidReason

set_option genInjectivity false in
/-- Unresolved `u`-strip endpoint clearance record retained on an inconclusive attempt. -/
structure UnresolvedDeformationEnd where
  /-- Index of the `u`-strip. -/
  stripIndex : Nat
  /-- `false` for left path endpoint `t = a`, `true` for right path endpoint `t = b`. -/
  isRightEnd : Bool
  /-- Unresolved `u`-subintervals remaining when the budget expired. -/
  unresolvedUIntervals : List (Rational × Rational)

constructive_injectivity UnresolvedDeformationEnd

set_option genInjectivity false in
/-- Complete certified deformation retaining the original `RawDeformation` owner and its grid certificate. -/
structure CertifiedDeformation {n : Nat} (raw : RawDeformation n) where
  /-- Leading `u`-strip. -/
  headStrip : RawDeformationStrip n
  /-- Leading strip certificate. -/
  headCert : CertifiedStrip headStrip
  /-- Remaining `u`-strips. -/
  tailStrips : List (RawDeformationStrip n)
  /-- Exact decomposition of `raw.strips`. -/
  strips_eq : raw.strips = headStrip :: tailStrips
  /-- Complete certified 2D deformation grid. -/
  grid : CertifiedDeformationGrid headStrip headCert tailStrips

constructive_injectivity CertifiedDeformation

set_option genInjectivity false in
/-- Typed outcome of executable 2D deformation preparation. -/
inductive DeformationOutcome {n : Nat} (raw : RawDeformation n) (request : DeformationRequest) where
  /-- Proved structural invalidity or endpoint singularity obstruction. -/
  | invalid (reason : DeformationInvalidReason n)
  /-- Finite budget exhausted without certifying endpoint clearance; retains unresolved cells and budget. -/
  | inconclusive (unresolved : List UnresolvedDeformationEnd) (budget : Nat) (reason : SearchStopReason)
  /-- Certified 2D deformation retaining the original owner and uniform endpoint clearances. -/
  | certified (cert : CertifiedDeformation raw)

constructive_injectivity DeformationOutcome

/-- Decide equality of two Gaussian `SquareMatrix Canonical n`s by coordinate scan. -/
private def decideMatrixEq {n : Nat} (A B : SquareMatrix Canonical n) : Decidable (A = B) :=
  match Matrix.Pivot.scan (fun r c : Fin n => if A r c = B r c then (0 : Nat) else 1) with
  | .found r c nonzero => isFalse (fun eq => nonzero (by rw [eq, ite_eq_left rfl]))
  | .zero allZero =>
      isTrue (SquareMatrix.matrix_ext fun r c => by
        by_cases h : A r c = B r c
        · exact h
        · have hz := allZero r c
          change (if A r c = B r c then (0 : Nat) else 1) = 0 at hz
          rw [ite_eq_right h] at hz
          exact Nat.noConfusion hz)

/-- Decide normalized polynomial-matrix equality by coordinate scan. -/
private def decidePolyMatrixNormEq {n : Nat} (A B : PolyMatrix n) :
    Decidable (∀ r c : Fin n, (A r c).normalize = (B r c).normalize) :=
  match Matrix.Pivot.scan (fun r c : Fin n => if (A r c).normalize = (B r c).normalize then (0 : Nat) else 1) with
  | .found r c nonzero => isFalse (fun eq => nonzero (by rw [eq r c, ite_eq_left rfl]))
  | .zero allZero =>
      isTrue (fun r c => by
        by_cases h : (A r c).normalize = (B r c).normalize
        · exact h
        · have hz := allZero r c
          change (if (A r c).normalize = (B r c).normalize then (0 : Nat) else 1) = 0 at hz
          rw [ite_eq_right h] at hz
          exact Nat.noConfusion hz)

set_option genInjectivity false in
private inductive CellChainCheck {n : Nat} (uStart uStop : Rational) (cells : List (RawDeformationCell n)) where
  | invalid (reason : DeformationInvalidReason n)
  | ok (ch : StripCellChain uStart uStop cells)

/-- Validate the `t`-cell chain of one `u`-strip. -/
private def checkStripCellChain {n : Nat} (stripIndex cellIndex : Nat) (uStart uStop : Rational) :
    (cells : List (RawDeformationCell n)) → CellChainCheck uStart uStop cells
  | [] => .invalid (.emptyStripCells stripIndex)
  | [cell] =>
      if hUS : cell.uStart = uStart then
        if hUE : cell.uStop = uStop then
          if hTOrd : cell.tStart < cell.tStop then
            match checkPolyMatrixListHermitian 0 cell.uCoeffs with
            | .mismatch cIdx r c => .invalid (.nonHermitian stripIndex cellIndex cIdx r c)
            | .valid allHerm => .ok (.single hUS hUE hTOrd allHerm)
          else .invalid (.badTOrder stripIndex cellIndex cell.tStart cell.tStop hTOrd)
        else .invalid (.cellUBoundsMismatch stripIndex cellIndex)
      else .invalid (.cellUBoundsMismatch stripIndex cellIndex)
  | cell :: next :: rest =>
      if hUS : cell.uStart = uStart then
        if hUE : cell.uStop = uStop then
          if hTOrd : cell.tStart < cell.tStop then
            match checkPolyMatrixListHermitian 0 cell.uCoeffs with
            | .mismatch cIdx r c => .invalid (.nonHermitian stripIndex cellIndex cIdx r c)
            | .valid allHerm =>
                if hTJoin : cell.tStop = next.tStart then
                  match decidePolyMatrixNormEq (cell.evalAtT cell.tStop).entries
                      (next.evalAtT next.tStart).entries with
                  | isFalse _ => .invalid (.tJoinMismatch stripIndex cellIndex)
                  | isTrue hEntries =>
                      match checkStripCellChain stripIndex (cellIndex + 1) uStart uStop (next :: rest) with
                      | .invalid r => .invalid r
                      | .ok tailCh => .ok (.cons hUS hUE hTOrd allHerm hTJoin hEntries tailCh)
                else .invalid (.tJoinMismatch stripIndex cellIndex)
          else .invalid (.badTOrder stripIndex cellIndex cell.tStart cell.tStop hTOrd)
        else .invalid (.cellUBoundsMismatch stripIndex cellIndex)
      else .invalid (.cellUBoundsMismatch stripIndex cellIndex)

set_option genInjectivity false in
private inductive StripOutcome {n : Nat} (strip : RawDeformationStrip n) where
  | invalid (reason : DeformationInvalidReason n)
  | inconclusive (unresolved : List UnresolvedDeformationEnd)
  | certified (cert : CertifiedStrip strip)

/-- Validate and certify endpoint clearances for a single `u`-strip. -/
private def prepareStrip {n : Nat} (stripIndex : Nat) (budget : Nat)
    (strip : RawDeformationStrip n) : StripOutcome strip :=
  if hUOrd : strip.uStart < strip.uStop then
    match hCells : strip.cells with
    | [] => .invalid (.emptyStripCells stripIndex)
    | headCell :: tailCells =>
        match checkStripCellChain stripIndex 0 strip.uStart strip.uStop (headCell :: tailCells) with
        | .invalid r => .invalid r
        | .ok ch =>
            let leftPiece := headCell.evalAtT headCell.tStart
            let rightPiece := ch.lastCell.evalAtT ch.lastCell.tStop
            let leftRes := certifyIntervalClearance leftPiece
              (headCell.evalAtT_hermitian ch.firstHerm headCell.tStart)
              budget strip.uStart strip.uStop hUOrd.le
            let rightRes := certifyIntervalClearance rightPiece
              (ch.lastCell.evalAtT_hermitian ch.lastHerm ch.lastCell.tStop)
              budget strip.uStart strip.uStop hUOrd.le
            match leftRes, rightRes with
            | .singular uBad _ ep idx zD outEq, _ =>
                .invalid (.endpointSingular stripIndex false uBad (leftPiece.eval uBad) _ ep idx zD outEq)
            | _, .singular uBad _ ep idx zD outEq =>
                .invalid (.endpointSingular stripIndex true uBad (rightPiece.eval uBad) _ ep idx zD outEq)
            | .inconclusive lUnres _, .inconclusive rUnres _ =>
                .inconclusive [⟨stripIndex, false, lUnres⟩, ⟨stripIndex, true, rUnres⟩]
            | .inconclusive lUnres _, .certified _ =>
                .inconclusive [⟨stripIndex, false, lUnres⟩]
            | .certified _, .inconclusive rUnres _ =>
                .inconclusive [⟨stripIndex, true, rUnres⟩]
            | .certified lClear, .certified rClear =>
                .certified ⟨hUOrd, headCell, tailCells, hCells, ch, lClear, rClear⟩
  else
    .invalid (.badUOrder stripIndex strip.uStart strip.uStop hUOrd)

set_option genInjectivity false in
private inductive GridOutcome {n : Nat} (head : RawDeformationStrip n) (rest : List (RawDeformationStrip n)) where
  | invalid (reason : DeformationInvalidReason n)
  | inconclusive (unresolved : List UnresolvedDeformationEnd)
  | certified (headCert : CertifiedStrip head) (grid : CertifiedDeformationGrid head headCert rest)

/-- Validate and certify an entire nonempty list of `u`-strips, retaining ALL unresolved strips on inconclusivity. -/
private def prepareGrid {n : Nat} (stripIndex : Nat) (budget : Nat) :
    (head : RawDeformationStrip n) → (rest : List (RawDeformationStrip n)) → GridOutcome head rest
  | strip, [] =>
      match prepareStrip stripIndex budget strip with
      | .invalid r => .invalid r
      | .inconclusive u => .inconclusive u
      | .certified c => .certified c (.single c)
  | strip, next :: rest =>
      match prepareStrip stripIndex budget strip, prepareGrid (stripIndex + 1) budget next rest with
      | .invalid r, _ => .invalid r
      | _, .invalid r => .invalid r
      | .inconclusive u1, .inconclusive u2 => .inconclusive (u1 ++ u2)
      | .inconclusive u1, .certified _ _ => .inconclusive u1
      | .certified _, .inconclusive u2 => .inconclusive u2
      | .certified c, .certified nextCert tailGrid =>
          if hUJoin : strip.uStop = next.uStart then
            match decideMatrixEq
                ((c.headCell.evalSlice strip.uStop).eval c.headCell.tStart)
                ((nextCert.headCell.evalSlice next.uStart).eval nextCert.headCell.tStart),
              decideMatrixEq
                ((c.sliceChain strip.uStop).lastPiece.eval (c.sliceChain strip.uStop).lastPiece.stop)
                ((nextCert.sliceChain next.uStart).lastPiece.eval
                  (nextCert.sliceChain next.uStart).lastPiece.stop) with
            | isTrue hL, isTrue hR => .certified c (.cons c hUJoin hL hR tailGrid)
            | _, _ => .invalid (.uJoinMismatch stripIndex)
          else .invalid (.uJoinMismatch stripIndex)

/-- Executable preparation of a 2D Hermitian path deformation with typed invalid, inconclusive, or certified outcome. -/
def prepareDeformation {n : Nat} (raw : RawDeformation n) (request : DeformationRequest) :
    DeformationOutcome raw request :=
  match hStrips : raw.strips with
  | [] => .invalid .emptyStrips
  | headStrip :: tailStrips =>
      match prepareGrid 0 request.clearanceBudget headStrip tailStrips with
      | .invalid r => .invalid r
      | .inconclusive unresolved => .inconclusive unresolved request.clearanceBudget .clearanceBudgetExhausted
      | .certified headCert grid => .certified ⟨headStrip, headCert, tailStrips, hStrips, grid⟩

end Purelib.LinearAlgebra.SpectralFlow.Deformation
