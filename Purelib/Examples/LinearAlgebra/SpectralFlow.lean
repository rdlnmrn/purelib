module

public import Purelib.LinearAlgebra.SpectralFlow
public import Purelib.Polynomial.Laurent.Matrix
public import Purelib.Approximation.Gaussian.Trigonometric.Name
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Negative
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Worked examples of constructive finite spectral flow and index comparisons

Demonstrates end-to-end construction chains for piecewise-polynomial Hermitian
matrix paths of arbitrary dimension `n` (including `n = 0`), covering crossing
inventories, signed spectral flow, independent rectangular suspension winding,
geometrically compared rational-circle Laurent boundary index models, and
endpoint-gapped 2D deformations with internal nontransverse slices.
-/

public section

namespace Purelib.Examples.LinearAlgebra.SpectralFlow

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_succ sumFin_ite_eq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.LinearAlgebra.SpectralFlow
open Purelib.LinearAlgebra.SpectralFlow.Crossings
open Purelib.LinearAlgebra.SpectralFlow.Suspension
  (suspensionWindingOfClear suspensionWindingOfClear_eq_inertia_diff)
open Purelib.LinearAlgebra.SpectralFlow.Index
open Purelib.LinearAlgebra.SpectralFlow.Index.Direct
open Purelib.LinearAlgebra.SpectralFlow.BulkBoundary
open Purelib.LinearAlgebra.SpectralFlow.Deformation
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.LinearAlgebra.Symplectic hiding PolyMatrix
open Purelib.LinearAlgebra.SpectralFlow.Maslov
open Purelib.Polynomial.Laurent.Basic (LaurentPolynomial)
open Purelib.Polynomial.Laurent.Matrix hiding PolyMatrix

/-! ## Compact exact polynomial and Hermitian matrix builders -/

/-- Constant real-rational dense Gaussian polynomial `c`. -/
@[expose] def polyConst (c : Rational) : DensePolynomial Canonical :=
  ⟨[⟨c, 0⟩]⟩

/-- Linear real-rational dense Gaussian polynomial `a * t + b`. -/
@[expose] def polyLinear (a b : Rational) : DensePolynomial Canonical :=
  ⟨[⟨a, 0⟩, ⟨b, 0⟩]⟩

/-- Quadratic real-rational dense Gaussian polynomial `a * t^2 + b * t + c`. -/
@[expose] def polyQuad (a b c : Rational) : DensePolynomial Canonical :=
  ⟨[⟨a, 0⟩, ⟨b, 0⟩, ⟨c, 0⟩]⟩

/-- `1 × 1` polynomial matrix `[p]`. -/
@[expose] def polyMat1 (p : DensePolynomial Canonical) : PolyMatrix 1 :=
  matrixOfFn fun _ _ => p

/-- `2 × 2` polynomial matrix `[[a, b], [c, d]]`. -/
@[expose] def polyMat2 (a b c d : DensePolynomial Canonical) : PolyMatrix 2 :=
  matrixOfFn fun r cIdx =>
    match r.val, cIdx.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

/-- `2 × 2` diagonal polynomial matrix `diag(a, b)`. -/
@[expose] def polyDiag2 (a b : DensePolynomial Canonical) : PolyMatrix 2 :=
  polyMat2 a 0 0 b

/-- `3 × 3` diagonal polynomial matrix `diag(a, b, c)`. -/
@[expose] def polyDiag3 (a b c : DensePolynomial Canonical) : PolyMatrix 3 :=
  matrixOfFn fun r cIdx =>
    if r = cIdx then
      match r.val with
      | 0 => a
      | 1 => b
      | _ => c
    else 0

/-! ## Basic 1D and nondiagonal worked paths -/

/-- Upward crossing path `H(t) = [t]` on `[-1, 1]`. -/
@[expose] def linearUpPath : List (RawPiece 1) :=
  [⟨-1, 1, polyMat1 (polyLinear 1 0)⟩]

/-- Downward crossing path `H(t) = [-t]` on `[-1, 1]`. -/
@[expose] def linearDownPath : List (RawPiece 1) :=
  [⟨-1, 1, polyMat1 (polyLinear (-1) 0)⟩]

/-- Nondiagonal path `H(t) = [[t + 1, 1], [1, t + 1]]` on `[-1, 1]`
with one zero crossing at `t = 0` inside `[-1, 1]` and another at `t = -2` outside. -/
@[expose] def nondiagonalShiftPath : List (RawPiece 2) :=
  [⟨-1, 1, polyMat2 (polyLinear 1 1) (polyConst 1) (polyConst 1) (polyLinear 1 1)⟩]

/-- Two-piece path with a transverse zero at the join `t = 0`:
`[t]` on `[-1, 0]` and `[t + t^2]` on `[0, 1]`, with matching kernel derivatives. -/
@[expose] def singularJoinPath : List (RawPiece 1) :=
  [⟨-1, 0, polyMat1 (polyLinear 1 0)⟩, ⟨0, 1, polyMat1 (polyQuad 1 1 0)⟩]

/-! ## Worked 2D deformations -/

/-- Internal creation/annihilation deformation `diag(t^2 + u - 1/4, 1)` on `t ∈ [-1, 1]`, `u ∈ [0, 1/2]`.
The `u = 0` slice has two opposite crossings, `u = 1/4` is nontransverse, and `u = 1/2` has none. -/
@[expose] def annihilationDeformation : RawDeformation 2 :=
  let u1Coeff : PolyMatrix 2 := polyDiag2 (polyConst 1) 0
  let u0Coeff : PolyMatrix 2 := polyDiag2 (polyQuad 1 0 (-(1 : Rational) / 4)) (polyConst 1)
  RawDeformation.singleCell ⟨0, (1 : Rational) / 2, -1, 1, [u1Coeff, u0Coeff]⟩

/-- Explicit unipotent congruence deformation `P(u)* diag(t, 1) P(u)` with `P(u) = [[1, u], [0, 1]]`
on `t ∈ [-1, 1]`, `u ∈ [0, 1]`, giving `[[t, t u], [t u, t u^2 + 1]]` with nonconstant endpoint gaps. -/
@[expose] def unipotentCongruenceDeformation : RawDeformation 2 :=
  let u2Coeff : PolyMatrix 2 := polyMat2 0 0 0 (polyLinear 1 0)
  let u1Coeff : PolyMatrix 2 := polyMat2 0 (polyLinear 1 0) (polyLinear 1 0) 0
  let u0Coeff : PolyMatrix 2 := polyMat2 (polyLinear 1 0) 0 0 (polyConst 1)
  RawDeformation.singleCell ⟨0, 1, -1, 1, [u2Coeff, u1Coeff, u0Coeff]⟩

/-! ## Dimension-generic family `H_n(t) = t * I_n` on `[-1, 1]` for every `n : Nat` -/

/-- `n × n` scalar-identity polynomial path `H_n(t) = t * I_n` on `[-1, 1]`, valid for all `n : Nat`
including `n = 0`. -/
@[expose] def diagLinearPiece (n : Nat) : RawPiece n :=
  ⟨-1, 1, matrixOfFn fun r c => if r = c then polyLinear 1 0 else 0⟩

/-- `diagLinearPiece n` is coefficientwise Hermitian for every `n : Nat`. -/
theorem diagLinearPiece_hermitian (n : Nat) : CoefficientHermitian (diagLinearPiece n) := by
  intro r c
  change (matrixOfFn (n := n) (fun i j => if i = j then polyLinear 1 0 else 0) r c).normalize =
    (Conjugate.polynomial
      (matrixOfFn (n := n) (fun i j => if i = j then polyLinear 1 0 else 0) c r)).normalize
  rw [matrixOfFn_apply, matrixOfFn_apply]
  by_cases h : r = c
  · subst h
    rw [ite_eq_left rfl]
    decide +kernel
  · have hSym : c ≠ r := fun eq => h eq.symm
    rw [ite_eq_right h, ite_eq_right hSym]
    decide +kernel

/-- Checked single-piece Hermitian chain for `diagLinearPiece n` in arbitrary dimension `n : Nat`. -/
@[expose] def diagLinearChain (n : Nat) : Chain [diagLinearPiece n] :=
  .single (by decide : (-1 : Rational) < 1) (diagLinearPiece_hermitian n)

/-- Sign counts of a constant family `Fin n → Rational`. -/
private theorem ofFamily_const (n : Nat) (c : Rational) :
    SignCounts.ofFamily (fun _ : Fin n => c) =
      if c < 0 then ⟨0, n, 0⟩ else if 0 < c then ⟨n, 0, 0⟩ else ⟨0, 0, n⟩ := by
  induction n with
  | zero =>
      by_cases hNeg : c < 0
      · rw [ite_eq_left hNeg]; rfl
      · rw [ite_eq_right hNeg]
        by_cases hPos : 0 < c
        · rw [ite_eq_left hPos]; rfl
        · rw [ite_eq_right hPos]; rfl
  | succ k ih =>
      change (if c < 0 then _ else if 0 < c then _ else _ : SignCounts) = _
      by_cases hNeg : c < 0
      · rw [ite_eq_left hNeg] at ih
        rw [ite_eq_left hNeg, ite_eq_left hNeg]
        change SignCounts.mk (SignCounts.ofFamily (fun _ : Fin k => c)).positive
          ((SignCounts.ofFamily (fun _ : Fin k => c)).negative + 1)
          (SignCounts.ofFamily (fun _ : Fin k => c)).zero = ⟨0, k + 1, 0⟩
        rw [ih]
      · rw [ite_eq_right hNeg] at ih
        rw [ite_eq_right hNeg, ite_eq_right hNeg]
        by_cases hPos : 0 < c
        · rw [ite_eq_left hPos] at ih
          rw [ite_eq_left hPos, ite_eq_left hPos]
          change SignCounts.mk ((SignCounts.ofFamily (fun _ : Fin k => c)).positive + 1)
            (SignCounts.ofFamily (fun _ : Fin k => c)).negative
            (SignCounts.ofFamily (fun _ : Fin k => c)).zero = ⟨k + 1, 0, 0⟩
          rw [ih]
        · rw [ite_eq_right hPos] at ih
          rw [ite_eq_right hPos, ite_eq_right hPos]
          change SignCounts.mk (SignCounts.ofFamily (fun _ : Fin k => c)).positive
            (SignCounts.ofFamily (fun _ : Fin k => c)).negative
            ((SignCounts.ofFamily (fun _ : Fin k => c)).zero + 1) = ⟨0, 0, k + 1⟩
          rw [ih]

/-- Evaluate `diagLinearPiece n` at any `t : Rational`: it equals `t * I_n`. -/
theorem diagLinearPiece_eval (n : Nat) (t : Rational) :
    (diagLinearPiece n).eval t = Multiplication.scaleIdentity (n := n) ⟨t, 0⟩ := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [RawPiece.eval, Evaluation.evalMatrix_apply, Multiplication.scaleIdentity_apply]
  change (matrixOfFn (n := n) (fun i j => if i = j then polyLinear 1 0 else 0) r c).eval ⟨t, 0⟩ = _
  rw [matrixOfFn_apply]
  by_cases h : r = c
  · rw [ite_eq_left h, ite_eq_left h]
    change (((0 : Canonical) * ⟨t, 0⟩ + ⟨1, 0⟩) * ⟨t, 0⟩ + ⟨0, 0⟩) = ⟨t, 0⟩
    apply Gaussian.Basic.ext
    · change ((0 * t - 0 * 0 + 1) * t - (0 * 0 + 0 * t + 0) * 0 + 0) = t
      ring1
    · change ((0 * t - 0 * 0 + 1) * 0 + (0 * 0 + 0 * t + 0) * t + 0) = 0
      ring1
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- Helper: transport `signCounts` across matrix equality to a scalar-identity matrix. -/
private theorem signCounts_eq_of_scaleIdentity {n : Nat} {A : SquareMatrix Canonical n} {c : Rational}
    (hEq : A = Multiplication.scaleIdentity (n := n) ⟨c, 0⟩)
    (hA : IsHermitian A) (dA : Diagonalization A) :
    dA.signCounts = SignCounts.ofFamily (fun _ : Fin n => c) := by
  subst hEq
  have diagonal : IsDiagonal (Multiplication.scaleIdentity (n := n) (⟨c, 0⟩ : Canonical)) := fun _ _ ne => by
    rw [Multiplication.scaleIdentity_apply, ite_eq_right ne]
  have hSame := Diagonalization.signCounts_eq hA dA (Diagonalization.ofDiagonal dA.history diagonal)
  rw [hSame]
  apply SignCounts.ofFamily_congr
  intro i
  change (Multiplication.scaleIdentity (n := n) (⟨c, 0⟩ : Canonical) i i).re = c
  rw [Multiplication.scaleIdentity_apply, ite_eq_left rfl]

/-- Negative inertia of `diagLinearPiece n` at `t = -1` is `n` (and nullity is `0`). -/
theorem diagLinear_start_signCounts (n : Nat) :
    (Diagonalization.build ((diagLinearPiece n).eval (-1))
      ((diagLinearPiece n).eval_hermitian (diagLinearChain n).headHermitian (-1))).signCounts =
      ⟨0, n, 0⟩ := by
  rw [signCounts_eq_of_scaleIdentity (diagLinearPiece_eval n (-1))
    ((diagLinearPiece n).eval_hermitian (diagLinearChain n).headHermitian (-1)),
    ofFamily_const, ite_eq_left (by decide : (-1 : Rational) < 0)]

/-- Negative inertia of `diagLinearPiece n` at `t = 1` is `0` (and nullity is `0`). -/
theorem diagLinear_end_signCounts (n : Nat) :
    (Diagonalization.build ((diagLinearPiece n).eval 1)
      ((diagLinearPiece n).eval_hermitian (diagLinearChain n).lastHermitian 1)).signCounts =
      ⟨n, 0, 0⟩ := by
  rw [signCounts_eq_of_scaleIdentity (diagLinearPiece_eval n 1)
    ((diagLinearPiece n).eval_hermitian (diagLinearChain n).lastHermitian 1),
    ofFamily_const, ite_eq_right (by decide : ¬ (1 : Rational) < 0),
    ite_eq_left (by decide : (0 : Rational) < 1)]

/-- Left endpoint clearance for `diagLinearChain n` in arbitrary dimension `n : Nat`. -/
def diagLinear_startClear (n : Nat) :
    EndpointClear (Diagonalization.build ((diagLinearPiece n).eval (diagLinearPiece n).start)
      ((diagLinearPiece n).eval_hermitian (diagLinearChain n).headHermitian (diagLinearPiece n).start)) :=
  endpointClearOfZeroNullity _ (congrArg SignCounts.zero (diagLinear_start_signCounts n))

/-- Right endpoint clearance for `diagLinearChain n` in arbitrary dimension `n : Nat`. -/
def diagLinear_endClear (n : Nat) :
    EndpointClear (Diagonalization.build ((diagLinearChain n).lastPiece.eval (diagLinearChain n).lastPiece.stop)
      ((diagLinearChain n).lastPiece.eval_hermitian (diagLinearChain n).lastHermitian
        (diagLinearChain n).lastPiece.stop)) :=
  endpointClearOfZeroNullity _ (congrArg SignCounts.zero (diagLinear_end_signCounts n))

/-- Dimension-generic suspension winding theorem for `H_n(t) = t * I_n` on `[-1, 1]`
for every `n : Nat` (including `n = 0`): `winding = n`. -/
theorem diagLinear_suspensionWinding (n : Nat) (ε : Rational) (εPos : 0 < ε) :
    suspensionWindingOfClear (diagLinearChain n) (diagLinear_startClear n) (diagLinear_endClear n) ε εPos =
      (n : Int) := by
  rw [suspensionWindingOfClear_eq_inertia_diff]
  have hS := congrArg SignCounts.negative (diagLinear_start_signCounts n)
  have hE := congrArg SignCounts.negative (diagLinear_end_signCounts n)
  change ((Diagonalization.build ((diagLinearPiece n).eval (-1))
      ((diagLinearPiece n).eval_hermitian (diagLinearChain n).headHermitian (-1))).signCounts.negative : Int) -
    ((Diagonalization.build ((diagLinearPiece n).eval 1)
      ((diagLinearPiece n).eval_hermitian (diagLinearChain n).lastHermitian 1)).signCounts.negative : Int) = (n : Int)
  rw [hS, hE]
  change (n : Int) - (0 : Int) = (n : Int)
  omega0

/-- Dimension-generic Laurent boundary index theorem for `H_n(t) = t * I_n` on `[-1, 1]`
for every `n : Nat` (including `n = 0`): `boundaryIndex = -n`. -/
theorem diagLinear_boundaryIndex (n : Nat) :
    (SuspensionLaurentModel.prepareOfClear (diagLinearChain n)).boundaryIndex = -(n : Int) := by
  rw [SuspensionLaurentModel.boundaryIndex_eq_neg_suspensionWinding
    (diagLinearChain n) (diagLinear_startClear n) (diagLinear_endClear n) 1 (by decide),
    diagLinear_suspensionWinding n 1 (by decide)]

/-! ## M8 algebraic, congruence, closed-loop, threshold, and Weyl worked examples -/

/-- Direct-sum worked path `diag(t) ⊕ diag(-t, t)` on `[-1, 1]`. -/
@[expose] def directSumExamplePath : List (RawPiece (1 + 2)) :=
  [directSumPiece ⟨-1, 1, polyMat1 (polyLinear 1 0)⟩
    ⟨-1, 1, polyDiag2 (polyLinear (-1) 0) (polyLinear 1 0)⟩]

/-- Negated nondiagonal shift path `-([[t + 1, 1], [1, t + 1]])` on `[-1, 1]`. -/
@[expose] def negatedShiftPath : List (RawPiece 2) :=
  nondiagonalShiftPath.map negPiece

/-- Non-unipotent polynomial basis `P(t) = [[2, t], [0, 3]]` (determinant `6 ≠ 0` everywhere). -/
@[expose] def nonUnipotentBasis : PolyMatrix 2 :=
  polyMat2 (polyConst 2) (polyLinear 1 0) 0 (polyConst 3)

/-- General 1D non-unipotent congruence `P(t)* diag(t, 1) P(t)` on `[-1, 1]`,
giving `[[4 t, 2 t^2], [2 t^2, t^3 + 9]]` with determinant `36 t`. -/
@[expose] def nonUnipotentCongruencePath : List (RawPiece 2) :=
  [congruencePiece nonUnipotentBasis
    ⟨-1, 1, polyDiag2 (polyLinear 1 0) (polyConst 1)⟩]

/-- Closed-loop Hermitian path `diag(t(1 - t) + 1/2, t(1 - t) - 1/2)` on `[0, 1]` with matching endpoints. -/
@[expose] def closedLoopPath : List (RawPiece 2) :=
  [⟨0, 1, polyDiag2 (polyQuad (-1) 1 ((1 : Rational) / 2)) (polyQuad (-1) 1 (-(1 : Rational) / 2))⟩]

/-- Weyl monotonicity lower path `H₁(t) = diag(t, 1)` on `[-1/4, 1]`. -/
@[expose] def weylLowerPath : List (RawPiece 2) :=
  [⟨-(1 : Rational) / 4, 1, polyDiag2 (polyLinear 1 0) (polyConst 1)⟩]

/-- Weyl monotonicity upper path `H₂(t) = diag(t + 1/2, 2)` on `[-1/4, 1]`. -/
@[expose] def weylUpperPath : List (RawPiece 2) :=
  [⟨-(1 : Rational) / 4, 1, polyDiag2 (polyLinear 1 ((1 : Rational) / 2)) (polyConst 2)⟩]

/-- Dimension-generic direct-sum boundary-index additivity on `H_m ⊕ H_n` for arbitrary `m, n : Nat`. -/
theorem diagLinear_directSum_boundaryIndex (m n : Nat) :
    (SuspensionLaurentModel.prepareOfClear
      (directSumChain (diagLinearChain m) (diagLinearChain n) (.cons rfl rfl .nil))).boundaryIndex =
      -((m : Int) + (n : Int)) := by
  rw [boundaryIndex_directSum (diagLinearChain m) (diagLinearChain n) (.cons rfl rfl .nil),
    diagLinear_boundaryIndex m, diagLinear_boundaryIndex n]
  ring1

/-- Dimension-generic negation boundary-index law on `-H_n` for arbitrary `n : Nat`. -/
theorem diagLinear_neg_boundaryIndex (n : Nat) :
    (SuspensionLaurentModel.prepareOfClear (negChain (diagLinearChain n))).boundaryIndex = (n : Int) := by
  rw [boundaryIndex_neg_eq_neg (diagLinearChain n)
    (congrArg SignCounts.zero (diagLinear_start_signCounts n))
    (congrArg SignCounts.zero (diagLinear_end_signCounts n)),
    diagLinear_boundaryIndex n]
  ring1

/-! ## M9 higher-order isolated crossings and mixed-order peeling worked examples -/

/-- Monomial real-rational dense Gaussian polynomial `c * t^m`. -/
@[expose] def polyMonomial (c : Rational) (m : Nat) : DensePolynomial Canonical :=
  DensePolynomial.constant ⟨c, 0⟩ * polyPow (polyLinear 1 0) m

/-- Even order-2 tangency path `[t^2]` on `[-1, 1]` (zero jump, determinant order `2`). -/
@[expose] def evenOrder2Path : List (RawPiece 1) :=
  [⟨-1, 1, polyMat1 (polyMonomial 1 2)⟩]

/-- Odd order-3 upward crossing path `[t^3]` on `[-1, 1]` (jump `+1`, determinant order `3`). -/
@[expose] def oddOrder3UpPath : List (RawPiece 1) :=
  [⟨-1, 1, polyMat1 (polyMonomial 1 3)⟩]

/-- Odd order-3 downward crossing path `[-t^3]` on `[-1, 1]` (jump `-1`, determinant order `3`). -/
@[expose] def oddOrder3DownPath : List (RawPiece 1) :=
  [⟨-1, 1, polyMat1 (polyMonomial (-1) 3)⟩]

/-- Even order-4 tangency path `[t^4]` on `[-1, 1]` (zero jump, determinant order `4`). -/
@[expose] def evenOrder4Path : List (RawPiece 1) :=
  [⟨-1, 1, polyMat1 (polyMonomial 1 4)⟩]

/-- Mixed-order simultaneous crossing `diag(t, t^2, t^3)` on `[-1, 1]`
(kernel multiplicity `3`, determinant vanishing order `6`, net jump `+2`). -/
@[expose] def mixedOrderPeelPath : List (RawPiece 3) :=
  [⟨-1, 1, polyDiag3 (polyMonomial 1 1) (polyMonomial 1 2) (polyMonomial 1 3)⟩]

/-! ## M10 algebraic-root completeness and sufficiency worked examples -/

/-- Scalar path `[t^2 - 2]` on `[1, 2]` with a single simple irrational root `√2 ∈ (1, 2)`
and no rational root, exercising complex-strip clearance and `enclosingBoxLoop.winding = 1`. -/
@[expose] def irrationalSqrt2StripPath : List (RawPiece 1) :=
  [⟨1, 2, polyMat1 (polyQuad 1 0 (-2))⟩]

/-- Two-crossing path `[t^2 - 1/16]` on `[-1, 1]` with nearby roots at `-1/4` and `+1/4`
(net spectral flow `0`, one downward and one upward crossing), exercising sufficiency depth sizing. -/
@[expose] def twoRootClusterPath : List (RawPiece 1) :=
  [⟨-1, 1, polyMat1 (polyQuad 1 0 (-(1 : Rational) / 16))⟩]

/-! ## M11 1D unitary Cayley-transform winding worked examples -/

/-- Dimension-generic 1D Cayley winding theorem for `H_n(t) = t * I_n` on `[-1, 1]`
for every `n : Nat` (including `n = 0`): `cayleyWinding = n`. -/
theorem diagLinear_cayleyWinding (n : Nat) :
    Cayley.cayleyWindingOfClear (diagLinearChain n) (diagLinear_startClear n) (diagLinear_endClear n) = (n : Int) :=
  (Cayley.cayleyWindingOfClear_eq_suspensionWindingOfClear (diagLinearChain n)
    (diagLinear_startClear n) (diagLinear_endClear n) 1 (by decide)).trans
    (diagLinear_suspensionWinding n 1 (by decide))

/-! ## A2 constructive Maslov index and Robbin–Salamon crossing worked examples -/

/-- Sum over `Fin 1` equals the unique `0` entry. -/
private theorem sumFin1 {K : Type} [CommRing K] (f : Fin 1 → K) : sumFin f = f 0 := by
  rw [sumFin_succ]; change f 0 + 0 = f 0; exact add_zero _

/-- Exact action gap `‖(±I_n) v‖² ≥ 1 * ‖v‖²` for `diagLinearChain n` at endpoints `t = ±1`. -/
private theorem diagLinear_endpoint_gap (n : Nat) (sgn : Rational) (hSgn : sgn ^ 2 = 1)
    (v : Data.Vector Canonical n) :
    (1 : Rational) * Norm.vector v ≤
      Norm.vector (Multiplication.matrixVector
        (Multiplication.scaleIdentity (⟨sgn, 0⟩ : Canonical)) v) := by
  have hEq : Norm.vector (Multiplication.matrixVector
      (Multiplication.scaleIdentity (⟨sgn, 0⟩ : Canonical)) v) = Norm.vector v := by
    unfold Norm.vector
    apply sumFin_congr; intro r
    rw [Multiplication.matrixVector_apply]
    have hRow : sumFin
        (fun k : Fin n => (Multiplication.scaleIdentity (⟨sgn, 0⟩ : Canonical) : SquareMatrix Canonical n) r k * v k) =
        (⟨sgn, 0⟩ : Canonical) * v r := by
      have hIf : sumFin
          (fun k : Fin n =>
            (Multiplication.scaleIdentity (⟨sgn, 0⟩ : Canonical) : SquareMatrix Canonical n) r k * v k) =
          sumFin (fun k : Fin n => if k = r then (⟨sgn, 0⟩ : Canonical) * v r else 0) := by
        apply sumFin_congr; intro k
        rw [Multiplication.scaleIdentity_apply]
        by_cases h : k = r
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
      rw [hIf, sumFin_ite_eq]
    rw [hRow, Gaussian.Norm.Basic.normSq_mul]
    have hN : Gaussian.Norm.Basic.normSq (⟨sgn, 0⟩ : Canonical) = 1 := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      calc sgn * sgn + (0 : Rational) * 0 = sgn ^ 2 := by ring1
        _ = 1 := hSgn
    rw [hN, one_mul]
  rw [hEq, one_mul]

/-- Example A2.1: 1D Lagrangian rotation `(t, 1)` in `ℝ²` on `[-1, 1]` with Maslov index `1`. -/
@[expose] def maslov1DRotationPath :
    LagrangianPath (ofHermitianHead (diagLinearChain 1) :: ofHermitianTail (diagLinearChain 1)) :=
  ofHermitianChain (diagLinearChain 1)

/-- Start endpoint action gap for `maslov1DRotationPath`. -/
theorem maslov1DRotation_startGap (v : Data.Vector Canonical 1) :
    (1 : Rational) * Norm.vector v ≤ Norm.vector (Multiplication.matrixVector maslov1DRotationPath.startX v) := by
  have hX : maslov1DRotationPath.startX = Multiplication.scaleIdentity (⟨-1, 0⟩ : Canonical) := by
    clear v; apply SquareMatrix.matrix_ext; decide +kernel
  rw [hX]
  exact diagLinear_endpoint_gap 1 (-1) (by decide) v

/-- Stop endpoint action gap for `maslov1DRotationPath`. -/
theorem maslov1DRotation_stopGap (v : Data.Vector Canonical 1) :
    (1 : Rational) * Norm.vector v ≤ Norm.vector (Multiplication.matrixVector maslov1DRotationPath.stopX v) := by
  have hX : maslov1DRotationPath.stopX = Multiplication.scaleIdentity (⟨1, 0⟩ : Canonical) := by
    clear v; apply SquareMatrix.matrix_ext; decide +kernel
  rw [hX]
  exact diagLinear_endpoint_gap 1 1 (by decide) v

/-- Certified Maslov index of the 1D Lagrangian rotation `(t, 1)` on `[-1, 1]` equals `1`. -/
theorem maslov1DRotation_index :
    maslovIndex maslov1DRotationPath 1 1 (by decide) (by decide)
      maslov1DRotation_startGap maslov1DRotation_stopGap = 1 := by
  have hS : ∀ v, (1 : Rational) * Norm.vector v ≤
      Norm.vector (Multiplication.matrixVector ((diagLinearPiece 1).eval (diagLinearPiece 1).start) v) := by
    intro v
    have hEq : (diagLinearPiece 1).eval (diagLinearPiece 1).start = maslov1DRotationPath.startX :=
      (ofHermitianChain_startX (diagLinearChain 1)).symm
    rw [hEq]; exact maslov1DRotation_startGap v
  have hE : ∀ v, (1 : Rational) * Norm.vector v ≤
      Norm.vector (Multiplication.matrixVector
        ((diagLinearChain 1).lastPiece.eval (diagLinearChain 1).lastPiece.stop) v) := by
    intro v
    have hEq : (diagLinearChain 1).lastPiece.eval (diagLinearChain 1).lastPiece.stop = maslov1DRotationPath.stopX :=
      (ofHermitianChain_stopX (diagLinearChain 1)).symm
    rw [hEq]; exact maslov1DRotation_stopGap v
  have hC := maslovIndex_ofHermitianChain (diagLinearChain 1) 1 1 (by decide) (by decide) hS hE
  have hIn := Cayley.cayleyWinding_eq_inertia_diff (diagLinearChain 1) 1 1 (by decide) (by decide) hS hE
  unfold maslov1DRotationPath
  rw [hC, hIn]
  have hStart := congrArg SignCounts.negative (diagLinear_start_signCounts 1)
  have hEnd := congrArg SignCounts.negative (diagLinear_end_signCounts 1)
  change ((Diagonalization.build ((diagLinearPiece 1).eval (-1))
      ((diagLinearPiece 1).eval_hermitian (diagLinearChain 1).headHermitian (-1))).signCounts.negative : Int) -
    ((Diagonalization.build ((diagLinearPiece 1).eval 1)
      ((diagLinearPiece 1).eval_hermitian (diagLinearChain 1).lastHermitian 1)).signCounts.negative : Int) = 1
  rw [hStart, hEnd]
  decide

/-- Symmetric `2 × 2` off-diagonal shear matrix `[[0, 1/2], [1/2, 0]]`. -/
@[expose] def coupledShearMatrix : SquareMatrix Canonical 2 :=
  matrixOfFn fun r c => if r = c then 0 else ⟨(1 : Rational) / 2, 0⟩

/-- `coupledShearMatrix` is Hermitian. -/
theorem coupledShearMatrix_hermitian : IsHermitian coupledShearMatrix := by
  unfold IsHermitian; decide +kernel

/-- Unitary `2 × 2` swap matrix `[[0, 1], [1, 0]]`. -/
@[expose] def swapUnitaryMatrix : SquareMatrix Canonical 2 :=
  matrixOfFn fun r c => if r = c then 0 else 1

/-- `swapUnitaryMatrix` is unitary (`U^* U = I_2`). -/
theorem swapUnitaryMatrix_unitary :
    Multiplication.mul (adjoint swapUnitaryMatrix) swapUnitaryMatrix = Multiplication.identity := by
  apply SquareMatrix.matrix_ext; decide +kernel

/-- Base 2D Lagrangian path `(t * I_2, I_2)` on `[-1, 1]` with Maslov index `2`. -/
@[expose] def maslov2DBasePath :
    LagrangianPath (ofHermitianHead (diagLinearChain 2) :: ofHermitianTail (diagLinearChain 2)) :=
  ofHermitianChain (diagLinearChain 2)

/-- Start endpoint action gap for `maslov2DBasePath`. -/
theorem maslov2DBase_startGap (v : Data.Vector Canonical 2) :
    (1 : Rational) * Norm.vector v ≤ Norm.vector (Multiplication.matrixVector maslov2DBasePath.startX v) := by
  have hX : maslov2DBasePath.startX = Multiplication.scaleIdentity (⟨-1, 0⟩ : Canonical) := by
    clear v; apply SquareMatrix.matrix_ext; decide +kernel
  rw [hX]
  exact diagLinear_endpoint_gap 2 (-1) (by decide) v

/-- Stop endpoint action gap for `maslov2DBasePath`. -/
theorem maslov2DBase_stopGap (v : Data.Vector Canonical 2) :
    (1 : Rational) * Norm.vector v ≤ Norm.vector (Multiplication.matrixVector maslov2DBasePath.stopX v) := by
  have hX : maslov2DBasePath.stopX = Multiplication.scaleIdentity (⟨1, 0⟩ : Canonical) := by
    clear v; apply SquareMatrix.matrix_ext; decide +kernel
  rw [hX]
  exact diagLinear_endpoint_gap 2 1 (by decide) v

/-- Example A2.2: 2D coupled symplectic-shear Lagrangian path
`X(t) = [[t, 0], [0, t]]`, `Y(t) = [[1, t/2], [t/2, 1]]` on `[-1, 1]`. -/
@[expose] def maslov2DCoupledShearPath :
    LagrangianPath
      ((ofHermitianHead (diagLinearChain 2) :: ofHermitianTail (diagLinearChain 2)).map
        (LagrangianPiece.applySymplectic
          (SymplecticBlock.lowerShear coupledShearMatrix coupledShearMatrix_hermitian))) :=
  maslov2DBasePath.applySymplectic (SymplecticBlock.lowerShear coupledShearMatrix coupledShearMatrix_hermitian)

/-- Certified Maslov index of `maslov2DCoupledShearPath` equals `2` via `maslovIndex_lowerShear`. -/
theorem maslov2DCoupledShear_index :
    maslovIndex maslov2DCoupledShearPath 1 1 (by decide) (by decide)
      (by unfold maslov2DCoupledShearPath; rw [startX_applyLowerShear]; exact maslov2DBase_startGap)
      (by unfold maslov2DCoupledShearPath; rw [stopX_applyLowerShear]; exact maslov2DBase_stopGap) = 2 := by
  unfold maslov2DCoupledShearPath
  rw [maslovIndex_lowerShear maslov2DBasePath coupledShearMatrix coupledShearMatrix_hermitian
    1 1 (by decide) (by decide) maslov2DBase_startGap maslov2DBase_stopGap]
  have hS : ∀ v, (1 : Rational) * Norm.vector v ≤
      Norm.vector (Multiplication.matrixVector ((diagLinearPiece 2).eval (diagLinearPiece 2).start) v) := by
    intro v
    have hEq : (diagLinearPiece 2).eval (diagLinearPiece 2).start = maslov2DBasePath.startX :=
      (ofHermitianChain_startX (diagLinearChain 2)).symm
    rw [hEq]; exact maslov2DBase_startGap v
  have hE : ∀ v, (1 : Rational) * Norm.vector v ≤
      Norm.vector (Multiplication.matrixVector
        ((diagLinearChain 2).lastPiece.eval (diagLinearChain 2).lastPiece.stop) v) := by
    intro v
    have hEq : (diagLinearChain 2).lastPiece.eval (diagLinearChain 2).lastPiece.stop = maslov2DBasePath.stopX :=
      (ofHermitianChain_stopX (diagLinearChain 2)).symm
    rw [hEq]; exact maslov2DBase_stopGap v
  have hC := maslovIndex_ofHermitianChain (diagLinearChain 2) 1 1 (by decide) (by decide) hS hE
  have hIn := Cayley.cayleyWinding_eq_inertia_diff (diagLinearChain 2) 1 1 (by decide) (by decide) hS hE
  unfold maslov2DBasePath
  rw [hC, hIn]
  have hStart := congrArg SignCounts.negative (diagLinear_start_signCounts 2)
  have hEnd := congrArg SignCounts.negative (diagLinear_end_signCounts 2)
  change ((Diagonalization.build ((diagLinearPiece 2).eval (-1))
      ((diagLinearPiece 2).eval_hermitian (diagLinearChain 2).headHermitian (-1))).signCounts.negative : Int) -
    ((Diagonalization.build ((diagLinearPiece 2).eval 1)
      ((diagLinearPiece 2).eval_hermitian (diagLinearChain 2).lastHermitian 1)).signCounts.negative : Int) = 2
  rw [hStart, hEnd]
  decide

/-- First piece of the 1D closed Lagrangian loop in `U(1)`: `(t, 1)` on `[-1, 1]`. -/
@[expose] def maslovU1Piece1 : LagrangianPiece 1 where
  start := -1
  stop := 1
  ordered := by decide
  xEntries := polyMat1 (polyLinear 1 0)
  yEntries := polyMat1 (polyConst 1)
  isotropic := fun t => by
    apply SquareMatrix.matrix_ext; intro r c
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      rw [Multiplication.mul_apply, Multiplication.mul_apply,
        sumFin1, sumFin1,
        adjoint_apply, adjoint_apply, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
      change Canonical.conj ((polyLinear 1 0).eval ⟨t, 0⟩) * (polyConst 1).eval ⟨t, 0⟩ =
        Canonical.conj ((polyConst 1).eval ⟨t, 0⟩) * (polyLinear 1 0).eval ⟨t, 0⟩
      have hX : (polyLinear 1 0).eval ⟨t, 0⟩ = ⟨t, 0⟩ := by
        unfold polyLinear DensePolynomial.eval; dsimp only
        apply Gaussian.Basic.ext
        · change ((0 * t - 0 * 0) + 1) * t - ((0 * 0 + 0 * t) + 0) * 0 + 0 = t; ring1
        · change ((0 * t - 0 * 0) + 1) * 0 + ((0 * 0 + 0 * t) + 0) * t + 0 = 0; ring1
      have hY : (polyConst 1).eval ⟨t, 0⟩ = ⟨1, 0⟩ := by
        unfold polyConst DensePolynomial.eval; dsimp only
        apply Gaussian.Basic.ext
        · change (0 * t - 0 * 0) + 1 = 1; ring1
        · change (0 * 0 + 0 * t) + 0 = 0; ring1
      rw [hX, hY]
      apply Gaussian.Basic.ext
      · change t * 1 - (-0) * 0 = 1 * t - (-0) * 0; ring1
      · change t * 0 + (-0) * 1 = 1 * 0 + (-0) * t; ring1
  gap := 1
  gap_pos := by decide
  gap_lower := fun t _ v => by
    have hY : Norm.vector (Multiplication.matrixVector
        (Evaluation.evalMatrix ⟨t, 0⟩ (polyMat1 (polyConst 1))) v) = Norm.vector v := by
      unfold Norm.vector
      rw [sumFin1, sumFin1,
        Multiplication.matrixVector_apply, sumFin1,
        Evaluation.evalMatrix_apply]
      have h1 : (polyConst 1).eval ⟨t, 0⟩ = 1 := by
        unfold polyConst DensePolynomial.eval; dsimp only
        apply Gaussian.Basic.ext
        · change (0 * t - 0 * 0) + 1 = 1; ring1
        · change (0 * 0 + 0 * t) + 0 = 0; ring1
      change Gaussian.Norm.Basic.normSq ((polyConst 1).eval ⟨t, 0⟩ * v 0) = Gaussian.Norm.Basic.normSq (v 0)
      rw [h1, one_mul]
    rw [one_mul, hY]
    have h0 := Rat.Fraction.Order.Arithmetic.add_le_add_direct
      (Norm.vector_nonnegative (Multiplication.matrixVector
        (Evaluation.evalMatrix ⟨t, 0⟩ (polyMat1 (polyLinear 1 0))) v))
      (Rat.Fraction.Order.Basic.le_refl (Norm.vector v))
    rwa [zero_add] at h0

/-- Second piece of the 1D closed Lagrangian loop in `U(1)`: `(1, 2 - t)` on `[1, 3]`,
connecting `(1, 1)` antiperiodically to `(1, -1)` (same Souriau ray as `(-1, 1)`). -/
@[expose] def maslovU1Piece2 : LagrangianPiece 1 where
  start := 1
  stop := 3
  ordered := by decide
  xEntries := polyMat1 (polyConst 1)
  yEntries := polyMat1 (polyLinear (-1) 2)
  isotropic := fun t => by
    apply SquareMatrix.matrix_ext; intro r c
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      rw [Multiplication.mul_apply, Multiplication.mul_apply,
        sumFin1, sumFin1,
        adjoint_apply, adjoint_apply, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
      change Canonical.conj ((polyConst 1).eval ⟨t, 0⟩) * (polyLinear (-1) 2).eval ⟨t, 0⟩ =
        Canonical.conj ((polyLinear (-1) 2).eval ⟨t, 0⟩) * (polyConst 1).eval ⟨t, 0⟩
      have hX : (polyConst 1).eval ⟨t, 0⟩ = ⟨1, 0⟩ := by
        unfold polyConst DensePolynomial.eval; dsimp only
        apply Gaussian.Basic.ext
        · change (0 * t - 0 * 0) + 1 = 1; ring1
        · change (0 * 0 + 0 * t) + 0 = 0; ring1
      have hY : (polyLinear (-1) 2).eval ⟨t, 0⟩ = ⟨2 - t, 0⟩ := by
        unfold polyLinear DensePolynomial.eval; dsimp only
        apply Gaussian.Basic.ext
        · change ((0 * t - 0 * 0) + -1) * t - ((0 * 0 + 0 * t) + 0) * 0 + 2 = 2 - t; ring1
        · change ((0 * t - 0 * 0) + -1) * 0 + ((0 * 0 + 0 * t) + 0) * t + 0 = 0; ring1
      rw [hX, hY]
      apply Gaussian.Basic.ext
      · change 1 * (2 - t) - (-0) * 0 = (2 - t) * 1 - (-0) * 0; ring1
      · change 1 * 0 + (-0) * (2 - t) = (2 - t) * 0 + (-0) * 1; ring1
  gap := 1
  gap_pos := by decide
  gap_lower := fun t _ v => by
    have hX : Norm.vector (Multiplication.matrixVector
        (Evaluation.evalMatrix ⟨t, 0⟩ (polyMat1 (polyConst 1))) v) = Norm.vector v := by
      unfold Norm.vector
      rw [sumFin1, sumFin1,
        Multiplication.matrixVector_apply, sumFin1,
        Evaluation.evalMatrix_apply]
      have h1 : (polyConst 1).eval ⟨t, 0⟩ = 1 := by
        unfold polyConst DensePolynomial.eval; dsimp only
        apply Gaussian.Basic.ext
        · change (0 * t - 0 * 0) + 1 = 1; ring1
        · change (0 * 0 + 0 * t) + 0 = 0; ring1
      change Gaussian.Norm.Basic.normSq ((polyConst 1).eval ⟨t, 0⟩ * v 0) = Gaussian.Norm.Basic.normSq (v 0)
      rw [h1, one_mul]
    rw [one_mul, hX]
    have h0 := Rat.Fraction.Order.Arithmetic.add_le_add_direct
      (Rat.Fraction.Order.Basic.le_refl (Norm.vector v))
      (Norm.vector_nonnegative (Multiplication.matrixVector
        (Evaluation.evalMatrix ⟨t, 0⟩ (polyMat1 (polyLinear (-1) 2))) v))
    rwa [add_zero] at h0

/-- Example A2.3a: 2-piece closed Lagrangian loop in `U(1)` with antiperiodic frame
`(-1, 1) → (1, 1) → (1, -1)` and `closedMaslovIndex = 1`. -/
@[expose] def maslovU1ClosedLoop : LagrangianPath [maslovU1Piece1, maslovU1Piece2] :=
  .cons maslovU1Piece1 maslovU1Piece2 rfl
    (by apply SquareMatrix.matrix_ext; decide +kernel)
    (by apply SquareMatrix.matrix_ext; decide +kernel)
    (.single maslovU1Piece2)

/-- Antiperiodic Souriau-ray closure witness for `maslovU1ClosedLoop`. -/
theorem maslovU1ClosedLoop_closed :
    souriauRay maslovU1ClosedLoop.stopX maslovU1ClosedLoop.stopY =
      souriauRay maslovU1ClosedLoop.startX maslovU1ClosedLoop.startY := by
  let U : SquareMatrix Canonical 1 := Multiplication.scaleIdentity (-1 : Canonical)
  have hU : Multiplication.mul (adjoint U) U = Multiplication.identity := by
    apply SquareMatrix.matrix_ext; decide +kernel
  have hX : maslovU1ClosedLoop.stopX = Multiplication.mul U maslovU1ClosedLoop.startX := by
    apply SquareMatrix.matrix_ext; decide +kernel
  have hY : maslovU1ClosedLoop.stopY = Multiplication.mul U maslovU1ClosedLoop.startY := by
    apply SquareMatrix.matrix_ext; decide +kernel
  rw [hX, hY]
  exact souriauRay_mul_unitary hU _ _

/-- Shared mesh for doubling `maslovU1ClosedLoop` into a closed `U(2)` loop. -/
@[expose] def maslovU2Mesh : LagrangianPath.SameMesh maslovU1ClosedLoop maslovU1ClosedLoop :=
  .cons rfl rfl (.single rfl rfl)

/-- Example A2.3b: closed Lagrangian loop in `U(2)` formed as `maslovU1ClosedLoop ⊕ maslovU1ClosedLoop`,
with `closedMaslovIndex = 2`. -/
@[expose] def maslovU2ClosedLoop :
    LagrangianPath (LagrangianPath.directSumHead maslovU2Mesh :: LagrangianPath.directSumTail maslovU2Mesh) :=
  LagrangianPath.directSum maslovU2Mesh

/-- Antiperiodic Souriau-ray closure witness for `maslovU2ClosedLoop`. -/
theorem maslovU2ClosedLoop_closed :
    souriauRay maslovU2ClosedLoop.stopX maslovU2ClosedLoop.stopY =
      souriauRay maslovU2ClosedLoop.startX maslovU2ClosedLoop.startY := by
  let U : SquareMatrix Canonical (1 + 1) := Multiplication.scaleIdentity (-1 : Canonical)
  have hU : Multiplication.mul (adjoint U) U = Multiplication.identity := by
    apply SquareMatrix.matrix_ext; decide +kernel
  have hX : maslovU2ClosedLoop.stopX = Multiplication.mul U maslovU2ClosedLoop.startX := by
    apply SquareMatrix.matrix_ext; decide +kernel
  have hY : maslovU2ClosedLoop.stopY = Multiplication.mul U maslovU2ClosedLoop.startY := by
    apply SquareMatrix.matrix_ext; decide +kernel
  rw [hX, hY]
  exact souriauRay_mul_unitary hU _ _

/-- Example A2.4: 1-parameter coupled Hermitian family `H_u(t) = [[t, u/2], [u/2, t]]` on `[-2, 2]`
preserving Maslov index `2` for all `u ∈ [0, 1]`. -/
@[expose] def maslovHomotopyRawPiece (u : Rational) : RawPiece 2 :=
  ⟨-2, 2, polyMat2 (polyLinear 1 0) (polyConst (u / 2)) (polyConst (u / 2)) (polyLinear 1 0)⟩

/-- Validated Hermitian chain for `maslovHomotopyRawPiece u`. -/
@[expose] def maslovHomotopyChain (u : Rational) : Chain [maslovHomotopyRawPiece u] :=
  .single (show (-2 : Rational) < 2 by decide) (fun r c => by
    have hReal (x : Rational) : Conjugate.polynomial (polyConst x) = polyConst x := by
      unfold Conjugate.polynomial polyConst
      have hC : (⟨x, 0⟩ : Canonical).conj = ⟨x, 0⟩ :=
        Gaussian.Basic.ext rfl (by change -(0 : Rational) = 0; ring1)
      change DensePolynomial.mk [Canonical.conj ⟨x, 0⟩] = DensePolynomial.mk [⟨x, 0⟩]
      rw [hC]
    have hDiag : DensePolynomial.normalize (polyLinear 1 0) =
        DensePolynomial.normalize (Conjugate.polynomial (polyLinear 1 0)) := by
      decide +kernel
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ => exact hDiag
    | ⟨0, _⟩, ⟨1, _⟩ =>
        unfold maslovHomotopyRawPiece polyMat2
        change DensePolynomial.normalize (polyConst (u / 2)) =
          DensePolynomial.normalize (Conjugate.polynomial (polyConst (u / 2)))
        rw [hReal]
    | ⟨1, _⟩, ⟨0, _⟩ =>
        unfold maslovHomotopyRawPiece polyMat2
        change DensePolynomial.normalize (polyConst (u / 2)) =
          DensePolynomial.normalize (Conjugate.polynomial (polyConst (u / 2)))
        rw [hReal]
    | ⟨1, _⟩, ⟨1, _⟩ => exact hDiag)

/-- Lagrangian path slice `u ↦ (H_u(t), I_2)` on `[-2, 2]` for `u ∈ [0, 1]`. -/
@[expose] def maslovHomotopySlice (u : Rational) :
    LagrangianPath (ofHermitianHead (maslovHomotopyChain u) :: ofHermitianTail (maslovHomotopyChain u)) :=
  ofHermitianChain (maslovHomotopyChain u)

/-! ## Milestone B2 worked examples: Matrix Laurent–Toeplitz symbols and direct suspension bridge -/

/-- Build a `2 × 2` matrix Laurent symbol from four scalar entries. -/
@[expose] def matLaurent2 (a b c d : LaurentPolynomial) : MatrixLaurent 2 :=
  ⟨matrixOfFn fun r c' =>
    match r, c' with
    | ⟨0, _⟩, ⟨0, _⟩ => a
    | ⟨0, _⟩, ⟨1, _⟩ => b
    | ⟨1, _⟩, ⟨0, _⟩ => c
    | ⟨1, _⟩, ⟨1, _⟩ => d⟩

/-- Example B2.1: `diag(z, z⁻¹)` (`kernelDim = 1`, `cokerDim = 1`, `index = 0`, `detWinding = 0`). -/
@[expose] def diagZInvSymbol : MatrixLaurent 2 :=
  matLaurent2 (monomialLaurent 1 1) ⟨[]⟩ ⟨[]⟩ (monomialLaurent 1 (-1))

/-- Example B2.2: genuinely coupled `2 × 2` symbol `[[z, 1], [1, 2 z⁻¹]]` with singular leading and
trailing coefficients (`A_1 = diag(1, 0)`, `A_{-1} = diag(0, 2)`), where off-diagonal coupling lifts
both zero modes (`kernelDim = 0`, `cokerDim = 0`, `index = 0`, `detWinding = 0`). -/
@[expose] def coupledSingularEndSymbol : MatrixLaurent 2 :=
  matLaurent2 (monomialLaurent 1 1) (constLaurent 1) (constLaurent 1) (monomialLaurent 2 (-1))

/-- Example B2.3: coupled `2 × 2` symbol `[[(z - 1/2)^2, 1], [0, z⁻¹]]` with repeated inside root
`z = 1/2` of multiplicity `2` and singular leading/trailing coefficients
(`kernelDim = 0`, `cokerDim = 1`, `index = -1`, `detWinding = 1`). -/
@[expose] def coupledRepeatedRootSymbol : MatrixLaurent 2 :=
  let sqHalf : LaurentPolynomial :=
    ⟨[⟨1, .nonnegative 2⟩, ⟨-1, .nonnegative 1⟩, ⟨⟨(1 : Rational) / 4, 0⟩, .nonnegative 0⟩]⟩
  matLaurent2 sqHalf (constLaurent 1) ⟨[]⟩ (monomialLaurent 1 (-1))

/-- Polynomial unimodular shear `U(z) = [[1, z], [0, 1]]` used for unimodular invariance checks. -/
@[expose] def shearUnimodularPoly : Purelib.Polynomial.Laurent.Matrix.PolyMatrix 2 :=
  polyMat2 (polyConst 1) (polyLinear 1 0) (polyConst 0) (polyConst 1)

/-- Polynomial inverse `U(z)⁻¹ = [[1, -z], [0, 1]]`. -/
@[expose] def shearUnimodularPolyInv : Purelib.Polynomial.Laurent.Matrix.PolyMatrix 2 :=
  polyMat2 (polyConst 1) (polyLinear (-1) 0) (polyConst 0) (polyConst 1)

/-- Expand a two-element `sumFin` over `Canonical`. -/
private theorem sumFin2 (f : Fin 2 → Canonical) : sumFin f = f 0 + f 1 := by
  rw [sumFin_succ, sumFin_succ]
  change f 0 + (f 1 + 0) = f 0 + f 1
  ring1

/-- Evaluate a real constant polynomial `polyConst c` at `z`. -/
private theorem eval_polyConst (c : Rational) (z : Canonical) :
    (polyConst c).eval z = ⟨c, 0⟩ := by
  change (0 : Canonical) * z + ⟨c, 0⟩ = ⟨c, 0⟩
  ring1

/-- Evaluate `polyLinear c 0` (`c * z`) at `z`. -/
private theorem eval_polyLinear_zero (c : Rational) (z : Canonical) :
    (polyLinear c 0).eval z = ⟨c, 0⟩ * z := by
  change ((0 : Canonical) * z + ⟨c, 0⟩) * z + 0 = ⟨c, 0⟩ * z
  ring1

/-- Exact inverse identity `U(z) U(z)⁻¹ = I_2` for `shearUnimodularPoly`. -/
theorem shearUnimodularPoly_mul_inv (z : Canonical) :
    Multiplication.mul (Evaluation.evalMatrix z shearUnimodularPoly)
      (Evaluation.evalMatrix z shearUnimodularPolyInv) = Multiplication.identity := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [Multiplication.mul_apply, sumFin2]
  have h1 : (polyConst 1).eval z = 1 := eval_polyConst 1 z
  have h0 : (polyConst 0).eval z = 0 := eval_polyConst 0 z
  have hZ : (polyLinear 1 0).eval z = z := by
    rw [eval_polyLinear_zero]; exact one_mul z
  have hNZ : (polyLinear (-1) 0).eval z = -z := by
    have hn : (⟨-(1 : Rational), 0⟩ : Canonical) = -1 := by decide +kernel
    rw [eval_polyLinear_zero, hn]; ring1
  match r, c with
  | ⟨0, _⟩, ⟨0, _⟩ =>
      change (polyConst 1).eval z * (polyConst 1).eval z + (polyLinear 1 0).eval z * (polyConst 0).eval z = 1
      rw [h1, h0, hZ]; ring1
  | ⟨0, _⟩, ⟨1, _⟩ =>
      change (polyConst 1).eval z * (polyLinear (-1) 0).eval z + (polyLinear 1 0).eval z * (polyConst 1).eval z = 0
      rw [h1, hZ, hNZ]; ring1
  | ⟨1, _⟩, ⟨0, _⟩ =>
      change (polyConst 0).eval z * (polyConst 1).eval z + (polyConst 1).eval z * (polyConst 0).eval z = 0
      rw [h1, h0]; ring1
  | ⟨1, _⟩, ⟨1, _⟩ =>
      change (polyConst 0).eval z * (polyLinear (-1) 0).eval z + (polyConst 1).eval z * (polyConst 1).eval z = 1
      rw [h1, h0, hNZ]; ring1

/-- Helper: `[[1, a*z], [0, 1]] * [[1, -a*z], [0, 1]] = I_2`. -/
private theorem upperShear2_mul (a b : Rational) (hab : a + b = 0) (z : Canonical) :
    Multiplication.mul
      (Evaluation.evalMatrix z (polyMat2 (polyConst 1) (polyLinear a 0) (polyConst 0) (polyConst 1)))
      (Evaluation.evalMatrix z (polyMat2 (polyConst 1) (polyLinear b 0) (polyConst 0) (polyConst 1))) =
      Multiplication.identity := by
  have h1 : (polyConst 1).eval z = 1 := eval_polyConst 1 z
  have h0 : (polyConst 0).eval z = 0 := eval_polyConst 0 z
  have hAB : (⟨a, 0⟩ : Canonical) + ⟨b, 0⟩ = 0 := by
    apply Gaussian.Basic.ext
    · exact hab
    · change (0 : Rational) + 0 = 0; ring1
  apply SquareMatrix.matrix_ext; intro r c
  rw [Multiplication.mul_apply, sumFin2]
  match r, c with
  | ⟨0, _⟩, ⟨0, _⟩ =>
      change (polyConst 1).eval z * (polyConst 1).eval z + (polyLinear a 0).eval z * (polyConst 0).eval z = 1
      rw [h1, h0]; ring1
  | ⟨0, _⟩, ⟨1, _⟩ =>
      change (polyConst 1).eval z * (polyLinear b 0).eval z + (polyLinear a 0).eval z * (polyConst 1).eval z = 0
      rw [h1, eval_polyLinear_zero a z, eval_polyLinear_zero b z]
      calc 1 * (⟨b, 0⟩ * z) + ⟨a, 0⟩ * z * 1 = (⟨a, 0⟩ + ⟨b, 0⟩) * z := by ring1
        _ = 0 * z := by rw [hAB]
        _ = 0 := zero_mul z
  | ⟨1, _⟩, ⟨0, _⟩ =>
      change (polyConst 0).eval z * (polyConst 1).eval z + (polyConst 1).eval z * (polyConst 0).eval z = 0
      rw [h1, h0]; ring1
  | ⟨1, _⟩, ⟨1, _⟩ =>
      change (polyConst 0).eval z * (polyLinear b 0).eval z + (polyConst 1).eval z * (polyConst 1).eval z = 1
      rw [h1, h0]; ring1

/-- Helper: `[[1, 0], [a*z, 1]] * [[1, 0], [b*z, 1]] = I_2` when `a + b = 0`. -/
private theorem lowerShear2_mul (a b : Rational) (hab : a + b = 0) (z : Canonical) :
    Multiplication.mul
      (Evaluation.evalMatrix z (polyMat2 (polyConst 1) (polyConst 0) (polyLinear a 0) (polyConst 1)))
      (Evaluation.evalMatrix z (polyMat2 (polyConst 1) (polyConst 0) (polyLinear b 0) (polyConst 1))) =
      Multiplication.identity := by
  have h1 : (polyConst 1).eval z = 1 := eval_polyConst 1 z
  have h0 : (polyConst 0).eval z = 0 := eval_polyConst 0 z
  have hAB : (⟨a, 0⟩ : Canonical) + ⟨b, 0⟩ = 0 := by
    apply Gaussian.Basic.ext
    · exact hab
    · change (0 : Rational) + 0 = 0; ring1
  apply SquareMatrix.matrix_ext; intro r c
  rw [Multiplication.mul_apply, sumFin2]
  match r, c with
  | ⟨0, _⟩, ⟨0, _⟩ =>
      change (polyConst 1).eval z * (polyConst 1).eval z + (polyConst 0).eval z * (polyLinear b 0).eval z = 1
      rw [h1, h0]; ring1
  | ⟨0, _⟩, ⟨1, _⟩ =>
      change (polyConst 1).eval z * (polyConst 0).eval z + (polyConst 0).eval z * (polyConst 1).eval z = 0
      rw [h1, h0]; ring1
  | ⟨1, _⟩, ⟨0, _⟩ =>
      change (polyLinear a 0).eval z * (polyConst 1).eval z + (polyConst 1).eval z * (polyLinear b 0).eval z = 0
      rw [h1, eval_polyLinear_zero a z, eval_polyLinear_zero b z]
      calc ⟨a, 0⟩ * z * 1 + 1 * (⟨b, 0⟩ * z) = (⟨a, 0⟩ + ⟨b, 0⟩) * z := by ring1
        _ = 0 * z := by rw [hAB]
        _ = 0 := zero_mul z
  | ⟨1, _⟩, ⟨1, _⟩ =>
      change (polyLinear a 0).eval z * (polyConst 0).eval z + (polyConst 1).eval z * (polyConst 1).eval z = 1
      rw [h1, h0]; ring1

/-- Explicit `PolyDiag` for `diagZInvSymbol.polyMatrix = diag(z^2, 1)`. -/
def diagZInvPolyDiag : PolyDiag diagZInvSymbol.polyMatrix where
  u := polyIdentity 2
  uInv := polyIdentity 2
  v := polyIdentity 2
  vInv := polyIdentity 2
  diag := fun i => match i with | ⟨0, _⟩ => ⟨[1, 0, 0]⟩ | ⟨1, _⟩ => ⟨[1]⟩
  laws :=
    { diag_norm := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      u_mul_uInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      uInv_mul_u := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      v_mul_vInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      vInv_mul_v := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      factor_eq := fun z => by
        rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul, MatrixLaurent.scalar_mul_identity]
        apply SquareMatrix.matrix_ext; intro r c
        rw [Evaluation.evalMatrix_apply]; unfold scalarDiag; rw [matrixOfFn_apply]
        match r, c with
        | ⟨0, _⟩, ⟨0, _⟩ =>
            have hEq : diagZInvSymbol.polyMatrix 0 0 = ⟨[1, 0, 0]⟩ := by decide +kernel
            change (diagZInvSymbol.polyMatrix 0 0).eval z = _
            rw [hEq, ite_eq_left rfl]
        | ⟨0, _⟩, ⟨1, _⟩ =>
            have hEq : diagZInvSymbol.polyMatrix 0 1 = ⟨[]⟩ := by decide +kernel
            change (diagZInvSymbol.polyMatrix 0 1).eval z = _
            rw [hEq, ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]; rfl
        | ⟨1, _⟩, ⟨0, _⟩ =>
            have hEq : diagZInvSymbol.polyMatrix 1 0 = ⟨[]⟩ := by decide +kernel
            change (diagZInvSymbol.polyMatrix 1 0).eval z = _
            rw [hEq, ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]; rfl
        | ⟨1, _⟩, ⟨1, _⟩ =>
            have hEq : diagZInvSymbol.polyMatrix 1 1 = ⟨[1]⟩ := by decide +kernel
            change (diagZInvSymbol.polyMatrix 1 1).eval z = _
            rw [hEq, ite_eq_left rfl] }

/-- Coupled `BlockRecurrence` for `diagZInvSymbol` (`kernelDim = 1`, `cokerDim = 1`, `index = 0`). -/
def diagZInvRecurrence : BlockRecurrence diagZInvSymbol :=
  BlockRecurrence.prepare diagZInvSymbol diagZInvPolyDiag fun i =>
    match i with
    | ⟨0, _⟩ =>
        (InsideFactorization.monomialPower 1 (by decide) 2).ofEvalEq (fun z => by
          rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant]
          change ((0 * z + 1) * z + 0) * z + 0 = 1 * z ^ 2; ring1)
    | ⟨1, _⟩ => (InsideFactorization.const 1 (by decide)).ofEvalEq (fun _ => rfl)

/-- Explicit `PolyDiag` for `coupledSingularEndSymbol.polyMatrix = [[z^2, z], [z, 2]]`:
`[[1, -z/2], [0, 1]] * P(z) * [[1, 0], [-z/2, 1]] = diag(z^2/2, 2)`. -/
def coupledSingularEndPolyDiag : PolyDiag coupledSingularEndSymbol.polyMatrix where
  u := polyMat2 (polyConst 1) (polyLinear (-(1 : Rational) / 2) 0) (polyConst 0) (polyConst 1)
  uInv := polyMat2 (polyConst 1) (polyLinear ((1 : Rational) / 2) 0) (polyConst 0) (polyConst 1)
  v := polyMat2 (polyConst 1) (polyConst 0) (polyLinear (-(1 : Rational) / 2) 0) (polyConst 1)
  vInv := polyMat2 (polyConst 1) (polyConst 0) (polyLinear ((1 : Rational) / 2) 0) (polyConst 1)
  diag := fun i => match i with
    | ⟨0, _⟩ => ⟨[⟨(1 : Rational) / 2, 0⟩, 0, 0]⟩
    | ⟨1, _⟩ => ⟨[2]⟩
  laws :=
    { diag_norm := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      u_mul_uInv := upperShear2_mul (-(1 : Rational) / 2) ((1 : Rational) / 2) (by decide)
      uInv_mul_u := upperShear2_mul ((1 : Rational) / 2) (-(1 : Rational) / 2) (by decide)
      v_mul_vInv := lowerShear2_mul (-(1 : Rational) / 2) ((1 : Rational) / 2) (by decide)
      vInv_mul_v := lowerShear2_mul ((1 : Rational) / 2) (-(1 : Rational) / 2) (by decide)
      factor_eq := fun z => by
        have hP00 : coupledSingularEndSymbol.polyMatrix 0 0 = ⟨[1, 0, 0]⟩ := by decide +kernel
        have hP01 : coupledSingularEndSymbol.polyMatrix 0 1 = ⟨[1, 0]⟩ := by decide +kernel
        have hP10 : coupledSingularEndSymbol.polyMatrix 1 0 = ⟨[1, 0]⟩ := by decide +kernel
        have hP11 : coupledSingularEndSymbol.polyMatrix 1 1 = ⟨[2]⟩ := by decide +kernel
        have hE00 : (coupledSingularEndSymbol.polyMatrix 0 0).eval z = z ^ 2 := by
          rw [hP00]; change ((0 * z + 1) * z + 0) * z + 0 = z ^ 2; ring1
        have hE01 : (coupledSingularEndSymbol.polyMatrix 0 1).eval z = z := by
          rw [hP01]; change (0 * z + 1) * z + 0 = z; ring1
        have hE10 : (coupledSingularEndSymbol.polyMatrix 1 0).eval z = z := by
          rw [hP10]; change (0 * z + 1) * z + 0 = z; ring1
        have hE11 : (coupledSingularEndSymbol.polyMatrix 1 1).eval z = 2 := by
          rw [hP11]; change (0 : Canonical) * z + 2 = 2; ring1
        have h1 : (polyConst 1).eval z = 1 := eval_polyConst 1 z
        have h0 : (polyConst 0).eval z = 0 := eval_polyConst 0 z
        have hNegH : (polyLinear (-(1 : Rational) / 2) 0).eval z = -⟨(1 : Rational) / 2, 0⟩ * z := by
          have hn : (⟨-(1 : Rational) / 2, 0⟩ : Canonical) = -⟨(1 : Rational) / 2, 0⟩ := by decide +kernel
          rw [eval_polyLinear_zero, hn]
        have hHalf2 : (⟨(1 : Rational) / 2, 0⟩ : Canonical) * (2 : Canonical) = 1 := by decide +kernel
        have h1mH : (1 : Canonical) - ⟨(1 : Rational) / 2, 0⟩ = ⟨(1 : Rational) / 2, 0⟩ := by decide +kernel
        apply SquareMatrix.matrix_ext; intro r c
        rw [Multiplication.mul_apply, sumFin2, Multiplication.mul_apply, Multiplication.mul_apply, sumFin2, sumFin2]
        unfold scalarDiag; rw [matrixOfFn_apply]
        match r, c with
        | ⟨0, _⟩, ⟨0, _⟩ =>
            rw [ite_eq_left rfl]
            change ((polyConst 1).eval z * (coupledSingularEndSymbol.polyMatrix 0 0).eval z +
                (polyLinear (-(1 : Rational) / 2) 0).eval z * (coupledSingularEndSymbol.polyMatrix 1 0).eval z) *
                (polyConst 1).eval z +
              ((polyConst 1).eval z * (coupledSingularEndSymbol.polyMatrix 0 1).eval z +
                (polyLinear (-(1 : Rational) / 2) 0).eval z * (coupledSingularEndSymbol.polyMatrix 1 1).eval z) *
                (polyLinear (-(1 : Rational) / 2) 0).eval z =
              ((0 * z + ⟨(1 : Rational) / 2, 0⟩) * z + 0) * z + 0
            rw [h1, hNegH, hE00, hE01, hE10, hE11]
            calc
              _ = ((1 : Canonical) - ⟨(1 : Rational) / 2, 0⟩) * z ^ 2 -
                    (1 - ⟨(1 : Rational) / 2, 0⟩ * 2) * (⟨(1 : Rational) / 2, 0⟩ * z ^ 2) := by ring1
              _ = ⟨(1 : Rational) / 2, 0⟩ * z ^ 2 - (1 - 1) * (⟨(1 : Rational) / 2, 0⟩ * z ^ 2) := by
                    rw [h1mH, hHalf2]
              _ = _ := by ring1
        | ⟨0, _⟩, ⟨1, _⟩ =>
            rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]
            change ((polyConst 1).eval z * (coupledSingularEndSymbol.polyMatrix 0 0).eval z +
                (polyLinear (-(1 : Rational) / 2) 0).eval z * (coupledSingularEndSymbol.polyMatrix 1 0).eval z) *
                (polyConst 0).eval z +
              ((polyConst 1).eval z * (coupledSingularEndSymbol.polyMatrix 0 1).eval z +
                (polyLinear (-(1 : Rational) / 2) 0).eval z * (coupledSingularEndSymbol.polyMatrix 1 1).eval z) *
                (polyConst 1).eval z = 0
            rw [h1, h0, hNegH, hE00, hE01, hE10, hE11]
            calc _ = (1 - ⟨(1 : Rational) / 2, 0⟩ * 2) * z := by ring1
              _ = (1 - 1) * z := by rw [hHalf2]
              _ = 0 := by ring1
        | ⟨1, _⟩, ⟨0, _⟩ =>
            rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]
            change ((polyConst 0).eval z * (coupledSingularEndSymbol.polyMatrix 0 0).eval z +
                (polyConst 1).eval z * (coupledSingularEndSymbol.polyMatrix 1 0).eval z) *
                (polyConst 1).eval z +
              ((polyConst 0).eval z * (coupledSingularEndSymbol.polyMatrix 0 1).eval z +
                (polyConst 1).eval z * (coupledSingularEndSymbol.polyMatrix 1 1).eval z) *
                (polyLinear (-(1 : Rational) / 2) 0).eval z = 0
            rw [h1, h0, hNegH, hE00, hE01, hE10, hE11]
            calc _ = (1 - ⟨(1 : Rational) / 2, 0⟩ * 2) * z := by ring1
              _ = (1 - 1) * z := by rw [hHalf2]
              _ = 0 := by ring1
        | ⟨1, _⟩, ⟨1, _⟩ =>
            rw [ite_eq_left rfl]
            change ((polyConst 0).eval z * (coupledSingularEndSymbol.polyMatrix 0 0).eval z +
                (polyConst 1).eval z * (coupledSingularEndSymbol.polyMatrix 1 0).eval z) *
                (polyConst 0).eval z +
              ((polyConst 0).eval z * (coupledSingularEndSymbol.polyMatrix 0 1).eval z +
                (polyConst 1).eval z * (coupledSingularEndSymbol.polyMatrix 1 1).eval z) *
                (polyConst 1).eval z = 0 * z + 2
            rw [h1, h0, hE00, hE01, hE10, hE11]; ring1 }

/-- Coupled `BlockRecurrence` for `coupledSingularEndSymbol` (`kernelDim = 0`, `cokerDim = 0`, `index = 0`). -/
def coupledSingularEndRecurrence : BlockRecurrence coupledSingularEndSymbol :=
  BlockRecurrence.prepare coupledSingularEndSymbol coupledSingularEndPolyDiag fun i =>
    match i with
    | ⟨0, _⟩ =>
        (InsideFactorization.monomialPower ⟨(1 : Rational) / 2, 0⟩ (by decide) 2).ofEvalEq (fun z => by
          rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant]
          change ((0 * z + ⟨(1 : Rational) / 2, 0⟩) * z + 0) * z + 0 = ⟨(1 : Rational) / 2, 0⟩ * z ^ 2
          ring1)
    | ⟨1, _⟩ => (InsideFactorization.const 2 (by decide)).ofEvalEq (fun _ => rfl)

/-- Explicit `PolyDiag` for `coupledRepeatedRootSymbol.polyMatrix = [[z(z - 1/2)^2, z], [0, 1]]`. -/
def coupledRepeatedRootPolyDiag : PolyDiag coupledRepeatedRootSymbol.polyMatrix where
  u := polyMat2 (polyConst 1) (polyLinear (-1) 0) (polyConst 0) (polyConst 1)
  uInv := polyMat2 (polyConst 1) (polyLinear 1 0) (polyConst 0) (polyConst 1)
  v := polyIdentity 2
  vInv := polyIdentity 2
  diag := fun i => match i with
    | ⟨0, _⟩ => ⟨[1, -1, ⟨(1 : Rational) / 4, 0⟩, 0]⟩
    | ⟨1, _⟩ => ⟨[1]⟩
  laws :=
    { diag_norm := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      u_mul_uInv := upperShear2_mul (-1) 1 (by decide)
      uInv_mul_u := upperShear2_mul 1 (-1) (by decide)
      v_mul_vInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      vInv_mul_v := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      factor_eq := fun z => by
        rw [eval_polyIdentity, MatrixLaurent.scalar_mul_identity]
        have hP00 : coupledRepeatedRootSymbol.polyMatrix 0 0 = ⟨[1, -1, ⟨(1 : Rational) / 4, 0⟩, 0]⟩ := by
          decide +kernel
        have hP01 : coupledRepeatedRootSymbol.polyMatrix 0 1 = ⟨[1, 0]⟩ := by decide +kernel
        have hP10 : coupledRepeatedRootSymbol.polyMatrix 1 0 = ⟨[]⟩ := by decide +kernel
        have hP11 : coupledRepeatedRootSymbol.polyMatrix 1 1 = ⟨[1]⟩ := by decide +kernel
        have hE01 : (coupledRepeatedRootSymbol.polyMatrix 0 1).eval z = z := by
          rw [hP01]; change (0 * z + 1) * z + 0 = z; ring1
        have hE10 : (coupledRepeatedRootSymbol.polyMatrix 1 0).eval z = 0 := by rw [hP10]; rfl
        have hE11 : (coupledRepeatedRootSymbol.polyMatrix 1 1).eval z = 1 := by
          rw [hP11]; change (0 : Canonical) * z + 1 = 1; ring1
        have h1 : (polyConst 1).eval z = 1 := eval_polyConst 1 z
        have h0 : (polyConst 0).eval z = 0 := eval_polyConst 0 z
        have hNZ : (polyLinear (-1) 0).eval z = -z := by
          have hn : (⟨-(1 : Rational), 0⟩ : Canonical) = -1 := by decide +kernel
          rw [eval_polyLinear_zero, hn]; ring1
        apply SquareMatrix.matrix_ext; intro r c
        rw [Multiplication.mul_apply, sumFin2]; unfold scalarDiag; rw [matrixOfFn_apply]
        match r, c with
        | ⟨0, _⟩, ⟨0, _⟩ =>
            rw [ite_eq_left rfl]
            change (polyConst 1).eval z * (coupledRepeatedRootSymbol.polyMatrix 0 0).eval z +
              (polyLinear (-1) 0).eval z * (coupledRepeatedRootSymbol.polyMatrix 1 0).eval z = _
            rw [h1, hP00, hE10]; ring1
        | ⟨0, _⟩, ⟨1, _⟩ =>
            rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]
            change (polyConst 1).eval z * (coupledRepeatedRootSymbol.polyMatrix 0 1).eval z +
              (polyLinear (-1) 0).eval z * (coupledRepeatedRootSymbol.polyMatrix 1 1).eval z = 0
            rw [h1, hNZ, hE01, hE11]; ring1
        | ⟨1, _⟩, ⟨0, _⟩ =>
            rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]
            change (polyConst 0).eval z * (coupledRepeatedRootSymbol.polyMatrix 0 0).eval z +
              (polyConst 1).eval z * (coupledRepeatedRootSymbol.polyMatrix 1 0).eval z = 0
            rw [h0, h1, hE10]; ring1
        | ⟨1, _⟩, ⟨1, _⟩ =>
            rw [ite_eq_left rfl]
            change (polyConst 0).eval z * (coupledRepeatedRootSymbol.polyMatrix 0 1).eval z +
              (polyConst 1).eval z * (coupledRepeatedRootSymbol.polyMatrix 1 1).eval z =
                (⟨[1]⟩ : DensePolynomial Canonical).eval z
            rw [h0, h1, hE11]; change 0 * _ + 1 * 1 = 0 * z + 1; ring1 }

/-- Coupled `BlockRecurrence` for `coupledRepeatedRootSymbol` (`kernelDim = 0`, `cokerDim = 1`, `index = -1`). -/
def coupledRepeatedRootRecurrence : BlockRecurrence coupledRepeatedRootSymbol :=
  let halfFactor := InsideFactorization.linearInsideFactor ⟨(1 : Rational) / 2, 0⟩ (by decide +kernel)
  let prodSplit := InsideFactorization.mul (InsideFactorization.monomialPower 1 (by decide) 1)
    (InsideFactorization.mul halfFactor halfFactor)
  BlockRecurrence.prepare coupledRepeatedRootSymbol coupledRepeatedRootPolyDiag fun i =>
    match i with
    | ⟨0, _⟩ => prodSplit.ofEvalEq (fun z => by
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_shift,
          DensePolynomial.eval_constant]
        have hHalf : (⟨[1, -⟨(1 : Rational) / 2, 0⟩]⟩ : DensePolynomial Canonical).eval z =
            z - ⟨(1 : Rational) / 2, 0⟩ := by
          change ((0 : Canonical) * z + 1) * z + -⟨(1 : Rational) / 2, 0⟩ = z - ⟨(1 : Rational) / 2, 0⟩; ring1
        change ((((0 * z + 1) * z + -1) * z + ⟨(1 : Rational) / 4, 0⟩) * z + 0) =
          (1 * z ^ 1) * ((⟨[1, -⟨(1 : Rational) / 2, 0⟩]⟩ : DensePolynomial Canonical).eval z *
            (⟨[1, -⟨(1 : Rational) / 2, 0⟩]⟩ : DensePolynomial Canonical).eval z)
        rw [hHalf]
        have h2 : (⟨(1 : Rational) / 2, 0⟩ : Canonical) + ⟨(1 : Rational) / 2, 0⟩ = 1 := by decide +kernel
        have h4 : (⟨(1 : Rational) / 2, 0⟩ : Canonical) * ⟨(1 : Rational) / 2, 0⟩ =
            ⟨(1 : Rational) / 4, 0⟩ := by decide +kernel
        calc
          ((((0 * z + 1) * z + -1) * z + ⟨(1 : Rational) / 4, 0⟩) * z + 0) =
              z ^ 3 - 1 * z ^ 2 + ⟨(1 : Rational) / 4, 0⟩ * z := by ring1
          _ = z ^ 3 - (⟨(1 : Rational) / 2, 0⟩ + ⟨(1 : Rational) / 2, 0⟩) * z ^ 2 +
                (⟨(1 : Rational) / 2, 0⟩ * ⟨(1 : Rational) / 2, 0⟩) * z := by rw [h2, h4]
          _ = _ := by ring1)
    | ⟨1, _⟩ => (InsideFactorization.const 1 (by decide)).ofEvalEq (fun _ => rfl)

/-- Retained `MatrixComparison` for the polynomial unimodular shear `U(z) = [[1, z], [0, 1]]`. -/
def shearUnimodularComparison : MatrixComparison (MatrixLaurent.ofPolyMatrix shearUnimodularPoly) :=
  MatrixComparison.ofDetBound (MatrixLaurent.ofPolyMatrix shearUnimodularPoly) 1 (by decide)
    (fun z hUnit => by
      have hz : z ≠ 0 := by
        intro h0; rw [h0, Gaussian.Basic.Canonical.normSq_zero] at hUnit
        exact (by decide : (0 : Rational) ≠ 1) hUnit
      rw [(MatrixLaurent.ofPolyMatrix shearUnimodularPoly).eval_detSymbol z hz,
        MatrixLaurent.eval_ofPolyMatrix]
      have hDet1 : Determinant.Laplace.scalarDeterminant 2
          (Evaluation.evalMatrix z shearUnimodularPoly) = 1 := by
        have h1 : (polyConst 1).eval z = 1 := eval_polyConst 1 z
        have h0 : (polyConst 0).eval z = 0 := eval_polyConst 0 z
        have hRow0 : (Evaluation.evalMatrix z shearUnimodularPoly) 0 0 = 1 := by
          rw [Evaluation.evalMatrix_apply]; exact h1
        have hRow10 : (Evaluation.evalMatrix z shearUnimodularPoly) 1 0 = 0 := by
          rw [Evaluation.evalMatrix_apply]; exact h0
        have hRow11 : (Evaluation.evalMatrix z shearUnimodularPoly) 1 1 = 1 := by
          rw [Evaluation.evalMatrix_apply]; exact h1
        have det2 (M : SquareMatrix Canonical 2) :
            Determinant.Laplace.scalarDeterminant 2 M = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
          change 0 + (-1 : Canonical) ^ 0 * M 0 0 * (0 + (-1 : Canonical) ^ 0 * M 1 1 * 1) +
            (-1 : Canonical) ^ 1 * M 1 0 * (0 + (-1 : Canonical) ^ 0 * M 0 1 * 1) = _
          ring1
        rw [det2, hRow0, hRow10, hRow11]; ring1
      rw [hDet1, Gaussian.Norm.Basic.normSq_one])

/-! ## Milestone B3 worked examples: 1D chiral Bloch chains and topological phase transition -/

/-- Build a `1 × 1` matrix Laurent symbol from a single scalar `LaurentPolynomial`. -/
@[expose] def matLaurent1 (f : LaurentPolynomial) : MatrixLaurent 1 :=
  ⟨matrixOfFn fun _ _ => f⟩

/-- SSH chain off-diagonal block `h_SSH(v, w)(z) = v + w z⁻¹` (`1 × 1`). -/
@[expose] def sshSymbol (v w : Rational) : MatrixLaurent 1 :=
  matLaurent1 ⟨[⟨⟨v, 0⟩, .nonnegative 0⟩, ⟨⟨w, 0⟩, .negative 0⟩]⟩

/-- Example B3.1: SSH chain in the trivial phase `v = 2, w = 1`
(`sublatticeAEdgeDim = 0`, `sublatticeBEdgeDim = 0`, `bulkWinding = 0`, `chiralEdgeIndex = 0`). -/
def sshTrivialPolyDiag : PolyDiag (sshSymbol 2 1).polyMatrix where
  u := polyIdentity 1
  uInv := polyIdentity 1
  v := polyIdentity 1
  vInv := polyIdentity 1
  diag := fun _ => ⟨[2, 1]⟩
  laws :=
    { diag_norm := fun _ => rfl
      u_mul_uInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      uInv_mul_u := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      v_mul_vInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      vInv_mul_v := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      factor_eq := fun z => by
        rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul, MatrixLaurent.scalar_mul_identity]
        apply SquareMatrix.matrix_ext; intro r c
        match r, c with
        | ⟨0, _⟩, ⟨0, _⟩ =>
            rw [Evaluation.evalMatrix_apply]; unfold scalarDiag; rw [matrixOfFn_apply, ite_eq_left rfl]
            have hEq : (sshSymbol 2 1).polyMatrix 0 0 = ⟨[2, 1]⟩ := by decide +kernel
            change ((sshSymbol 2 1).polyMatrix 0 0).eval z = _
            rw [hEq] }

/-- Complete half-line chiral edge-mode recurrence for the trivial SSH chain (`v = 2, w = 1`). -/
def sshTrivialRecurrence : ChiralBlochRecurrence (sshSymbol 2 1) :=
  let lin := InsideFactorization.scale 2 (by decide)
    (InsideFactorization.linearInsideFactor ⟨-(1 : Rational) / 2, 0⟩ (by decide +kernel))
  ChiralBlochRecurrence.ofBlockRecurrence
    (BlockRecurrence.prepare (sshSymbol 2 1) sshTrivialPolyDiag fun _ =>
      lin.ofEvalEq (fun z => by
        rw [DensePolynomial.eval_scale]
        have h2H : (2 : Canonical) * -⟨-(1 : Rational) / 2, 0⟩ = 1 := by decide +kernel
        change (0 * z + 2) * z + 1 = 2 * ((0 * z + 1) * z + -⟨-(1 : Rational) / 2, 0⟩)
        calc (0 * z + 2) * z + 1 = 2 * z + 1 := by ring1
          _ = 2 * z + 2 * -⟨-(1 : Rational) / 2, 0⟩ := by rw [h2H]
          _ = _ := by ring1))

/-- Example B3.2: SSH chain in the topological phase `v = 1/2, w = 1`
(`sublatticeAEdgeDim = 1`, `sublatticeBEdgeDim = 0`, `bulkWinding = -1`, `chiralEdgeIndex = 1`). -/
def sshTopologicalPolyDiag : PolyDiag (sshSymbol ((1 : Rational) / 2) 1).polyMatrix where
  u := polyIdentity 1
  uInv := polyIdentity 1
  v := polyIdentity 1
  vInv := polyIdentity 1
  diag := fun _ => ⟨[⟨(1 : Rational) / 2, 0⟩, 1]⟩
  laws :=
    { diag_norm := fun _ => rfl
      u_mul_uInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      uInv_mul_u := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      v_mul_vInv := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      vInv_mul_v := fun z => by rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul]
      factor_eq := fun z => by
        rw [eval_polyIdentity, MatrixLaurent.scalar_identity_mul, MatrixLaurent.scalar_mul_identity]
        apply SquareMatrix.matrix_ext; intro r c
        match r, c with
        | ⟨0, _⟩, ⟨0, _⟩ =>
            rw [Evaluation.evalMatrix_apply]; unfold scalarDiag; rw [matrixOfFn_apply, ite_eq_left rfl]
            have hEq : (sshSymbol ((1 : Rational) / 2) 1).polyMatrix 0 0 =
                ⟨[⟨(1 : Rational) / 2, 0⟩, 1]⟩ := by decide +kernel
            change ((sshSymbol ((1 : Rational) / 2) 1).polyMatrix 0 0).eval z = _
            rw [hEq] }

/-- Complete half-line chiral edge-mode recurrence for the topological SSH chain (`v = 1/2, w = 1`). -/
def sshTopologicalRecurrence : ChiralBlochRecurrence (sshSymbol ((1 : Rational) / 2) 1) :=
  let lin := InsideFactorization.scale ⟨(1 : Rational) / 2, 0⟩ (by decide)
    (InsideFactorization.linearOutsideFactor (-2) (by decide +kernel))
  ChiralBlochRecurrence.ofBlockRecurrence
    (BlockRecurrence.prepare (sshSymbol ((1 : Rational) / 2) 1) sshTopologicalPolyDiag fun _ =>
      lin.ofEvalEq (fun z => by
        rw [DensePolynomial.eval_scale]
        have hH2 : (⟨(1 : Rational) / 2, 0⟩ : Canonical) * -(-2 : Canonical) = 1 := by decide +kernel
        change (0 * z + ⟨(1 : Rational) / 2, 0⟩) * z + 1 =
          ⟨(1 : Rational) / 2, 0⟩ * ((0 * z + 1) * z + -(-2 : Canonical))
        calc (0 * z + ⟨(1 : Rational) / 2, 0⟩) * z + 1 = ⟨(1 : Rational) / 2, 0⟩ * z + 1 := by ring1
          _ = ⟨(1 : Rational) / 2, 0⟩ * z + ⟨(1 : Rational) / 2, 0⟩ * -(-2 : Canonical) := by rw [hH2]
          _ = _ := by ring1))

/-- Example B3.3: genuinely coupled `2 × 2` next-nearest-neighbor / 2-band chiral chain
`h_NNN(z) = [[z⁻¹, 1/2], [(1/2) z⁻², z⁻¹]]` (`sublatticeAEdgeDim = 2`, `sublatticeBEdgeDim = 0`,
`bulkWinding = -2`, `chiralEdgeIndex = 2`). -/
@[expose] def coupledNnnSymbol : MatrixLaurent 2 :=
  matLaurent2 (monomialLaurent 1 (-1)) (constLaurent ⟨(1 : Rational) / 2, 0⟩)
    (monomialLaurent ⟨(1 : Rational) / 2, 0⟩ (-2)) (monomialLaurent 1 (-1))

/-- Explicit unimodular diagonalization of `coupledNnnSymbol.polyMatrix = [[z, z²/2], [1/2, z]]`:
`[[0, 1], [1, -2z]] * P(z) * [[1, -2z], [0, 1]] = diag(1/2, -(3/2) z²)`. -/
def coupledNnnPolyDiag : PolyDiag coupledNnnSymbol.polyMatrix where
  u := polyMat2 (polyConst 0) (polyConst 1) (polyConst 1) (polyLinear (-2) 0)
  uInv := polyMat2 (polyLinear 2 0) (polyConst 1) (polyConst 1) (polyConst 0)
  v := polyMat2 (polyConst 1) (polyLinear (-2) 0) (polyConst 0) (polyConst 1)
  vInv := polyMat2 (polyConst 1) (polyLinear 2 0) (polyConst 0) (polyConst 1)
  diag := fun i => match i with
    | ⟨0, _⟩ => ⟨[⟨(1 : Rational) / 2, 0⟩]⟩
    | ⟨1, _⟩ => ⟨[⟨-(3 : Rational) / 2, 0⟩, 0, 0]⟩
  laws :=
    { diag_norm := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      u_mul_uInv := fun z => by
        have h1 : (polyConst 1).eval z = 1 := eval_polyConst 1 z
        have h0 : (polyConst 0).eval z = 0 := eval_polyConst 0 z
        have hP2 : (polyLinear 2 0).eval z = 2 * z := eval_polyLinear_zero 2 z
        have hN2 : (polyLinear (-2) 0).eval z = -2 * z := by
          have hn : (⟨-(2 : Rational), 0⟩ : Canonical) = -2 := by decide +kernel
          rw [eval_polyLinear_zero, hn]
        apply SquareMatrix.matrix_ext; intro r c
        rw [Multiplication.mul_apply, sumFin2]
        match r, c with
        | ⟨0, _⟩, ⟨0, _⟩ =>
            change (polyConst 0).eval z * (polyLinear 2 0).eval z + (polyConst 1).eval z * (polyConst 1).eval z = 1
            rw [h0, h1, hP2]; ring1
        | ⟨0, _⟩, ⟨1, _⟩ =>
            change (polyConst 0).eval z * (polyConst 1).eval z + (polyConst 1).eval z * (polyConst 0).eval z = 0
            rw [h0, h1]; ring1
        | ⟨1, _⟩, ⟨0, _⟩ =>
            change (polyConst 1).eval z * (polyLinear 2 0).eval z +
              (polyLinear (-2) 0).eval z * (polyConst 1).eval z = 0
            rw [h1, hP2, hN2]; ring1
        | ⟨1, _⟩, ⟨1, _⟩ =>
            change (polyConst 1).eval z * (polyConst 1).eval z + (polyLinear (-2) 0).eval z * (polyConst 0).eval z = 1
            rw [h0, h1, hN2]; ring1
      uInv_mul_u := fun z => by
        have h1 : (polyConst 1).eval z = 1 := eval_polyConst 1 z
        have h0 : (polyConst 0).eval z = 0 := eval_polyConst 0 z
        have hP2 : (polyLinear 2 0).eval z = 2 * z := eval_polyLinear_zero 2 z
        have hN2 : (polyLinear (-2) 0).eval z = -2 * z := by
          have hn : (⟨-(2 : Rational), 0⟩ : Canonical) = -2 := by decide +kernel
          rw [eval_polyLinear_zero, hn]
        apply SquareMatrix.matrix_ext; intro r c
        rw [Multiplication.mul_apply, sumFin2]
        match r, c with
        | ⟨0, _⟩, ⟨0, _⟩ =>
            change (polyLinear 2 0).eval z * (polyConst 0).eval z + (polyConst 1).eval z * (polyConst 1).eval z = 1
            rw [h0, h1, hP2]; ring1
        | ⟨0, _⟩, ⟨1, _⟩ =>
            change (polyLinear 2 0).eval z * (polyConst 1).eval z +
              (polyConst 1).eval z * (polyLinear (-2) 0).eval z = 0
            rw [h1, hP2, hN2]; ring1
        | ⟨1, _⟩, ⟨0, _⟩ =>
            change (polyConst 1).eval z * (polyConst 0).eval z + (polyConst 0).eval z * (polyConst 1).eval z = 0
            rw [h0, h1]; ring1
        | ⟨1, _⟩, ⟨1, _⟩ =>
            change (polyConst 1).eval z * (polyConst 1).eval z + (polyConst 0).eval z * (polyLinear (-2) 0).eval z = 1
            rw [h0, h1, hN2]; ring1
      v_mul_vInv := upperShear2_mul (-2) 2 (by decide)
      vInv_mul_v := upperShear2_mul 2 (-2) (by decide)
      factor_eq := fun z => by
        have hP00 : coupledNnnSymbol.polyMatrix 0 0 = ⟨[1, 0]⟩ := by decide +kernel
        have hP01 : coupledNnnSymbol.polyMatrix 0 1 = ⟨[⟨(1 : Rational) / 2, 0⟩, 0, 0]⟩ := by decide +kernel
        have hP10 : coupledNnnSymbol.polyMatrix 1 0 = ⟨[⟨(1 : Rational) / 2, 0⟩]⟩ := by decide +kernel
        have hP11 : coupledNnnSymbol.polyMatrix 1 1 = ⟨[1, 0]⟩ := by decide +kernel
        have hE00 : (coupledNnnSymbol.polyMatrix 0 0).eval z = z := by
          rw [hP00]; change (0 * z + 1) * z + 0 = z; ring1
        have hE01 : (coupledNnnSymbol.polyMatrix 0 1).eval z = ⟨(1 : Rational) / 2, 0⟩ * z ^ 2 := by
          rw [hP01]; change ((0 * z + ⟨(1 : Rational) / 2, 0⟩) * z + 0) * z + 0 = ⟨(1 : Rational) / 2, 0⟩ * z ^ 2; ring1
        have hE10 : (coupledNnnSymbol.polyMatrix 1 0).eval z = ⟨(1 : Rational) / 2, 0⟩ := by
          rw [hP10]; change 0 * z + ⟨(1 : Rational) / 2, 0⟩ = ⟨(1 : Rational) / 2, 0⟩; ring1
        have hE11 : (coupledNnnSymbol.polyMatrix 1 1).eval z = z := by
          rw [hP11]; change (0 * z + 1) * z + 0 = z; ring1
        have h1 : (polyConst 1).eval z = 1 := eval_polyConst 1 z
        have h0 : (polyConst 0).eval z = 0 := eval_polyConst 0 z
        have hN2 : (polyLinear (-2) 0).eval z = -2 * z := by
          have hn : (⟨-(2 : Rational), 0⟩ : Canonical) = -2 := by decide +kernel
          rw [eval_polyLinear_zero, hn]
        have h2H : (2 : Canonical) * ⟨(1 : Rational) / 2, 0⟩ = 1 := by decide +kernel
        have hSub : (⟨(1 : Rational) / 2, 0⟩ : Canonical) - 2 = ⟨-(3 : Rational) / 2, 0⟩ := by decide +kernel
        apply SquareMatrix.matrix_ext; intro r c
        rw [Multiplication.mul_apply, sumFin2, Multiplication.mul_apply, Multiplication.mul_apply, sumFin2, sumFin2]
        unfold scalarDiag; rw [matrixOfFn_apply]
        match r, c with
        | ⟨0, _⟩, ⟨0, _⟩ =>
            rw [ite_eq_left rfl]
            change ((polyConst 0).eval z * (coupledNnnSymbol.polyMatrix 0 0).eval z +
                (polyConst 1).eval z * (coupledNnnSymbol.polyMatrix 1 0).eval z) * (polyConst 1).eval z +
              ((polyConst 0).eval z * (coupledNnnSymbol.polyMatrix 0 1).eval z +
                (polyConst 1).eval z * (coupledNnnSymbol.polyMatrix 1 1).eval z) * (polyConst 0).eval z =
              0 * z + ⟨(1 : Rational) / 2, 0⟩
            rw [h1, h0, hE00, hE01, hE10, hE11]; ring1
        | ⟨0, _⟩, ⟨1, _⟩ =>
            rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]
            change ((polyConst 0).eval z * (coupledNnnSymbol.polyMatrix 0 0).eval z +
                (polyConst 1).eval z * (coupledNnnSymbol.polyMatrix 1 0).eval z) * (polyLinear (-2) 0).eval z +
              ((polyConst 0).eval z * (coupledNnnSymbol.polyMatrix 0 1).eval z +
                (polyConst 1).eval z * (coupledNnnSymbol.polyMatrix 1 1).eval z) * (polyConst 1).eval z = 0
            rw [h1, h0, hN2, hE00, hE01, hE10, hE11]
            calc
              _ = -(2 * ⟨(1 : Rational) / 2, 0⟩) * z + z := by ring1
              _ = -1 * z + z := by rw [h2H]
              _ = 0 := by ring1
        | ⟨1, _⟩, ⟨0, _⟩ =>
            rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]
            change ((polyConst 1).eval z * (coupledNnnSymbol.polyMatrix 0 0).eval z +
                (polyLinear (-2) 0).eval z * (coupledNnnSymbol.polyMatrix 1 0).eval z) * (polyConst 1).eval z +
              ((polyConst 1).eval z * (coupledNnnSymbol.polyMatrix 0 1).eval z +
                (polyLinear (-2) 0).eval z * (coupledNnnSymbol.polyMatrix 1 1).eval z) * (polyConst 0).eval z = 0
            rw [h1, h0, hN2, hE00, hE01, hE10, hE11]
            calc
              _ = z - (2 * ⟨(1 : Rational) / 2, 0⟩) * z := by ring1
              _ = z - 1 * z := by rw [h2H]
              _ = 0 := by ring1
        | ⟨1, _⟩, ⟨1, _⟩ =>
            rw [ite_eq_left rfl]
            change ((polyConst 1).eval z * (coupledNnnSymbol.polyMatrix 0 0).eval z +
                (polyLinear (-2) 0).eval z * (coupledNnnSymbol.polyMatrix 1 0).eval z) * (polyLinear (-2) 0).eval z +
              ((polyConst 1).eval z * (coupledNnnSymbol.polyMatrix 0 1).eval z +
                (polyLinear (-2) 0).eval z * (coupledNnnSymbol.polyMatrix 1 1).eval z) * (polyConst 1).eval z =
              ((0 * z + ⟨-(3 : Rational) / 2, 0⟩) * z + 0) * z + 0
            rw [h1, hN2, hE00, hE01, hE10, hE11]
            calc
              _ = (z - (2 * ⟨(1 : Rational) / 2, 0⟩) * z) * (-2 * z) + (⟨(1 : Rational) / 2, 0⟩ - 2) * z ^ 2 := by ring1
              _ = (z - 1 * z) * (-2 * z) + ⟨-(3 : Rational) / 2, 0⟩ * z ^ 2 := by rw [h2H, hSub]
              _ = _ := by ring1 }

/-- Complete half-line chiral edge-mode recurrence for the coupled `2 × 2` NNN chain
(`sublatticeAEdgeDim = 2`, `sublatticeBEdgeDim = 0`, `bulkWinding = -2`, `chiralEdgeIndex = 2`). -/
def coupledNnnRecurrence : ChiralBlochRecurrence coupledNnnSymbol :=
  ChiralBlochRecurrence.ofBlockRecurrence
    (BlockRecurrence.prepare coupledNnnSymbol coupledNnnPolyDiag fun i =>
      match i with
      | ⟨0, _⟩ => (InsideFactorization.const ⟨(1 : Rational) / 2, 0⟩ (by decide)).ofEvalEq (fun _ => rfl)
      | ⟨1, _⟩ => (InsideFactorization.monomialPower ⟨-(3 : Rational) / 2, 0⟩ (by decide) 2).ofEvalEq (fun z => by
          rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant]
          change ((0 * z + ⟨-(3 : Rational) / 2, 0⟩) * z + 0) * z + 0 = ⟨-(3 : Rational) / 2, 0⟩ * z ^ 2
          ring1))

/-- Example B3.4: 1-parameter SSH topological phase transition path `h_t(z) = (1/2 + t) + z⁻¹`
for `t ∈ [0, 1]`, transitioning from topological (`t = 0`, `edgeIndex = 1`) through the bulk gap
closure (`t = 1/2, z = -1`) to trivial (`t = 1`, `edgeIndex = 0`, jump `-1`). -/
@[expose] def sshPhaseTransitionPath : Purelib.Polynomial.Laurent.Path :=
  ⟨[⟨⟨[1, ⟨(1 : Rational) / 2, 0⟩]⟩, .nonnegative 0⟩, ⟨⟨[1]⟩, .negative 0⟩]⟩

/-! ## Milestone A3 worked examples: CCL trigonometric and exponential Hermitian channel paths -/

section CCLChannelExamples

open Purelib.Approximation.Gaussian

/-- CCL cosine entry channel `t ↦ cos(t)` built directly from `Trigonometric.Name.cosine`. -/
@[expose] def cclCosineChannel : Approximation.MatrixEntryChannel :=
  Approximation.MatrixEntryChannel.ofCoherentNamed fun t =>
    Trigonometric.Name.cosine (Name.Coherent.CoherentNamed.Coherence.exact ⟨t, 0⟩)

/-- CCL sine entry channel `t ↦ sin(t)` built directly from `Trigonometric.Name.sine`. -/
@[expose] def cclSineChannel : Approximation.MatrixEntryChannel :=
  Approximation.MatrixEntryChannel.ofCoherentNamed fun t =>
    Trigonometric.Name.sine (Name.Coherent.CoherentNamed.Coherence.exact ⟨t, 0⟩)

/-- Shifted CCL exponential entry channel `t ↦ exp(s * t) - 2` built from
`Exponential.Progressive.Range.Coherent.exp`. -/
@[expose] def cclExpShiftChannel (s : Rational) : Approximation.MatrixEntryChannel :=
  Approximation.MatrixEntryChannel.ofCoherentNamed fun t =>
    Name.Coherent.CoherentNamed.sub
      (Exponential.Progressive.Range.Coherent.exp (Name.Basic.Named.exact ⟨s * t, 0⟩))
      (Name.Coherent.CoherentNamed.Coherence.exact 2)

end CCLChannelExamples

/-- Example A3.1: diagonal trigonometric CCL Hermitian path `diag(cos t, sin t)` on `[1/2, 2]`
with certified spectral flow `-1` (`neg(1/2) = 0 → neg(2) = 1`). -/
@[expose] def trigDiagChannelPath : Approximation.HermitianChannelPath 2 where
  tStart := (1 : Rational) / 2
  tStop := 2
  tOrdered := by decide
  entries := fun r c =>
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ => cclCosineChannel
    | ⟨1, _⟩, ⟨1, _⟩ => cclSineChannel
    | _, _ => Approximation.MatrixEntryChannel.ofExact fun _ => 0
  lipschitzSq := 1
  lipschitzSq_nonneg := by decide

/-- Example A3.2: coupled `2 × 2` trigonometric CCL Hermitian path
`[[cos t, (1/4) sin t], [(1/4) sin t, sin t]]` on `[1/2, 2]` with certified spectral flow `-1`. -/
@[expose] def trigCoupledChannelPath : Approximation.HermitianChannelPath 2 where
  tStart := (1 : Rational) / 2
  tStop := 2
  tOrdered := by decide
  entries := fun r c =>
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ => cclCosineChannel
    | ⟨1, _⟩, ⟨1, _⟩ => cclSineChannel
    | _, _ => Approximation.MatrixEntryChannel.scaleReal ((1 : Rational) / 4) cclSineChannel
  lipschitzSq := 1
  lipschitzSq_nonneg := by decide

/-- Example A3.3: shifted exponential CCL Hermitian path `diag(exp(t) - 2, exp(-t) - 2)` on `[0, 1]`
with certified spectral flow `+1` (`neg(0) = 2 → neg(1) = 1`). -/
@[expose] def expShiftChannelPath : Approximation.HermitianChannelPath 2 where
  tStart := 0
  tStop := 1
  tOrdered := by decide
  entries := fun r c =>
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ => cclExpShiftChannel 1
    | ⟨1, _⟩, ⟨1, _⟩ => cclExpShiftChannel (-1)
    | _, _ => Approximation.MatrixEntryChannel.ofExact fun _ => 0
  lipschitzSq := 9
  lipschitzSq_nonneg := by decide

end Purelib.Examples.LinearAlgebra.SpectralFlow
