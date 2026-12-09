module

public import Purelib.LinearAlgebra.Symplectic.Lagrangian
public import Purelib.Polynomial.Winding.Path
import Purelib.LinearAlgebra.SpectralFlow.Cayley
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Polynomial.Dense.Rational.Pair.Product
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Matrix.Determinant.Block
import Purelib.LinearAlgebra.Matrix.Determinant.Schur

/-! Constructive finite Maslov index for piecewise-polynomial Lagrangian paths over `ℚ(i)`
via the exact rational unitary Souriau map `W(t) = (X(t) - i Y(t))(X(t) + i Y(t))^{-1}`,
together with closed-loop Maslov indices, arbitrary reference Lagrangians, and synchronization
helpers for homotopy comparisons. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_split sumFin_zero
  sumFin_mul_left sumFin_mul_right sumFin_ite_eq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular)
open Purelib.LinearAlgebra.Matrix.Blocks (block block_ll block_lr block_rl block_rr)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul matrixVector matrixVector_apply
  scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.SpectralFlow.Suspension hiding PolyMatrix
open Purelib.LinearAlgebra.SpectralFlow.Cayley
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Components (realPart imagPart eval_realPart eval_imagPart)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Product (eval_productReal eval_productImag)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
  (cauchyIndex2_constants cauchyIndex2_eq_of_eval_eq cauchyIndex2_neg_denominator
   cauchyIndex2_reverse cauchyIndex2_add)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic.Sturm (cauchyIndex2)
open Purelib.Polynomial.Winding.Path

/-! ## Conjugate edges, positive-real bridges, and the Souriau determinant ray -/

/-- Real part of `e.evalAt t` equals `e.realPart.eval t`. -/
theorem evalAt_re (e : ClearEdge) (t : Rational) : (e.evalAt t).re = e.realPart.eval t := rfl

/-- Imaginary part of `e.evalAt t` equals `e.imagPart.eval t`. -/
theorem evalAt_im (e : ClearEdge) (t : Rational) : (e.evalAt t).im = e.imagPart.eval t := rfl

/-- Positive dot product of two clear edges from pointwise `evalAt` norm-squared dominance. -/
theorem positiveDot_of_evalAt_normSq_lt {e1 e2 : ClearEdge} {t : Rational}
    (dom : normSq (e2.evalAt t - e1.evalAt t) < normSq (e1.evalAt t)) :
    0 < e1.realPart.eval t * e2.realPart.eval t + e1.imagPart.eval t * e2.imagPart.eval t :=
  ClearEdge.positiveDot_of_normSq_lt dom

/-- Two clear edges with matching intervals, orientations, and pointwise evaluations have equal raw index. -/
theorem rawIndex_eq_of_evalAt_eq (e1 e2 : ClearEdge)
    (hL : e1.lower = e2.lower) (hU : e1.upper = e2.upper) (hF : e1.forward = e2.forward)
    (hEv : ∀ t : Rational, e1.evalAt t = e2.evalAt t) :
    e1.rawIndex = e2.rawIndex := by
  unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
  rw [hF, hL, hU]
  exact cauchyIndex2_eq_of_eval_eq _ _ _ _ _ _
    (fun t => by rw [← evalAt_re, ← evalAt_re, hEv t])
    (fun t => by rw [← evalAt_im, ← evalAt_im, hEv t])

/-- Transporting the stop vertex of a `ClearChain` preserves `rawIndex`. -/
theorem transportStop_rawIndex {a b b' : Canonical} (eq : b = b') (ch : ClearChain a b) :
    (ClearChain.transportStop eq ch).rawIndex = ch.rawIndex := by
  cases eq; rfl

/-- Transporting the start vertex of a `ClearChain` preserves `rawIndex`. -/
theorem transportStart_rawIndex {a a' b : Canonical} (eq : a = a') (ch : ClearChain a b) :
    (ClearChain.transportStart eq ch).rawIndex = ch.rawIndex := by
  cases eq; rfl

/-- Raw Cauchy index of `ClearChain.cons` equals `e.rawIndex + rest.rawIndex`. -/
theorem cons_rawIndex {a c : Canonical} (e : ClearEdge) (hS : e.startVal = a)
    (rest : ClearChain e.stopVal c) :
    (ClearChain.cons e hS rest).rawIndex = e.rawIndex + rest.rawIndex := rfl

/-- Raw Cauchy index of `ClearChain.nil` equals `0`. -/
theorem nil_rawIndex (a : Canonical) : (ClearChain.nil a).rawIndex = 0 := rfl

/-- Isotropy at the start of a `LagrangianPath`. -/
theorem start_isotropic {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail)) : IsIsotropic path.startX path.startY :=
  piece.isotropic piece.start

/-- Isotropy at the stop of a `LagrangianPath`. -/
theorem stop_isotropic {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail)) : IsIsotropic path.stopX path.stopY :=
  path.lastPiece.isotropic path.lastPiece.stop

/-- Conjugate a `ClearEdge` pointwise (`realPart` unchanged, `imagPart` negated). -/
@[expose] def conjEdge (e : ClearEdge) : ClearEdge where
  realPart := e.realPart
  imagPart := -e.imagPart
  lower := e.lower
  upper := e.upper
  proper := e.proper
  forward := e.forward
  clearance :=
    { bound := e.clearance.bound
      positive := e.clearance.positive
      lower := fun t ht => by
        rw [DensePolynomial.eval_neg]
        have hSq : (-e.imagPart.eval t) ^ 2 = e.imagPart.eval t ^ 2 := by ring1
        rw [hSq]
        exact e.clearance.lower t ht }

/-- Lower endpoint of `conjEdge e` equals `e.lower`. -/
theorem conjEdge_lower (e : ClearEdge) : (conjEdge e).lower = e.lower := rfl

/-- Upper endpoint of `conjEdge e` equals `e.upper`. -/
theorem conjEdge_upper (e : ClearEdge) : (conjEdge e).upper = e.upper := rfl

/-- Orientation of `conjEdge e` equals `e.forward`. -/
theorem conjEdge_forward (e : ClearEdge) : (conjEdge e).forward = e.forward := rfl

/-- Pointwise evaluation of `conjEdge e` is `conj (e.evalAt t)`. -/
theorem conjEdge_evalAt (e : ClearEdge) (t : Rational) :
    (conjEdge e).evalAt t = conj (e.evalAt t) := by
  unfold conjEdge ClearEdge.evalAt
  dsimp only
  rw [DensePolynomial.eval_neg]
  rfl

/-- Start value of `conjEdge e` is `conj e.startVal`. -/
theorem conjEdge_startVal (e : ClearEdge) : (conjEdge e).startVal = conj e.startVal :=
  conjEdge_evalAt e e.startParam

/-- Stop value of `conjEdge e` is `conj e.stopVal`. -/
theorem conjEdge_stopVal (e : ClearEdge) : (conjEdge e).stopVal = conj e.stopVal :=
  conjEdge_evalAt e e.stopParam

/-- Lower endpoint of `e1.mul e2` equals `e1.lower`. -/
theorem mulEdge_lower (e1 e2 : ClearEdge)
    (hL : e1.lower = e2.lower) (hU : e1.upper = e2.upper) (hF : e1.forward = e2.forward) :
    (e1.mul e2 hL hU hF).lower = e1.lower := rfl

/-- Upper endpoint of `e1.mul e2` equals `e1.upper`. -/
theorem mulEdge_upper (e1 e2 : ClearEdge)
    (hL : e1.lower = e2.lower) (hU : e1.upper = e2.upper) (hF : e1.forward = e2.forward) :
    (e1.mul e2 hL hU hF).upper = e1.upper := rfl

/-- Orientation of `e1.mul e2` equals `e1.forward`. -/
theorem mulEdge_forward (e1 e2 : ClearEdge)
    (hL : e1.lower = e2.lower) (hU : e1.upper = e2.upper) (hF : e1.forward = e2.forward) :
    (e1.mul e2 hL hU hF).forward = e1.forward := rfl

/-- Pointwise evaluation of `e1.mul e2` equals `e1.evalAt t * e2.evalAt t`. -/
theorem mulEdge_evalAt (e1 e2 : ClearEdge)
    (hL : e1.lower = e2.lower) (hU : e1.upper = e2.upper) (hF : e1.forward = e2.forward)
    (t : Rational) :
    (e1.mul e2 hL hU hF).evalAt t = e1.evalAt t * e2.evalAt t := by
  unfold ClearEdge.mul ClearEdge.evalAt
  dsimp only
  apply Gaussian.Basic.ext
  · exact eval_productReal _ _ _ _ _
  · exact eval_productImag _ _ _ _ _

/-- Start value of `e1.mul e2` equals `e1.startVal * e2.startVal`. -/
theorem mulEdge_startVal (e1 e2 : ClearEdge)
    (hL : e1.lower = e2.lower) (hU : e1.upper = e2.upper) (hF : e1.forward = e2.forward) :
    (e1.mul e2 hL hU hF).startVal = e1.startVal * e2.startVal := by
  have hParam : (e1.mul e2 hL hU hF).startParam = e1.startParam := by
    unfold ClearEdge.startParam ClearEdge.mul; dsimp only
  have hParam2 : e1.startParam = e2.startParam := by
    unfold ClearEdge.startParam; rw [hF, hL, hU]
  unfold ClearEdge.startVal
  rw [hParam, mulEdge_evalAt, hParam2]

/-- Stop value of `e1.mul e2` equals `e1.stopVal * e2.stopVal`. -/
theorem mulEdge_stopVal (e1 e2 : ClearEdge)
    (hL : e1.lower = e2.lower) (hU : e1.upper = e2.upper) (hF : e1.forward = e2.forward) :
    (e1.mul e2 hL hU hF).stopVal = e1.stopVal * e2.stopVal := by
  have hParam : (e1.mul e2 hL hU hF).stopParam = e1.stopParam := by
    unfold ClearEdge.stopParam ClearEdge.mul; dsimp only
  have hParam2 : e1.stopParam = e2.stopParam := by
    unfold ClearEdge.stopParam; rw [hF, hL, hU]
  unfold ClearEdge.stopVal
  rw [hParam, mulEdge_evalAt, hParam2]

/-- Positive-real linear bridge edge from `⟨rB, 0⟩` to `⟨rA, 0⟩` (`rA, rB > 0`), with raw index `0`. -/
def positiveRealBridge (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA) : ClearEdge :=
  let bound : Rational := min rB rA ^ 2
  have boundPos : 0 < bound :=
    exact_rational_sq_pos (Basic.lt_min rBPos rAPos).ne.symm
  { realPart := ⟨[rA - rB, rB]⟩
    imagPart := ⟨[0]⟩
    lower := 0
    upper := 1
    proper := by decide
    forward := true
    clearance :=
      { bound := bound
        positive := boundPos
        lower := fun u hu => by
          have hReal : (⟨[rA - rB, rB]⟩ : CoordinatePolynomial).eval u = (1 - u) * rB + u * rA := by
            change ((0 : Rational) * u + (rA - rB)) * u + rB = (1 - u) * rB + u * rA; ring1
          have hImag : (⟨[0]⟩ : CoordinatePolynomial).eval u = 0 := by
            change (0 : Rational) * u + 0 = 0; ring1
          rw [hReal, hImag, show (0 : Rational) ^ 2 = 0 by decide, add_zero]
          have oneSubNonneg : 0 ≤ 1 - u := sub_nonneg_direct hu.2
          have mPos : 0 < min rB rA := Basic.lt_min rBPos rAPos
          have h1 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_left rB rA) oneSubNonneg
          have h2 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_right rB rA) hu.1
          have hGe : min rB rA ≤ (1 - u) * rB + u * rA := by
            have hS := add_le_add_direct h1 h2
            exact (show min rB rA = (1 - u) * min rB rA + u * min rB rA by ring1).trans_le hS
          dsimp only [bound]
          rw [pow_two, pow_two]
          exact mul_le_mul_direct hGe hGe mPos.le (mPos.le.trans hGe) } }

/-- Lower endpoint of `positiveRealBridge` is `0`. -/
theorem positiveRealBridge_lower (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA) :
    (positiveRealBridge rB rA rBPos rAPos).lower = 0 := by
  unfold positiveRealBridge; rfl

/-- Upper endpoint of `positiveRealBridge` is `1`. -/
theorem positiveRealBridge_upper (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA) :
    (positiveRealBridge rB rA rBPos rAPos).upper = 1 := by
  unfold positiveRealBridge; rfl

/-- Orientation of `positiveRealBridge` is `true`. -/
theorem positiveRealBridge_forward (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA) :
    (positiveRealBridge rB rA rBPos rAPos).forward = true := by
  unfold positiveRealBridge; rfl

/-- Real part of `positiveRealBridge` at `u` equals `(1 - u) * rB + u * rA`. -/
theorem positiveRealBridge_realPart_eval (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA)
    (u : Rational) :
    (positiveRealBridge rB rA rBPos rAPos).realPart.eval u = (1 - u) * rB + u * rA := by
  change ((0 : Rational) * u + (rA - rB)) * u + rB = (1 - u) * rB + u * rA; ring1

/-- Imaginary part of `positiveRealBridge` at `u` equals `0`. -/
theorem positiveRealBridge_imagPart_eval (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA)
    (u : Rational) :
    (positiveRealBridge rB rA rBPos rAPos).imagPart.eval u = 0 := by
  change (0 : Rational) * u + 0 = 0; ring1

/-- Start value of `positiveRealBridge rB rA` is `⟨rB, 0⟩`. -/
theorem positiveRealBridge_startVal (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA) :
    (positiveRealBridge rB rA rBPos rAPos).startVal = ⟨rB, 0⟩ := by
  unfold ClearEdge.startVal ClearEdge.evalAt ClearEdge.startParam
  rw [positiveRealBridge_forward, ite_eq_left rfl, positiveRealBridge_lower,
    positiveRealBridge_realPart_eval, positiveRealBridge_imagPart_eval]
  apply Gaussian.Basic.ext
  · change (1 - 0) * rB + 0 * rA = rB; ring1
  · rfl

/-- Stop value of `positiveRealBridge rB rA` is `⟨rA, 0⟩`. -/
theorem positiveRealBridge_stopVal (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA) :
    (positiveRealBridge rB rA rBPos rAPos).stopVal = ⟨rA, 0⟩ := by
  unfold ClearEdge.stopVal ClearEdge.evalAt ClearEdge.stopParam
  rw [positiveRealBridge_forward, ite_eq_left rfl, positiveRealBridge_upper,
    positiveRealBridge_realPart_eval, positiveRealBridge_imagPart_eval]
  apply Gaussian.Basic.ext
  · change (1 - 1) * rB + 1 * rA = rA; ring1
  · rfl

/-- `positiveRealBridge rB rA` has raw Cauchy index `0`. -/
theorem positiveRealBridge_rawIndex (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA) :
    (positiveRealBridge rB rA rBPos rAPos).rawIndex = 0 := by
  let constEdge : ClearEdge :=
    { realPart := DensePolynomial.constant 1
      imagPart := DensePolynomial.constant 0
      lower := 0
      upper := 1
      proper := by decide
      forward := true
      clearance :=
        { bound := 1
          positive := by decide
          lower := fun _ _ => by
            rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
            exact (by decide : (1 : Rational) ≤ 1 ^ 2 + 0 ^ 2) } }
  have hDot : ∀ u : Rational, (0 : Rational) ≤ u ∧ u ≤ 1 →
      0 < constEdge.realPart.eval u * (positiveRealBridge rB rA rBPos rAPos).realPart.eval u +
        constEdge.imagPart.eval u * (positiveRealBridge rB rA rBPos rAPos).imagPart.eval u := by
    intro u hu
    rw [positiveRealBridge_realPart_eval, positiveRealBridge_imagPart_eval]
    change 0 < (DensePolynomial.constant (1 : Rational)).eval u * ((1 - u) * rB + u * rA) +
        (DensePolynomial.constant (0 : Rational)).eval u * 0
    rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant, one_mul, zero_mul, add_zero]
    have oneSubNonneg : 0 ≤ 1 - u := sub_nonneg_direct hu.2
    have mPos : 0 < min rB rA := Basic.lt_min rBPos rAPos
    have h1 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_left rB rA) oneSubNonneg
    have h2 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_right rB rA) hu.1
    exact mPos.trans_le ((show min rB rA = (1 - u) * min rB rA + u * min rB rA by ring1).trans_le
      (add_le_add_direct h1 h2))
  have hComp := constEdge.positiveDot_rawIndex (positiveRealBridge rB rA rBPos rAPos)
    (positiveRealBridge_lower _ _ _ _).symm
    (positiveRealBridge_upper _ _ _ _).symm
    (positiveRealBridge_forward _ _ _ _).symm hDot
  have hConstRaw : constEdge.rawIndex = 0 := by
    unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
    dsimp only [constEdge]
    rw [show (if (true : Bool) = true then (0 : Rational) else 1) = 0 from rfl,
      show (if (true : Bool) = true then (1 : Rational) else 0) = 1 from rfl]
    exact cauchyIndex2_constants 1 0 0 1
  have hCorrConst (r : Rational) :
      Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2 ⟨1, 0⟩ ⟨r, 0⟩ =
        (Data.Rat.Sign.Jump.signJump 1 0 : Int) + (Data.Rat.Sign.Jump.signJump 1 0 : Int) := by
    unfold Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2
    dsimp only
    have hIm0 : (1 : Rational) * 0 - 0 * r = 0 := by ring1
    have hProd1 : ((1 : Rational) * r + 0 * 0) * ((1 : Rational) * 0 - 0 * r) = 0 := by
      rw [hIm0, mul_zero]
    have hProd2 : ((1 : Rational) * 0 - 0 * r) * (-(0 : Rational) * 0) = 0 := by
      rw [hIm0, zero_mul]
    rw [hProd1, hProd2]
  have hConstStart : constEdge.startVal = ⟨1, 0⟩ := by
    unfold ClearEdge.startVal ClearEdge.evalAt ClearEdge.startParam
    dsimp only [constEdge]
    rw [show (if (true : Bool) = true then (0 : Rational) else 1) = 0 from rfl,
      DensePolynomial.eval_constant, DensePolynomial.eval_constant]
  have hConstStop : constEdge.stopVal = ⟨1, 0⟩ := by
    unfold ClearEdge.stopVal ClearEdge.evalAt ClearEdge.stopParam
    dsimp only [constEdge]
    rw [show (if (true : Bool) = true then (1 : Rational) else 0) = 1 from rfl,
      DensePolynomial.eval_constant, DensePolynomial.eval_constant]
  rw [hComp, hConstRaw, hConstStart, hConstStop,
    positiveRealBridge_startVal, positiveRealBridge_stopVal,
    hCorrConst rB, hCorrConst rA]
  ring1

/-- Positive-real-scaled Souriau determinant value `det(X - i Y) * conj(det(X + i Y))`.

Equals `⟨normSq(det(X + i Y)), 0⟩ * det W(X, Y)` for every Lagrangian frame `(X, Y)`. -/
@[expose] def souriauRay {n : Nat} (X Y : SquareMatrix Canonical n) : Canonical :=
  scalarDeterminant n (minusImag X Y) * conj (scalarDeterminant n (plusImag X Y))

/-- For a real-scaled zero vertical block `(X, 0)`, `souriauRay X 0 = ⟨normSq (det X), 0⟩`. -/
theorem souriauRay_zero_right {n : Nat} (X : SquareMatrix Canonical n) :
    souriauRay X (matrixOfFn fun _ _ => 0) = ⟨normSq (scalarDeterminant n X), 0⟩ := by
  have hPlus : plusImag X (matrixOfFn fun _ _ => 0) = X := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [plusImag_apply, matrixOfFn_apply, mul_zero, add_zero]
  have hMinus : minusImag X (matrixOfFn fun _ _ => 0) = X := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [minusImag_apply, matrixOfFn_apply, mul_zero, add_zero]
  unfold souriauRay
  rw [hPlus, hMinus]
  change scalarDeterminant n X * Canonical.conj (scalarDeterminant n X) = _
  rw [Gaussian.Basic.Canonical.mul_conj, Gaussian.Norm.Basic.normSq_eq_canonical]

/-- Negating both blocks of a frame leaves `souriauRay` identically unchanged:
`souriauRay (-X) (-Y) = souriauRay X Y`. -/
theorem souriauRay_neg {n : Nat} (X Y : SquareMatrix Canonical n) :
    souriauRay (SquareMatrix.Arithmetic.scale (-1 : Canonical) X)
      (SquareMatrix.Arithmetic.scale (-1 : Canonical) Y) = souriauRay X Y := by
  have hMinus : minusImag (SquareMatrix.Arithmetic.scale (-1 : Canonical) X)
      (SquareMatrix.Arithmetic.scale (-1 : Canonical) Y) =
      SquareMatrix.Arithmetic.scale (-1 : Canonical) (minusImag X Y) := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply,
      SquareMatrix.Arithmetic.scale_apply, minusImag_apply]
    ring1
  have hPlus : plusImag (SquareMatrix.Arithmetic.scale (-1 : Canonical) X)
      (SquareMatrix.Arithmetic.scale (-1 : Canonical) Y) =
      SquareMatrix.Arithmetic.scale (-1 : Canonical) (plusImag X Y) := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply,
      SquareMatrix.Arithmetic.scale_apply, plusImag_apply]
    ring1
  have hNegPowSq (k : Nat) : ((-1 : Canonical) ^ k) * conj ((-1 : Canonical) ^ k) = 1 := by
    induction k with
    | zero => decide +kernel
    | succ m ih =>
        rw [pow_succ, Gaussian.Basic.conj_mul]
        have hNeg : (-1 : Canonical) * conj (-1 : Canonical) = 1 := by decide +kernel
        calc
          ((-1 : Canonical) ^ m * (-1 : Canonical)) * (conj ((-1 : Canonical) ^ m) * conj (-1 : Canonical)) =
              (((-1 : Canonical) ^ m) * conj ((-1 : Canonical) ^ m)) * ((-1 : Canonical) * conj (-1 : Canonical)) := by
                ring1
          _ = 1 * 1 := by rw [ih, hNeg]
          _ = 1 := one_mul 1
  unfold souriauRay
  rw [hMinus, hPlus, scale_eq_mul_scaleIdentity, scale_eq_mul_scaleIdentity,
    scalarDeterminant_mul, scalarDeterminant_mul, scalarDeterminant_scaleIdentity,
    Gaussian.Basic.conj_mul]
  calc
    ((-1 : Canonical) ^ n * scalarDeterminant n (minusImag X Y)) *
        (conj ((-1 : Canonical) ^ n) * conj (scalarDeterminant n (plusImag X Y))) =
        (((-1 : Canonical) ^ n) * conj ((-1 : Canonical) ^ n)) *
          (scalarDeterminant n (minusImag X Y) * conj (scalarDeterminant n (plusImag X Y))) := by ring1
    _ = 1 * (scalarDeterminant n (minusImag X Y) * conj (scalarDeterminant n (plusImag X Y))) := by
          rw [hNegPowSq n]
    _ = scalarDeterminant n (minusImag X Y) * conj (scalarDeterminant n (plusImag X Y)) := one_mul _

/-- For a Hermitian matrix `H`, `souriauRay H I = det(H - i I)^2`. -/
theorem souriauRay_ofHermitian {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    souriauRay H identity =
      scalarDeterminant n (shifted H ⟨0, 1⟩) * scalarDeterminant n (shifted H ⟨0, 1⟩) := by
  have hMinus : minusImag H identity = shifted H ⟨0, 1⟩ := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [minusImag_apply]; unfold shifted
    rw [SquareMatrix.add_apply, scaleIdentity_apply]
    unfold identity; rw [matrixOfFn_apply]
    by_cases h : r = c
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
      apply congrArg (H r c + ·); decide +kernel
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hPlus : plusImag H identity = shifted H ⟨0, -1⟩ := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [plusImag_apply]; unfold shifted
    rw [SquareMatrix.add_apply, scaleIdentity_apply]
    unfold identity; rw [matrixOfFn_apply]
    by_cases h : r = c
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
      apply congrArg (H r c + ·); decide +kernel
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  unfold souriauRay
  rw [hMinus, hPlus, ← scalarDeterminant_adjoint, adjoint_shifted_imag hH 1]

/-- `souriauRay` of a block-diagonal frame equals the product of the two `souriauRay`s. -/
theorem souriauRay_blockDiag {m n : Nat} (X1 Y1 : SquareMatrix Canonical m) (X2 Y2 : SquareMatrix Canonical n) :
    souriauRay
      (block X1 (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) X2)
      (block Y1 (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) Y2) =
      souriauRay X1 Y1 * souriauRay X2 Y2 := by
  have hPlus : plusImag
      (block X1 (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) X2)
      (block Y1 (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) Y2) =
      block (plusImag X1 Y1) (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) (plusImag X2 Y2) := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [plusImag_apply]
    by_cases hr : r.val < m
    · have hR : r = Fin.castAdd n ⟨r.val, hr⟩ := Fin.ext rfl
      rw [hR]
      by_cases hc : c.val < m
      · have hC : c = Fin.castAdd n ⟨c.val, hc⟩ := Fin.ext rfl
        rw [hC, block_ll, block_ll, block_ll, plusImag_apply]
      · have hcGe : m ≤ c.val := Nat.le_of_not_lt hc
        have hC : c = Fin.natAdd m ⟨c.val - m, Nat.sub_lt_left_of_lt_add hcGe c.isLt⟩ :=
          Fin.ext (Nat.add_sub_of_le hcGe).symm
        rw [hC, block_lr, block_lr, block_lr, Rectangular.ofFn_apply, mul_zero, add_zero]
    · have hrGe : m ≤ r.val := Nat.le_of_not_lt hr
      have hR : r = Fin.natAdd m ⟨r.val - m, Nat.sub_lt_left_of_lt_add hrGe r.isLt⟩ :=
        Fin.ext (Nat.add_sub_of_le hrGe).symm
      rw [hR]
      by_cases hc : c.val < m
      · have hC : c = Fin.castAdd n ⟨c.val, hc⟩ := Fin.ext rfl
        rw [hC, block_rl, block_rl, block_rl, Rectangular.ofFn_apply, mul_zero, add_zero]
      · have hcGe : m ≤ c.val := Nat.le_of_not_lt hc
        have hC : c = Fin.natAdd m ⟨c.val - m, Nat.sub_lt_left_of_lt_add hcGe c.isLt⟩ :=
          Fin.ext (Nat.add_sub_of_le hcGe).symm
        rw [hC, block_rr, block_rr, block_rr, plusImag_apply]
  have hMinus : minusImag
      (block X1 (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) X2)
      (block Y1 (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) Y2) =
      block (minusImag X1 Y1) (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) (minusImag X2 Y2) := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [minusImag_apply]
    by_cases hr : r.val < m
    · have hR : r = Fin.castAdd n ⟨r.val, hr⟩ := Fin.ext rfl
      rw [hR]
      by_cases hc : c.val < m
      · have hC : c = Fin.castAdd n ⟨c.val, hc⟩ := Fin.ext rfl
        rw [hC, block_ll, block_ll, block_ll, minusImag_apply]
      · have hcGe : m ≤ c.val := Nat.le_of_not_lt hc
        have hC : c = Fin.natAdd m ⟨c.val - m, Nat.sub_lt_left_of_lt_add hcGe c.isLt⟩ :=
          Fin.ext (Nat.add_sub_of_le hcGe).symm
        rw [hC, block_lr, block_lr, block_lr, Rectangular.ofFn_apply, mul_zero, add_zero]
    · have hrGe : m ≤ r.val := Nat.le_of_not_lt hr
      have hR : r = Fin.natAdd m ⟨r.val - m, Nat.sub_lt_left_of_lt_add hrGe r.isLt⟩ :=
        Fin.ext (Nat.add_sub_of_le hrGe).symm
      rw [hR]
      by_cases hc : c.val < m
      · have hC : c = Fin.castAdd n ⟨c.val, hc⟩ := Fin.ext rfl
        rw [hC, block_rl, block_rl, block_rl, Rectangular.ofFn_apply, mul_zero, add_zero]
      · have hcGe : m ≤ c.val := Nat.le_of_not_lt hc
        have hC : c = Fin.natAdd m ⟨c.val - m, Nat.sub_lt_left_of_lt_add hcGe c.isLt⟩ :=
          Fin.ext (Nat.add_sub_of_le hcGe).symm
        rw [hC, block_rr, block_rr, block_rr, minusImag_apply]
  unfold souriauRay
  rw [hPlus, hMinus, scalarDeterminant_blockUpper, scalarDeterminant_blockUpper, Gaussian.Basic.conj_mul]
  ring1

/-! ## Maslov loop, open and closed Maslov indices, and general reference Lagrangians -/

/-- Souriau determinant `ClearEdge` along a single `LagrangianPiece n`. -/
def pieceSouriauEdge {n : Nat} (p : LagrangianPiece n) : ClearEdge :=
  let eMinus := detClearEdge (polyMinusImag p.xEntries p.yEntries) p.start p.stop p.ordered true
    (p.gap ^ n) (pow_pos_direct p.gap_pos n)
    (fun t ht => by
      rw [eval_polyMinusImag]
      exact det_minusImag_normSq_lower (p.isotropic t) p.gap_pos (p.gap_lower t ht))
  let ePlus := detClearEdge (polyPlusImag p.xEntries p.yEntries) p.start p.stop p.ordered true
    (p.gap ^ n) (pow_pos_direct p.gap_pos n)
    (fun t ht => by
      rw [eval_polyPlusImag]
      exact det_plusImag_normSq_lower (p.isotropic t) p.gap_pos (p.gap_lower t ht))
  eMinus.mul (conjEdge ePlus)
    ((detClearEdge_lower _ _ _ _ _ _ _ _).trans (detClearEdge_lower _ _ _ _ _ _ _ _).symm)
    ((detClearEdge_upper _ _ _ _ _ _ _ _).trans (detClearEdge_upper _ _ _ _ _ _ _ _).symm)
    ((detClearEdge_forward _ _ _ _ _ _ _ _).trans (detClearEdge_forward _ _ _ _ _ _ _ _).symm)

/-- Lower endpoint of `pieceSouriauEdge p` is `p.start`. -/
theorem pieceSouriauEdge_lower {n : Nat} (p : LagrangianPiece n) :
    (pieceSouriauEdge p).lower = p.start := by
  unfold pieceSouriauEdge
  rw [mulEdge_lower, detClearEdge_lower]

/-- Upper endpoint of `pieceSouriauEdge p` is `p.stop`. -/
theorem pieceSouriauEdge_upper {n : Nat} (p : LagrangianPiece n) :
    (pieceSouriauEdge p).upper = p.stop := by
  unfold pieceSouriauEdge
  rw [mulEdge_upper, detClearEdge_upper]

/-- Orientation of `pieceSouriauEdge p` is `true`. -/
theorem pieceSouriauEdge_forward {n : Nat} (p : LagrangianPiece n) :
    (pieceSouriauEdge p).forward = true := by
  unfold pieceSouriauEdge
  rw [mulEdge_forward, detClearEdge_forward]

/-- Pointwise evaluation of `pieceSouriauEdge p` at `t` equals `souriauRay (p.evalX t) (p.evalY t)`. -/
theorem pieceSouriauEdge_evalAt {n : Nat} (p : LagrangianPiece n) (t : Rational) :
    (pieceSouriauEdge p).evalAt t = souriauRay (p.evalX t) (p.evalY t) := by
  unfold pieceSouriauEdge souriauRay LagrangianPiece.evalX LagrangianPiece.evalY
  rw [mulEdge_evalAt, conjEdge_evalAt, detClearEdge_evalAt, detClearEdge_evalAt,
    eval_polyMinusImag, eval_polyPlusImag]

/-- Start value of `pieceSouriauEdge p` is `souriauRay (p.evalX p.start) (p.evalY p.start)`. -/
theorem pieceSouriauEdge_startVal {n : Nat} (p : LagrangianPiece n) :
    (pieceSouriauEdge p).startVal = souriauRay (p.evalX p.start) (p.evalY p.start) := by
  have hParam : (pieceSouriauEdge p).startParam = p.start := by
    unfold ClearEdge.startParam
    rw [pieceSouriauEdge_forward, ite_eq_left rfl, pieceSouriauEdge_lower]
  unfold ClearEdge.startVal
  rw [hParam]
  exact pieceSouriauEdge_evalAt p p.start

/-- Stop value of `pieceSouriauEdge p` is `souriauRay (p.evalX p.stop) (p.evalY p.stop)`. -/
theorem pieceSouriauEdge_stopVal {n : Nat} (p : LagrangianPiece n) :
    (pieceSouriauEdge p).stopVal = souriauRay (p.evalX p.stop) (p.evalY p.stop) := by
  have hParam : (pieceSouriauEdge p).stopParam = p.stop := by
    unfold ClearEdge.stopParam
    rw [pieceSouriauEdge_forward, ite_eq_left rfl, pieceSouriauEdge_upper]
  unfold ClearEdge.stopVal
  rw [hParam]
  exact pieceSouriauEdge_evalAt p p.stop

/-- Open `ClearChain` of `pieceSouriauEdge`s along a `LagrangianPath`. -/
@[expose] def pathSouriauChain {n : Nat} : {piece : LagrangianPiece n} → {tail : List (LagrangianPiece n)} →
    (path : LagrangianPath (piece :: tail)) →
    ClearChain (souriauRay path.startX path.startY) (souriauRay path.stopX path.stopY)
  | piece, [], .single _ =>
      let e := pieceSouriauEdge piece
      .cons e (pieceSouriauEdge_startVal piece)
        (ClearChain.transportStop (pieceSouriauEdge_stopVal piece) (.nil e.stopVal))
  | piece, next :: rest, .cons _ _ _ joinX joinY tailPath =>
      let e := pieceSouriauEdge piece
      have hJoin : e.stopVal = souriauRay tailPath.startX tailPath.startY := by
        dsimp only [e]
        rw [pieceSouriauEdge_stopVal]
        change souriauRay (piece.evalX piece.stop) (piece.evalY piece.stop) =
          souriauRay (next.evalX next.start) (next.evalY next.start)
        rw [joinX, joinY]
      .cons e (pieceSouriauEdge_startVal piece)
        (ClearChain.transportStart hJoin.symm (pathSouriauChain tailPath))

/-- Raw Cauchy index of `pathSouriauChain` on a single piece. -/
theorem pathSouriauChain_single_rawIndex {n : Nat} (piece : LagrangianPiece n) :
    (pathSouriauChain (.single piece)).rawIndex = (pieceSouriauEdge piece).rawIndex := by
  unfold pathSouriauChain ClearChain.rawIndex
  exact (congrArg ((pieceSouriauEdge piece).rawIndex + ·)
    (transportStop_rawIndex (pieceSouriauEdge_stopVal piece)
      (.nil (pieceSouriauEdge piece).stopVal))).trans (add_zero _)

/-- Raw Cauchy index of `pathSouriauChain` on a `cons` path. -/
theorem pathSouriauChain_cons_rawIndex {n : Nat} (piece next : LagrangianPiece n)
    {tail : List (LagrangianPiece n)} (hB : piece.stop = next.start)
    (hX : piece.evalX piece.stop = next.evalX next.start)
    (hY : piece.evalY piece.stop = next.evalY next.start)
    (rest : LagrangianPath (next :: tail)) :
    (pathSouriauChain (.cons piece next hB hX hY rest)).rawIndex =
      (pieceSouriauEdge piece).rawIndex + (pathSouriauChain rest).rawIndex := by
  change (pieceSouriauEdge piece).rawIndex + (ClearChain.transportStart _ (pathSouriauChain rest)).rawIndex = _
  exact congrArg ((pieceSouriauEdge piece).rawIndex + ·)
    (transportStart_rawIndex _ (pathSouriauChain rest))

/-- Raw Cauchy index of `pathSouriauChain` is additive under `LagrangianPath.concat`. -/
theorem pathSouriauChain_concat_rawIndex {n : Nat} :
    {p1 : LagrangianPiece n} → {t1 : List (LagrangianPiece n)} →
    {p2 : LagrangianPiece n} → {t2 : List (LagrangianPiece n)} →
    (first : LagrangianPath (p1 :: t1)) → (second : LagrangianPath (p2 :: t2)) →
    (hB : first.stopParam = second.startParam) →
    (hX : first.stopX = second.startX) → (hY : first.stopY = second.startY) →
    (pathSouriauChain (first.concat second hB hX hY)).rawIndex =
      (pathSouriauChain first).rawIndex + (pathSouriauChain second).rawIndex
  | p1, [], p2, t2, .single _, second, hB, hX, hY => by
      have hB' : p1.stop = p2.start := hB
      have hX' : p1.evalX p1.stop = p2.evalX p2.start := hX
      have hY' : p1.evalY p1.stop = p2.evalY p2.start := hY
      change (pathSouriauChain (.cons p1 p2 hB' hX' hY' second)).rawIndex = _
      rw [pathSouriauChain_cons_rawIndex, pathSouriauChain_single_rawIndex]
  | p1, n1 :: r1, p2, t2, .cons _ _ hB1 hX1 hY1 rest, second, hB2, hX2, hY2 => by
      change (pathSouriauChain (.cons p1 n1 hB1 hX1 hY1 (rest.concat second hB2 hX2 hY2))).rawIndex = _
      rw [pathSouriauChain_cons_rawIndex, pathSouriauChain_cons_rawIndex,
        pathSouriauChain_concat_rawIndex rest second hB2 hX2 hY2]
      ring1

/-- Polynomial matrix `s ↦ X + i s Y` for endpoint closing/opening homotopies on `s ∈ [0, 1]`. -/
@[expose] def capPlusPoly {n : Nat} (X Y : SquareMatrix Canonical n) :
    SquareMatrix (DensePolynomial Canonical) n :=
  matrixOfFn fun r c => ⟨[(⟨0, 1⟩ : Canonical) * Y r c, X r c]⟩

/-- Polynomial matrix `s ↦ X - i s Y` for endpoint closing/opening homotopies on `s ∈ [0, 1]`. -/
@[expose] def capMinusPoly {n : Nat} (X Y : SquareMatrix Canonical n) :
    SquareMatrix (DensePolynomial Canonical) n :=
  matrixOfFn fun r c => ⟨[(⟨0, -1⟩ : Canonical) * Y r c, X r c]⟩

/-- Evaluating `capPlusPoly X Y` at real `s` gives `plusImag X (scale ⟨s, 0⟩ Y)`. -/
theorem eval_capPlusPoly {n : Nat} (X Y : SquareMatrix Canonical n) (s : Rational) :
    Evaluation.evalMatrix ⟨s, 0⟩ (capPlusPoly X Y) =
      plusImag X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y) := by
  apply SquareMatrix.matrix_ext; intro r c
  unfold capPlusPoly
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, plusImag_apply, SquareMatrix.Arithmetic.scale_apply]
  change (0 * (⟨s, 0⟩ : Canonical) + (⟨0, 1⟩ : Canonical) * Y r c) * ⟨s, 0⟩ + X r c = _
  ring1

/-- Evaluating `capMinusPoly X Y` at real `s` gives `minusImag X (scale ⟨s, 0⟩ Y)`. -/
theorem eval_capMinusPoly {n : Nat} (X Y : SquareMatrix Canonical n) (s : Rational) :
    Evaluation.evalMatrix ⟨s, 0⟩ (capMinusPoly X Y) =
      minusImag X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y) := by
  apply SquareMatrix.matrix_ext; intro r c
  unfold capMinusPoly
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, minusImag_apply, SquareMatrix.Arithmetic.scale_apply]
  change (0 * (⟨s, 0⟩ : Canonical) + (⟨0, -1⟩ : Canonical) * Y r c) * ⟨s, 0⟩ + X r c = _
  ring1

/-- Endpoint transversality closing/opening cap `s ∈ [0, 1] ↦ souriauRay X (s Y)`.

When `fwd = true`, runs `s : 0 → 1` (`⟨normSq (det X), 0⟩ → souriauRay X Y`).
When `fwd = false`, runs `s : 1 → 0` (`souriauRay X Y → ⟨normSq (det X), 0⟩`). -/
def capSouriauEdge {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    (g : Rational) (gPos : 0 < g)
    (gapX : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector X v))
    (fwd : Bool) : ClearEdge :=
  have hCapGap (s : Rational) (v : Data.Vector Canonical n) :
      g * Norm.vector v ≤ Norm.vector (matrixVector X v) +
        Norm.vector (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y) v) := by
    have h := add_le_add_direct (gapX v)
      (Norm.vector_nonnegative (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y) v))
    rwa [add_zero] at h
  let eMinus := detClearEdge (capMinusPoly X Y) 0 1 (by decide) fwd
    (g ^ n) (pow_pos_direct gPos n)
    (fun s _ => by
      rw [eval_capMinusPoly]
      exact det_minusImag_normSq_lower (isIsotropic_scale_real iso s) gPos (hCapGap s))
  let ePlus := detClearEdge (capPlusPoly X Y) 0 1 (by decide) fwd
    (g ^ n) (pow_pos_direct gPos n)
    (fun s _ => by
      rw [eval_capPlusPoly]
      exact det_plusImag_normSq_lower (isIsotropic_scale_real iso s) gPos (hCapGap s))
  eMinus.mul (conjEdge ePlus)
    ((detClearEdge_lower _ _ _ _ _ _ _ _).trans (detClearEdge_lower _ _ _ _ _ _ _ _).symm)
    ((detClearEdge_upper _ _ _ _ _ _ _ _).trans (detClearEdge_upper _ _ _ _ _ _ _ _).symm)
    ((detClearEdge_forward _ _ _ _ _ _ _ _).trans (detClearEdge_forward _ _ _ _ _ _ _ _).symm)

/-- Lower endpoint of `capSouriauEdge` is `0`. -/
theorem capSouriauEdge_lower {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    (g : Rational) (gPos : 0 < g) (gapX : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector X v))
    (fwd : Bool) :
    (capSouriauEdge X Y iso g gPos gapX fwd).lower = 0 := by
  unfold capSouriauEdge; rw [mulEdge_lower, detClearEdge_lower]

/-- Upper endpoint of `capSouriauEdge` is `1`. -/
theorem capSouriauEdge_upper {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    (g : Rational) (gPos : 0 < g) (gapX : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector X v))
    (fwd : Bool) :
    (capSouriauEdge X Y iso g gPos gapX fwd).upper = 1 := by
  unfold capSouriauEdge; rw [mulEdge_upper, detClearEdge_upper]

/-- Orientation of `capSouriauEdge` is `fwd`. -/
theorem capSouriauEdge_forward {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    (g : Rational) (gPos : 0 < g) (gapX : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector X v))
    (fwd : Bool) :
    (capSouriauEdge X Y iso g gPos gapX fwd).forward = fwd := by
  unfold capSouriauEdge; rw [mulEdge_forward, detClearEdge_forward]

/-- Pointwise evaluation of `capSouriauEdge` at `s` equals `souriauRay X (scale ⟨s, 0⟩ Y)`. -/
theorem capSouriauEdge_evalAt {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    (g : Rational) (gPos : 0 < g)
    (gapX : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector X v))
    (fwd : Bool) (s : Rational) :
    (capSouriauEdge X Y iso g gPos gapX fwd).evalAt s =
      souriauRay X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y) := by
  unfold capSouriauEdge souriauRay
  rw [mulEdge_evalAt, conjEdge_evalAt, detClearEdge_evalAt, detClearEdge_evalAt,
    eval_capMinusPoly, eval_capPlusPoly]

/-- At `s = 0`, `souriauRay X (scale ⟨0, 0⟩ Y) = ⟨normSq (det X), 0⟩`. -/
private theorem souriauRay_scale_zero {n : Nat} (X Y : SquareMatrix Canonical n) :
    souriauRay X (SquareMatrix.Arithmetic.scale (⟨0, 0⟩ : Canonical) Y) =
      ⟨normSq (scalarDeterminant n X), 0⟩ := by
  have hZ : SquareMatrix.Arithmetic.scale (⟨0, 0⟩ : Canonical) Y = matrixOfFn fun _ _ => 0 := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Arithmetic.scale_apply, matrixOfFn_apply]
    change (0 : Canonical) * Y r c = 0; ring1
  rw [hZ, souriauRay_zero_right]

/-- At `s = 1`, `souriauRay X (scale ⟨1, 0⟩ Y) = souriauRay X Y`. -/
private theorem souriauRay_scale_one {n : Nat} (X Y : SquareMatrix Canonical n) :
    souriauRay X (SquareMatrix.Arithmetic.scale (⟨1, 0⟩ : Canonical) Y) = souriauRay X Y := by
  have h1 : SquareMatrix.Arithmetic.scale (⟨1, 0⟩ : Canonical) Y = Y := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Arithmetic.scale_apply]
    change (1 : Canonical) * Y r c = Y r c; ring1
  rw [h1]

/-- Start value of `capSouriauEdge ... true` is `⟨normSq (det X), 0⟩`. -/
theorem capSouriauEdge_startVal_true {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    (g : Rational) (gPos : 0 < g) (gapX : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector X v)) :
    (capSouriauEdge X Y iso g gPos gapX true).startVal = ⟨normSq (scalarDeterminant n X), 0⟩ := by
  have hP : (capSouriauEdge X Y iso g gPos gapX true).startParam = 0 := by
    unfold ClearEdge.startParam
    rw [capSouriauEdge_forward, ite_eq_left rfl, capSouriauEdge_lower]
  unfold ClearEdge.startVal
  rw [hP, capSouriauEdge_evalAt, souriauRay_scale_zero]

/-- Stop value of `capSouriauEdge ... true` is `souriauRay X Y`. -/
theorem capSouriauEdge_stopVal_true {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    (g : Rational) (gPos : 0 < g) (gapX : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector X v)) :
    (capSouriauEdge X Y iso g gPos gapX true).stopVal = souriauRay X Y := by
  have hP : (capSouriauEdge X Y iso g gPos gapX true).stopParam = 1 := by
    unfold ClearEdge.stopParam
    rw [capSouriauEdge_forward, ite_eq_left rfl, capSouriauEdge_upper]
  unfold ClearEdge.stopVal
  rw [hP, capSouriauEdge_evalAt, souriauRay_scale_one]

/-- Start value of `capSouriauEdge ... false` is `souriauRay X Y`. -/
theorem capSouriauEdge_startVal_false {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    (g : Rational) (gPos : 0 < g) (gapX : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector X v)) :
    (capSouriauEdge X Y iso g gPos gapX false).startVal = souriauRay X Y := by
  have hP : (capSouriauEdge X Y iso g gPos gapX false).startParam = 1 := by
    unfold ClearEdge.startParam
    rw [capSouriauEdge_forward, ite_eq_right (by decide : ¬false = true), capSouriauEdge_upper]
  unfold ClearEdge.startVal
  rw [hP, capSouriauEdge_evalAt, souriauRay_scale_one]

/-- Stop value of `capSouriauEdge ... false` is `⟨normSq (det X), 0⟩`. -/
theorem capSouriauEdge_stopVal_false {n : Nat} (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
    (g : Rational) (gPos : 0 < g) (gapX : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector X v)) :
    (capSouriauEdge X Y iso g gPos gapX false).stopVal = ⟨normSq (scalarDeterminant n X), 0⟩ := by
  have hP : (capSouriauEdge X Y iso g gPos gapX false).stopParam = 0 := by
    unfold ClearEdge.stopParam
    rw [capSouriauEdge_forward, ite_eq_right (by decide : ¬false = true), capSouriauEdge_lower]
  unfold ClearEdge.stopVal
  rw [hP, capSouriauEdge_evalAt, souriauRay_scale_zero]

/-- Raw index of `capSouriauEdge` depends only on `X`, `Y`, and `fwd` (not on the gap witness). -/
theorem capSouriauEdge_rawIndex_eq {n : Nat}
    {X1 Y1 X2 Y2 : SquareMatrix Canonical n} (hX : X1 = X2) (hY : Y1 = Y2)
    (iso1 : IsIsotropic X1 Y1) (iso2 : IsIsotropic X2 Y2)
    (g1 g2 : Rational) (g1Pos : 0 < g1) (g2Pos : 0 < g2)
    (gap1 : ∀ v, g1 * Norm.vector v ≤ Norm.vector (matrixVector X1 v))
    (gap2 : ∀ v, g2 * Norm.vector v ≤ Norm.vector (matrixVector X2 v)) (fwd : Bool) :
    (capSouriauEdge X1 Y1 iso1 g1 g1Pos gap1 fwd).rawIndex =
      (capSouriauEdge X2 Y2 iso2 g2 g2Pos gap2 fwd).rawIndex :=
  rawIndex_eq_of_evalAt_eq _ _
    ((capSouriauEdge_lower _ _ _ _ _ _ _).trans (capSouriauEdge_lower _ _ _ _ _ _ _).symm)
    ((capSouriauEdge_upper _ _ _ _ _ _ _).trans (capSouriauEdge_upper _ _ _ _ _ _ _).symm)
    ((capSouriauEdge_forward _ _ _ _ _ _ _).trans (capSouriauEdge_forward _ _ _ _ _ _ _).symm)
    (fun s => (capSouriauEdge_evalAt X1 Y1 iso1 g1 g1Pos gap1 fwd s).trans
      ((by rw [hX, hY] : souriauRay X1 (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y1) =
        souriauRay X2 (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y2)).trans
      (capSouriauEdge_evalAt X2 Y2 iso2 g2 g2Pos gap2 fwd s).symm))

/-- Reversing the orientation of `capSouriauEdge` negates its raw Cauchy index, independently of the gap proof. -/
theorem capSouriauEdge_rawIndex_false_eq_neg_true {n : Nat} (X Y : SquareMatrix Canonical n)
    (iso : IsIsotropic X Y) (g1 g2 : Rational) (g1Pos : 0 < g1) (g2Pos : 0 < g2)
    (gap1 : ∀ v, g1 * Norm.vector v ≤ Norm.vector (matrixVector X v))
    (gap2 : ∀ v, g2 * Norm.vector v ≤ Norm.vector (matrixVector X v)) :
    (capSouriauEdge X Y iso g1 g1Pos gap1 false).rawIndex =
      -(capSouriauEdge X Y iso g2 g2Pos gap2 true).rawIndex := by
  let eF := capSouriauEdge X Y iso g1 g1Pos gap1 false
  let eT := capSouriauEdge X Y iso g2 g2Pos gap2 true
  have hRevL : eT.reverse.lower = eT.lower := rfl
  have hRevU : eT.reverse.upper = eT.upper := rfl
  have hRevF : eT.reverse.forward = !eT.forward := rfl
  have hRevEv (s : Rational) : eT.reverse.evalAt s = eT.evalAt s := rfl
  have hEq : eF.rawIndex = eT.reverse.rawIndex :=
    rawIndex_eq_of_evalAt_eq eF eT.reverse
      ((capSouriauEdge_lower X Y iso g1 g1Pos gap1 false).trans
        (hRevL.trans (capSouriauEdge_lower X Y iso g2 g2Pos gap2 true)).symm)
      ((capSouriauEdge_upper X Y iso g1 g1Pos gap1 false).trans
        (hRevU.trans (capSouriauEdge_upper X Y iso g2 g2Pos gap2 true)).symm)
      ((capSouriauEdge_forward X Y iso g1 g1Pos gap1 false).trans
        (by rw [hRevF, capSouriauEdge_forward]; rfl))
      (fun s => (capSouriauEdge_evalAt X Y iso g1 g1Pos gap1 false s).trans
        ((hRevEv s).trans (capSouriauEdge_evalAt X Y iso g2 g2Pos gap2 true s)).symm)
  exact hEq.trans eT.reverse_rawIndex

/-- Closed 1D Souriau unitary determinant loop for any endpoint-transverse `LagrangianPath`. -/
@[expose] def maslovLoop {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)) : ClosedLoop :=
  let mainChain := pathSouriauChain path
  let closeCap := capSouriauEdge path.stopX path.stopY (stop_isotropic path) gB gBPos gapB false
  let openCap := capSouriauEdge path.startX path.startY (start_isotropic path) gA gAPos gapA true
  let rB := normSq (scalarDeterminant n path.stopX)
  let rA := normSq (scalarDeterminant n path.startX)
  have rBPos : 0 < rB := (pow_pos_direct gBPos n).trans_le (det_normSq_lower_of_actionGap path.stopX gBPos gapB)
  have rAPos : 0 < rA := (pow_pos_direct gAPos n).trans_le (det_normSq_lower_of_actionGap path.startX gAPos gapA)
  let bridge := positiveRealBridge rB rA rBPos rAPos
  let openChain : ClearChain bridge.stopVal (souriauRay path.startX path.startY) :=
    .cons openCap
      ((capSouriauEdge_startVal_true _ _ _ _ _ _).trans (positiveRealBridge_stopVal rB rA rBPos rAPos).symm)
      (ClearChain.transportStop (capSouriauEdge_stopVal_true _ _ _ _ _ _) (.nil openCap.stopVal))
  let closingChain : ClearChain (souriauRay path.stopX path.stopY) (souriauRay path.startX path.startY) :=
    .cons closeCap (capSouriauEdge_startVal_false _ _ _ _ _ _)
      (.cons bridge
        ((positiveRealBridge_startVal rB rA rBPos rAPos).trans (capSouriauEdge_stopVal_false _ _ _ _ _ _).symm)
        openChain)
  ⟨souriauRay path.startX path.startY, mainChain.append closingChain⟩

/-- Raw winding of `maslovLoop` equals `pathSouriauChain.rawIndex + closeCap.rawIndex + openCap.rawIndex`. -/
theorem maslovLoop_rawWinding {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)) :
    (maslovLoop path gA gB gAPos gBPos gapA gapB).rawWinding =
      (pathSouriauChain path).rawIndex +
        (capSouriauEdge path.stopX path.stopY (stop_isotropic path) gB gBPos gapB false).rawIndex +
        (capSouriauEdge path.startX path.startY (start_isotropic path) gA gAPos gapA true).rawIndex := by
  unfold maslovLoop ClosedLoop.rawWinding
  dsimp only
  rw [ClearChain.rawIndex_append, cons_rawIndex, cons_rawIndex, cons_rawIndex,
    positiveRealBridge_rawIndex, transportStop_rawIndex, nil_rawIndex]
  ring1

/-- Exact integer Maslov index of an endpoint-transverse `LagrangianPath` relative to `Λ_vert = (0, I_n)`. -/
def maslovIndex {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)) : Int :=
  (maslovLoop path gA gB gAPos gBPos gapA gapB).winding

/-- Equation connecting `maslovIndex` to `(maslovLoop ...).winding`. -/
theorem maslovIndex_eq_winding {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)) :
    maslovIndex path gA gB gAPos gBPos gapA gapB =
      (maslovLoop path gA gB gAPos gBPos gapA gapB).winding := by
  unfold maslovIndex; rfl

/-- `maslovIndex` is independent of the specific positive endpoint action-gap witnesses. -/
theorem maslovIndex_indep_gaps {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (gA1 gB1 : Rational) (gA1Pos : 0 < gA1) (gB1Pos : 0 < gB1)
    (gapA1 : ∀ v, gA1 * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB1 : ∀ v, gB1 * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v))
    (gA2 gB2 : Rational) (gA2Pos : 0 < gA2) (gB2Pos : 0 < gB2)
    (gapA2 : ∀ v, gA2 * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB2 : ∀ v, gB2 * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)) :
    maslovIndex path gA1 gB1 gA1Pos gB1Pos gapA1 gapB1 =
      maslovIndex path gA2 gB2 gA2Pos gB2Pos gapA2 gapB2 := by
  unfold maslovIndex
  apply ClosedLoop.winding_eq_of_rawWinding_eq
  rw [maslovLoop_rawWinding, maslovLoop_rawWinding,
    capSouriauEdge_rawIndex_eq rfl rfl (stop_isotropic path) (stop_isotropic path)
      gB1 gB2 gB1Pos gB2Pos gapB1 gapB2 false,
    capSouriauEdge_rawIndex_eq rfl rfl (start_isotropic path) (start_isotropic path)
      gA1 gA2 gA1Pos gA2Pos gapA1 gapA2 true]

/-- Closed-loop Souriau determinant `ClosedLoop` for any Lagrangian loop with matching Souriau ray at start/stop
(including antiperiodic frames `(X, Y) → (-X, -Y)`). -/
def closedMaslovLoop {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (hClosed : souriauRay path.stopX path.stopY = souriauRay path.startX path.startY) : ClosedLoop :=
  ⟨souriauRay path.startX path.startY, ClearChain.transportStop hClosed (pathSouriauChain path)⟩

/-- Exact integer Maslov index of a closed Lagrangian loop (requires no endpoint transversality). -/
def closedMaslovIndex {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (hClosed : souriauRay path.stopX path.stopY = souriauRay path.startX path.startY) : Int :=
  (closedMaslovLoop path hClosed).winding

/-- The closed index reads the original Souriau chain's raw Cauchy index divided by four. -/
theorem closedMaslovIndex_eq_rawIndex {n : Nat} {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: tail))
    (close : souriauRay path.stopX path.stopY = souriauRay path.startX path.startY) :
    closedMaslovIndex path close = (pathSouriauChain path).rawIndex / 4 :=
  congrArg (fun k : Int => k / 4) (transportStop_rawIndex close (pathSouriauChain path))

/-- On any closed loop whose endpoint caps share the same Souriau ray (including periodic frames
`(X, Y) → (X, Y)` and antiperiodic frames `(X, Y) → (-X, -Y)`) and are transverse to `Λ_vert`,
`maslovIndex` equals `closedMaslovIndex`. -/
theorem maslovIndex_eq_closedMaslovIndex {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (hCap : ∀ s : Rational,
      souriauRay path.stopX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ path.stopY) =
        souriauRay path.startX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ path.startY))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)) :
    maslovIndex path gA gB gAPos gBPos gapA gapB =
      closedMaslovIndex path (by
        have h1 := hCap 1
        rwa [souriauRay_scale_one, souriauRay_scale_one] at h1) := by
  unfold maslovIndex closedMaslovIndex
  apply ClosedLoop.winding_eq_of_rawWinding_eq
  rw [maslovLoop_rawWinding]
  unfold closedMaslovLoop ClosedLoop.rawWinding
  dsimp only
  have hT : (ClearChain.transportStop (by
      have h1 := hCap 1; rwa [souriauRay_scale_one, souriauRay_scale_one] at h1 :
      souriauRay path.stopX path.stopY = souriauRay path.startX path.startY)
      (pathSouriauChain path)).rawIndex = (pathSouriauChain path).rawIndex :=
    transportStop_rawIndex _ _
  rw [hT]
  have hCapEq : (capSouriauEdge path.stopX path.stopY (stop_isotropic path) gB gBPos gapB false).rawIndex =
      -(capSouriauEdge path.startX path.startY (start_isotropic path) gA gAPos gapA true).rawIndex := by
    have hSameFalse :
        (capSouriauEdge path.stopX path.stopY (stop_isotropic path) gB gBPos gapB false).rawIndex =
        (capSouriauEdge path.startX path.startY (start_isotropic path) gA gAPos gapA false).rawIndex :=
      rawIndex_eq_of_evalAt_eq _ _
        ((capSouriauEdge_lower _ _ _ _ _ _ _).trans (capSouriauEdge_lower _ _ _ _ _ _ _).symm)
        ((capSouriauEdge_upper _ _ _ _ _ _ _).trans (capSouriauEdge_upper _ _ _ _ _ _ _).symm)
        ((capSouriauEdge_forward _ _ _ _ _ _ _).trans (capSouriauEdge_forward _ _ _ _ _ _ _).symm)
        (fun s => (capSouriauEdge_evalAt _ _ _ _ _ _ _ s).trans
          ((hCap s).trans (capSouriauEdge_evalAt _ _ _ _ _ _ _ s).symm))
    rw [hSameFalse]
    exact capSouriauEdge_rawIndex_false_eq_neg_true _ _ _ _ _ _ _ _ _
  rw [hCapEq]
  ring1

/-- Specialization of `maslovIndex_eq_closedMaslovIndex` to strictly periodic frames
`stopX = startX`, `stopY = startY`. -/
theorem maslovIndex_eq_closedMaslovIndex_periodic {n : Nat}
    {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (hX : path.stopX = path.startX) (hY : path.stopY = path.startY)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)) :
    maslovIndex path gA gB gAPos gBPos gapA gapB =
      closedMaslovIndex path (by rw [hX, hY]) :=
  maslovIndex_eq_closedMaslovIndex path (fun s => by rw [hX, hY]) gA gB gAPos gBPos gapA gapB

/-- Specialization of `maslovIndex_eq_closedMaslovIndex` to antiperiodic frames
`stopX = -startX`, `stopY = -startY`. -/
theorem maslovIndex_eq_closedMaslovIndex_antiperiodic {n : Nat} {piece : LagrangianPiece n}
    {tail : List (LagrangianPiece n)} (path : LagrangianPath (piece :: tail))
    (hX : path.stopX = SquareMatrix.Arithmetic.scale (-1 : Canonical) path.startX)
    (hY : path.stopY = SquareMatrix.Arithmetic.scale (-1 : Canonical) path.startY)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)) :
    maslovIndex path gA gB gAPos gBPos gapA gapB =
      closedMaslovIndex path (by rw [hX, hY, souriauRay_neg]) :=
  maslovIndex_eq_closedMaslovIndex path (fun s => by
    rw [hX, hY]
    have hComm : SquareMatrix.Arithmetic.scale ⟨s, 0⟩
        (SquareMatrix.Arithmetic.scale (-1 : Canonical) path.startY) =
        SquareMatrix.Arithmetic.scale (-1 : Canonical)
          (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ path.startY) := by
      apply SquareMatrix.matrix_ext; intro r c
      rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply,
        SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
      ring1
    rw [hComm, souriauRay_neg]) gA gB gAPos gBPos gapA gapB

/-- Relative Maslov index against an arbitrary certified reference Lagrangian `ref : LagrangianFrame n`,
defined by transporting the path via the exact rational symplectic map `ref.referenceToVertical`. -/
def maslovIndexRel {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail)) (ref : LagrangianFrame n)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤
      Norm.vector (matrixVector (path.applySymplectic ref.referenceToVertical).startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤
      Norm.vector (matrixVector (path.applySymplectic ref.referenceToVertical).stopX v)) : Int :=
  maslovIndex (path.applySymplectic ref.referenceToVertical) gA gB gAPos gBPos gapA gapB

/-- Unfolding equation for `maslovIndexRel`. -/
theorem maslovIndexRel_eq {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail)) (ref : LagrangianFrame n)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤
      Norm.vector (matrixVector (path.applySymplectic ref.referenceToVertical).startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤
      Norm.vector (matrixVector (path.applySymplectic ref.referenceToVertical).stopX v)) :
    maslovIndexRel path ref gA gB gAPos gBPos gapA gapB =
      maslovIndex (path.applySymplectic ref.referenceToVertical) gA gB gAPos gBPos gapA gapB := by
  unfold maslovIndexRel; rfl

/-! ## Synchronization helpers for homotopy comparisons -/

/-- Synchronize two `pathSouriauChain`s along a `SameMesh` witness. -/
@[expose] def syncPathSouriauChains {m n : Nat}
    {p1 : LagrangianPiece m} {t1 : List (LagrangianPiece m)}
    {p2 : LagrangianPiece n} {t2 : List (LagrangianPiece n)}
    {path1 : LagrangianPath (p1 :: t1)} {path2 : LagrangianPath (p2 :: t2)}
    (mesh : LagrangianPath.SameMesh path1 path2) :
    SyncChains (pathSouriauChain path1) (pathSouriauChain path2) :=
  match mesh with
  | @LagrangianPath.SameMesh.single _ _ q1 q2 hStart hStop =>
      .cons
        ((pieceSouriauEdge_lower q1).trans (hStart.trans (pieceSouriauEdge_lower q2).symm))
        ((pieceSouriauEdge_upper q1).trans (hStop.trans (pieceSouriauEdge_upper q2).symm))
        ((pieceSouriauEdge_forward q1).trans (pieceSouriauEdge_forward q2).symm)
        (SyncChains.castStop (pieceSouriauEdge_stopVal q1) (pieceSouriauEdge_stopVal q2)
          (.nil (pieceSouriauEdge q1).stopVal (pieceSouriauEdge q2).stopVal))
  | @LagrangianPath.SameMesh.cons _ _ q1 _ _ _ _ _ _ q2 _ _ _ _ _ _ hStart hStop tailMesh =>
      .cons
        ((pieceSouriauEdge_lower q1).trans (hStart.trans (pieceSouriauEdge_lower q2).symm))
        ((pieceSouriauEdge_upper q1).trans (hStop.trans (pieceSouriauEdge_upper q2).symm))
        ((pieceSouriauEdge_forward q1).trans (pieceSouriauEdge_forward q2).symm)
        (SyncChains.castStart _ _ (syncPathSouriauChains tailMesh))

/-- Synchronize `maslovLoop` of two same-mesh `LagrangianPath`s for homotopy comparison. -/
def syncMaslovLoops {n : Nat}
    {p1 : LagrangianPiece n} {t1 : List (LagrangianPiece n)}
    {p2 : LagrangianPiece n} {t2 : List (LagrangianPiece n)}
    {path1 : LagrangianPath (p1 :: t1)} {path2 : LagrangianPath (p2 :: t2)}
    (mesh : LagrangianPath.SameMesh path1 path2)
    (gA1 gB1 : Rational) (gA1Pos : 0 < gA1) (gB1Pos : 0 < gB1)
    (gapA1 : ∀ v, gA1 * Norm.vector v ≤ Norm.vector (matrixVector path1.startX v))
    (gapB1 : ∀ v, gB1 * Norm.vector v ≤ Norm.vector (matrixVector path1.stopX v))
    (gA2 gB2 : Rational) (gA2Pos : 0 < gA2) (gB2Pos : 0 < gB2)
    (gapA2 : ∀ v, gA2 * Norm.vector v ≤ Norm.vector (matrixVector path2.startX v))
    (gapB2 : ∀ v, gB2 * Norm.vector v ≤ Norm.vector (matrixVector path2.stopX v)) :
    SyncChains (maslovLoop path1 gA1 gB1 gA1Pos gB1Pos gapA1 gapB1).chain
      (maslovLoop path2 gA2 gB2 gA2Pos gB2Pos gapA2 gapB2).chain :=
  SyncChains.append (syncPathSouriauChains mesh)
    (.cons
      ((capSouriauEdge_lower _ _ _ _ _ _ _).trans (capSouriauEdge_lower _ _ _ _ _ _ _).symm)
      ((capSouriauEdge_upper _ _ _ _ _ _ _).trans (capSouriauEdge_upper _ _ _ _ _ _ _).symm)
      ((capSouriauEdge_forward _ _ _ _ _ _ _).trans (capSouriauEdge_forward _ _ _ _ _ _ _).symm)
      (.cons
        ((positiveRealBridge_lower _ _ _ _).trans (positiveRealBridge_lower _ _ _ _).symm)
        ((positiveRealBridge_upper _ _ _ _).trans (positiveRealBridge_upper _ _ _ _).symm)
        ((positiveRealBridge_forward _ _ _ _).trans (positiveRealBridge_forward _ _ _ _).symm)
        (.cons
          ((capSouriauEdge_lower _ _ _ _ _ _ _).trans (capSouriauEdge_lower _ _ _ _ _ _ _).symm)
          ((capSouriauEdge_upper _ _ _ _ _ _ _).trans (capSouriauEdge_upper _ _ _ _ _ _ _).symm)
          ((capSouriauEdge_forward _ _ _ _ _ _ _).trans (capSouriauEdge_forward _ _ _ _ _ _ _).symm)
          (SyncChains.castStop _ _ (.nil _ _)))))

/-- Helper: construct `SyncChains.NormDom` for a `cons` step using `evalAt` without unfolding edges. -/
private theorem syncChains_normDom_cons {a1 c1 a2 c2 : Canonical}
    {e1 e2 : ClearEdge} {hS1 : e1.startVal = a1} {hS2 : e2.startVal = a2}
    {r1 : ClearChain e1.stopVal c1} {r2 : ClearChain e2.stopVal c2}
    {hL : e1.lower = e2.lower} {hU : e1.upper = e2.upper} {hF : e1.forward = e2.forward}
    {tail : SyncChains r1 r2}
    (hHead : ∀ t : Rational, e1.lower ≤ t ∧ t ≤ e1.upper →
      normSq (e2.evalAt t - e1.evalAt t) < normSq (e1.evalAt t))
    (hTail : tail.NormDom) :
    (@SyncChains.cons a1 c1 a2 c2 e1 e2 hS1 hS2 r1 r2 hL hU hF tail).NormDom :=
  ⟨hHead, hTail⟩

attribute [local irreducible] pieceSouriauEdge capSouriauEdge in
/-- Helper: `SyncChains.NormDom` on `syncPathSouriauChains` from pointwise ray norm-dominance on every piece. -/
theorem syncPathSouriauChains_normDom {n : Nat}
    {p1 : LagrangianPiece n} {t1 : List (LagrangianPiece n)}
    {p2 : LagrangianPiece n} {t2 : List (LagrangianPiece n)}
    {path1 : LagrangianPath (p1 :: t1)} {path2 : LagrangianPath (p2 :: t2)}
    (mesh : LagrangianPath.SameMesh path1 path2)
    (hDom : ∀ (k : Nat) (q1 q2 : LagrangianPiece n),
      (p1 :: t1)[k]? = some q1 → (p2 :: t2)[k]? = some q2 →
      ∀ t : Rational, q1.start ≤ t ∧ t ≤ q1.stop →
        normSq (souriauRay (q2.evalX t) (q2.evalY t) - souriauRay (q1.evalX t) (q1.evalY t)) <
          normSq (souriauRay (q1.evalX t) (q1.evalY t))) :
    (syncPathSouriauChains mesh).NormDom := by
  match mesh with
  | @LagrangianPath.SameMesh.single _ _ q1 q2 _ _ =>
      have hHead : ∀ t : Rational,
          (pieceSouriauEdge q1).lower ≤ t ∧ t ≤ (pieceSouriauEdge q1).upper →
          normSq ((pieceSouriauEdge q2).evalAt t - (pieceSouriauEdge q1).evalAt t) <
            normSq ((pieceSouriauEdge q1).evalAt t) := fun t ht => by
        rw [pieceSouriauEdge_evalAt, pieceSouriauEdge_evalAt]
        exact hDom 0 q1 q2 rfl rfl t
          ⟨(pieceSouriauEdge_lower q1) ▸ ht.1, (pieceSouriauEdge_upper q1) ▸ ht.2⟩
      have hCast : ∀ {x1 y1 x2 y2 : Canonical} (e1 : x1 = y1) (e2 : x2 = y2),
          (SyncChains.castStop e1 e2 (SyncChains.nil x1 x2)).NormDom := by
        intro _ _ _ _ e1 e2; cases e1; cases e2; exact True.intro
      exact syncChains_normDom_cons hHead (hCast _ _)
  | @LagrangianPath.SameMesh.cons _ _ q1 _ _ _ _ _ _ q2 _ _ _ _ _ _ _ _ tailMesh =>
      have hHead : ∀ t : Rational,
          (pieceSouriauEdge q1).lower ≤ t ∧ t ≤ (pieceSouriauEdge q1).upper →
          normSq ((pieceSouriauEdge q2).evalAt t - (pieceSouriauEdge q1).evalAt t) <
            normSq ((pieceSouriauEdge q1).evalAt t) := fun t ht => by
        rw [pieceSouriauEdge_evalAt, pieceSouriauEdge_evalAt]
        exact hDom 0 q1 q2 rfl rfl t
          ⟨(pieceSouriauEdge_lower q1) ▸ ht.1, (pieceSouriauEdge_upper q1) ▸ ht.2⟩
      have hTail := syncPathSouriauChains_normDom tailMesh
        (fun k r1 r2 h1 h2 => hDom (k + 1) r1 r2 h1 h2)
      have hCast : ∀ {x1 y1 z1 x2 y2 z2 : Canonical}
          {c1 : ClearChain x1 z1} {c2 : ClearChain x2 z2}
          (e1 : x1 = y1) (e2 : x2 = y2) (s : SyncChains c1 c2),
          s.NormDom → (SyncChains.castStart e1 e2 s).NormDom := by
        intro _ _ _ _ _ _ _ _ e1 e2 s hs; cases e1; cases e2; exact hs
      exact syncChains_normDom_cons hHead (hCast _ _ _ hTail)

attribute [local irreducible] pieceSouriauEdge capSouriauEdge in
/-- `SyncChains.PositiveDot` on `syncMaslovLoops` from path ray dominance and cap ray dominance. -/
theorem syncMaslovLoops_positiveDot {n : Nat}
    {p1 : LagrangianPiece n} {t1 : List (LagrangianPiece n)}
    {p2 : LagrangianPiece n} {t2 : List (LagrangianPiece n)}
    {path1 : LagrangianPath (p1 :: t1)} {path2 : LagrangianPath (p2 :: t2)}
    (mesh : LagrangianPath.SameMesh path1 path2)
    (gA1 gB1 : Rational) (gA1Pos : 0 < gA1) (gB1Pos : 0 < gB1)
    (gapA1 : ∀ v, gA1 * Norm.vector v ≤ Norm.vector (matrixVector path1.startX v))
    (gapB1 : ∀ v, gB1 * Norm.vector v ≤ Norm.vector (matrixVector path1.stopX v))
    (gA2 gB2 : Rational) (gA2Pos : 0 < gA2) (gB2Pos : 0 < gB2)
    (gapA2 : ∀ v, gA2 * Norm.vector v ≤ Norm.vector (matrixVector path2.startX v))
    (gapB2 : ∀ v, gB2 * Norm.vector v ≤ Norm.vector (matrixVector path2.stopX v))
    (hPathDom : ∀ (k : Nat) (q1 q2 : LagrangianPiece n),
      (p1 :: t1)[k]? = some q1 → (p2 :: t2)[k]? = some q2 →
      ∀ t : Rational, q1.start ≤ t ∧ t ≤ q1.stop →
        normSq (souriauRay (q2.evalX t) (q2.evalY t) - souriauRay (q1.evalX t) (q1.evalY t)) <
          normSq (souriauRay (q1.evalX t) (q1.evalY t)))
    (hCloseDom : ∀ s : Rational, (0 : Rational) ≤ s ∧ s ≤ 1 →
      normSq (souriauRay path2.stopX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ path2.stopY) -
        souriauRay path1.stopX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ path1.stopY)) <
      normSq (souriauRay path1.stopX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ path1.stopY)))
    (hOpenDom : ∀ s : Rational, (0 : Rational) ≤ s ∧ s ≤ 1 →
      normSq (souriauRay path2.startX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ path2.startY) -
        souriauRay path1.startX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ path1.startY)) <
      normSq (souriauRay path1.startX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ path1.startY))) :
    (syncMaslovLoops mesh gA1 gB1 gA1Pos gB1Pos gapA1 gapB1
      gA2 gB2 gA2Pos gB2Pos gapA2 gapB2).PositiveDot := by
  have normToPos : ∀ {a1 b1 a2 b2 : Canonical} {c1 : ClearChain a1 b1} {c2 : ClearChain a2 b2}
      (s : SyncChains c1 c2), s.NormDom → s.PositiveDot := by
    intro _ _ _ _ _ _ s
    induction s with
    | nil _ _ => intro _; exact True.intro
    | cons _ _ _ _ ih =>
        intro ⟨hD, hT⟩
        exact ⟨fun t ht => ClearEdge.positiveDot_of_normSq_lt (hD t ht), ih hT⟩
  have hPathPos := normToPos (syncPathSouriauChains mesh) (syncPathSouriauChains_normDom mesh hPathDom)
  have hClosePos : ∀ s : Rational,
      (capSouriauEdge path1.stopX path1.stopY (stop_isotropic path1) gB1 gB1Pos gapB1 false).lower ≤ s ∧
      s ≤ (capSouriauEdge path1.stopX path1.stopY (stop_isotropic path1) gB1 gB1Pos gapB1 false).upper →
      0 < (capSouriauEdge path1.stopX path1.stopY (stop_isotropic path1) gB1 gB1Pos gapB1 false).realPart.eval s *
          (capSouriauEdge path2.stopX path2.stopY (stop_isotropic path2) gB2 gB2Pos gapB2 false).realPart.eval s +
          (capSouriauEdge path1.stopX path1.stopY (stop_isotropic path1) gB1 gB1Pos gapB1 false).imagPart.eval s *
          (capSouriauEdge path2.stopX path2.stopY (stop_isotropic path2) gB2 gB2Pos gapB2 false).imagPart.eval s := by
    intro s hs
    have hs01 : (0 : Rational) ≤ s ∧ s ≤ 1 :=
      ⟨(capSouriauEdge_lower _ _ _ _ _ _ _) ▸ hs.1, (capSouriauEdge_upper _ _ _ _ _ _ _) ▸ hs.2⟩
    have hDom := hCloseDom s hs01
    rw [← capSouriauEdge_evalAt path1.stopX path1.stopY (stop_isotropic path1) gB1 gB1Pos gapB1 false s,
      ← capSouriauEdge_evalAt path2.stopX path2.stopY (stop_isotropic path2) gB2 gB2Pos gapB2 false s] at hDom
    exact positiveDot_of_evalAt_normSq_lt hDom
  have hOpenPos : ∀ s : Rational,
      (capSouriauEdge path1.startX path1.startY (start_isotropic path1) gA1 gA1Pos gapA1 true).lower ≤ s ∧
      s ≤ (capSouriauEdge path1.startX path1.startY (start_isotropic path1) gA1 gA1Pos gapA1 true).upper →
      0 < (capSouriauEdge path1.startX path1.startY (start_isotropic path1) gA1 gA1Pos gapA1 true).realPart.eval s *
          (capSouriauEdge path2.startX path2.startY (start_isotropic path2) gA2 gA2Pos gapA2 true).realPart.eval s +
          (capSouriauEdge path1.startX path1.startY (start_isotropic path1) gA1 gA1Pos gapA1 true).imagPart.eval s *
          (capSouriauEdge path2.startX path2.startY (start_isotropic path2) gA2 gA2Pos gapA2 true).imagPart.eval s := by
    intro s hs
    have hs01 : (0 : Rational) ≤ s ∧ s ≤ 1 :=
      ⟨(capSouriauEdge_lower _ _ _ _ _ _ _) ▸ hs.1, (capSouriauEdge_upper _ _ _ _ _ _ _) ▸ hs.2⟩
    have hDom := hOpenDom s hs01
    rw [← capSouriauEdge_evalAt path1.startX path1.startY (start_isotropic path1) gA1 gA1Pos gapA1 true s,
      ← capSouriauEdge_evalAt path2.startX path2.startY (start_isotropic path2) gA2 gA2Pos gapA2 true s] at hDom
    exact positiveDot_of_evalAt_normSq_lt hDom
  have hBridgePos : ∀ (rB1 rA1 rB2 rA2 : Rational)
      (rB1P : 0 < rB1) (rA1P : 0 < rA1) (rB2P : 0 < rB2) (rA2P : 0 < rA2) (s : Rational),
      (positiveRealBridge rB1 rA1 rB1P rA1P).lower ≤ s ∧ s ≤ (positiveRealBridge rB1 rA1 rB1P rA1P).upper →
      0 < (positiveRealBridge rB1 rA1 rB1P rA1P).realPart.eval s *
          (positiveRealBridge rB2 rA2 rB2P rA2P).realPart.eval s +
          (positiveRealBridge rB1 rA1 rB1P rA1P).imagPart.eval s *
          (positiveRealBridge rB2 rA2 rB2P rA2P).imagPart.eval s := by
    intro rB1 rA1 rB2 rA2 rB1P rA1P rB2P rA2P s hs
    have hs01 : (0 : Rational) ≤ s ∧ s ≤ 1 :=
      ⟨(positiveRealBridge_lower _ _ _ _) ▸ hs.1, (positiveRealBridge_upper _ _ _ _) ▸ hs.2⟩
    have hRePos (rB rA : Rational) (rBP : 0 < rB) (rAP : 0 < rA) :
        0 < (positiveRealBridge rB rA rBP rAP).realPart.eval s := by
      rw [positiveRealBridge_realPart_eval]
      have mPos := Basic.lt_min rBP rAP
      have h1 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_left rB rA) (sub_nonneg_direct hs01.2)
      have h2 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_right rB rA) hs01.1
      exact mPos.trans_le ((show min rB rA = (1 - s) * min rB rA + s * min rB rA by ring1).trans_le
        (add_le_add_direct h1 h2))
    rw [positiveRealBridge_imagPart_eval, positiveRealBridge_imagPart_eval, mul_zero, add_zero]
    exact mul_pos_direct (hRePos rB1 rA1 rB1P rA1P) (hRePos rB2 rA2 rB2P rA2P)
  have hAppendPos : ∀ {a1 b1 c1 a2 b2 c2 : Canonical}
      {x1 : ClearChain a1 b1} {y1 : ClearChain b1 c1}
      {x2 : ClearChain a2 b2} {y2 : ClearChain b2 c2}
      (s1 : SyncChains x1 x2) (s2 : SyncChains y1 y2),
      s1.PositiveDot → s2.PositiveDot → (s1.append s2).PositiveDot := by
    intro _ _ _ _ _ _ _ _ _ _ s1
    induction s1 with
    | nil _ _ => intro _ _ h2; exact h2
    | cons _ _ _ _ ih => intro s2 ⟨hE, hT⟩ h2; exact ⟨hE, ih s2 hT h2⟩
  have hCastStopPos : ∀ {x1 y1 x2 y2 : Canonical} (e1 : x1 = y1) (e2 : x2 = y2),
      (SyncChains.castStop e1 e2 (SyncChains.nil x1 x2)).PositiveDot := by
    intro _ _ _ _ e1 e2; cases e1; cases e2; exact True.intro
  unfold syncMaslovLoops
  exact hAppendPos (syncPathSouriauChains mesh) _ hPathPos
    ⟨hClosePos,
     fun s hs => hBridgePos _ _ _ _ _ _ _ _ s hs,
     hOpenPos,
     hCastStopPos _ _⟩

end Purelib.LinearAlgebra.SpectralFlow.Maslov
