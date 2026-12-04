module

public import Purelib.Polynomial.Laurent.Arithmetic
public import Purelib.Polynomial.Laurent.Normalization
public import Purelib.LinearAlgebra.Matrix.Arithmetic
public import Purelib.LinearAlgebra.Matrix.Blocks
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.PolynomialMatrix.Determinant
public import Purelib.LinearAlgebra.PolynomialMatrix.Evaluation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Field
import Purelib.Data.Nat.Order
import Purelib.LinearAlgebra.Matrix.Determinant.Block
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.LinearAlgebra.Matrix.Determinant.Operations
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Matrix-valued Laurent symbols over Gaussian rationals

Defines `n × n` matrix Laurent polynomials `F(z) = ∑_{k = -p}^{q} A_k z^k`
retaining original per-entry `LaurentPolynomial` syntax, exact evaluation,
multiplication, block direct sum, unit-circle adjoint symbol `F^*(z)`,
uniform polynomialization `P(z) = z^p F(z)`, determinant Laurent symbol `det F`,
and unimodular matrix Laurent certificates.
-/

public section

namespace Purelib.Polynomial.Laurent.Matrix

open Purelib.Data
open Purelib.Data.Int (Exponent)
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.Power.Gaussian.Signed.Secant (signedPower signedPower_add)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_zero sumFin_succ sumFin_ite_eq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular)
open Purelib.LinearAlgebra.Matrix.Blocks (block_ll block_lr block_rl block_rr)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian (adjoint adjoint_apply)
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Laurent.Basic (LaurentTerm LaurentPolynomial)
open Purelib.Polynomial.Laurent.Arithmetic (productTerms)
open Purelib.Data.Gaussian.Norm.Sum.Basic.DividedDifference (sumGaussian)

/-- Alias for an `n × n` polynomial matrix over `Canonical`. -/
abbrev PolyMatrix (n : Nat) := SquareMatrix (DensePolynomial Canonical) n

/-! ## Scalar Laurent helpers -/

/-- Exact Laurent polynomial addition by concatenating term lists. -/
@[expose] def addLaurent (f g : LaurentPolynomial) : LaurentPolynomial :=
  ⟨f.terms ++ g.terms⟩

/-- Evaluating `addLaurent f g` equals `f.eval z + g.eval z`. -/
theorem eval_addLaurent (f g : LaurentPolynomial) (z : Canonical) :
    (addLaurent f g).eval z = f.eval z + g.eval z := by
  unfold addLaurent LaurentPolynomial.eval
  induction f.terms with
  | nil => exact (zero_add _).symm
  | cons t rest ih =>
      change t.eval z + sumGaussian ((rest ++ g.terms).map fun term => term.eval z) =
        (t.eval z + sumGaussian (rest.map fun term => term.eval z)) +
          sumGaussian (g.terms.map fun term => term.eval z)
      rw [ih]; ring1

/-- Negate every displayed coefficient of a `LaurentPolynomial`. -/
@[expose] def negLaurent (f : LaurentPolynomial) : LaurentPolynomial :=
  ⟨f.terms.map fun t => ⟨-t.coefficient, t.exponent⟩⟩

/-- Evaluating `negLaurent f` equals `-f.eval z`. -/
theorem eval_negLaurent (f : LaurentPolynomial) (z : Canonical) :
    (negLaurent f).eval z = -f.eval z := by
  unfold negLaurent LaurentPolynomial.eval
  induction f.terms with
  | nil => change (0 : Canonical) = -0; ring1
  | cons t rest ih =>
      change (-t.coefficient) * signedPower z t.exponent + _ =
        -(t.coefficient * signedPower z t.exponent + _)
      rw [ih]; ring1

/-- Scale every displayed coefficient of a `LaurentPolynomial` by a constant `c : Canonical`. -/
@[expose] def scaleLaurent (c : Canonical) (f : LaurentPolynomial) : LaurentPolynomial :=
  ⟨f.terms.map fun t => ⟨c * t.coefficient, t.exponent⟩⟩

/-- Evaluating `scaleLaurent c f` equals `c * f.eval z`. -/
theorem eval_scaleLaurent (c : Canonical) (f : LaurentPolynomial) (z : Canonical) :
    (scaleLaurent c f).eval z = c * f.eval z := by
  unfold scaleLaurent LaurentPolynomial.eval
  induction f.terms with
  | nil => exact (mul_zero c).symm
  | cons t rest ih =>
      change (c * t.coefficient) * signedPower z t.exponent + _ =
        c * (t.coefficient * signedPower z t.exponent + _)
      rw [ih]; ring1

/-- Multiply two `LaurentPolynomial`s via their exact cross-product term list. -/
@[expose] def mulLaurent (f g : LaurentPolynomial) : LaurentPolynomial :=
  ⟨productTerms f.terms g.terms⟩

/-- Evaluating `mulLaurent f g` at any nonzero `z` equals `f.eval z * g.eval z`. -/
theorem eval_mulLaurent (f g : LaurentPolynomial) (z : Canonical) (hz : z ≠ 0) :
    (mulLaurent f g).eval z = f.eval z * g.eval z :=
  (Laurent.Arithmetic.multiply f g).eval_eq_mul z ⟨f.definedAt_of_nonzero hz, g.definedAt_of_nonzero hz⟩

/-- Finite sum of a `Fin k`-indexed family of `LaurentPolynomial`s. -/
@[expose] def sumFinLaurent : {k : Nat} → (Fin k → LaurentPolynomial) → LaurentPolynomial
  | 0, _ => ⟨[]⟩
  | _ + 1, f => addLaurent (f 0) (sumFinLaurent fun i => f i.succ)

/-- Evaluating `sumFinLaurent f` equals `sumFin (fun i => (f i).eval z)`. -/
theorem eval_sumFinLaurent : {k : Nat} → (f : Fin k → LaurentPolynomial) → (z : Canonical) →
    (sumFinLaurent f).eval z = sumFin (fun i => (f i).eval z)
  | 0, _, _ => rfl
  | _ + 1, f, z => by
      change (addLaurent (f 0) (sumFinLaurent fun i => f i.succ)).eval z = _
      rw [eval_addLaurent, eval_sumFinLaurent, sumFin_succ]

/-- Shift every displayed exponent of a `LaurentPolynomial` by `k : Int`. -/
@[expose] def shiftLaurent (k : Int) (f : LaurentPolynomial) : LaurentPolynomial :=
  ⟨f.terms.map fun t => ⟨t.coefficient, Exponent.add (Exponent.ofInt k) t.exponent⟩⟩

/-- Evaluating `shiftLaurent k f` at any nonzero `z` equals `signedPower z (Exponent.ofInt k) * f.eval z`. -/
theorem eval_shiftLaurent (k : Int) (f : LaurentPolynomial) (z : Canonical) (hz : z ≠ 0) :
    (shiftLaurent k f).eval z = signedPower z (Exponent.ofInt k) * f.eval z := by
  unfold shiftLaurent LaurentPolynomial.eval
  induction f.terms with
  | nil => exact (mul_zero _).symm
  | cons t rest ih =>
      change t.coefficient * signedPower z (Exponent.add (Exponent.ofInt k) t.exponent) + _ =
        signedPower z (Exponent.ofInt k) * (t.coefficient * signedPower z t.exponent + _)
      rw [signedPower_add z (Exponent.ofInt k) t.exponent (fun _ => hz) (fun _ => hz), ih]
      ring1

/-- Conjugate coefficients and negate exponents of a `LaurentPolynomial` (`f^*(z) = ∑ c_k^* z^{-k}`). -/
@[expose] def adjointLaurent (f : LaurentPolynomial) : LaurentPolynomial :=
  ⟨f.terms.map fun t => ⟨conj t.coefficient, Exponent.ofInt (-t.exponent.value)⟩⟩

/-- On the unit circle (`normSq z = 1`), `z⁻¹ = conj z`. -/
theorem inv_eq_conj_of_unit {z : Canonical} (hUnit : normSq z = 1) : z⁻¹ = conj z := by
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, Gaussian.Norm.Basic.normSq_zero] at hUnit
    exact (by decide : (0 : Rational) ≠ 1) hUnit
  have hMul : z * conj z = 1 := by
    change z * Canonical.conj z = 1
    rw [Gaussian.Basic.Canonical.mul_conj, ← Gaussian.Norm.Basic.normSq_eq_canonical, hUnit]
    rfl
  calc
    z⁻¹ = z⁻¹ * 1 := (mul_one _).symm
    _ = z⁻¹ * (z * conj z) := by rw [hMul]
    _ = (z⁻¹ * z) * conj z := by ring1
    _ = 1 * conj z := by rw [Gaussian.Basic.mul_comm z⁻¹ z, Gaussian.Basic.Canonical.mul_inv_cancel z hz]
    _ = conj z := one_mul _

/-- On the unit circle (`normSq z = 1`), `signedPower z (-e) = conj (signedPower z e)`. -/
theorem signedPower_neg_unit {z : Canonical} (hUnit : normSq z = 1) (e : Exponent) :
    signedPower z (Exponent.ofInt (-e.value)) = conj (signedPower z e) := by
  have hPowUnit (m : Nat) : normSq (z ^ m) = 1 := by
    induction m with
    | zero => exact Gaussian.Norm.Basic.normSq_one
    | succ m' ih => rw [pow_succ, Gaussian.Norm.Basic.normSq_mul, ih, hUnit, one_mul]
  have hConj1 : conj (1 : Canonical) = 1 :=
    Gaussian.Basic.ext rfl (by change -(0 : Rational) = 0; ring1)
  cases e with
  | nonnegative d =>
      cases d with
      | zero => exact hConj1.symm
      | succ d' =>
          have hNeg : Exponent.ofInt (-(Exponent.nonnegative (d' + 1)).value) = Exponent.negative d' := rfl
          rw [hNeg]
          exact inv_eq_conj_of_unit (hPowUnit (d' + 1))
  | negative p =>
      have hNeg : Exponent.ofInt (-(Exponent.negative p).value) = Exponent.nonnegative (p + 1) := rfl
      rw [hNeg]
      change z ^ (p + 1) = conj ((z ^ (p + 1))⁻¹)
      rw [inv_eq_conj_of_unit (hPowUnit (p + 1)), Gaussian.Basic.conj_conj]

/-- On the unit circle (`normSq z = 1`), `(adjointLaurent f).eval z = conj (f.eval z)`. -/
theorem eval_adjointLaurent_unit (f : LaurentPolynomial) {z : Canonical} (hUnit : normSq z = 1) :
    (adjointLaurent f).eval z = conj (f.eval z) := by
  unfold adjointLaurent LaurentPolynomial.eval
  induction f.terms with
  | nil => exact Gaussian.Basic.conj_zero.symm
  | cons t rest ih =>
      change conj t.coefficient * signedPower z (Exponent.ofInt (-t.exponent.value)) + _ =
        conj (t.coefficient * signedPower z t.exponent + _)
      rw [signedPower_neg_unit hUnit t.exponent, ih, Gaussian.Basic.conj_add, Gaussian.Basic.conj_mul]

/-- Convert a descending `DensePolynomial Canonical` coefficient list into `LaurentTerm`s
with nonnegative exponents `0 .. coeffs.length - 1`. -/
@[expose] def denseCoeffsToTerms : List Canonical → List LaurentTerm
  | [] => []
  | c :: rest => ⟨c, .nonnegative rest.length⟩ :: denseCoeffsToTerms rest

/-- Embed a `DensePolynomial Canonical` into `LaurentPolynomial` (nonnegative exponents). -/
@[expose] def ofDense (p : DensePolynomial Canonical) : LaurentPolynomial :=
  ⟨denseCoeffsToTerms p.coeffs⟩

/-- Helper relating Horner evaluation of a descending list `cs` to `sumGaussian` of its Laurent terms. -/
private theorem eval_denseCoeffsToTerms (z : Canonical) (cs : List Canonical) :
    ∀ acc : Canonical,
      cs.foldl (fun a c => a * z + c) acc =
        acc * z ^ cs.length + sumGaussian ((denseCoeffsToTerms cs).map fun t => t.eval z) := by
  induction cs with
  | nil =>
      intro acc
      change acc = acc * 1 + 0
      ring1
  | cons c rest ih =>
      intro acc
      change rest.foldl (fun a d => a * z + d) (acc * z + c) =
        acc * z ^ (rest.length + 1) +
          (c * z ^ rest.length + sumGaussian ((denseCoeffsToTerms rest).map fun t => t.eval z))
      rw [ih (acc * z + c), pow_succ]
      ring1

/-- Evaluating `ofDense p` equals `p.eval z` at every `z : Canonical`. -/
theorem eval_ofDense (p : DensePolynomial Canonical) (z : Canonical) :
    (ofDense p).eval z = p.eval z := by
  unfold ofDense LaurentPolynomial.eval DensePolynomial.eval
  have h := eval_denseCoeffsToTerms z p.coeffs 0
  rw [zero_mul, zero_add] at h
  exact h.symm

/-- Embed a `DensePolynomial Canonical` shifted by `z^k` (`k : Int`) into `LaurentPolynomial`. -/
@[expose] def ofDenseShift (k : Int) (p : DensePolynomial Canonical) : LaurentPolynomial :=
  shiftLaurent k (ofDense p)

/-- Evaluating `ofDenseShift k p` at any nonzero `z` equals `signedPower z (Exponent.ofInt k) * p.eval z`. -/
theorem eval_ofDenseShift (k : Int) (p : DensePolynomial Canonical) (z : Canonical) (hz : z ≠ 0) :
    (ofDenseShift k p).eval z = signedPower z (Exponent.ofInt k) * p.eval z := by
  unfold ofDenseShift
  rw [eval_shiftLaurent k (ofDense p) z hz, eval_ofDense]

/-- Constant scalar Laurent polynomial `c`. -/
@[expose] def constLaurent (c : Canonical) : LaurentPolynomial :=
  ⟨[⟨c, .nonnegative 0⟩]⟩

/-- Evaluating `constLaurent c` equals `c`. -/
theorem eval_constLaurent (c z : Canonical) : (constLaurent c).eval z = c := by
  change c * 1 + 0 = c; ring1

/-- Single monomial Laurent term `c * z^k` (`k : Int`). -/
@[expose] def monomialLaurent (c : Canonical) (k : Int) : LaurentPolynomial :=
  ⟨[⟨c, Exponent.ofInt k⟩]⟩

/-- Evaluating `monomialLaurent c k` equals `c * signedPower z (Exponent.ofInt k)`. -/
theorem eval_monomialLaurent (c : Canonical) (k : Int) (z : Canonical) :
    (monomialLaurent c k).eval z = c * signedPower z (Exponent.ofInt k) := by
  change c * signedPower z (Exponent.ofInt k) + 0 = _; ring1

/-! ## `n × n` Matrix-valued Laurent symbols -/

set_option genInjectivity false in
/-- An `n × n` matrix-valued Laurent polynomial retaining original per-entry `LaurentPolynomial` syntax. -/
structure MatrixLaurent (n : Nat) where
  /-- The `n × n` matrix of original scalar `LaurentPolynomial` entries. -/
  entries : SquareMatrix LaurentPolynomial n

constructive_injectivity MatrixLaurent

namespace MatrixLaurent

/-- Pointwise evaluation of a `MatrixLaurent n` at `z : Canonical`. -/
@[expose] def eval {n : Nat} (F : MatrixLaurent n) (z : Canonical) : SquareMatrix Canonical n :=
  matrixOfFn fun r c => (F.entries r c).eval z

/-- Entry readback of `F.eval z`. -/
theorem eval_apply {n : Nat} (F : MatrixLaurent n) (z : Canonical) (r c : Fin n) :
    F.eval z r c = (F.entries r c).eval z :=
  matrixOfFn_apply _ r c

/-- Guarded domain of a `MatrixLaurent n`: every entry is defined at `z`. -/
@[expose] def DefinedAt {n : Nat} (F : MatrixLaurent n) (z : Canonical) : Prop :=
  ∀ r c : Fin n, (F.entries r c).DefinedAt z

/-- Every `MatrixLaurent n` is defined at every nonzero `z : Canonical`. -/
theorem definedAt_of_nonzero {n : Nat} (F : MatrixLaurent n) {z : Canonical} (hz : z ≠ 0) :
    F.DefinedAt z :=
  fun r c => (F.entries r c).definedAt_of_nonzero hz

/-- Zero `n × n` matrix Laurent symbol. -/
@[expose] def zero (n : Nat) : MatrixLaurent n :=
  ⟨matrixOfFn fun _ _ => ⟨[]⟩⟩

/-- Constant `n × n` matrix embedded as a degree-0 `MatrixLaurent n`. -/
@[expose] def ofConst {n : Nat} (A : SquareMatrix Canonical n) : MatrixLaurent n :=
  ⟨matrixOfFn fun r c => constLaurent (A r c)⟩

/-- Evaluating `ofConst A` equals `A`. -/
theorem eval_ofConst {n : Nat} (A : SquareMatrix Canonical n) (z : Canonical) :
    (ofConst A).eval z = A := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [eval_apply]; unfold ofConst; rw [matrixOfFn_apply, eval_constLaurent]

/-- Identity `n × n` matrix Laurent symbol. -/
@[expose] def identity (n : Nat) : MatrixLaurent n :=
  ofConst SquareMatrix.Multiplication.identity

/-- Evaluating `MatrixLaurent.identity n` equals `SquareMatrix.Multiplication.identity`. -/
theorem eval_identity (n : Nat) (z : Canonical) :
    (MatrixLaurent.identity n).eval z = SquareMatrix.Multiplication.identity :=
  eval_ofConst SquareMatrix.Multiplication.identity z

/-- Diagonal `n × n` matrix Laurent symbol from `Fin n → LaurentPolynomial`. -/
@[expose] def ofDiag {n : Nat} (d : Fin n → LaurentPolynomial) : MatrixLaurent n :=
  ⟨matrixOfFn fun r c => if r = c then d r else ⟨[]⟩⟩

/-- Evaluating `ofDiag d` yields the diagonal matrix `fun i => (d i).eval z`. -/
theorem eval_ofDiag {n : Nat} (d : Fin n → LaurentPolynomial) (z : Canonical) (r c : Fin n) :
    (ofDiag d).eval z r c = if r = c then (d r).eval z else 0 := by
  rw [eval_apply]; unfold ofDiag; rw [matrixOfFn_apply]
  by_cases h : r = c
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- Embed a polynomial matrix `P : PolyMatrix n` into `MatrixLaurent n`. -/
@[expose] def ofPolyMatrix {n : Nat} (P : PolyMatrix n) : MatrixLaurent n :=
  ⟨matrixOfFn fun r c => ofDense (P r c)⟩

/-- Evaluating `ofPolyMatrix P` equals `Evaluation.evalMatrix z P`. -/
theorem eval_ofPolyMatrix {n : Nat} (P : PolyMatrix n) (z : Canonical) :
    (ofPolyMatrix P).eval z = Evaluation.evalMatrix z P := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [eval_apply, Evaluation.evalMatrix_apply]
  unfold ofPolyMatrix; rw [matrixOfFn_apply, eval_ofDense]

/-- Entrywise addition of two `MatrixLaurent n` symbols. -/
@[expose] def add {n : Nat} (F G : MatrixLaurent n) : MatrixLaurent n :=
  ⟨matrixOfFn fun r c => addLaurent (F.entries r c) (G.entries r c)⟩

/-- Evaluating `F.add G` equals `SquareMatrix.add (F.eval z) (G.eval z)`. -/
theorem eval_add {n : Nat} (F G : MatrixLaurent n) (z : Canonical) :
    (F.add G).eval z = SquareMatrix.add (F.eval z) (G.eval z) := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [eval_apply, SquareMatrix.add_apply, eval_apply, eval_apply]
  unfold add; rw [matrixOfFn_apply, eval_addLaurent]

/-- Entrywise negation of a `MatrixLaurent n`. -/
@[expose] def neg {n : Nat} (F : MatrixLaurent n) : MatrixLaurent n :=
  ⟨matrixOfFn fun r c => negLaurent (F.entries r c)⟩

/-- Scale a `MatrixLaurent n` by a constant scalar `c : Canonical`. -/
@[expose] def scale {n : Nat} (c : Canonical) (F : MatrixLaurent n) : MatrixLaurent n :=
  ⟨matrixOfFn fun r c' => scaleLaurent c (F.entries r c')⟩

/-- Evaluating `F.scale c` equals `SquareMatrix.Arithmetic.scale c (F.eval z)`. -/
theorem eval_scale {n : Nat} (c : Canonical) (F : MatrixLaurent n) (z : Canonical) :
    (F.scale c).eval z = SquareMatrix.Arithmetic.scale c (F.eval z) := by
  apply SquareMatrix.matrix_ext; intro r c'
  rw [eval_apply, SquareMatrix.Arithmetic.scale_apply, eval_apply]
  unfold scale; rw [matrixOfFn_apply, eval_scaleLaurent]

/-- Shift every entry of a `MatrixLaurent n` by `z^k` (`k : Int`). -/
@[expose] def shift {n : Nat} (k : Int) (F : MatrixLaurent n) : MatrixLaurent n :=
  ⟨matrixOfFn fun r c => shiftLaurent k (F.entries r c)⟩

/-- Evaluating `F.shift k` at nonzero `z` scales `F.eval z` by `signedPower z (Exponent.ofInt k)`. -/
theorem eval_shift {n : Nat} (k : Int) (F : MatrixLaurent n) (z : Canonical) (hz : z ≠ 0) :
    (F.shift k).eval z = SquareMatrix.Arithmetic.scale (signedPower z (Exponent.ofInt k)) (F.eval z) := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [eval_apply, SquareMatrix.Arithmetic.scale_apply, eval_apply]
  unfold shift; rw [matrixOfFn_apply, eval_shiftLaurent k _ z hz]

/-- Exact matrix multiplication of two `MatrixLaurent n` symbols. -/
@[expose] def mul {n : Nat} (F G : MatrixLaurent n) : MatrixLaurent n :=
  ⟨matrixOfFn fun r c => sumFinLaurent fun k : Fin n => mulLaurent (F.entries r k) (G.entries k c)⟩

/-- Evaluating `F.mul G` at nonzero `z` equals `SquareMatrix.Multiplication.mul (F.eval z) (G.eval z)`. -/
theorem eval_mul {n : Nat} (F G : MatrixLaurent n) (z : Canonical) (hz : z ≠ 0) :
    (F.mul G).eval z = SquareMatrix.Multiplication.mul (F.eval z) (G.eval z) := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [eval_apply, SquareMatrix.Multiplication.mul_apply]
  unfold mul; rw [matrixOfFn_apply, eval_sumFinLaurent]
  apply sumFin_congr; intro k
  rw [eval_mulLaurent _ _ z hz, eval_apply, eval_apply]

/-- Split an index `i : Fin (m + n)` into left `Fin.castAdd n` or right `Fin.natAdd m`. -/
private theorem fin_add_cases {m n : Nat} {P : Fin (m + n) → Prop}
    (hL : ∀ i : Fin m, P (Fin.castAdd n i)) (hR : ∀ j : Fin n, P (Fin.natAdd m j))
    (k : Fin (m + n)) : P k := by
  by_cases h : k.val < m
  · have hEq : k = Fin.castAdd n ⟨k.val, h⟩ := Fin.ext rfl
    rw [hEq]; exact hL ⟨k.val, h⟩
  · have hEq : k = Fin.natAdd m ⟨k.val - m, by omega0⟩ := Fin.ext (by change k.val = m + (k.val - m); omega0)
    rw [hEq]; exact hR ⟨k.val - m, by omega0⟩

/-- Block direct sum `F ⊕ G : MatrixLaurent (m + n)`. -/
@[expose] def directSum {m n : Nat} (F : MatrixLaurent m) (G : MatrixLaurent n) : MatrixLaurent (m + n) :=
  ⟨matrixOfFn fun r c =>
    if hr : r.val < m then
      if hc : c.val < m then F.entries ⟨r.val, hr⟩ ⟨c.val, hc⟩ else ⟨[]⟩
    else
      if hc : c.val < m then ⟨[]⟩
      else G.entries ⟨r.val - m, by omega0⟩ ⟨c.val - m, by omega0⟩⟩

/-- Block direct sum of two scalar square matrices `A ⊕ B`. -/
@[expose] def scalarDirectSum {m n : Nat} (A : SquareMatrix Canonical m) (B : SquareMatrix Canonical n) :
    SquareMatrix Canonical (m + n) :=
  SquareMatrix.Blocks.block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B

/-- Left identity law for scalar square matrix multiplication over `Canonical`. -/
theorem scalar_identity_mul {n : Nat} (A : SquareMatrix Canonical n) :
    SquareMatrix.Multiplication.mul SquareMatrix.Multiplication.identity A = A := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [SquareMatrix.Multiplication.mul_apply]
  have hIf : sumFin (fun k : Fin n => (SquareMatrix.Multiplication.identity : SquareMatrix Canonical n) r k * A k c) =
      sumFin (fun k : Fin n => if k = r then A r c else 0) := by
    apply sumFin_congr; intro k
    unfold SquareMatrix.Multiplication.identity; rw [matrixOfFn_apply]
    by_cases h : k = r
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
  rw [hIf, sumFin_ite_eq]

/-- Right identity law for scalar square matrix multiplication over `Canonical`. -/
theorem scalar_mul_identity {n : Nat} (A : SquareMatrix Canonical n) :
    SquareMatrix.Multiplication.mul A SquareMatrix.Multiplication.identity = A := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [SquareMatrix.Multiplication.mul_apply]
  have hIf : sumFin (fun k : Fin n => A r k * (SquareMatrix.Multiplication.identity : SquareMatrix Canonical n) k c) =
      sumFin (fun k : Fin n => if k = c then A r c else 0) := by
    apply sumFin_congr; intro k
    unfold SquareMatrix.Multiplication.identity; rw [matrixOfFn_apply]
    by_cases h : k = c
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hIf, sumFin_ite_eq]

/-- Evaluating `F.directSum G` equals `scalarDirectSum (F.eval z) (G.eval z)`. -/
theorem eval_directSum {m n : Nat} (F : MatrixLaurent m) (G : MatrixLaurent n) (z : Canonical) :
    (F.directSum G).eval z = scalarDirectSum (F.eval z) (G.eval z) := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [eval_apply]; unfold directSum scalarDirectSum; rw [matrixOfFn_apply]
  induction r using fin_add_cases with
  | hL rL =>
      induction c using fin_add_cases with
      | hL cL =>
          rw [block_ll, eval_apply]
          have hr : (Fin.castAdd n rL).val < m := rL.isLt
          have hc : (Fin.castAdd n cL).val < m := cL.isLt
          rw [dite_eq_left hr, dite_eq_left hc]
          have hrEq : (⟨(Fin.castAdd n rL).val, hr⟩ : Fin m) = rL := Fin.ext rfl
          have hcEq : (⟨(Fin.castAdd n cL).val, hc⟩ : Fin m) = cL := Fin.ext rfl
          rw [hrEq, hcEq]
      | hR cR =>
          rw [block_lr, Rectangular.ofFn_apply]
          have hr : (Fin.castAdd n rL).val < m := rL.isLt
          have hc : ¬(Fin.natAdd m cR).val < m := by change ¬(m + cR.val < m); omega0
          rw [dite_eq_left hr, dite_eq_right hc]; rfl
  | hR rR =>
      induction c using fin_add_cases with
      | hL cL =>
          rw [block_rl, Rectangular.ofFn_apply]
          have hr : ¬(Fin.natAdd m rR).val < m := by change ¬(m + rR.val < m); omega0
          have hc : (Fin.castAdd n cL).val < m := cL.isLt
          rw [dite_eq_right hr, dite_eq_left hc]; rfl
      | hR cR =>
          rw [block_rr, eval_apply]
          have hr : ¬(Fin.natAdd m rR).val < m := by change ¬(m + rR.val < m); omega0
          have hc : ¬(Fin.natAdd m cR).val < m := by change ¬(m + cR.val < m); omega0
          rw [dite_eq_right hr, dite_eq_right hc]
          have hrEq : (⟨(Fin.natAdd m rR).val - m, by omega0⟩ : Fin n) = rR :=
            Fin.ext (by change m + rR.val - m = rR.val; omega0)
          have hcEq : (⟨(Fin.natAdd m cR).val - m, by omega0⟩ : Fin n) = cR :=
            Fin.ext (by change m + cR.val - m = cR.val; omega0)
          rw [hrEq, hcEq]

/-- Unit-circle adjoint matrix Laurent symbol `F^*(z) = ∑ A_k^* z^{-k}`,
satisfying `F^*(z) = (F(z))^*` at every point `z` with `normSq z = 1`. -/
@[expose] def adjointSymbol {n : Nat} (F : MatrixLaurent n) : MatrixLaurent n :=
  ⟨matrixOfFn fun r c => adjointLaurent (F.entries c r)⟩

/-- On the unit circle (`normSq z = 1`), `F.adjointSymbol.eval z = adjoint (F.eval z)`. -/
theorem eval_adjointSymbol_unit {n : Nat} (F : MatrixLaurent n) {z : Canonical} (hUnit : normSq z = 1) :
    F.adjointSymbol.eval z = adjoint (F.eval z) := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [eval_apply, adjoint_apply, eval_apply]
  unfold adjointSymbol; rw [matrixOfFn_apply, eval_adjointLaurent_unit _ hUnit]

/-! ## Uniform pole bound, polynomialization `P(z) = z^p F(z)`, and determinant symbol `det F` -/

/-- Maximum over a `Fin k`-indexed family of naturals. -/
@[expose] def maxFin : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => Nat.max (f 0) (maxFin fun i => f i.succ)

/-- Every value in `Fin k → Nat` is bounded by `maxFin f`. -/
theorem le_maxFin : {k : Nat} → (f : Fin k → Nat) → (i : Fin k) → f i ≤ maxFin f
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
      refine Fin.cases_induction ?_ (fun j => ?_) i
      · exact Data.Nat.Order.le_max_left _ _
      · exact (le_maxFin (fun a => f a.succ) j).trans (Data.Nat.Order.le_max_right _ _)

/-- Uniform natural pole bound clearing every displayed negative power across all `n²` entries. -/
@[expose] def poleBound {n : Nat} (F : MatrixLaurent n) : Nat :=
  maxFin fun r : Fin n => maxFin fun c : Fin n => (F.entries r c).rawShift

/-- Every entry's `rawShift` is bounded by `F.poleBound`. -/
theorem entry_rawShift_le_poleBound {n : Nat} (F : MatrixLaurent n) (r c : Fin n) :
    (F.entries r c).rawShift ≤ F.poleBound :=
  (le_maxFin (fun j => (F.entries r j).rawShift) c).trans
    (le_maxFin (fun i => maxFin fun j => (F.entries i j).rawShift) r)

/-- Uniform polynomialization `P(z) = z^{poleBound} F(z) ∈ M_n(Canonical[z])` with normalized entries. -/
@[expose] def polyMatrix {n : Nat} (F : MatrixLaurent n) : PolyMatrix n :=
  matrixOfFn fun r c => ((F.entries r c).polynomialize F.poleBound).normalize

/-- Evaluating `F.polyMatrix` at nonzero `z` equals `z^{poleBound} * F.eval z`. -/
theorem eval_polyMatrix {n : Nat} (F : MatrixLaurent n) (z : Canonical) (hz : z ≠ 0) :
    Evaluation.evalMatrix z F.polyMatrix =
      SquareMatrix.Arithmetic.scale (z ^ F.poleBound) (F.eval z) := by
  apply SquareMatrix.matrix_ext; intro r c
  rw [Evaluation.evalMatrix_apply, SquareMatrix.Arithmetic.scale_apply, eval_apply]
  unfold polyMatrix; rw [matrixOfFn_apply, DensePolynomial.eval_normalize]
  exact (F.entries r c).eval_polynomialize F.poleBound (F.entry_rawShift_le_poleBound r c) z
    ((F.entries r c).definedAt_of_nonzero hz)

/-- Normalized polynomial determinant `det(z^{poleBound} F(z))` of `F.polyMatrix`. -/
@[expose] def detPoly {n : Nat} (F : MatrixLaurent n) : DensePolynomial Canonical :=
  (Determinant.determinant n F.polyMatrix).normalize

/-- `F.detPoly` is normalized. -/
theorem detPoly_normalized {n : Nat} (F : MatrixLaurent n) : F.detPoly.normalize = F.detPoly :=
  DensePolynomial.normalize_normalize _

/-- Evaluating `F.detPoly` at nonzero `z` equals `z^{n * poleBound} * det(F(z))`. -/
theorem eval_detPoly {n : Nat} (F : MatrixLaurent n) (z : Canonical) (hz : z ≠ 0) :
    F.detPoly.eval z = z ^ (n * F.poleBound) * scalarDeterminant n (F.eval z) := by
  unfold detPoly
  rw [DensePolynomial.eval_normalize, Determinant.eval_determinant z n F.polyMatrix]
  have hEv : (matrixOfFn fun r c => (F.polyMatrix r c).eval z) =
      SquareMatrix.Multiplication.mul (scaleIdentity (z ^ F.poleBound)) (F.eval z) := by
    have h1 : (matrixOfFn fun r c => (F.polyMatrix r c).eval z) =
        SquareMatrix.Arithmetic.scale (z ^ F.poleBound) (F.eval z) := F.eval_polyMatrix z hz
    rw [h1]
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Multiplication.mul_apply]
    have hIf : sumFin (fun k : Fin n =>
          (scaleIdentity (z ^ F.poleBound) : SquareMatrix Canonical n) r k * F.eval z k c) =
        sumFin (fun k : Fin n => if k = r then z ^ F.poleBound * F.eval z r c else 0) := by
      apply sumFin_congr; intro k; rw [scaleIdentity_apply]
      by_cases h : k = r
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
    rw [hIf, sumFin_ite_eq]
  rw [hEv, scalarDeterminant_mul, scalarDeterminant_scaleIdentity]
  have hPow : (z ^ F.poleBound) ^ n = z ^ (n * F.poleBound) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hPow]

/-- Scalar Laurent determinant symbol `det(F(z)) = z^{-(n * poleBound)} det(F.polyMatrix)`. -/
@[expose] def detSymbol {n : Nat} (F : MatrixLaurent n) : LaurentPolynomial :=
  ofDenseShift (-(n * F.poleBound : Int)) F.detPoly

/-- Evaluating `F.detSymbol` at any nonzero `z` equals `scalarDeterminant n (F.eval z)`. -/
theorem eval_detSymbol {n : Nat} (F : MatrixLaurent n) (z : Canonical) (hz : z ≠ 0) :
    F.detSymbol.eval z = scalarDeterminant n (F.eval z) := by
  unfold detSymbol
  rw [eval_ofDenseShift _ _ z hz, eval_detPoly F z hz]
  have hInv : signedPower z (Exponent.ofInt (-(n * F.poleBound : Int))) * z ^ (n * F.poleBound) = 1 := by
    have hAdd := signedPower_add z (Exponent.ofInt (-(n * F.poleBound : Int))) (.nonnegative (n * F.poleBound))
      (fun _ => hz) (fun _ => hz)
    have hZero : Exponent.add (Exponent.ofInt (-(n * F.poleBound : Int))) (.nonnegative (n * F.poleBound)) =
        .nonnegative 0 := by
      unfold Exponent.add
      have hV : (Exponent.ofInt (-(n * F.poleBound : Int))).value +
          (Exponent.nonnegative (n * F.poleBound)).value = 0 := by
        rw [Exponent.value_ofInt]; change -(n * F.poleBound : Int) + (n * F.poleBound : Int) = 0; omega0
      rw [hV]; rfl
    change signedPower z (Exponent.ofInt (-(n * F.poleBound : Int))) *
        signedPower z (.nonnegative (n * F.poleBound)) = 1
    rw [← hAdd, hZero]; rfl
  calc
    signedPower z (Exponent.ofInt (-(n * F.poleBound : Int))) *
        (z ^ (n * F.poleBound) * scalarDeterminant n (F.eval z)) =
      (signedPower z (Exponent.ofInt (-(n * F.poleBound : Int))) * z ^ (n * F.poleBound)) *
        scalarDeterminant n (F.eval z) := by ring1
    _ = 1 * scalarDeterminant n (F.eval z) := by rw [hInv]
    _ = scalarDeterminant n (F.eval z) := one_mul _

/-- Determinant multiplicativity on matrix Laurent products at every nonzero `z`. -/
theorem eval_detSymbol_mul {n : Nat} (F G : MatrixLaurent n) (z : Canonical) (hz : z ≠ 0) :
    (F.mul G).detSymbol.eval z = F.detSymbol.eval z * G.detSymbol.eval z := by
  rw [eval_detSymbol _ z hz, eval_detSymbol _ z hz, eval_detSymbol _ z hz, eval_mul F G z hz,
    scalarDeterminant_mul]

/-- Determinant multiplicativity on scalar block direct sums `A ⊕ B`. -/
theorem scalarDeterminant_directSum {m n : Nat}
    (A : SquareMatrix Canonical m) (B : SquareMatrix Canonical n) :
    scalarDeterminant (m + n) (scalarDirectSum A B) =
      scalarDeterminant m A * scalarDeterminant n B :=
  scalarDeterminant_blockUpper m n A (Rectangular.ofFn fun _ _ => 0) B

/-- Determinant multiplicativity on matrix Laurent direct sums at every nonzero `z`. -/
theorem eval_detSymbol_directSum {m n : Nat} (F : MatrixLaurent m) (G : MatrixLaurent n)
    (z : Canonical) (hz : z ≠ 0) :
    (F.directSum G).detSymbol.eval z = F.detSymbol.eval z * G.detSymbol.eval z := by
  rw [eval_detSymbol _ z hz, eval_detSymbol _ z hz, eval_detSymbol _ z hz,
    eval_directSum F G z, scalarDeterminant_directSum]

/-- On the unit circle (`normSq z = 1`), `det(F^*(z)) = conj(det(F(z)))`. -/
theorem eval_detSymbol_adjoint_unit {n : Nat} (F : MatrixLaurent n)
    {z : Canonical} (hUnit : normSq z = 1) :
    F.adjointSymbol.detSymbol.eval z = conj (F.detSymbol.eval z) := by
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, Gaussian.Norm.Basic.normSq_zero] at hUnit
    exact (by decide : (0 : Rational) ≠ 1) hUnit
  rw [eval_detSymbol _ z hz, eval_detSymbol _ z hz, eval_adjointSymbol_unit F hUnit,
    scalarDeterminant_adjoint]

set_option genInjectivity false in
/-- Certified unimodular `n × n` matrix Laurent factor `U(z)` retaining its exact Laurent inverse `U(z)⁻¹`. -/
structure Unimodular {n : Nat} (U : MatrixLaurent n) where
  /-- The exact `n × n` matrix Laurent inverse `U(z)⁻¹`. -/
  inv : MatrixLaurent n
  /-- Pointwise right inverse identity `U(z) U(z)⁻¹ = I_n` for all nonzero `z`. -/
  mul_inv : ∀ z : Canonical, z ≠ 0 →
    SquareMatrix.Multiplication.mul (U.eval z) (inv.eval z) = SquareMatrix.Multiplication.identity
  /-- Pointwise left inverse identity `U(z)⁻¹ U(z) = I_n` for all nonzero `z`. -/
  inv_mul : ∀ z : Canonical, z ≠ 0 →
    SquareMatrix.Multiplication.mul (inv.eval z) (U.eval z) = SquareMatrix.Multiplication.identity

constructive_injectivity Unimodular

namespace Unimodular

/-- Determinant product identity `det(U(z)) * det(U(z)⁻¹) = 1` for all nonzero `z`. -/
theorem det_mul_inv {n : Nat} {U : MatrixLaurent n} (hU : Unimodular U) (z : Canonical) (hz : z ≠ 0) :
    U.detSymbol.eval z * hU.inv.detSymbol.eval z = 1 := by
  rw [eval_detSymbol _ z hz, eval_detSymbol _ z hz, ← scalarDeterminant_mul, hU.mul_inv z hz,
    scalarDeterminant_identity]

/-- A unimodular matrix Laurent symbol has nonzero determinant at every nonzero `z`. -/
theorem det_ne_zero {n : Nat} {U : MatrixLaurent n} (hU : Unimodular U) (z : Canonical) (hz : z ≠ 0) :
    U.detSymbol.eval z ≠ 0 := by
  intro h0
  have h1 := hU.det_mul_inv z hz
  rw [h0, zero_mul] at h1
  exact (by decide : (0 : Canonical) ≠ 1) h1

/-- Identity matrix Laurent symbol is unimodular. -/
@[expose] def refl (n : Nat) : Unimodular (MatrixLaurent.identity n) where
  inv := MatrixLaurent.identity n
  mul_inv := fun z _ => by rw [eval_identity, scalar_identity_mul]
  inv_mul := fun z _ => by rw [eval_identity, scalar_identity_mul]

/-- Product of two unimodular matrix Laurent symbols is unimodular. -/
@[expose] def comp {n : Nat} {U V : MatrixLaurent n} (hU : Unimodular U) (hV : Unimodular V) :
    Unimodular (U.mul V) where
  inv := hV.inv.mul hU.inv
  mul_inv := fun z hz => by
    rw [eval_mul _ _ z hz, eval_mul _ _ z hz,
      SquareMatrix.Multiplication.mul_assoc, ← SquareMatrix.Multiplication.mul_assoc (V.eval z),
      hV.mul_inv z hz, scalar_identity_mul, hU.mul_inv z hz]
  inv_mul := fun z hz => by
    rw [eval_mul _ _ z hz, eval_mul _ _ z hz,
      SquareMatrix.Multiplication.mul_assoc, ← SquareMatrix.Multiplication.mul_assoc (hU.inv.eval z),
      hU.inv_mul z hz, scalar_identity_mul, hV.inv_mul z hz]

/-- Every polynomial matrix with a polynomial inverse embeds as an analytic unimodular `MatrixLaurent n`. -/
@[expose] def ofPolyInverse {n : Nat} (P PInv : PolyMatrix n)
    (hR : ∀ z : Canonical, SquareMatrix.Multiplication.mul (Evaluation.evalMatrix z P) (Evaluation.evalMatrix z PInv) =
      SquareMatrix.Multiplication.identity)
    (hL : ∀ z : Canonical, SquareMatrix.Multiplication.mul (Evaluation.evalMatrix z PInv) (Evaluation.evalMatrix z P) =
      SquareMatrix.Multiplication.identity) :
    Unimodular (ofPolyMatrix P) where
  inv := ofPolyMatrix PInv
  mul_inv := fun z _ => by rw [eval_ofPolyMatrix, eval_ofPolyMatrix]; exact hR z
  inv_mul := fun z _ => by rw [eval_ofPolyMatrix, eval_ofPolyMatrix]; exact hL z

end Unimodular

end MatrixLaurent

end Purelib.Polynomial.Laurent.Matrix
