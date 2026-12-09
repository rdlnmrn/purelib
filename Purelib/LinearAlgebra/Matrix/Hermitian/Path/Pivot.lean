module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Congruence
public import Purelib.Algebra.Galois.OrderedExtension.RationalRoot
public import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.LinearAlgebra.Matrix.Hermitian.Reduction
import Purelib.LinearAlgebra.Matrix.Pivot
import Purelib.Algebra.Galois.PolyNorm
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.Ring

/-! Choosing a constant rational Gaussian pivot basis at a real algebraic parameter. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path.RawPiece

open Purelib.Algebra.Galois
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Gaussian.Basic (Canonical add_re add_im mul_re mul_im conj)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.PolynomialMatrix.Evaluation (evalMatrix_apply)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Components (realPart imagPart eval_realPart eval_imagPart)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Inverse.Scaled.Basic (ScaledInverse)
open Multiplication (mul)

variable {n : Nat} (p : RawPiece (n + 1)) (h : CoefficientHermitian p)

include h

private theorem permuted_diagonal (i : Fin (n + 1)) (t : Rational) :
    ((p.inBasis (Permutation.matrix i)).diagonalPolynomial 0).eval t = (p.diagonalPolynomial i).eval t := by
  have head := (p.inBasis (Permutation.matrix i)).eval_diagonalPolynomial (p.inBasis_hermitian _ h) t 0
  rw [eval_inBasis, permuted_congruence, permuted_head, p.eval_diagonalPolynomial h] at head
  exact (congrArg Canonical.re head).symm

/-- Shearing by one reads twice the real coordinate; shearing by the imaginary unit reads
minus twice the imaginary coordinate, in each case in addition to the two original diagonals. -/
private theorem shear_diagonal (i j : Fin (n + 1)) (imaginary : Bool) (t : Rational) :
    let c : Canonical := if imaginary then ⟨0, 1⟩ else ⟨1, 0⟩
    let u := mul (shear i j c) (Permutation.matrix i)
    ((p.inBasis u).diagonalPolynomial 0).eval t =
      (p.diagonalPolynomial i).eval t + (p.diagonalPolynomial j).eval t +
        (if imaginary then -2 else 2) * (((if imaginary then imagPart else realPart) (p.entries i j)).eval t) := by
  dsimp only
  let c : Canonical := if imaginary then ⟨0, 1⟩ else ⟨1, 0⟩
  let u := mul (shear i j c) (Permutation.matrix i)
  have eq := (p.inBasis u).eval_diagonalPolynomial (p.inBasis_hermitian _ h) t 0
  rw [eval_inBasis, show u = _ from rfl, congruence_mul, permuted_congruence, permuted_head,
    shear_congruence_diagonal, p.eval_hermitian h t j i, p.eval_diagonalPolynomial h t i,
    p.eval_diagonalPolynomial h t j] at eq
  have entry : p.eval t i j = (p.entries i j).eval ⟨t, 0⟩ := evalMatrix_apply _ _ _ _
  rw [entry] at eq
  refine (congrArg Canonical.re eq).symm.trans ?_
  let z := (p.entries i j).eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate t)
  let d := fun k => (p.diagonalPolynomial k).eval t
  have calcRe (c : Canonical) :
      ((⟨d i, 0⟩ + conj c * conj z) + (z + conj c * ⟨d j, 0⟩) * c).re =
        d i + (c.re * c.re + c.im * c.im) * d j + 2 * (c.re * z.re - c.im * z.im) := by
    simp only [add_re, add_im, mul_re, mul_im, conj]
    ring1
  cases imaginary
  · change _ = d i + d j + 2 * (realPart (p.entries i j)).eval t
    refine (calcRe ⟨1, 0⟩).trans ?_
    rw [eval_realPart]
    change d i + (1 * 1 + 0 * 0) * d j + 2 * (1 * z.re - 0 * z.im) = d i + d j + 2 * z.re
    ring1
  · change _ = d i + d j + (-2) * (imagPart (p.entries i j)).eval t
    refine (calcRe ⟨0, 1⟩).trans ?_
    rw [eval_imagPart]
    change d i + (0 * 0 + 1 * 1) * d j + 2 * (0 * z.re - 1 * z.im) = d i + d j + (-2) * z.im
    ring1

/-- At any point in an explicit field extension with injective rational embedding, either every
original coordinate vanishes or a fixed invertible Gaussian rational basis makes the leading diagonal regular. -/
theorem zero_or_regular_basis_at {K : Type*} [ExplicitField K] [DecidableEq K]
    (φ : RingMap Rational K) (inj : Function.Injective φ.toFun) (x : K) :
    (∀ i j, evalPolyRing φ (realPart (p.entries i j)) x = 0 ∧
      evalPolyRing φ (imagPart (p.entries i j)) x = 0) ∨
    ∃ u : SquareMatrix Canonical (n + 1), ∃ inv : ScaledInverse u, inv.scalar = 1 ∧
      evalPolyRing φ ((p.inBasis u).diagonalPolynomial 0) x ≠ 0 := by
  let ev := fun f : CoordinatePolynomial => evalPolyRing φ f x
  cases Pivot.scanRow (fun i => ev (p.diagonalPolynomial i)) with
  | found i reg =>
    right
    refine ⟨Permutation.matrix i, Permutation.inverse i, rfl, ?_⟩
    rw [evalPolyRing_eval_congr charZero_rational φ x (p.permuted_diagonal h i)]
    exact reg
  | zero diagonals =>
    have imaginaryZero (i : Fin (n + 1)) : ev (imagPart (p.entries i i)) = 0 := by
      have identity (t : Rational) : (imagPart (p.entries i i)).eval t = (DensePolynomial.constant 0).eval t := by
        rw [eval_imagPart, DensePolynomial.eval_constant]
        have entry : p.eval t i i = (p.entries i i).eval ⟨t, 0⟩ := evalMatrix_apply _ _ _ _
        change ((p.entries i i).eval ⟨t, 0⟩).im = 0
        rw [← entry, p.eval_diagonalPolynomial h]
      unfold ev
      rw [evalPolyRing_eval_congr charZero_rational _ _ identity, evalPolyRing_constant, φ.map_zero]
    have off (i j : Fin (n + 1)) (imaginary : Bool)
        (nz : ev ((if imaginary then imagPart else realPart) (p.entries i j)) ≠ 0) :
        ∃ u : SquareMatrix Canonical (n + 1), ∃ inv : ScaledInverse u, inv.scalar = 1 ∧
          ev ((p.inBasis u).diagonalPolynomial 0) ≠ 0 := by
      have distinct : i ≠ j := by
        rintro rfl
        cases imaginary
        · exact nz (diagonals i)
        · exact nz (imaginaryZero i)
      let c : Canonical := if imaginary then ⟨0, 1⟩ else ⟨1, 0⟩
      let v := shear i j c
      let u := mul v (Permutation.matrix i)
      have inverse := shear_inverse i j distinct c
      let vi : ScaledInverse v := ⟨1, shear i j (-c), inverse.2, inverse.1⟩
      refine ⟨u, vi.mul rfl (Permutation.inverse i) rfl, rfl, ?_⟩
      let a := (if imaginary then imagPart else realPart) (p.entries i j)
      let k : Rational := if imaginary then -2 else 2
      have kn : k ≠ 0 := by cases imaginary <;> decide
      have scalar : φ.toFun k ≠ 0 :=
        fun z => kn (inj (z.trans φ.map_zero.symm))
      have identity (t : Rational) : ((p.inBasis u).diagonalPolynomial 0).eval t =
          (p.diagonalPolynomial i + p.diagonalPolynomial j + DensePolynomial.scale k a).eval t := by
        rw [DensePolynomial.eval_add, DensePolynomial.eval_add, DensePolynomial.eval_scale]
        exact p.shear_diagonal h i j imaginary t
      unfold ev
      rw [evalPolyRing_eval_congr charZero_rational _ _ identity, evalPolyRing_add charZero_rational,
        evalPolyRing_add charZero_rational, evalPolyRing_scale charZero_rational,
        show evalPolyRing φ (p.diagonalPolynomial i) x = 0 from diagonals i,
        show evalPolyRing φ (p.diagonalPolynomial j) x = 0 from diagonals j, zero_add, zero_add]
      exact ExplicitField.mul_ne_zero scalar nz
    cases Pivot.scan (fun i j => ev (realPart (p.entries i j))) with
    | found i j nz => exact .inr (off i j false nz)
    | zero re =>
      cases Pivot.scan (fun i j => ev (imagPart (p.entries i j))) with
      | found i j nz => exact .inr (off i j true nz)
      | zero im => exact .inl fun i j => ⟨re i j, im i j⟩

/-- At an ordered algebraic parameter, either every original coordinate vanishes or a fixed
invertible Gaussian rational basis makes the leading diagonal regular. -/
theorem zero_or_regular_basis {q : CoordinatePolynomial} {lower upper : Rational}
    (r : RationalOrderedRoot q lower upper) :
    (∀ i j, evalPolyRing r.embedding.ringMap (realPart (p.entries i j)) r.point = 0 ∧
      evalPolyRing r.embedding.ringMap (imagPart (p.entries i j)) r.point = 0) ∨
    ∃ u : SquareMatrix Canonical (n + 1), ∃ inv : ScaledInverse u, inv.scalar = 1 ∧
      evalPolyRing r.embedding.ringMap ((p.inBasis u).diagonalPolynomial 0) r.point ≠ 0 :=
  p.zero_or_regular_basis_at h r.embedding.ringMap r.embedding_injective r.point

end Purelib.LinearAlgebra.Matrix.Hermitian.Path.RawPiece

end
