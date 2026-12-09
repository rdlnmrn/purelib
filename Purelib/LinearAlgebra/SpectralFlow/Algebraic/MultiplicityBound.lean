module

public import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Piece
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Congruence
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Schur
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Pivot
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.Polynomial.Dense.Rational.Roots.Extension
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
public import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Data.Gaussian.Power
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Inertia change and determinant vanishing order at an isolated Hermitian matrix crossing. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebraic

open Purelib.Algebra.Galois
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Components (realPart imagPart eval_realPart eval_imagPart)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Polynomial.Dense.Rational.Roots
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Determinant.Laplace
open Purelib.Data.List
open Purelib.LinearAlgebra.PolynomialMatrix.Evaluation (evalMatrix_apply)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)

namespace MatrixEvent

variable {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p} (e : MatrixEvent p h)

/-- The change in negative inertia cannot exceed the dimension of the original matrix. -/
theorem abs_jump_le_dimension : e.jump.natAbs ≤ n := by
  have a := (p.prepareAt h e.detEvent.cell.interval.lower).diagonalization.signCounts_total
  have b := (p.prepareAt h e.detEvent.cell.interval.upper).diagonalization.signCounts_total
  have l := e.lowerNeg_eq
  have u := e.upperNeg_eq
  have signs := Int.natAbs_eq e.jump
  change (e.lowerNeg : Int) - e.upperNeg = _ ∨ (e.lowerNeg : Int) - e.upperNeg = _ at signs
  generalize e.jump.natAbs = magnitude at signs ⊢
  omega0

/-- If every matrix entry vanishes at the isolated parameter, its determinant vanishes to at least the dimension.

Finite rational Euclid extracts a common factor of the real and imaginary coordinates. Factoring it out of
the whole matrix contributes one copy to the determinant for each column. -/
theorem dimension_le_order_of_zero_matrix
    (root : RationalOrderedRoot (detPoly p) e.detEvent.cell.interval.lower e.detEvent.cell.interval.upper)
    (vanishes : ∀ i j, evalPolyRing root.embedding.ringMap (realPart (p.entries i j)) root.point = 0 ∧
      evalPolyRing root.embedding.ringMap (imagPart (p.entries i j)) root.point = 0) : n ≤ e.detOrder := by
  let indices := List.ofFn (fun i : Fin n => i)
  let coords := fun i j => [realPart (p.entries i j), imagPart (p.entries i j)]
  let polys := indices.flatMap fun i => indices.flatMap (coords i)
  have mem (i j : Fin n) {q} (m : q ∈ coords i j) : q ∈ polys :=
    Flatten.mem_flatMap.mpr ⟨i, mem_ofFn.mpr ⟨i, rfl⟩, Flatten.mem_flatMap.mpr ⟨j, mem_ofFn.mpr ⟨j, rfl⟩, m⟩⟩
  have allZero (q : CoordinatePolynomial) (m : q ∈ polys) : evalPolyRing root.embedding.ringMap q root.point = 0 := by
    obtain ⟨i, _, hm⟩ := Flatten.mem_flatMap.mp m
    obtain ⟨j, _, hm⟩ := Flatten.mem_flatMap.mp hm
    cases hm with
    | head => exact (vanishes i j).1
    | tail _ hm =>
      cases hm with
      | head => exact (vanishes i j).2
      | tail _ hm => cases hm
  obtain ⟨g, quotient, _, gz, factors⟩ := commonFactor_at_root root
    (DensePolynomial.isZero_false_of_eval_ne e.detEvent.lowerClear) polys allZero
  let iUnit : Canonical := ⟨0, 1⟩
  let b : RawPiece n := ⟨p.start, p.stop, matrixOfFn fun i j =>
    gaussianPolynomial (quotient (realPart (p.entries i j))) +
      DensePolynomial.scale iUnit (gaussianPolynomial (quotient (imagPart (p.entries i j))))⟩
  have entries (t : Rational) (i j : Fin n) : p.eval t i j = (⟨g.eval t, 0⟩ : Canonical) * b.eval t i j := by
    let a := p.entries i j
    have re := factors (realPart a) (mem i j (.head _)) t
    have im := factors (imagPart a) (mem i j (.tail _ (.head _))) t
    unfold RawPiece.eval
    rw [evalMatrix_apply, evalMatrix_apply]
    dsimp only [b, RawPiece.entries]
    rw [matrixOfFn_apply, DensePolynomial.eval_add,
      DensePolynomial.eval_scale]
    have ev (f : CoordinatePolynomial) : (gaussianPolynomial f).eval ⟨t, 0⟩ = ⟨f.eval t, 0⟩ :=
      eval_gaussianPolynomial f t
    rw [ev, ev]
    apply Canonical.ext
    · change (a.eval ⟨t, 0⟩).re = _
      refine (eval_realPart a t).symm.trans (re.trans ?_)
      change _ = g.eval t * (_ + (0 * _ - 1 * 0)) - 0 * _
      ring1
    · change (a.eval ⟨t, 0⟩).im = _
      refine (eval_imagPart a t).symm.trans (im.trans ?_)
      change _ = g.eval t * (0 + (0 * 0 + 1 * _)) + 0 * _
      ring1
  apply le_order_of_power_factor root (e.detEvent.factor root).2.2 gz (h := detPoly b)
  intro t
  let scalar : Canonical := ⟨g.eval t, 0⟩
  have matrix : p.eval t = Arithmetic.scale scalar (b.eval t) := by
    apply matrix_ext
    intro i j
    rw [Arithmetic.scale_apply]
    exact entries t i j
  rw [detPoly_eval, detPoly_eval, matrix, scalarDeterminant_scale]
  change (((⟨g.eval t, 0⟩ : Canonical) ^ n) * _).re = _
  rw [Purelib.Data.Gaussian.Power.realAxis_pow]
  change _ - 0 * _ = _
  ring1

/-- Each isolated determinant root bounds the absolute signed change in negative inertia by its order.

A unit rational change of basis exposes a regular pivot unless the whole matrix vanishes at the root.
Regular Schur reduction preserves both invariants. In the remaining zero matrix the determinant
contains at least one vanishing factor per dimension. -/
theorem abs_jump_le_detOrder : e.jump.natAbs ≤ e.detOrder := by
  induction n with
  | zero => exact e.abs_jump_le_dimension.trans (Nat.zero_le _)
  | succ n ih =>
    obtain ⟨r⟩ := e.detEvent.inhabited
    rcases p.zero_or_regular_basis h r with allZero | ⟨u, inv, unit, pivot⟩
    · exact e.abs_jump_le_dimension.trans (e.dimension_le_order_of_zero_matrix r allZero)
    · obtain ⟨f, cell, order, jump⟩ := e.exists_inBasis p u inv (by rw [unit]; decide)
      let k := Purelib.Data.Gaussian.Norm.Basic.normSq (scalarDeterminant (n + 1) u)
      have identity (t : Rational) : (detPoly (p.inBasis u)).eval t =
          (DensePolynomial.scale k (detPoly p)).eval t := by
        rw [DensePolynomial.eval_scale, detPoly_inBasis, mul_comm]
      have zero : evalPolyRing r.embedding.ringMap (detPoly (p.inBasis u)) r.point = 0 := by
        rw [evalPolyRing_eval_congr charZero_rational _ _ identity, evalPolyRing_scale charZero_rational,
          show evalPolyRing r.embedding.ringMap (detPoly p) r.point = 0 from r.is_root, mul_zero]
      let s : RationalOrderedRoot (detPoly (p.inBasis u))
          f.detEvent.cell.interval.lower f.detEvent.cell.interval.upper :=
        { r.of_equation zero with
          above := by rw [cell]; exact r.above
          below := by rw [cell]; exact r.below }
      obtain ⟨smaller, _, sameJump, sameOrder⟩ := f.exists_scaledSchur s pivot
      rw [← jump, ← sameJump, ← order, ← sameOrder]
      exact ih smaller

/-- The part of the determinant order left after the absolute jump is an even nonnegative integer. -/
theorem detOrder_eq_abs_jump_add_twice : ∃ k : Nat, e.detOrder = e.jump.natAbs + 2 * k := by
  have bound := e.abs_jump_le_detOrder
  have parity := e.jump_mod_two
  have signs := Int.natAbs_eq e.jump
  generalize e.jump.natAbs = magnitude at signs bound ⊢
  have split := Nat.sub_add_cancel bound
  have even : (e.detOrder - magnitude) % 2 = 0 := by omega0
  exact ⟨(e.detOrder - magnitude) / 2, by omega0⟩

/-- A simple determinant root has signed inertia jump plus or minus one. -/
theorem jump_unit_of_simple (simple : e.detOrder = 1) : e.jump = 1 ∨ e.jump = -1 := by
  obtain ⟨k, order⟩ := e.detOrder_eq_abs_jump_add_twice
  have unit : e.jump.natAbs = 1 := by
    generalize e.jump.natAbs = magnitude at order ⊢
    omega0
  have signs := Int.natAbs_eq e.jump
  rwa [unit] at signs

/-- A zero-jump matrix event (tangency or cancelling crossing) has determinant order at least two. -/
theorem detOrder_ge_two_of_jump_zero (zero : e.jump = 0) : 2 ≤ e.detOrder := by
  obtain ⟨k, order⟩ := e.detOrder_eq_abs_jump_add_twice
  have pos := e.detOrder_bounds.1
  rw [zero] at order
  change e.detOrder = 0 + 2 * k at order
  omega0

end MatrixEvent

/-- The magnitude of the total signed flow of a matrix inventory cannot exceed the sum of its determinant orders. -/
theorem MatrixInventory.abs_total_le_sum_detOrders {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    {c : Purelib.Data.Rat.Interval.Proper.Cell} (a : MatrixInventory p h c) :
    ((a.events.map MatrixEvent.jump).sum).natAbs ≤ (a.events.map MatrixEvent.detOrder).sum := by
  suffices go : ∀ es : List (MatrixEvent p h),
      ((es.map MatrixEvent.jump).sum).natAbs ≤ (es.map MatrixEvent.detOrder).sum from go a.events
  intro es
  induction es with
  | nil => exact Nat.zero_le _
  | cons e rest ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add e.abs_jump_le_detOrder ih)

end Purelib.LinearAlgebra.SpectralFlow.Algebraic

end
