module

public import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Piece
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Schur
import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic.RegularFactors
import Purelib.Polynomial.Dense.Rational.Roots.Extension
import Purelib.Data.Rat.Sign.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! Preservation of the matrix jump and determinant order under regular leading Schur reduction. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebraic.MatrixEvent

open Purelib.Algebra.Galois
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat
open Fraction (Rational)
open Sign.Basic (sign sign_eq_neg_one_iff)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Roots (eval_power_over)
open Purelib.RootIsolation.Sturm.Count

/-- A leading pivot regular at an isolated algebraic crossing can be removed on a nested rational cut.
The reduced polynomial matrix has exactly the same signed inertia jump and determinant order. -/
theorem exists_scaledSchur {n : Nat} {p : RawPiece (n + 1)} {h : CoefficientHermitian p} (e : MatrixEvent p h)
    (r : RationalOrderedRoot (detPoly p) e.detEvent.cell.interval.lower e.detEvent.cell.interval.upper)
    (pivot : evalPolyRing r.embedding.ringMap (p.diagonalPolynomial 0) r.point ≠ 0) :
    ∃ f : MatrixEvent p.scaledSchur (p.scaledSchur_hermitian h),
      f.detEvent.cell.interval.Refines e.detEvent.cell.interval ∧ f.jump = e.jump ∧ f.detOrder = e.detOrder := by
  let v := p.diagonalPolynomial 0
  let square := v * v
  let a := v * Power.power square n
  have identity (t : Rational) : (detPoly p).eval t * a.eval t = (detPoly p.scaledSchur).eval t * square.eval t := by
    unfold a square
    rw [DensePolynomial.eval_mul, Power.eval_power, DensePolynomial.eval_mul, detPoly_eval, detPoly_eval]
    exact p.scaledSchur_determinant h t
  have sq : evalPolyRing r.embedding.ringMap square r.point ≠ 0 := by
    rw [show evalPolyRing r.embedding.ringMap square r.point = _ from
      evalPolyRing_mul charZero_rational _ v v _]
    exact ExplicitField.mul_ne_zero pivot pivot
  have nz : evalPolyRing r.embedding.ringMap a r.point ≠ 0 := by
    unfold a
    rw [evalPolyRing_mul charZero_rational, eval_power_over]
    exact ExplicitField.mul_ne_zero pivot (ExplicitField.pow_ne_zero_of_ne_zero sq n)
  obtain ⟨cut, fits, full, order, l, u, empty⟩ := e.detEvent.exists_replacement r identity nz sq
  let c := cut.cell
  have regular (t : Rational) (clear : (a * square).eval t ≠ 0) : v.eval t ≠ 0 := by
    intro z
    apply clear
    rw [DensePolynomial.eval_mul, show square.eval t = _ from DensePolynomial.eval_mul v v t, z, mul_zero, mul_zero]
  have lower := regular _ l
  have upper := regular _ u
  have clearCut : Purelib.RootIsolation.Sturm.Count.Basic.cellCount2 v c = 0 := by
    apply (zero_iff_no_root c lower upper).mpr
    rintro ⟨s⟩
    have zero : evalPolyRing s.embedding.ringMap (a * square) s.point = 0 := by
      rw [evalPolyRing_mul charZero_rational _ a square,
        show evalPolyRing s.embedding.ringMap square s.point = _ from evalPolyRing_mul charZero_rational _ v v _,
        show evalPolyRing s.embedding.ringMap v s.point = 0 from s.is_root, mul_zero, mul_zero]
    exact (zero_iff_no_root c l u).mp empty ⟨s.of_equation zero⟩
  have signs := sign_eq_of_count_zero c.proper.le lower upper clearCut
  have correction : (if v.eval c.interval.lower < 0 then 1 else 0 : Nat) =
      (if v.eval c.interval.upper < 0 then 1 else 0 : Nat) := by
    by_cases neg : v.eval c.interval.lower < 0
    · have other := sign_eq_neg_one_iff.mp (signs.symm.trans (sign_eq_neg_one_iff.mpr neg))
      rw [ite_eq_left neg, ite_eq_left other]
    · have other : ¬ v.eval c.interval.upper < 0 :=
        fun h => neg (sign_eq_neg_one_iff.mp (signs.trans (sign_eq_neg_one_iff.mpr h)))
      rw [ite_eq_right neg, ite_eq_right other]
  let f := prepare p.scaledSchur (p.scaledSchur_hermitian h) cut
  refine ⟨f, fits, ?_, order⟩
  have same := e.counts_on_subcell (e.detEvent.refine c fits full) fits
  have left := p.negative_scaledSchur h c.interval.lower lower
  have right := p.negative_scaledSchur h c.interval.upper upper
  change e.lowerNeg = (p.prepareAt h c.interval.lower).diagonalization.signCounts.negative ∧
    e.upperNeg = (p.prepareAt h c.interval.upper).diagonalization.signCounts.negative at same
  unfold jump
  rw [same.1, same.2, left, right, show (p.diagonalPolynomial 0) = v from rfl, correction,
    f.lowerNeg_eq, f.upperNeg_eq]
  have cancel (x y k : Nat) : (x : Int) - y = ((x + k : Nat) : Int) - (y + k : Nat) := by omega0
  exact cancel _ _ _

end Purelib.LinearAlgebra.SpectralFlow.Algebraic.MatrixEvent

end
